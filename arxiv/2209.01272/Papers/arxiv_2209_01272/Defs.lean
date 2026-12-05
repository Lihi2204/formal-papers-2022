module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moslem Zamani, Hadi Abbaszadehpeivasti,
   Etienne de Klerk, "Convergence rate analysis of the gradient descent-ascent method for
   convex-concave saddle-point problems", arXiv:2209.01272, https://arxiv.org/abs/2209.01272.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.SaddlePoint
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import PaperLib.Optimization.FirstOrder.SmoothConvexInterpolation
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Definitions and Preliminaries for Gradient Descent-Ascent

This module defines the smooth (strongly) convex-concave function class
`F ∈ ℱ(L_x, L_y, L_xy, μ_x, μ_y)`, the saddle-point solution set `S⋆`, Algorithm 1 (gradient
descent-ascent), the rate formulas, quadratic gradient growth (Definition 3.1), and Conjecture 1
from Zamani, Abbaszadehpeivasti, and de Klerk (`arXiv:2209.01272`).

## Main declarations

* `Papers.arxiv_2209_01272.gradX`, `gradY`: Partial gradients with respect to `x` and `y`.
* `Papers.arxiv_2209_01272.IsSmoothConvexConcave`: Function class `ℱ(L_x, L_y, L_xy, μ_x, μ_y)`.
* `Papers.arxiv_2209_01272.saddlePointSet`: Saddle-point set `S⋆` via `IsSaddlePointOn`.
* `Papers.arxiv_2209_01272.gdaStep`, `gdaIter`: Algorithm 1 (gradient descent-ascent).
* `Papers.arxiv_2209_01272.gdaRate`, `gdaRatePoly`, `gdaOptStep`, `gdaOptRate`: Rate formulas.
* `Papers.arxiv_2209_01272.HasQuadraticGradientGrowth`, `gdaRateQGG`: Section 3 definitions.
* `Papers.arxiv_2209_01272.conjecture1`: Statement of Conjecture 1 (unproved in the paper).
* `Papers.arxiv_2209_01272.existsUnique_saddlePoint_of_pos`: Uniqueness of the saddle point
  when `min μ_x μ_y > 0`.
* `Papers.arxiv_2209_01272.vi_gda_one_step`: Introductory variational-inequality rate (1.2).
-/

public section

namespace Papers.arxiv_2209_01272

open scoped RealInnerProductSpace
open Set PaperLib.Optimization.FirstOrder

/-! ### Partial gradients -/

section PartialGradients

/-- Partial gradient of `func : E → F → ℝ` with respect to its first variable `x`. -/
noncomputable def gradX {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (func : E → F → ℝ) (x : E) (y : F) : E :=
  gradient (fun x' ↦ func x' y) x

/-- Defining formula for `gradX`. -/
theorem gradX_def {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (func : E → F → ℝ) (x : E) (y : F) :
    gradX func x y = gradient (fun x' ↦ func x' y) x := by rfl

/-- Partial gradient of `func : E → F → ℝ` with respect to its second variable `y`. -/
noncomputable def gradY {E F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (func : E → F → ℝ) (x : E) (y : F) : F :=
  gradient (fun y' ↦ func x y') y

/-- Defining formula for `gradY`. -/
theorem gradY_def {E F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (func : E → F → ℝ) (x : E) (y : F) :
    gradY func x y = gradient (fun y' ↦ func x y') y := by rfl

/-- Partial gradient of `func` in `x` computed from a `HasGradientAt` witness. -/
theorem gradX_eq_of_hasGradientAt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {func : E → F → ℝ} {x g : E} {y : F}
    (h : HasGradientAt (fun x' ↦ func x' y) g x) : gradX func x y = g :=
  h.gradient

/-- Partial gradient of `func` in `y` computed from a `HasGradientAt` witness. -/
theorem gradY_eq_of_hasGradientAt {E F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {func : E → F → ℝ} {x : E} {y g : F}
    (h : HasGradientAt (fun y' ↦ func x y') g y) : gradY func x y = g :=
  h.gradient

end PartialGradients

/-! ### Scalar rate functions -/

section ScalarRates

/-- Auxiliary function `u(t)` from Lemma 2.1. -/
noncomputable def gdaRatePoly (L μ c t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (L ^ 2 + μ ^ 2 + 2 * c ^ 2) * t ^ 2 - (L + μ) * t +
    (1 / 2 : ℝ) * (L - μ) * t * Real.sqrt ((L * t + μ * t - 2) ^ 2 + 4 * c ^ 2 * t ^ 2)

/-- Defining formula for `gdaRatePoly`. -/
theorem gdaRatePoly_def (L μ c t : ℝ) :
    gdaRatePoly L μ c t =
      (1 / 2 : ℝ) * (L ^ 2 + μ ^ 2 + 2 * c ^ 2) * t ^ 2 - (L + μ) * t +
        (1 / 2 : ℝ) * (L - μ) * t *
          Real.sqrt ((L * t + μ * t - 2) ^ 2 + 4 * c ^ 2 * t ^ 2) := by rfl

/-- One-step contraction factor `α(L, μ, Lxy, t)` from Theorem 2.2. -/
noncomputable def gdaRate (L μ Lxy t : ℝ) : ℝ :=
  1 + gdaRatePoly L μ Lxy t

/-- Relation `gdaRate = 1 + gdaRatePoly`. -/
theorem gdaRate_eq_one_add_poly (L μ Lxy t : ℝ) :
    gdaRate L μ Lxy t = 1 + gdaRatePoly L μ Lxy t := by rfl

/-- Defining formula for `gdaRate`. -/
theorem gdaRate_def (L μ Lxy t : ℝ) :
    gdaRate L μ Lxy t =
      1 + (1 / 2 : ℝ) * (L ^ 2 + μ ^ 2 + 2 * Lxy ^ 2) * t ^ 2 - (L + μ) * t +
        (1 / 2 : ℝ) * (L - μ) * t *
          Real.sqrt ((L * t + μ * t - 2) ^ 2 + 4 * Lxy ^ 2 * t ^ 2) := by
  rw [gdaRate_eq_one_add_poly, gdaRatePoly_def]; ring

/-- Optimal step length `t⋆` from Proposition 2.3 (equation (2.7)). -/
noncomputable def gdaOptStep (L μ Lxy : ℝ) : ℝ :=
  2 * ((L + μ) * Real.sqrt (Lxy ^ 2 + L * μ) + Lxy * (μ - L)) /
    ((4 * Lxy ^ 2 + (L + μ) ^ 2) * Real.sqrt (Lxy ^ 2 + L * μ))

/-- Defining formula for `gdaOptStep`. -/
theorem gdaOptStep_def (L μ Lxy : ℝ) :
    gdaOptStep L μ Lxy =
      2 * ((L + μ) * Real.sqrt (Lxy ^ 2 + L * μ) + Lxy * (μ - L)) /
        ((4 * Lxy ^ 2 + (L + μ) ^ 2) * Real.sqrt (Lxy ^ 2 + L * μ)) := by rfl

/-- Optimal one-step contraction factor `α⋆` from Proposition 2.3 (equation (2.8)). -/
noncomputable def gdaOptRate (L μ Lxy : ℝ) : ℝ :=
  (8 * Lxy * (L ^ 2 - μ ^ 2) * Real.sqrt (L * μ + Lxy ^ 2) + (L ^ 2 - μ ^ 2) ^ 2 +
      16 * Lxy ^ 2 * (L * μ + Lxy ^ 2)) /
    ((L + μ) ^ 2 + 4 * Lxy ^ 2) ^ 2

/-- Defining formula for `gdaOptRate`. -/
theorem gdaOptRate_def (L μ Lxy : ℝ) :
    gdaOptRate L μ Lxy =
      (8 * Lxy * (L ^ 2 - μ ^ 2) * Real.sqrt (L * μ + Lxy ^ 2) + (L ^ 2 - μ ^ 2) ^ 2 +
          16 * Lxy ^ 2 * (L * μ + Lxy ^ 2)) /
        ((L + μ) ^ 2 + 4 * Lxy ^ 2) ^ 2 := by rfl

/-- One-step contraction factor `α` under quadratic gradient growth from Theorem 3.3. -/
noncomputable def gdaRateQGG (L μF Lxy t : ℝ) : ℝ :=
  t * (2 * t * Lxy * Real.sqrt (μF * (L - μF)) + μF * (L * t - 2) + t * Lxy ^ 2) + 1

/-- Defining formula for `gdaRateQGG`. -/
theorem gdaRateQGG_def (L μF Lxy t : ℝ) :
    gdaRateQGG L μF Lxy t =
      t * (2 * t * Lxy * Real.sqrt (μF * (L - μF)) + μF * (L * t - 2) + t * Lxy ^ 2) + 1 := by
  rfl

end ScalarRates

/-! ### Saddle-point set and product Hilbert space norms -/

section SaddleSet

/-- Solution set `S⋆ ⊆ WithLp 2 (E × F)` of the saddle-point problem `min_x max_y F(x, y)`. -/
def saddlePointSet {E F : Type*} (func : E → F → ℝ) : Set (WithLp 2 (E × F)) :=
  {z | IsSaddlePointOn univ univ func (WithLp.ofLp z).1 (WithLp.ofLp z).2}

/-- Membership characterization for `saddlePointSet`. -/
@[simp]
theorem mem_saddlePointSet_iff {E F : Type*} {func : E → F → ℝ} {z : WithLp 2 (E × F)} :
    z ∈ saddlePointSet func ↔
      IsSaddlePointOn univ univ func (WithLp.ofLp z).1 (WithLp.ofLp z).2 := by rfl

/-- Expanded saddle-point inequalities for membership in `saddlePointSet`. -/
theorem mem_saddlePointSet_iff_le {E F : Type*} {func : E → F → ℝ} {x : E} {y : F} :
    WithLp.toLp 2 (x, y) ∈ saddlePointSet func ↔
      (∀ y' : F, func x y' ≤ func x y) ∧ (∀ x' : E, func x y ≤ func x' y) := by
  constructor
  · intro h
    exact ⟨fun y' ↦ h x (mem_univ x) y' (mem_univ y'),
      fun x' ↦ h x' (mem_univ x') y (mem_univ y)⟩
  · rintro ⟨hy, hx⟩ x' _ y' _
    exact (hy y').trans (hx x')

/-- Squared norm on `WithLp 2 (E × F)` splits as the sum of squared component norms. -/
theorem prodLp_norm_sq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : E) (y : F) :
    ‖WithLp.toLp 2 (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  simp only [real_inner_self_eq_norm_sq]

/-- Squared distance on `WithLp 2 (E × F)` splits as the sum of squared component distances. -/
theorem prodLp_norm_sub_sq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x₁ x₂ : E) (y₁ y₂ : F) :
    ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖ ^ 2 =
      ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 := by
  have hsub : WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂) =
      WithLp.toLp 2 (x₁ - x₂, y₁ - y₂) := rfl
  rw [hsub, prodLp_norm_sq]

/-- Squared norm of a difference of `WithLp 2 (E × F)` elements splits by coordinates. -/
theorem prodLp_norm_sub_sq' {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (z₁ z₂ : WithLp 2 (E × F)) :
    ‖z₁ - z₂‖ ^ 2 =
      ‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ ^ 2 +
        ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_sq]

end SaddleSet

/-! ### Smooth convex-concave class, Algorithm 1, QGG, and Conjecture 1 -/

section MainSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Smooth (strongly) convex-concave saddle-point function class `ℱ(Lx, Ly, Lxy, μx, μy)`.

A function `func : E → F → ℝ` belongs to `ℱ(Lx, Ly, Lxy, μx, μy)` if:
1. `Lx, Ly, Lxy, μx, μy ≥ 0`,
2. For each `y`, `x ↦ func x y` has `Lx`-Lipschitz gradient `gradX func · y` and is
   `μx`-strongly convex on `univ`,
3. For each `x`, `y ↦ func x y` has `Ly`-Lipschitz gradient `gradY func x ·` and `y ↦ -func x y`
   is `μy`-strongly convex on `univ`,
4. Cross-Lipschitz bounds: `‖gradX func x y₂ - gradX func x y₁‖ ≤ Lxy * ‖y₂ - y₁‖` and
   `‖gradY func x₂ y - gradY func x₁ y‖ ≤ Lxy * ‖x₂ - x₁‖`. -/
def IsSmoothConvexConcave (Lx Ly Lxy μx μy : ℝ) (func : E → F → ℝ) : Prop :=
  0 ≤ Lx ∧ 0 ≤ Ly ∧ 0 ≤ Lxy ∧ 0 ≤ μx ∧ 0 ≤ μy ∧
    (∀ y : F, TauCeti.HasLipschitzGrad Lx (fun x ↦ func x y) (fun x ↦ gradX func x y)) ∧
    (∀ x : E, TauCeti.HasLipschitzGrad Ly (fun y ↦ func x y) (fun y ↦ gradY func x y)) ∧
    (∀ x : E, ∀ y₁ y₂ : F, ‖gradX func x y₂ - gradX func x y₁‖ ≤ Lxy * ‖y₂ - y₁‖) ∧
    (∀ x₁ x₂ : E, ∀ y : F, ‖gradY func x₂ y - gradY func x₁ y‖ ≤ Lxy * ‖x₂ - x₁‖) ∧
    (∀ y : F, StrongConvexOn univ μx (fun x ↦ func x y)) ∧
    (∀ x : E, StrongConvexOn univ μy (fun y ↦ -func x y))

/-- Defining equivalence for `IsSmoothConvexConcave`. -/
theorem isSmoothConvexConcave_iff {Lx Ly Lxy μx μy : ℝ} {func : E → F → ℝ} :
    IsSmoothConvexConcave Lx Ly Lxy μx μy func ↔
      0 ≤ Lx ∧ 0 ≤ Ly ∧ 0 ≤ Lxy ∧ 0 ≤ μx ∧ 0 ≤ μy ∧
      (∀ y : F, TauCeti.HasLipschitzGrad Lx (fun x ↦ func x y) (fun x ↦ gradX func x y)) ∧
      (∀ x : E, TauCeti.HasLipschitzGrad Ly (fun y ↦ func x y) (fun y ↦ gradY func x y)) ∧
      (∀ x : E, ∀ y₁ y₂ : F, ‖gradX func x y₂ - gradX func x y₁‖ ≤ Lxy * ‖y₂ - y₁‖) ∧
      (∀ x₁ x₂ : E, ∀ y : F, ‖gradY func x₂ y - gradY func x₁ y‖ ≤ Lxy * ‖x₂ - x₁‖) ∧
      (∀ y : F, StrongConvexOn univ μx (fun x ↦ func x y)) ∧
      (∀ x : E, StrongConvexOn univ μy (fun y ↦ -func x y)) := by rfl

namespace IsSmoothConvexConcave

variable {Lx Ly Lxy μx μy : ℝ} {func : E → F → ℝ}

/-- Nonnegativity of `Lx`. -/
theorem lx_nonneg (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) : 0 ≤ Lx := h.1

/-- Nonnegativity of `Ly`. -/
theorem ly_nonneg (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) : 0 ≤ Ly := h.2.1

/-- Nonnegativity of `Lxy`. -/
theorem lxy_nonneg (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) : 0 ≤ Lxy := h.2.2.1

/-- Nonnegativity of `μx`. -/
theorem mux_nonneg (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) : 0 ≤ μx := h.2.2.2.1

/-- Nonnegativity of `μy`. -/
theorem muy_nonneg (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) : 0 ≤ μy := h.2.2.2.2.1

/-- `Lx`-Lipschitz gradient in `x`. -/
theorem hasLipschitzGrad_x (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (y : F) :
    TauCeti.HasLipschitzGrad Lx (fun x ↦ func x y) (fun x ↦ gradX func x y) :=
  h.2.2.2.2.2.1 y

/-- `Ly`-Lipschitz gradient in `y`. -/
theorem hasLipschitzGrad_y (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (x : E) :
    TauCeti.HasLipschitzGrad Ly (fun y ↦ func x y) (fun y ↦ gradY func x y) :=
  h.2.2.2.2.2.2.1 x

/-- Cross-Lipschitz bound for `gradX` in `y`. -/
theorem gradX_lipschitz_y (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (x : E) (y₁ y₂ : F) :
    ‖gradX func x y₂ - gradX func x y₁‖ ≤ Lxy * ‖y₂ - y₁‖ :=
  h.2.2.2.2.2.2.2.1 x y₁ y₂

/-- Cross-Lipschitz bound for `gradY` in `x`. -/
theorem gradY_lipschitz_x (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (x₁ x₂ : E) (y : F) :
    ‖gradY func x₂ y - gradY func x₁ y‖ ≤ Lxy * ‖x₂ - x₁‖ :=
  h.2.2.2.2.2.2.2.2.1 x₁ x₂ y

/-- `μx`-strong convexity in `x`. -/
theorem strongConvexOn_x (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (y : F) :
    StrongConvexOn univ μx (fun x ↦ func x y) :=
  h.2.2.2.2.2.2.2.2.2.1 y

/-- `μy`-strong concavity in `y` (stated as strong convexity of `-func x ·`). -/
theorem strongConvexOn_neg_y (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (x : E) :
    StrongConvexOn univ μy (fun y ↦ -func x y) :=
  h.2.2.2.2.2.2.2.2.2.2 x

/-- Convexity in `x`. -/
theorem convexOn_x (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (y : F) :
    ConvexOn ℝ univ (fun x ↦ func x y) :=
  strongConvexOn_zero.1 ((h.strongConvexOn_x y).mono h.mux_nonneg)

/-- Convexity of `-func x ·` in `y`. -/
theorem convexOn_neg_y (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (x : E) :
    ConvexOn ℝ univ (fun y ↦ -func x y) :=
  strongConvexOn_zero.1 ((h.strongConvexOn_neg_y x).mono h.muy_nonneg)

/-- `HasGradientAt` witness in `x`. -/
theorem hasGradientAt_x (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (x : E) (y : F) :
    HasGradientAt (fun x' ↦ func x' y) (gradX func x y) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 ((h.hasLipschitzGrad_x y).hasFDerivAt x)

/-- `HasGradientAt` witness in `y`. -/
theorem hasGradientAt_y (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (x : E) (y : F) :
    HasGradientAt (fun y' ↦ func x y') (gradY func x y) y :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 ((h.hasLipschitzGrad_y x).hasFDerivAt y)

/-- `HasGradientAt` witness for `-func x ·` in `y`. -/
theorem hasGradientAt_neg_y (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (x : E) (y : F) :
    HasGradientAt (fun y' ↦ -func x y') (-gradY func x y) y := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  exact ((h.hasLipschitzGrad_y x).neg).hasFDerivAt y

/-- Monotonicity of `IsSmoothConvexConcave` in the smoothness and strong-convexity constants. -/
theorem mono (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func)
    {Lx' Ly' Lxy' μx' μy' : ℝ}
    (hLx : Lx ≤ Lx') (hLy : Ly ≤ Ly') (hLxy : Lxy ≤ Lxy')
    (hμx0 : 0 ≤ μx') (hμx : μx' ≤ μx) (hμy0 : 0 ≤ μy') (hμy : μy' ≤ μy) :
    IsSmoothConvexConcave Lx' Ly' Lxy' μx' μy' func :=
  ⟨h.lx_nonneg.trans hLx, h.ly_nonneg.trans hLy, h.lxy_nonneg.trans hLxy, hμx0, hμy0,
    fun y ↦ (h.hasLipschitzGrad_x y).mono hLx,
    fun x ↦ (h.hasLipschitzGrad_y x).mono hLy,
    fun x y₁ y₂ ↦ (h.gradX_lipschitz_y x y₁ y₂).trans
      (mul_le_mul_of_nonneg_right hLxy (norm_nonneg _)),
    fun x₁ x₂ y ↦ (h.gradY_lipschitz_x x₁ x₂ y).trans
      (mul_le_mul_of_nonneg_right hLxy (norm_nonneg _)),
    fun y ↦ (h.strongConvexOn_x y).mono hμx,
    fun x ↦ (h.strongConvexOn_neg_y x).mono hμy⟩

/-- Each `x`-slice has bounded curvature `(μx, Lx)`. -/
theorem hasBoundedCurvature_x (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (y : F) :
    Optimization.HasBoundedCurvature μx Lx (fun x ↦ func x y) := by
  have hcurv := (Optimization.hasBoundedCurvature_neg_self_iff_hasLipschitzGrad h.lx_nonneg
    (fun x ↦ (h.hasLipschitzGrad_x y).hasFDerivAt x)).2 (h.hasLipschitzGrad_x y)
  exact Optimization.hasBoundedCurvature_iff.2 ⟨h.strongConvexOn_x y, hcurv.2⟩

/-- Each negated `y`-slice has bounded curvature `(μy, Ly)`. -/
theorem hasBoundedCurvature_neg_y (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (x : E) :
    Optimization.HasBoundedCurvature μy Ly (fun y ↦ -func x y) := by
  have hlip : TauCeti.HasLipschitzGrad Ly (fun y ↦ -func x y) (fun y ↦ -gradY func x y) :=
    (h.hasLipschitzGrad_y x).neg
  have hcurv := (Optimization.hasBoundedCurvature_neg_self_iff_hasLipschitzGrad h.ly_nonneg
    (fun y ↦ hlip.hasFDerivAt y)).2 hlip
  exact Optimization.hasBoundedCurvature_iff.2 ⟨h.strongConvexOn_neg_y x, hcurv.2⟩

/-- Subgradient membership of `gradX func x y` in the convex slice `func · y`. -/
theorem gradX_mem_subdifferential (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func)
    (x : E) (y : F) :
    gradX func x y ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (func z y : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro x'
  simp only [innerₗ_apply_apply]
  have hle := (h.convexOn_x y).add_inner_le_of_hasFDerivAt
    ((h.hasLipschitzGrad_x y).hasFDerivAt x) x'
  rw [real_inner_comm] at hle
  exact hle

/-- Subgradient membership of `-gradY func x y` in the convex slice `-func x ·`. -/
theorem neg_gradY_mem_subdifferential (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func)
    (x : E) (y : F) :
    -gradY func x y ∈
      TauCeti.subdifferential (innerₗ F) (fun z ↦ ((-func x z : ℝ) : EReal)) y := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro y'
  simp only [innerₗ_apply_apply]
  have hlip := (h.hasLipschitzGrad_y x).neg
  have hle := (h.convexOn_neg_y x).add_inner_le_of_hasFDerivAt (hlip.hasFDerivAt y) y'
  rw [real_inner_comm] at hle
  exact hle

/-- Two-point PEP interpolation inequality for the `x`-slice when `μx < Lx`. -/
theorem pepInterpolationResidual_x_nonpos (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func)
    (hμL : μx < Lx) (y : F) (x₁ x₂ : E) :
    Optimization.pepInterpolationResidual μx Lx
      x₁ (gradX func x₁ y) (func x₁ y) x₂ (gradX func x₂ y) (func x₂ y) ≤ 0 :=
  (h.hasBoundedCurvature_x y).pepInterpolationResidual_nonpos hμL
    (h.mux_nonneg.trans_lt hμL).ne'
    (h.gradX_mem_subdifferential x₁ y) (h.gradX_mem_subdifferential x₂ y)

/-- Two-point PEP interpolation inequality for the negated `y`-slice when `μy < Ly`. -/
theorem pepInterpolationResidual_neg_y_nonpos (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func)
    (hμL : μy < Ly) (x : E) (y₁ y₂ : F) :
    Optimization.pepInterpolationResidual μy Ly
      y₁ (-gradY func x y₁) (-func x y₁) y₂ (-gradY func x y₂) (-func x y₂) ≤ 0 :=
  (h.hasBoundedCurvature_neg_y x).pepInterpolationResidual_nonpos hμL
    (h.muy_nonneg.trans_lt hμL).ne'
    (h.neg_gradY_mem_subdifferential x y₁) (h.neg_gradY_mem_subdifferential x y₂)

/-- Positive scalar rescaling of a smooth convex-concave function. -/
theorem const_mul (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) {c : ℝ} (hc : 0 < c) :
    IsSmoothConvexConcave (c * Lx) (c * Ly) (c * Lxy) (c * μx) (c * μy)
      (fun x y ↦ c * func x y) := by
  have hfd_x : ∀ x y,
      HasFDerivAt (fun x' ↦ c * func x' y) (innerSL ℝ (c • gradX func x y)) x := by
    intro x y
    have h1 := ((h.hasLipschitzGrad_x y).hasFDerivAt x).const_mul c
    convert h1 using 1
    ext v; simp
  have hfd_y : ∀ x y,
      HasFDerivAt (fun y' ↦ c * func x y') (innerSL ℝ (c • gradY func x y)) y := by
    intro x y
    have h1 := ((h.hasLipschitzGrad_y x).hasFDerivAt y).const_mul c
    convert h1 using 1
    ext v; simp
  have hgx : ∀ x y, gradX (fun x' y' ↦ c * func x' y') x y = c • gradX func x y := fun x y ↦
    gradX_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 (hfd_x x y))
  have hgy : ∀ x y, gradY (fun x' y' ↦ c * func x' y') x y = c • gradY func x y := fun x y ↦
    gradY_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 (hfd_y x y))
  refine ⟨mul_nonneg hc.le h.lx_nonneg, mul_nonneg hc.le h.ly_nonneg,
    mul_nonneg hc.le h.lxy_nonneg, mul_nonneg hc.le h.mux_nonneg, mul_nonneg hc.le h.muy_nonneg,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    refine TauCeti.hasLipschitzGrad_iff.2
      ⟨mul_nonneg hc.le h.lx_nonneg, fun x ↦ by rw [hgx]; exact hfd_x x y, fun x₁ x₂ ↦ ?_⟩
    rw [hgx, hgx, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h.hasLipschitzGrad_x y).lipschitz x₁ x₂) hc.le
  · intro x
    refine TauCeti.hasLipschitzGrad_iff.2
      ⟨mul_nonneg hc.le h.ly_nonneg, fun y ↦ by rw [hgy]; exact hfd_y x y, fun y₁ y₂ ↦ ?_⟩
    rw [hgy, hgy, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h.hasLipschitzGrad_y x).lipschitz y₁ y₂) hc.le
  · intro x y₁ y₂
    rw [hgx, hgx, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.gradX_lipschitz_y x y₁ y₂) hc.le
  · intro x₁ x₂ y
    rw [hgy, hgy, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.gradY_lipschitz_x x₁ x₂ y) hc.le
  · intro y
    rw [strongConvexOn_iff_convex]
    have hcv := (strongConvexOn_iff_convex.1 (h.strongConvexOn_x y)).smul hc.le
    convert hcv using 1
    ext x; dsimp only [Pi.smul_apply, smul_eq_mul]; ring
  · intro x
    rw [strongConvexOn_iff_convex]
    have hcv := (strongConvexOn_iff_convex.1 (h.strongConvexOn_neg_y x)).smul hc.le
    convert hcv using 1
    ext y; dsimp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Translation invariance of `IsSmoothConvexConcave`. -/
theorem translate (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (x₀ : E) (y₀ : F) :
    IsSmoothConvexConcave Lx Ly Lxy μx μy (fun x y ↦ func (x + x₀) (y + y₀)) := by
  have hfd_x : ∀ x y,
      HasFDerivAt (fun x' ↦ func (x' + x₀) (y + y₀))
        (innerSL ℝ (gradX func (x + x₀) (y + y₀))) x := by
    intro x y
    simpa [Function.comp_def] using
      ((h.hasLipschitzGrad_x (y + y₀)).hasFDerivAt (x + x₀)).comp x
        ((hasFDerivAt_id x).add_const x₀)
  have hfd_y : ∀ x y,
      HasFDerivAt (fun y' ↦ func (x + x₀) (y' + y₀))
        (innerSL ℝ (gradY func (x + x₀) (y + y₀))) y := by
    intro x y
    simpa [Function.comp_def] using
      ((h.hasLipschitzGrad_y (x + x₀)).hasFDerivAt (y + y₀)).comp y
        ((hasFDerivAt_id y).add_const y₀)
  have hgx : ∀ x y,
      gradX (fun x' y' ↦ func (x' + x₀) (y' + y₀)) x y = gradX func (x + x₀) (y + y₀) :=
    fun x y ↦ gradX_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 (hfd_x x y))
  have hgy : ∀ x y,
      gradY (fun x' y' ↦ func (x' + x₀) (y' + y₀)) x y = gradY func (x + x₀) (y + y₀) :=
    fun x y ↦ gradY_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 (hfd_y x y))
  refine ⟨h.lx_nonneg, h.ly_nonneg, h.lxy_nonneg, h.mux_nonneg, h.muy_nonneg,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    refine TauCeti.hasLipschitzGrad_iff.2
      ⟨h.lx_nonneg, fun x ↦ by rw [hgx]; exact hfd_x x y, fun x₁ x₂ ↦ ?_⟩
    rw [hgx, hgx]
    simpa [add_sub_add_right_eq_sub] using
      (h.hasLipschitzGrad_x (y + y₀)).lipschitz (x₁ + x₀) (x₂ + x₀)
  · intro x
    refine TauCeti.hasLipschitzGrad_iff.2
      ⟨h.ly_nonneg, fun y ↦ by rw [hgy]; exact hfd_y x y, fun y₁ y₂ ↦ ?_⟩
    rw [hgy, hgy]
    simpa [add_sub_add_right_eq_sub] using
      (h.hasLipschitzGrad_y (x + x₀)).lipschitz (y₁ + y₀) (y₂ + y₀)
  · intro x y₁ y₂
    rw [hgx, hgx]
    simpa [add_sub_add_right_eq_sub] using
      h.gradX_lipschitz_y (x + x₀) (y₁ + y₀) (y₂ + y₀)
  · intro x₁ x₂ y
    rw [hgy, hgy]
    simpa [add_sub_add_right_eq_sub] using
      h.gradY_lipschitz_x (x₁ + x₀) (x₂ + x₀) (y + y₀)
  · intro y
    exact ((h.hasBoundedCurvature_x (y + y₀)).comp_add_right x₀).strongConvexOn
  · intro x
    exact ((h.hasBoundedCurvature_neg_y (x + x₀)).comp_add_right y₀).strongConvexOn

end IsSmoothConvexConcave

/-- One step of Algorithm 1 (gradient descent-ascent) with step length `t`. -/
noncomputable def gdaStep (func : E → F → ℝ) (t : ℝ) (z : WithLp 2 (E × F)) :
    WithLp 2 (E × F) :=
  let p := WithLp.ofLp z
  WithLp.toLp 2 (p.1 - t • gradX func p.1 p.2, p.2 + t • gradY func p.1 p.2)

/-- Defining formula for `gdaStep`. -/
theorem gdaStep_def (func : E → F → ℝ) (t : ℝ) (z : WithLp 2 (E × F)) :
    gdaStep func t z =
      WithLp.toLp 2 ((WithLp.ofLp z).1 - t • gradX func (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        (WithLp.ofLp z).2 + t • gradY func (WithLp.ofLp z).1 (WithLp.ofLp z).2) := by rfl

/-- First coordinate of `gdaStep`. -/
@[simp]
theorem gdaStep_fst (func : E → F → ℝ) (t : ℝ) (x : E) (y : F) :
    (gdaStep func t (WithLp.toLp 2 (x, y))).fst = x - t • gradX func x y := by rfl

/-- Second coordinate of `gdaStep`. -/
@[simp]
theorem gdaStep_snd (func : E → F → ℝ) (t : ℝ) (x : E) (y : F) :
    (gdaStep func t (WithLp.toLp 2 (x, y))).snd = y + t • gradY func x y := by rfl

/-- `k`-th iterate of Algorithm 1 starting from `z`. -/
noncomputable def gdaIter (func : E → F → ℝ) (t : ℝ) (k : ℕ) (z : WithLp 2 (E × F)) :
    WithLp 2 (E × F) :=
  (gdaStep func t)^[k] z

/-- Defining formula for `gdaIter`. -/
theorem gdaIter_def (func : E → F → ℝ) (t : ℝ) (k : ℕ) (z : WithLp 2 (E × F)) :
    gdaIter func t k z = (gdaStep func t)^[k] z := by rfl

/-- Zero-step iterate of `gdaIter`. -/
@[simp]
theorem gdaIter_zero (func : E → F → ℝ) (t : ℝ) (z : WithLp 2 (E × F)) :
    gdaIter func t 0 z = z := by rfl

/-- Successor step of `gdaIter`. -/
@[simp]
theorem gdaIter_succ (func : E → F → ℝ) (t : ℝ) (k : ℕ) (z : WithLp 2 (E × F)) :
    gdaIter func t (k + 1) z = gdaStep func t (gdaIter func t k z) :=
  Function.iterate_succ_apply' _ _ _

/-- Quadratic gradient growth (Definition 3.1, equation (3.1)). -/
def HasQuadraticGradientGrowth (μF : ℝ) (func : E → F → ℝ) : Prop :=
  ∀ (x : E) (y : F),
    let p := WithLp.ofLp (Optimization.metricProj (saddlePointSet func) (WithLp.toLp 2 (x, y)))
    μF * (Metric.infDist (WithLp.toLp 2 (x, y)) (saddlePointSet func)) ^ 2 ≤
      ⟪gradX func x y, x - p.1⟫ - ⟪gradY func x y, y - p.2⟫

/-- Defining equivalence for `HasQuadraticGradientGrowth`. -/
theorem hasQuadraticGradientGrowth_iff {μF : ℝ} {func : E → F → ℝ} :
    HasQuadraticGradientGrowth μF func ↔
      ∀ (x : E) (y : F),
        let p :=
          WithLp.ofLp (Optimization.metricProj (saddlePointSet func) (WithLp.toLp 2 (x, y)))
        μF * (Metric.infDist (WithLp.toLp 2 (x, y)) (saddlePointSet func)) ^ 2 ≤
          ⟪gradX func x y, x - p.1⟫ - ⟪gradY func x y, y - p.2⟫ := by rfl

/-- Statement of Conjecture 1 (Section 2, unproved open conjecture in `arXiv:2209.01272`).

This records the exact conjectured one-step contraction rate in terms of all five parameters
`(Lx, Ly, Lxy, μx, μy)` when `μy > μx > 0`, `Lx ≥ Ly`, and `μbar` is well-defined
(`0 < Lxy` and `c + t * Lxy ^ 2 + Lx * (2 - Lx * t) ≠ 0`, plus `0 ≤ 1 + t * (c + t * Lxy ^ 2)`). -/
def conjecture1 (E' F' : Type*)
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F'] : Prop :=
  ∀ (Lx Ly Lxy μx μy t : ℝ) (func : E' → F' → ℝ),
    IsSmoothConvexConcave Lx Ly Lxy μx μy func →
    0 < μx → μx < μy → Ly ≤ Lx → 0 < Lxy →
    let c := (1 / 2 : ℝ) * (Ly ^ 2 + μx ^ 2) * t - (Ly + μx) +
      (1 / 2 : ℝ) * (Ly - μx) * Real.sqrt ((Ly * t + μx * t - 2) ^ 2 + 4 * Lxy ^ 2 * t ^ 2)
    let den := t * Lxy * (c + t * Lxy ^ 2 + Lx * (2 - Lx * t))
    den ≠ 0 →
    0 ≤ 1 + t * (c + t * Lxy ^ 2) →
    let μbar := (c + 2 * Lx - Lx ^ 2 * t + Lx * Lxy ^ 2 * t ^ 2 -
        (c + Lx * (2 - Lx * t)) * Real.sqrt (1 + t * (c + t * Lxy ^ 2))) / den
    ∀ (xStar x₁ : E') (yStar y₁ : F'),
      WithLp.toLp 2 (xStar, yStar) ∈ saddlePointSet func →
      let z₂ := WithLp.ofLp (gdaStep func t (WithLp.toLp 2 (x₁, y₁)))
      ((Lxy ^ 2 * (μy - μx) ≤ μx * μy * (Lx - Ly) ∧
          0 < t ∧ t < 2 * μy / (Lx * μy + Lxy ^ 2)) →
        (μy ≤ μbar → ‖z₂.1 - xStar‖ ^ 2 + ‖z₂.2 - yStar‖ ^ 2 ≤
          gdaRate Lx μy Lxy t * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2)) ∧
        (μbar ≤ μy → ‖z₂.1 - xStar‖ ^ 2 + ‖z₂.2 - yStar‖ ^ 2 ≤
          gdaRate Ly μx Lxy t * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2))) ∧
      ((μx * μy * (Lx - Ly) ≤ Lxy ^ 2 * (μy - μx) ∧
          0 < t ∧ t < 2 * μx / (Ly * μx + Lxy ^ 2)) →
        (μy ≤ μbar → ‖z₂.1 - xStar‖ ^ 2 + ‖z₂.2 - yStar‖ ^ 2 ≤
          gdaRate Lx μy Lxy t * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2)) ∧
        (μbar ≤ μy → ‖z₂.1 - xStar‖ ^ 2 + ‖z₂.2 - yStar‖ ^ 2 ≤
          gdaRate Ly μx Lxy t * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2)))

/-! ### Geometry of the saddle-point set and uniqueness -/

/-- First-order characterization of saddle points for smooth convex-concave functions:
`(x, y) ∈ S⋆` iff `gradX func x y = 0` and `gradY func x y = 0`. -/
theorem mem_saddlePointSet_iff_grad_eq_zero {Lx Ly Lxy μx μy : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (x : E) (y : F) :
    WithLp.toLp 2 (x, y) ∈ saddlePointSet func ↔
      gradX func x y = 0 ∧ gradY func x y = 0 := by
  rw [mem_saddlePointSet_iff_le]
  have hx : (∀ x' : E, func x y ≤ func x' y) ↔ gradX func x y = 0 := by
    simpa [IsMinOn, IsMinFilter] using
      (isMinOn_iff_gradient_eq_zero_of_convexOn (h.convexOn_x y)
        (fun x' ↦ h.hasGradientAt_x x' y) x)
  have hy : (∀ y' : F, func x y' ≤ func x y) ↔ gradY func x y = 0 := by
    have hmin := isMinOn_iff_gradient_eq_zero_of_convexOn (h.convexOn_neg_y x)
      (fun y' ↦ h.hasGradientAt_neg_y x y') y
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, mem_univ, true_implies,
      neg_le_neg_iff, neg_eq_zero] at hmin
    exact hmin
  tauto

/-- At any saddle point, the `x`-gradient vanishes. -/
theorem gradX_eq_zero_of_mem_saddlePointSet {Lx Ly Lxy μx μy : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) {x : E} {y : F}
    (hs : WithLp.toLp 2 (x, y) ∈ saddlePointSet func) :
    gradX func x y = 0 :=
  ((mem_saddlePointSet_iff_grad_eq_zero h x y).1 hs).1

/-- At any saddle point, the `y`-gradient vanishes. -/
theorem gradY_eq_zero_of_mem_saddlePointSet {Lx Ly Lxy μx μy : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) {x : E} {y : F}
    (hs : WithLp.toLp 2 (x, y) ∈ saddlePointSet func) :
    gradY func x y = 0 :=
  ((mem_saddlePointSet_iff_grad_eq_zero h x y).1 hs).2

/-- The saddle-point set `S⋆` is closed for any `func ∈ ℱ(Lx, Ly, Lxy, μx, μy)`. -/
theorem isClosed_saddlePointSet {Lx Ly Lxy μx μy : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) :
    IsClosed (saddlePointSet func) := by
  have heq : saddlePointSet func =
      (⋂ x' : E, {z : WithLp 2 (E × F) |
        func (WithLp.ofLp z).1 (WithLp.ofLp z).2 ≤ func x' (WithLp.ofLp z).2}) ∩
      (⋂ y' : F, {z : WithLp 2 (E × F) |
        func (WithLp.ofLp z).1 y' ≤ func (WithLp.ofLp z).1 (WithLp.ofLp z).2}) := by
    ext z
    have hz : z = WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2) := rfl
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rw [hz, mem_saddlePointSet_iff_le]
    tauto
  have hcont_F : Continuous (fun z : WithLp 2 (E × F) ↦
      func (WithLp.ofLp z).1 (WithLp.ofLp z).2) := by
    rw [Metric.continuous_iff]
    intro z ε hε
    set x₀ : E := (WithLp.ofLp z).1
    set y₀ : F := (WithLp.ofLp z).2
    have hcx := (h.hasLipschitzGrad_x y₀).continuous
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.1 hcx.continuousAt (ε / 2) (half_pos hε)
    set M : ℝ := ‖gradY func x₀ y₀‖ + Lxy + Ly / 2 + 1
    have hM : 0 < M := by positivity [h.lxy_nonneg, h.ly_nonneg]
    refine ⟨min (min δ₁ 1) (ε / (4 * M)), lt_min (lt_min hδ₁ one_pos) (by positivity), ?_⟩
    intro w hw
    have hdist : dist (WithLp.ofLp w).1 x₀ ≤ dist w z ∧ dist (WithLp.ofLp w).2 y₀ ≤ dist w z := by
      have hsq := prodLp_norm_sub_sq' w z
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      constructor <;> nlinarith [norm_nonneg ((WithLp.ofLp w).1 - x₀),
        norm_nonneg ((WithLp.ofLp w).2 - y₀), norm_nonneg (w - z)]
    have hdx_lt : dist (WithLp.ofLp w).1 x₀ < δ₁ :=
      hdist.1.trans_lt (hw.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hdx_le1 : ‖(WithLp.ofLp w).1 - x₀‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact hdist.1.trans (hw.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hdy_le1 : ‖(WithLp.ofLp w).2 - y₀‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact hdist.2.trans (hw.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hdy_lt : ‖(WithLp.ofLp w).2 - y₀‖ < ε / (4 * M) := by
      rw [← dist_eq_norm]
      exact hdist.2.trans_lt (hw.trans_le (min_le_right _ _))
    have hpart1 : |func (WithLp.ofLp w).1 y₀ - func x₀ y₀| < ε / 2 := by
      simpa [Real.dist_eq] using h1 hdx_lt
    have habs_y :=
      (h.hasLipschitzGrad_y (WithLp.ofLp w).1).abs_sub_sub_inner_le y₀ (WithLp.ofLp w).2
    have hgy_w : ‖gradY func (WithLp.ofLp w).1 y₀‖ ≤ ‖gradY func x₀ y₀‖ + Lxy := by
      calc ‖gradY func (WithLp.ofLp w).1 y₀‖
          = ‖gradY func x₀ y₀ + (gradY func (WithLp.ofLp w).1 y₀ - gradY func x₀ y₀)‖ := by
            congr 1; abel
        _ ≤ ‖gradY func x₀ y₀‖ + ‖gradY func (WithLp.ofLp w).1 y₀ - gradY func x₀ y₀‖ :=
            norm_add_le _ _
        _ ≤ ‖gradY func x₀ y₀‖ + Lxy * ‖(WithLp.ofLp w).1 - x₀‖ := by
            linarith [h.gradY_lipschitz_x x₀ (WithLp.ofLp w).1 y₀]
        _ ≤ ‖gradY func x₀ y₀‖ + Lxy * 1 := by
            linarith [mul_le_mul_of_nonneg_left hdx_le1 h.lxy_nonneg]
        _ = ‖gradY func x₀ y₀‖ + Lxy := by ring
    have hinner_le : |⟪gradY func (WithLp.ofLp w).1 y₀, (WithLp.ofLp w).2 - y₀⟫| ≤
        (‖gradY func x₀ y₀‖ + Lxy) * ‖(WithLp.ofLp w).2 - y₀‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hgy_w (norm_nonneg _))
    have hpart2 :
        |func (WithLp.ofLp w).1 (WithLp.ofLp w).2 - func (WithLp.ofLp w).1 y₀| < ε / 2 := by
      have htri : |func (WithLp.ofLp w).1 (WithLp.ofLp w).2 - func (WithLp.ofLp w).1 y₀| ≤
          |func (WithLp.ofLp w).1 (WithLp.ofLp w).2 - func (WithLp.ofLp w).1 y₀ -
            ⟪gradY func (WithLp.ofLp w).1 y₀, (WithLp.ofLp w).2 - y₀⟫| +
          |⟪gradY func (WithLp.ofLp w).1 y₀, (WithLp.ofLp w).2 - y₀⟫| := by
        simpa [sub_add_cancel] using abs_add_le
          (func (WithLp.ofLp w).1 (WithLp.ofLp w).2 - func (WithLp.ofLp w).1 y₀ -
            ⟪gradY func (WithLp.ofLp w).1 y₀, (WithLp.ofLp w).2 - y₀⟫)
          ⟪gradY func (WithLp.ofLp w).1 y₀, (WithLp.ofLp w).2 - y₀⟫
      have hsq_le : ‖(WithLp.ofLp w).2 - y₀‖ ^ 2 ≤ ‖(WithLp.ofLp w).2 - y₀‖ := by
        nlinarith [norm_nonneg ((WithLp.ofLp w).2 - y₀)]
      have hbound :
          |func (WithLp.ofLp w).1 (WithLp.ofLp w).2 - func (WithLp.ofLp w).1 y₀| ≤
          M * ‖(WithLp.ofLp w).2 - y₀‖ := by
        have hLy0 := h.ly_nonneg
        dsimp only [M]
        nlinarith [norm_nonneg ((WithLp.ofLp w).2 - y₀)]
      have hM_mul : M * ‖(WithLp.ofLp w).2 - y₀‖ < M * (ε / (4 * M)) :=
        mul_lt_mul_of_pos_left hdy_lt hM
      have hM_eq : M * (ε / (4 * M)) = ε / 4 := by field_simp
      linarith
    rw [Real.dist_eq]
    have htri2 : |func (WithLp.ofLp w).1 (WithLp.ofLp w).2 - func x₀ y₀| ≤
        |func (WithLp.ofLp w).1 (WithLp.ofLp w).2 - func (WithLp.ofLp w).1 y₀| +
        |func (WithLp.ofLp w).1 y₀ - func x₀ y₀| := by
      simpa [sub_add_sub_cancel] using abs_add_le
        (func (WithLp.ofLp w).1 (WithLp.ofLp w).2 - func (WithLp.ofLp w).1 y₀)
        (func (WithLp.ofLp w).1 y₀ - func x₀ y₀)
    linarith
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun x' ↦ ?_) (isClosed_iInter fun y' ↦ ?_)
  · exact isClosed_le hcont_F
      (((h.hasLipschitzGrad_y x').continuous).comp
        (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E F)))
  · exact isClosed_le
      (((h.hasLipschitzGrad_x y').continuous).comp
        (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E F)))
      hcont_F

/-- The saddle-point set `S⋆` is convex for any `func ∈ ℱ(Lx, Ly, Lxy, μx, μy)`. -/
theorem convex_saddlePointSet {Lx Ly Lxy μx μy : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) :
    Convex ℝ (saddlePointSet func) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  set x₁ : E := (WithLp.ofLp z₁).1
  set y₁ : F := (WithLp.ofLp z₁).2
  set x₂ : E := (WithLp.ofLp z₂).1
  set y₂ : F := (WithLp.ofLp z₂).2
  have h1 : IsSaddlePointOn univ univ func x₁ y₁ := mem_saddlePointSet_iff.1 hz₁
  have h2 : IsSaddlePointOn univ univ func x₂ y₂ := mem_saddlePointSet_iff.1 hz₂
  have hval : func x₁ y₁ = func x₂ y₂ :=
    le_antisymm
      ((h1 x₂ (mem_univ _) y₁ (mem_univ _)).trans (h2 x₂ (mem_univ _) y₁ (mem_univ _)))
      ((h2 x₁ (mem_univ _) y₂ (mem_univ _)).trans (h1 x₁ (mem_univ _) y₂ (mem_univ _)))
  have hcomb : WithLp.ofLp (a • z₁ + b • z₂) = (a • x₁ + b • x₂, a • y₁ + b • y₂) := rfl
  rw [mem_saddlePointSet_iff, hcomb]
  intro x _ y _
  have hleft : func (a • x₁ + b • x₂) y ≤ func x₁ y₁ := by
    have hcx := (h.convexOn_x y).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    have h1y : func x₁ y ≤ func x₁ y₁ := h1 x₁ (mem_univ _) y (mem_univ _)
    have h2y : func x₂ y ≤ func x₁ y₁ := by rw [hval]; exact h2 x₂ (mem_univ _) y (mem_univ _)
    simp only [smul_eq_mul] at hcx
    calc func (a • x₁ + b • x₂) y ≤ a * func x₁ y + b * func x₂ y := hcx
      _ ≤ a * func x₁ y₁ + b * func x₁ y₁ := by nlinarith
      _ = func x₁ y₁ := by rw [← add_mul, hab, one_mul]
  have hright : func x₁ y₁ ≤ func x (a • y₁ + b • y₂) := by
    have hcy := (h.convexOn_neg_y x).2 (mem_univ y₁) (mem_univ y₂) ha hb hab
    have hx1 : func x₁ y₁ ≤ func x y₁ := h1 x (mem_univ _) y₁ (mem_univ _)
    have hx2 : func x₁ y₁ ≤ func x y₂ := by rw [hval]; exact h2 x (mem_univ _) y₂ (mem_univ _)
    simp only [smul_eq_mul] at hcy
    have hneg : -func x (a • y₁ + b • y₂) ≤ -func x₁ y₁ :=
      calc -func x (a • y₁ + b • y₂) ≤ a * (-func x y₁) + b * (-func x y₂) := hcy
        _ ≤ a * (-func x₁ y₁) + b * (-func x₁ y₁) := by nlinarith
        _ = -func x₁ y₁ := by rw [← add_mul, hab, one_mul]
    linarith
  exact hleft.trans hright

/-- Distance to the saddle-point set equals the norm to its metric projection. -/
theorem norm_sub_metricProj_saddlePointSet {Lx Ly Lxy μx μy : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func)
    (hne : (saddlePointSet func).Nonempty) (z : WithLp 2 (E × F)) :
    ‖z - Optimization.metricProj (saddlePointSet func) z‖ =
      Metric.infDist z (saddlePointSet func) := by
  have hcl := isClosed_saddlePointSet h
  have hcv := convex_saddlePointSet h
  set p := Optimization.metricProj (saddlePointSet func) z
  have hproj := (Optimization.eq_metricProj_iff hne hcl hcv (x := z) (p := p)).1 rfl
  have hmem : p ∈ saddlePointSet func := hproj.1
  have hnorm : ∀ w ∈ saddlePointSet func, ‖z - p‖ ≤ ‖z - w‖ := by
    intro w hw
    have hinner := hproj.2 w hw
    have hsq : ‖z - w‖ ^ 2 = ‖z - p‖ ^ 2 + ‖p - w‖ ^ 2 + 2 * ⟪z - p, p - w⟫ := by
      have : z - w = (z - p) + (p - w) := by abel
      rw [this, norm_add_sq_real]
      ring
    have hge : 0 ≤ ⟪z - p, p - w⟫ := by
      have : p - w = -(w - p) := by abel
      rw [this, inner_neg_right]
      linarith
    have hle_sq : ‖z - p‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by nlinarith [sq_nonneg ‖p - w‖]
    nlinarith [norm_nonneg (z - p), norm_nonneg (z - w)]
  apply le_antisymm
  · rw [Metric.infDist_eq_iInf]
    have : Nonempty (saddlePointSet func) := hne.to_subtype
    refine le_ciInf fun w ↦ ?_
    rw [dist_eq_norm]
    exact hnorm w.1 w.2
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hmem

/-- Saddle-point operator `ϕ(x, y) = (∇_x F(x, y), -∇_y F(x, y))` (Introduction, p. 2). -/
noncomputable def saddleOperator (func : E → F → ℝ) (z : WithLp 2 (E × F)) :
    WithLp 2 (E × F) :=
  WithLp.toLp 2 (gradX func (WithLp.ofLp z).1 (WithLp.ofLp z).2,
    -gradY func (WithLp.ofLp z).1 (WithLp.ofLp z).2)

/-- Defining formula for `saddleOperator`. -/
theorem saddleOperator_def (func : E → F → ℝ) (z : WithLp 2 (E × F)) :
    saddleOperator func z =
      WithLp.toLp 2 (gradX func (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        -gradY func (WithLp.ofLp z).1 (WithLp.ofLp z).2) := by rfl

/-- `saddleOperator` is `2 * L`-Lipschitz for `L = max Lx (max Ly Lxy)`. -/
theorem saddleOperator_lipschitz {Lx Ly Lxy μx μy : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (z₁ z₂ : WithLp 2 (E × F)) :
    ‖saddleOperator func z₁ - saddleOperator func z₂‖ ≤
      2 * max Lx (max Ly Lxy) * ‖z₁ - z₂‖ := by
  set L : ℝ := max Lx (max Ly Lxy)
  have hLx : Lx ≤ L := le_max_left _ _
  have hLy : Ly ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLxy : Lxy ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hL0 : 0 ≤ L := h.lx_nonneg.trans hLx
  set x₁ : E := (WithLp.ofLp z₁).1
  set y₁ : F := (WithLp.ofLp z₁).2
  set x₂ : E := (WithLp.ofLp z₂).1
  set y₂ : F := (WithLp.ofLp z₂).2
  have hdx : ‖gradX func x₁ y₁ - gradX func x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
    calc ‖gradX func x₁ y₁ - gradX func x₂ y₂‖
        = ‖(gradX func x₁ y₁ - gradX func x₂ y₁) + (gradX func x₂ y₁ - gradX func x₂ y₂)‖ := by
          congr 1; abel
      _ ≤ ‖gradX func x₁ y₁ - gradX func x₂ y₁‖ + ‖gradX func x₂ y₁ - gradX func x₂ y₂‖ :=
          norm_add_le _ _
      _ ≤ Lx * ‖x₁ - x₂‖ + Lxy * ‖y₁ - y₂‖ := by
          have h1 := (h.hasLipschitzGrad_x y₁).lipschitz x₁ x₂
          have h2 := h.gradX_lipschitz_y x₂ y₂ y₁
          linarith
      _ ≤ L * ‖x₁ - x₂‖ + L * ‖y₁ - y₂‖ := by
          nlinarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]
      _ = L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by ring
  have hdy : ‖(-gradY func x₁ y₁) - (-gradY func x₂ y₂)‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
    have hneg : (-gradY func x₁ y₁) - (-gradY func x₂ y₂) =
        -(gradY func x₁ y₁ - gradY func x₂ y₂) := by abel
    rw [hneg, norm_neg]
    calc ‖gradY func x₁ y₁ - gradY func x₂ y₂‖
        = ‖(gradY func x₁ y₁ - gradY func x₁ y₂) + (gradY func x₁ y₂ - gradY func x₂ y₂)‖ := by
          congr 1; abel
      _ ≤ ‖gradY func x₁ y₁ - gradY func x₁ y₂‖ + ‖gradY func x₁ y₂ - gradY func x₂ y₂‖ :=
          norm_add_le _ _
      _ ≤ Ly * ‖y₁ - y₂‖ + Lxy * ‖x₁ - x₂‖ := by
          have h1 := (h.hasLipschitzGrad_y x₁).lipschitz y₁ y₂
          have h2 := h.gradY_lipschitz_x x₂ x₁ y₂
          linarith
      _ ≤ L * ‖y₁ - y₂‖ + L * ‖x₁ - x₂‖ := by
          nlinarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]
      _ = L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by ring
  have hsq : ‖saddleOperator func z₁ - saddleOperator func z₂‖ ^ 2 ≤
      (2 * L * ‖z₁ - z₂‖) ^ 2 := by
    have hz : ‖z₁ - z₂‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 := prodLp_norm_sub_sq' z₁ z₂
    have hφ : ‖saddleOperator func z₁ - saddleOperator func z₂‖ ^ 2 =
        ‖gradX func x₁ y₁ - gradX func x₂ y₂‖ ^ 2 +
          ‖(-gradY func x₁ y₁) - (-gradY func x₂ y₂)‖ ^ 2 := by
      have htmp := prodLp_norm_sub_sq' (saddleOperator func z₁) (saddleOperator func z₂)
      simpa only [saddleOperator_def, WithLp.ofLp_toLp] using htmp
    have hsum_sq : (‖x₁ - x₂‖ + ‖y₁ - y₂‖) ^ 2 ≤ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x₁ - x₂‖ - ‖y₁ - y₂‖)]
    rw [hφ, mul_pow, mul_pow, hz]
    nlinarith [norm_nonneg (gradX func x₁ y₁ - gradX func x₂ y₂),
      norm_nonneg ((-gradY func x₁ y₁) - (-gradY func x₂ y₂)),
      sq_nonneg L]
  have h2L : 0 ≤ 2 * L * ‖z₁ - z₂‖ := by positivity
  nlinarith [norm_nonneg (saddleOperator func z₁ - saddleOperator func z₂)]

/-- `saddleOperator` is `μ`-strongly monotone for `μ = min μx μy`. -/
theorem saddleOperator_stronglyMonotone {Lx Ly Lxy μx μy : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (z₁ z₂ : WithLp 2 (E × F)) :
    min μx μy * ‖z₁ - z₂‖ ^ 2 ≤ ⟪saddleOperator func z₁ - saddleOperator func z₂, z₁ - z₂⟫ := by
  set x₁ : E := (WithLp.ofLp z₁).1
  set y₁ : F := (WithLp.ofLp z₁).2
  set x₂ : E := (WithLp.ofLp z₂).1
  set y₂ : F := (WithLp.ofLp z₂).2
  have h1 := (h.strongConvexOn_x y₁).add_inner_add_half_le_of_hasFDerivAt
    ((h.hasLipschitzGrad_x y₁).hasFDerivAt x₁) x₂
  have h2 := (h.strongConvexOn_x y₂).add_inner_add_half_le_of_hasFDerivAt
    ((h.hasLipschitzGrad_x y₂).hasFDerivAt x₂) x₁
  have h3 := (h.strongConvexOn_neg_y x₁).add_inner_add_half_le_of_hasFDerivAt
    (((h.hasLipschitzGrad_y x₁).neg).hasFDerivAt y₁) y₂
  have h4 := (h.strongConvexOn_neg_y x₂).add_inner_add_half_le_of_hasFDerivAt
    (((h.hasLipschitzGrad_y x₂).neg).hasFDerivAt y₂) y₁
  simp only [← gradX_def, Pi.neg_apply] at h1 h2 h3 h4
  have hnorm_x : ‖x₂ - x₁‖ = ‖x₁ - x₂‖ := norm_sub_rev x₂ x₁
  have hnorm_y : ‖y₂ - y₁‖ = ‖y₁ - y₂‖ := norm_sub_rev y₂ y₁
  have hinner_x : ⟪gradX func x₁ y₁ - gradX func x₂ y₂, x₁ - x₂⟫ =
      -⟪gradX func x₁ y₁, x₂ - x₁⟫ - ⟪gradX func x₂ y₂, x₁ - x₂⟫ := by
    rw [inner_sub_left, show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right]; ring
  have hinner_y : ⟪(-gradY func x₁ y₁) - (-gradY func x₂ y₂), y₁ - y₂⟫ =
      -⟪-gradY func x₁ y₁, y₂ - y₁⟫ - ⟪-gradY func x₂ y₂, y₁ - y₂⟫ := by
    rw [inner_sub_left, show y₂ - y₁ = -(y₁ - y₂) by abel, inner_neg_right]; ring
  have hprod_inner : ⟪saddleOperator func z₁ - saddleOperator func z₂, z₁ - z₂⟫ =
      ⟪gradX func x₁ y₁ - gradX func x₂ y₂, x₁ - x₂⟫ +
        ⟪(-gradY func x₁ y₁) - (-gradY func x₂ y₂), y₁ - y₂⟫ := by
    rw [WithLp.prod_inner_apply]
    simp only [saddleOperator_def, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    rfl
  have hprod_norm : ‖z₁ - z₂‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 := prodLp_norm_sub_sq' z₁ z₂
  rw [hnorm_x] at h1
  rw [hnorm_y] at h3
  rw [hprod_inner, hprod_norm, hinner_x, hinner_y]
  have hmx : min μx μy ≤ μx := min_le_left _ _
  have hmy : min μx μy ≤ μy := min_le_right _ _
  nlinarith [sq_nonneg ‖x₁ - x₂‖, sq_nonneg ‖y₁ - y₂‖]

/-- Introductory variational-inequality convergence rate (equation (1.2), p. 2). -/
theorem vi_gda_one_step {Lx Ly Lxy μx μy t : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func)
    {xStar : E} {yStar : F} (hs : WithLp.toLp 2 (xStar, yStar) ∈ saddlePointSet func)
    (x₁ : E) (y₁ : F) (ht : 0 ≤ t) :
    let z₂ := WithLp.ofLp (gdaStep func t (WithLp.toLp 2 (x₁, y₁)))
    let L := max Lx (max Ly Lxy)
    let μ := min μx μy
    ‖z₂.1 - xStar‖ ^ 2 + ‖z₂.2 - yStar‖ ^ 2 ≤
      (1 + 4 * L ^ 2 * t ^ 2 - 2 * μ * t) * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2) := by
  set z₁ := WithLp.toLp 2 (x₁, y₁)
  set zStar := WithLp.toLp 2 (xStar, yStar)
  have hφStar : saddleOperator func zStar = 0 := by
    have ⟨hx, hy⟩ := (mem_saddlePointSet_iff_grad_eq_zero h xStar yStar).1 hs
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp [saddleOperator_def, zStar, hx]
    · simp [saddleOperator_def, zStar, hy]
  have hstep : gdaStep func t z₁ - zStar =
      (z₁ - zStar) - t • (saddleOperator func z₁ - saddleOperator func zStar) := by
    rw [hφStar, sub_zero]
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp [gdaStep_def, saddleOperator_def]; abel
    · simp [gdaStep_def, saddleOperator_def, sub_eq_add_neg]; abel
  have hnorm2 : ‖gdaStep func t z₁ - zStar‖ ^ 2 =
      ‖z₁ - zStar‖ ^ 2 -
        2 * t * ⟪saddleOperator func z₁ - saddleOperator func zStar, z₁ - zStar⟫ +
        t ^ 2 * ‖saddleOperator func z₁ - saddleOperator func zStar‖ ^ 2 := by
    rw [hstep, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (z₁ - zStar),
      norm_smul, Real.norm_of_nonneg ht, mul_pow]
    ring
  have hlip := saddleOperator_lipschitz h z₁ zStar
  have hmon := saddleOperator_stronglyMonotone h z₁ zStar
  have hlip_sq : ‖saddleOperator func z₁ - saddleOperator func zStar‖ ^ 2 ≤
      4 * (max Lx (max Ly Lxy)) ^ 2 * ‖z₁ - zStar‖ ^ 2 := by
    have hL0 : 0 ≤ 2 * max Lx (max Ly Lxy) * ‖z₁ - zStar‖ := by
      have : 0 ≤ max Lx (max Ly Lxy) := h.lx_nonneg.trans (le_max_left _ _)
      positivity
    nlinarith [norm_nonneg (saddleOperator func z₁ - saddleOperator func zStar)]
  have hmain : ‖gdaStep func t z₁ - zStar‖ ^ 2 ≤
      (1 + 4 * (max Lx (max Ly Lxy)) ^ 2 * t ^ 2 - 2 * min μx μy * t) * ‖z₁ - zStar‖ ^ 2 := by
    nlinarith [sq_nonneg t]
  have h1 : ‖z₁ - zStar‖ ^ 2 = ‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2 :=
    prodLp_norm_sub_sq x₁ xStar y₁ yStar
  have h2 : ‖gdaStep func t z₁ - zStar‖ ^ 2 =
      ‖(WithLp.ofLp (gdaStep func t z₁)).1 - xStar‖ ^ 2 +
        ‖(WithLp.ofLp (gdaStep func t z₁)).2 - yStar‖ ^ 2 :=
    prodLp_norm_sub_sq' (gdaStep func t z₁) zStar
  dsimp only
  rw [← h1, ← h2]
  exact hmain

/-- Any strongly convex-strongly concave smooth function (`min μx μy > 0`) admits a unique
saddle point in `WithLp 2 (E × F)`. -/
theorem existsUnique_saddlePoint_of_pos {Lx Ly Lxy μx μy : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (hμ : 0 < min μx μy) :
    ∃! zStar : WithLp 2 (E × F), zStar ∈ saddlePointSet func := by
  set μ : ℝ := min μx μy
  set L : ℝ := max (max Lx (max Ly Lxy)) μ + 1
  have hL_ge : max Lx (max Ly Lxy) ≤ L := by linarith [le_max_left (max Lx (max Ly Lxy)) μ]
  have hμ_lt_L : μ < L := by linarith [le_max_right (max Lx (max Ly Lxy)) μ]
  have hL : 0 < L := hμ.trans hμ_lt_L
  have hlip_L : ∀ z₁ z₂,
      ‖saddleOperator func z₁ - saddleOperator func z₂‖ ≤ 2 * L * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    calc ‖saddleOperator func z₁ - saddleOperator func z₂‖
        ≤ 2 * max Lx (max Ly Lxy) * ‖z₁ - z₂‖ := saddleOperator_lipschitz h z₁ z₂
      _ ≤ 2 * L * ‖z₁ - z₂‖ := by nlinarith [norm_nonneg (z₁ - z₂)]
  set t : ℝ := μ / (4 * L ^ 2)
  have ht : 0 < t := by positivity
  set q : ℝ := Real.sqrt (1 - μ ^ 2 / (4 * L ^ 2))
  have hrad_pos : 0 < 1 - μ ^ 2 / (4 * L ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  have hrad_lt_one : 1 - μ ^ 2 / (4 * L ^ 2) < 1 := by
    have : 0 < μ ^ 2 / (4 * L ^ 2) := by positivity
    linarith
  have hq_nonneg : 0 ≤ q := Real.sqrt_nonneg _
  have hq_lt_one : q < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt hrad_pos.le hrad_lt_one
  have hq_sq : q ^ 2 = 1 - μ ^ 2 / (4 * L ^ 2) := Real.sq_sqrt hrad_pos.le
  have hstep_contr : ∀ z₁ z₂,
      ‖gdaStep func t z₁ - gdaStep func t z₂‖ ≤ q * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    have hdiff : gdaStep func t z₁ - gdaStep func t z₂ =
        (z₁ - z₂) - t • (saddleOperator func z₁ - saddleOperator func z₂) := by
      apply WithLp.ofLp_injective
      apply Prod.ext
      · simp [gdaStep_def, saddleOperator_def, smul_sub]; abel
      · simp [gdaStep_def, saddleOperator_def, sub_eq_add_neg]; abel
    have hnorm2 : ‖gdaStep func t z₁ - gdaStep func t z₂‖ ^ 2 =
        ‖z₁ - z₂‖ ^ 2 - 2 * t * ⟪saddleOperator func z₁ - saddleOperator func z₂, z₁ - z₂⟫ +
          t ^ 2 * ‖saddleOperator func z₁ - saddleOperator func z₂‖ ^ 2 := by
      rw [hdiff, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (z₁ - z₂),
        norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
      ring
    have hlip := hlip_L z₁ z₂
    have hmon := saddleOperator_stronglyMonotone h z₁ z₂
    have hlip_sq : ‖saddleOperator func z₁ - saddleOperator func z₂‖ ^ 2 ≤
        4 * L ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
      nlinarith [norm_nonneg (saddleOperator func z₁ - saddleOperator func z₂),
        norm_nonneg (z₁ - z₂)]
    have hcoeff : 1 - 2 * t * μ + t ^ 2 * (4 * L ^ 2) = q ^ 2 := by
      rw [hq_sq]; dsimp only [t]; field_simp; ring
    have hsq_le : ‖gdaStep func t z₁ - gdaStep func t z₂‖ ^ 2 ≤ (q * ‖z₁ - z₂‖) ^ 2 := by
      rw [mul_pow, ← hcoeff]
      nlinarith [sq_nonneg t]
    nlinarith [norm_nonneg (gdaStep func t z₁ - gdaStep func t z₂),
      mul_nonneg hq_nonneg (norm_nonneg (z₁ - z₂))]
  have hcontr : ContractingWith (Real.toNNReal q) (gdaStep func t) := by
    refine ⟨?_, ?_⟩
    · exact_mod_cast (Real.toNNReal_lt_one.2 hq_lt_one)
    · refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hq_nonneg]
      exact hstep_contr z₁ z₂
  have hfix_iff : ∀ z : WithLp 2 (E × F), gdaStep func t z = z ↔ z ∈ saddlePointSet func := by
    intro z
    set x : E := (WithLp.ofLp z).1
    set y : F := (WithLp.ofLp z).2
    have hz : z = WithLp.toLp 2 (x, y) := rfl
    rw [hz, mem_saddlePointSet_iff_grad_eq_zero h]
    constructor
    · intro hfix
      have h1 : x - t • gradX func x y = x := by
        have := congrArg (fun w ↦ (WithLp.ofLp w).1) hfix
        rwa [gdaStep_def] at this
      have h2 : y + t • gradY func x y = y := by
        have := congrArg (fun w ↦ (WithLp.ofLp w).2) hfix
        rwa [gdaStep_def] at this
      have hx0 : t • gradX func x y = 0 := sub_eq_self.1 h1
      have hy0 : t • gradY func x y = 0 := by
        have := congrArg (fun w ↦ w - y) h2
        simpa using this
      exact ⟨(smul_eq_zero.1 hx0).resolve_left ht.ne',
        (smul_eq_zero.1 hy0).resolve_left ht.ne'⟩
    · rintro ⟨hx, hy⟩
      apply WithLp.ofLp_injective
      apply Prod.ext
      · rw [gdaStep_def]; simp [hx]
      · rw [gdaStep_def]; simp [hy]
  refine ⟨hcontr.fixedPoint (gdaStep func t), (hfix_iff _).1 hcontr.fixedPoint_isFixedPt, ?_⟩
  intro z hz
  exact hcontr.fixedPoint_unique ((hfix_iff z).2 hz)

end MainSpace

end Papers.arxiv_2209_01272
