module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Szilárd Csaba, "On the strong
   convergence of the trajectories of a Tikhonov regularized second order dynamical system with
   asymptotically vanishing damping", arXiv:2202.08980 (v1), https://arxiv.org/abs/2202.08980, DOI:
   https://doi.org/10.1016/j.jde.2023.03.014. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.TikhonovReg
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Tikhonov-Regularized Damped Second-Order Dynamical System: Core Definitions

This module develops the foundational objects and calculus identities for the Tikhonov-regularized
second-order dynamical system with asymptotically vanishing damping on a complete real Hilbert space
`H` studied in `arXiv:2202.08980v1`:
$$\ddot{x}(t) + \frac{\alpha}{t^q}\dot{x}(t) + \nabla g(x(t)) + \frac{a}{t^p}x(t) = 0, \qquad
x(t_0) = u_0,\quad \dot{x}(t_0) = v_0.$$

## Main declarations

* `Papers.arxiv_2202_08980.argminSet`: global minimizer set `{x : H | IsMinOn g Set.univ x}`,
  closedness, convexity, first-order convexity inequality `sub_ge_inner_gradient`, gradient
  monotonicity `inner_gradient_sub_nonneg`, and Fermat optimality
  `mem_argminSet_iff_gradient_eq_zero`.
* `Papers.arxiv_2202_08980.minVal`: infimal objective value `sInf (Set.range g)` and its
  characterization on `argminSet`.
* `Papers.arxiv_2202_08980.tikhonovObj`: time-dependent Tikhonov-regularized objective
  $g_t(x) = g(x) + \frac{a}{2 t^p}\|x\|^2$, bridge `tikhonovObj_eq_tikhonovReg` to
  `InnerProductSpace.tikhonovReg`, gradient `gradient_tikhonovObj`, strong-convexity inequality
  `tikhonovObj_sub_ge_inner_add_norm_sq`, and chain rule along curves `hasDerivAt_tikhonovObj_comp`.
* `Papers.arxiv_2202_08980.IsTikhonovDynSysSolution`: classical $C^2([t_0, \infty), H)$ solution
  predicate for the Cauchy problem, congruence on `[t₀, ∞)`, and interior $t > t_0$ derivative API.

## Source correspondence

* Standing optimization problem `(P)` and dynamical system `\eqref{DynSys}` (`arXiv:2202.08980v1`,
  `strconv1.tex` L142–153): `argminSet`, `minVal`, `IsTikhonovDynSysSolution`.
* Interior second-order equation `\eqref{SecondOrderDeriv}` (`strconv1.tex` L264–266):
  `IsTikhonovDynSysSolution.deriv_deriv_eq_of_gt`.
* Tikhonov objective $g_t$, strong-convexity inequality `\eqref{fontos2}`, and curve derivative
  `\eqref{fontos4}` (`strconv1.tex` L285–289, L633–653): `tikhonovObj`,
  `tikhonovObj_sub_ge_inner_add_norm_sq`, `hasDerivAt_tikhonovObj_comp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_08980

open Filter InnerProductSpace Set
open scoped Gradient Topology

/-! ### Global minimizers and infimal value -/

section ArgminBasic

variable {H : Type*}

/-- The set $\mathrm{argmin}\, g$ of global minimizers of `g : H → ℝ` on `H`. -/
def argminSet (g : H → ℝ) : Set H :=
  {x : H | IsMinOn g Set.univ x}

theorem argminSet_def (g : H → ℝ) : argminSet g = {x : H | IsMinOn g Set.univ x} := by
  rfl

@[simp, grind =]
theorem mem_argminSet_iff {g : H → ℝ} {x : H} : x ∈ argminSet g ↔ ∀ y, g x ≤ g y := by
  simp [argminSet, IsMinOn, IsMinFilter]

theorem mem_argminSet_iff_isMinOn {g : H → ℝ} {x : H} :
    x ∈ argminSet g ↔ IsMinOn g Set.univ x := by
  rfl

/-- The infimal value $\inf_{x \in H} g(x)$ of `g : H → ℝ`, defined via `sInf (Set.range g)`. -/
noncomputable def minVal (g : H → ℝ) : ℝ :=
  sInf (Set.range g)

theorem minVal_def (g : H → ℝ) : minVal g = sInf (Set.range g) := by
  rfl

/-- At any global minimizer `x ∈ argminSet g`, the infimal value `minVal g` equals `g x`. -/
theorem minVal_eq_of_mem_argminSet {g : H → ℝ} {x : H} (hx : x ∈ argminSet g) :
    minVal g = g x := by
  refine IsLeast.csInf_eq ⟨⟨x, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact mem_argminSet_iff.mp hx y

/-- If `argminSet g` is nonempty, then `minVal g` bounds `g x` from below for all `x : H`. -/
theorem minVal_le {g : H → ℝ} (hne : (argminSet g).Nonempty) (x : H) : minVal g ≤ g x := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [minVal_eq_of_mem_argminSet hx₀]
  exact mem_argminSet_iff.mp hx₀ x

/-- If `argminSet g` is nonempty, then `0 ≤ g x - minVal g` for all `x : H`. -/
theorem sub_minVal_nonneg {g : H → ℝ} (hne : (argminSet g).Nonempty) (x : H) :
    0 ≤ g x - minVal g :=
  sub_nonneg.mpr (minVal_le hne x)

/-- When `argminSet g` is nonempty, `x ∈ argminSet g` holds if and only if `g x = minVal g`. -/
theorem mem_argminSet_iff_eq_minVal {g : H → ℝ} (hne : (argminSet g).Nonempty) {x : H} :
    x ∈ argminSet g ↔ g x = minVal g := by
  refine ⟨fun hx ↦ (minVal_eq_of_mem_argminSet hx).symm, fun hx ↦ mem_argminSet_iff.mpr fun y ↦ ?_⟩
  rw [hx]
  exact minVal_le hne y

end ArgminBasic

section ArgminTopology

variable {H : Type*} [TopologicalSpace H]

/-- The global minimizer set `argminSet g` of a continuous function `g : H → ℝ` is closed. -/
theorem isClosed_argminSet {g : H → ℝ} (hg : Continuous g) : IsClosed (argminSet g) := by
  exact InnerProductSpace.isClosed_setOf_isMinOn_univ hg

end ArgminTopology

section ArgminConvex

variable {H : Type*} [AddCommMonoid H] [Module ℝ H]

/-- The global minimizer set `argminSet g` of a convex function `g : H → ℝ` is convex. -/
theorem convex_argminSet {g : H → ℝ} (hg : ConvexOn ℝ Set.univ g) : Convex ℝ (argminSet g) := by
  exact InnerProductSpace.convex_setOf_isMinOn_univ hg

end ArgminConvex

/-! ### First-order convexity and optimality in Hilbert spaces -/

section ConvexGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma sub_ge_inner_gradient_of_differentiableAt {g : H → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {x : H} (hd : DifferentiableAt ℝ g x) (y : H) :
    g y - g x ≥ ⟪gradient g x, y - x⟫_ℝ := by
  let l : ℝ →ᵃ[ℝ] H := AffineMap.lineMap x y
  have hconv : ConvexOn ℝ Set.univ (g ∘ l) := hg.comp_affineMap l
  have hl_eq : ∀ t : ℝ, l t = x + t • (y - x) := fun t ↦ by
    simp [l, AffineMap.lineMap_apply_module', add_comm]
  have hl_deriv : HasDerivAt l (y - x) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (0 + (1 : ℝ) • (y - x)) 0 :=
      (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const (y - x))
    rw [one_smul, zero_add] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hl_eq)
  have hcomp_deriv : HasDerivAt (g ∘ l) ⟪gradient g x, y - x⟫_ℝ 0 := by
    have h0 : l 0 = x := by simp [l]
    have hf : HasFDerivAt g (fderiv ℝ g x) (l 0) := h0 ▸ hd.hasFDerivAt
    simpa only [inner_gradient_left] using hf.comp_hasDerivAt 0 hl_deriv
  have hslope := hconv.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    zero_lt_one hcomp_deriv
  simpa [l, slope_def_field] using hslope

/-- **First-order convexity inequality**: for a convex differentiable function `g : H → ℝ`,
`g y - g x ≥ ⟪∇ g x, y - x⟫_ℝ` for all `x y : H`. -/
theorem sub_ge_inner_gradient {g : H → ℝ} (hg : ConvexOn ℝ Set.univ g) (hd : Differentiable ℝ g)
    (x y : H) : g y - g x ≥ ⟪gradient g x, y - x⟫_ℝ :=
  sub_ge_inner_gradient_of_differentiableAt hg (hd x) y

/-- **Monotonicity of the gradient**: if `g : H → ℝ` is convex and differentiable, then
`0 ≤ ⟪∇ g x - ∇ g y, x - y⟫_ℝ` for all `x y : H`. -/
theorem inner_gradient_sub_nonneg {g : H → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (hd : Differentiable ℝ g) (x y : H) :
    0 ≤ ⟪gradient g x - gradient g y, x - y⟫_ℝ := by
  have hxy := sub_ge_inner_gradient hg hd x y
  have hyx := sub_ge_inner_gradient hg hd y x
  have hrewrite :
      ⟪gradient g x - gradient g y, x - y⟫_ℝ =
        -⟪gradient g x, y - x⟫_ℝ - ⟪gradient g y, x - y⟫_ℝ := by
    rw [inner_sub_left, ← neg_sub y x, inner_neg_right]
  linarith

/-- **Fermat's optimality condition**: if `g : H → ℝ` is differentiable at `x` and `x` is a global
minimizer of `g`, then `gradient g x = 0`. -/
theorem gradient_eq_zero_of_mem_argminSet {g : H → ℝ} {x : H}
    (hd : DifferentiableAt ℝ g x) (hx : x ∈ argminSet g) : gradient g x = 0 :=
  TauCeti.gradient_eq_zero_iff.mpr
    ((hx.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hd.hasFDerivAt)

/-- For a convex differentiable function `g : H → ℝ`, a point `x : H` belongs to `argminSet g` if
and only if `gradient g x = 0`. -/
theorem mem_argminSet_iff_gradient_eq_zero {g : H → ℝ} {x : H}
    (hg : ConvexOn ℝ Set.univ g) (hd : Differentiable ℝ g) :
    x ∈ argminSet g ↔ gradient g x = 0 := by
  refine ⟨gradient_eq_zero_of_mem_argminSet (hd x), fun hgrad ↦ mem_argminSet_iff.mpr fun y ↦ ?_⟩
  have hsub := sub_ge_inner_gradient hg hd x y
  rw [hgrad, inner_zero_left] at hsub
  linarith

end ConvexGradient

/-! ### Tikhonov-regularized objective `g_t` -/

section TikhonovObjBasic

variable {H : Type*} [NormedAddCommGroup H]

/-- The time-dependent Tikhonov-regularized objective
$g_t(x) = g(x) + \frac{a}{2 t^p}\|x\|^2$. -/
noncomputable def tikhonovObj (g : H → ℝ) (a p t : ℝ) (x : H) : ℝ :=
  g x + a / (2 * t ^ p) * ‖x‖ ^ 2

theorem tikhonovObj_def (g : H → ℝ) (a p t : ℝ) :
    tikhonovObj g a p t = fun x ↦ g x + a / (2 * t ^ p) * ‖x‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem tikhonovObj_apply (g : H → ℝ) (a p t : ℝ) (x : H) :
    tikhonovObj g a p t x = g x + a / (2 * t ^ p) * ‖x‖ ^ 2 := by
  rfl

/-- Bridge identifying `tikhonovObj g a p t` with `InnerProductSpace.tikhonovReg g (a / t ^ p)`. -/
theorem tikhonovObj_eq_tikhonovReg (g : H → ℝ) (a p t : ℝ) :
    tikhonovObj g a p t = InnerProductSpace.tikhonovReg g (a / t ^ p) := by
  ext x
  simp only [tikhonovObj_apply, InnerProductSpace.tikhonovReg_apply, div_div, mul_comm (t ^ p) 2]

end TikhonovObjBasic

section TikhonovObjConvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `g : H → ℝ` is convex, then `tikhonovObj g a p t` is `(a / t ^ p)`-strongly convex. -/
theorem strongConvexOn_tikhonovObj {g : H → ℝ} (hg : ConvexOn ℝ Set.univ g) (a p t : ℝ) :
    StrongConvexOn Set.univ (a / t ^ p) (tikhonovObj g a p t) := by
  rw [strongConvexOn_iff_convex]
  convert hg using 1
  ext x
  simp only [tikhonovObj_apply, div_div, mul_comm (t ^ p) 2, add_sub_cancel_right]

/-- If `g : H → ℝ` is convex, `0 < t`, and `0 ≤ a`, then `tikhonovObj g a p t` is convex. -/
theorem convexOn_tikhonovObj {g : H → ℝ} {a p t : ℝ} (hg : ConvexOn ℝ Set.univ g)
    (ht : 0 < t) (ha : 0 ≤ a) : ConvexOn ℝ Set.univ (tikhonovObj g a p t) := by
  refine (strongConvexOn_tikhonovObj hg a p t).convexOn fun r ↦ ?_
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  positivity

end TikhonovObjConvex

section TikhonovObjCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `g : H → ℝ` is differentiable at `x`, then `tikhonovObj g a p t` has gradient
`gradient g x + (a / t ^ p) • x` at `x`. -/
theorem hasGradientAt_tikhonovObj {g : H → ℝ} {x : H} (hd : DifferentiableAt ℝ g x)
    (a p t : ℝ) :
    HasGradientAt (tikhonovObj g a p t) (gradient g x + (a / t ^ p) • x) x := by
  rw [tikhonovObj_eq_tikhonovReg]
  exact InnerProductSpace.hasGradientAt_tikhonovReg hd (a / t ^ p)

/-- Gradient formula for the Tikhonov-regularized objective:
`∇ (tikhonovObj g a p t) x = ∇ g x + (a / t ^ p) • x`. -/
theorem gradient_tikhonovObj {g : H → ℝ} {x : H} (hd : DifferentiableAt ℝ g x) (a p t : ℝ) :
    gradient (tikhonovObj g a p t) x = gradient g x + (a / t ^ p) • x :=
  (hasGradientAt_tikhonovObj hd a p t).gradient

/-- **Strong-convexity gradient inequality** (`\eqref{fontos2}`) for `tikhonovObj`: for convex
differentiable `g`, `tikhonovObj g a p t y - tikhonovObj g a p t x` dominates
`⟪∇ g x + (a / t ^ p) • x, y - x⟫_ℝ + a / (2 * t ^ p) * ‖x - y‖ ^ 2`. -/
theorem tikhonovObj_sub_ge_inner_add_norm_sq {g : H → ℝ} (a p t : ℝ)
    (hg : ConvexOn ℝ Set.univ g) (hd : Differentiable ℝ g) (x y : H) :
    tikhonovObj g a p t y - tikhonovObj g a p t x ≥
      ⟪gradient g x + (a / t ^ p) • x, y - x⟫_ℝ + a / (2 * t ^ p) * ‖x - y‖ ^ 2 := by
  rw [tikhonovObj_eq_tikhonovReg]
  have h := InnerProductSpace.tikhonovReg_sub_ge_inner_add_norm_sq hg hd (a / t ^ p) x y
  simpa only [div_div, mul_comm (t ^ p) 2, ge_iff_le] using h

private lemma hasDerivAt_coeff_tikhonov (a p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ a / (2 * s ^ p)) (-(a * p / (2 * t ^ (p + 1)))) t := by
  have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have h2tp_ne : 2 * t ^ p ≠ 0 := mul_ne_zero two_ne_zero htp_pos.ne'
  have hd_denom : HasDerivAt (fun s : ℝ ↦ 2 * s ^ p) (2 * (p * t ^ (p - 1))) t :=
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).const_mul 2
  have hd_div := (hasDerivAt_const t a).div hd_denom h2tp_ne
  refine hd_div.congr_deriv ?_
  rw [Real.rpow_sub ht p 1, Real.rpow_add ht p 1, Real.rpow_one]
  have ht_ne : t ≠ 0 := ht.ne'
  have htp_ne : t ^ p ≠ 0 := htp_pos.ne'
  field_simp
  ring

/-- Time-derivative within a set `S` of `tikhonovObj` along a curve `y : ℝ → H` at `t > 0`. -/
theorem hasDerivWithinAt_tikhonovObj_comp {g : H → ℝ} {y : ℝ → H} {y' : H} {S : Set ℝ}
    {a p t : ℝ} (hd : Differentiable ℝ g) (ht : 0 < t) (hy : HasDerivWithinAt y y' S t) :
    HasDerivWithinAt (fun s ↦ tikhonovObj g a p s (y s))
      (⟪gradient g (y t) + (a / t ^ p) • y t, y'⟫_ℝ - a * p / (2 * t ^ (p + 1)) * ‖y t‖ ^ 2)
      S t := by
  have hg_comp : HasDerivWithinAt (fun s ↦ g (y s)) ⟪gradient g (y t), y'⟫_ℝ S t := by
    simpa only [Function.comp_def, inner_gradient_left] using
      (hd (y t)).hasFDerivAt.comp_hasDerivWithinAt t hy
  have hcoeff : HasDerivWithinAt (fun s : ℝ ↦ a / (2 * s ^ p))
      (-(a * p / (2 * t ^ (p + 1)))) S t :=
    (hasDerivAt_coeff_tikhonov a p ht).hasDerivWithinAt
  have hnorm : HasDerivWithinAt (fun s ↦ ‖y s‖ ^ 2) (2 * ⟪y t, y'⟫_ℝ) S t := hy.norm_sq
  have hsum : HasDerivWithinAt (fun s ↦ tikhonovObj g a p s (y s))
      (⟪gradient g (y t), y'⟫_ℝ +
        (-(a * p / (2 * t ^ (p + 1))) * ‖y t‖ ^ 2 + a / (2 * t ^ p) * (2 * ⟪y t, y'⟫_ℝ)))
      S t :=
    (hg_comp.add (hcoeff.mul hnorm)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [tikhonovObj_apply])
      (by simp [tikhonovObj_apply])
  refine hsum.congr_deriv ?_
  have htp_ne : t ^ p ≠ 0 := (Real.rpow_pos_of_pos ht p).ne'
  rw [inner_add_left, real_inner_smul_left]
  field_simp
  ring

/-- **Time-derivative of `tikhonovObj` along a curve** (`\eqref{fontos4}`): if `g` is
differentiable, `0 < t`, and `HasDerivAt y y' t`, then `s ↦ tikhonovObj g a p s (y s)` has
derivative `⟪∇ g (y t) + (a / t ^ p) • y t, y'⟫_ℝ - a * p / (2 * t ^ (p + 1)) * ‖y t‖ ^ 2`
at `t`. -/
theorem hasDerivAt_tikhonovObj_comp {g : H → ℝ} {y : ℝ → H} {y' : H} {a p t : ℝ}
    (hd : Differentiable ℝ g) (ht : 0 < t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ tikhonovObj g a p s (y s))
      (⟪gradient g (y t) + (a / t ^ p) • y t, y'⟫_ℝ - a * p / (2 * t ^ (p + 1)) * ‖y t‖ ^ 2) t := by
  rw [← hasDerivWithinAt_univ] at hy ⊢
  exact hasDerivWithinAt_tikhonovObj_comp hd ht hy

end TikhonovObjCalculus

/-! ### Classical solutions of the Tikhonov dynamical system -/

section Solution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Classical $C^2([t_0, \infty), H)$ solution predicate for the Cauchy problem `\eqref{DynSys}`:
$\ddot{x}(t) + \frac{\alpha}{t^q}\dot{x}(t) + \nabla g(x(t)) + \frac{a}{t^p}x(t) = 0$ with initial
conditions $x(t_0) = u_0$ and $\dot{x}(t_0) = v_0$. -/
def IsTikhonovDynSysSolution (g : H → ℝ) (α q a p t₀ : ℝ) (u₀ v₀ : H) (x : ℝ → H) : Prop :=
  ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
    x t₀ = u₀ ∧
    derivWithin x (Set.Ici t₀) t₀ = v₀ ∧
    ∀ t ≥ t₀,
      derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t +
        (α / t ^ q) • derivWithin x (Set.Ici t₀) t +
        gradient g (x t) + (a / t ^ p) • x t = 0

theorem isTikhonovDynSysSolution_def (g : H → ℝ) (α q a p t₀ : ℝ) (u₀ v₀ : H) (x : ℝ → H) :
    IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x =
      (ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
        x t₀ = u₀ ∧
        derivWithin x (Set.Ici t₀) t₀ = v₀ ∧
        ∀ t ≥ t₀,
          derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t +
            (α / t ^ q) • derivWithin x (Set.Ici t₀) t +
            gradient g (x t) + (a / t ^ p) • x t = 0) := by
  rfl

@[simp, grind =]
theorem isTikhonovDynSysSolution_iff {g : H → ℝ} {α q a p t₀ : ℝ} {u₀ v₀ : H} {x : ℝ → H} :
    IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x ↔
      ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
        x t₀ = u₀ ∧
        derivWithin x (Set.Ici t₀) t₀ = v₀ ∧
        ∀ t ≥ t₀,
          derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t +
            (α / t ^ q) • derivWithin x (Set.Ici t₀) t +
            gradient g (x t) + (a / t ^ p) • x t = 0 := by
  rfl

namespace IsTikhonovDynSysSolution

variable {g : H → ℝ} {α q a p t₀ : ℝ} {u₀ v₀ : H} {x x₁ x₂ : ℝ → H}

/-- A classical solution is $C^2$ on `[t₀, ∞)`. -/
theorem contDiffOn (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ContDiffOn ℝ 2 x (Set.Ici t₀) := by
  exact hx.1

/-- A classical solution is continuous on `[t₀, ∞)`. -/
theorem continuousOn (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ContinuousOn x (Set.Ici t₀) :=
  hx.contDiffOn.continuousOn

/-- Initial position `x t₀ = u₀`. -/
theorem init_pos (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) : x t₀ = u₀ := by
  exact hx.2.1

/-- Initial velocity `derivWithin x (Set.Ici t₀) t₀ = v₀`. -/
theorem init_vel (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    derivWithin x (Set.Ici t₀) t₀ = v₀ := by
  exact hx.2.2.1

/-- The second-order ODE holds for all `t ≥ t₀` using `derivWithin` on `[t₀, ∞)`. -/
theorem ode_of_ge (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) {t : ℝ} (ht : t ≥ t₀) :
    derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t +
      (α / t ^ q) • derivWithin x (Set.Ici t₀) t +
      gradient g (x t) + (a / t ^ p) • x t = 0 := by
  exact hx.2.2.2 t ht

/-- Explicit formula for the second `derivWithin` on `[t₀, ∞)` for `t ≥ t₀`. -/
theorem derivWithin_two_eq_of_ge (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    {t : ℝ} (ht : t ≥ t₀) :
    derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t =
      -(a / t ^ p) • x t - (α / t ^ q) • derivWithin x (Set.Ici t₀) t - gradient g (x t) := by
  have h := hx.ode_of_ge ht
  calc
    derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t =
        (derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t +
          (α / t ^ q) • derivWithin x (Set.Ici t₀) t + gradient g (x t) + (a / t ^ p) • x t) -
          (a / t ^ p) • x t - (α / t ^ q) • derivWithin x (Set.Ici t₀) t - gradient g (x t) := by
      abel
    _ = -(a / t ^ p) • x t - (α / t ^ q) • derivWithin x (Set.Ici t₀) t - gradient g (x t) := by
      rw [h]
      simp only [neg_smul]
      abel

/-- The first `derivWithin` of a classical solution is $C^1$ on `[t₀, ∞)`. -/
theorem contDiffOn_derivWithin (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ContDiffOn ℝ 1 (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) :=
  hx.contDiffOn.derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)

/-- The first `derivWithin` of a classical solution is continuous on `[t₀, ∞)`. -/
theorem continuousOn_derivWithin (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ContinuousOn (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) :=
  hx.contDiffOn_derivWithin.continuousOn

/-- The second `derivWithin` of a classical solution is continuous on `[t₀, ∞)`. -/
theorem continuousOn_derivWithin_two (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ContinuousOn (derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀)) (Set.Ici t₀) :=
  hx.contDiffOn_derivWithin.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl

/-- `HasDerivWithinAt` for `x` on `[t₀, ∞)` at any `t ≥ t₀`. -/
theorem hasDerivWithinAt_of_ge (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    {t : ℝ} (ht : t ≥ t₀) :
    HasDerivWithinAt x (derivWithin x (Set.Ici t₀) t) (Set.Ici t₀) t :=
  ((hx.contDiffOn.differentiableOn (by norm_num)) t ht).hasDerivWithinAt

/-- `HasDerivWithinAt` for `derivWithin x (Set.Ici t₀)` on `[t₀, ∞)` at any `t ≥ t₀`. -/
theorem hasDerivWithinAt_derivWithin_of_ge (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    {t : ℝ} (ht : t ≥ t₀) :
    HasDerivWithinAt (derivWithin x (Set.Ici t₀))
      (derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t) (Set.Ici t₀) t :=
  ((hx.contDiffOn_derivWithin.differentiableOn one_ne_zero) t ht).hasDerivWithinAt

/-- Invariance of `IsTikhonovDynSysSolution` under equality on `Set.Ici t₀`. -/
theorem congr_on_Ici (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x₁)
    (heq : Set.EqOn x₁ x₂ (Set.Ici t₀)) :
    IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x₂ := by
  have hderiv1 : Set.EqOn (derivWithin x₁ (Set.Ici t₀)) (derivWithin x₂ (Set.Ici t₀))
      (Set.Ici t₀) := fun t ht ↦ derivWithin_congr heq (heq ht)
  have hderiv2 :
      Set.EqOn (derivWithin (derivWithin x₁ (Set.Ici t₀)) (Set.Ici t₀))
        (derivWithin (derivWithin x₂ (Set.Ici t₀)) (Set.Ici t₀)) (Set.Ici t₀) :=
    fun t ht ↦ derivWithin_congr hderiv1 (hderiv1 ht)
  refine ⟨hx.contDiffOn.congr heq.symm, (heq self_mem_Ici).symm.trans hx.init_pos,
    (hderiv1 self_mem_Ici).symm.trans hx.init_vel, fun t ht ↦ ?_⟩
  rw [← hderiv2 ht, ← hderiv1 ht, ← heq ht]
  exact hx.ode_of_ge ht

/-- At any interior time `t > t₀`, `derivWithin x (Set.Ici t₀) t = deriv x t`. -/
theorem derivWithin_eq_deriv_of_gt (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    {t : ℝ} (ht : t₀ < t) :
    derivWithin x (Set.Ici t₀) t = deriv x t :=
  ((hx.hasDerivWithinAt_of_ge ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv.symm

/-- At any interior time `t > t₀`, `HasDerivAt x (deriv x t) t`. -/
theorem hasDerivAt_of_gt (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (deriv x t) t := by
  have hd := (hx.hasDerivWithinAt_of_ge ht.le).hasDerivAt (Ici_mem_nhds ht)
  rwa [hx.derivWithin_eq_deriv_of_gt ht] at hd

/-- At any interior time `t > t₀`, the iterated `derivWithin` on `Set.Ici t₀` equals
`deriv (deriv x) t`. -/
theorem derivWithin_two_eq_deriv_deriv_of_gt (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    {t : ℝ} (ht : t₀ < t) :
    derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t = deriv (deriv x) t := by
  have hd := (hx.hasDerivWithinAt_derivWithin_of_ge ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hev : deriv x =ᶠ[𝓝 t] derivWithin x (Set.Ici t₀) :=
    eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ (hx.derivWithin_eq_deriv_of_gt hs).symm
  exact (hd.congr_of_eventuallyEq hev).deriv.symm

/-- At any interior time `t > t₀`, `HasDerivAt (deriv x) (deriv (deriv x) t) t`. -/
theorem hasDerivAt_deriv_of_gt (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (deriv x) (deriv (deriv x) t) t := by
  have hd := (hx.hasDerivWithinAt_derivWithin_of_ge ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hev : deriv x =ᶠ[𝓝 t] derivWithin x (Set.Ici t₀) :=
    eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ (hx.derivWithin_eq_deriv_of_gt hs).symm
  have hd' := hd.congr_of_eventuallyEq hev
  rwa [hx.derivWithin_two_eq_deriv_deriv_of_gt ht] at hd'

/-- On `(t₀, ∞)`, the velocity `deriv x` of a classical solution is continuous. -/
theorem continuous_deriv_on_Ioi (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ContinuousOn (deriv x) (Set.Ioi t₀) :=
  (hx.continuousOn_derivWithin.mono Ioi_subset_Ici_self).congr fun _ ht ↦
    (hx.derivWithin_eq_deriv_of_gt ht).symm

/-- On `(t₀, ∞)`, the acceleration `deriv (deriv x)` of a classical solution is continuous. -/
theorem continuous_deriv_deriv_on_Ioi (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) :
    ContinuousOn (deriv (deriv x)) (Set.Ioi t₀) :=
  (hx.continuousOn_derivWithin_two.mono Ioi_subset_Ici_self).congr fun _ ht ↦
    (hx.derivWithin_two_eq_deriv_deriv_of_gt ht).symm

/-- At any interior time `t > t₀`, the second-order ODE holds in terms of `deriv`:
`deriv (deriv x) t + (α / t ^ q) • deriv x t + gradient g (x t) + (a / t ^ p) • x t = 0`. -/
theorem ode_of_gt (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) {t : ℝ} (ht : t₀ < t) :
    deriv (deriv x) t + (α / t ^ q) • deriv x t + gradient g (x t) + (a / t ^ p) • x t = 0 := by
  have h := hx.ode_of_ge ht.le
  rwa [hx.derivWithin_eq_deriv_of_gt ht, hx.derivWithin_two_eq_deriv_deriv_of_gt ht] at h

/-- Explicit interior acceleration formula (`\eqref{SecondOrderDeriv}`) for `t > t₀`:
`deriv (deriv x) t = -(a / t ^ p) • x t - (α / t ^ q) • deriv x t - gradient g (x t)`. -/
theorem deriv_deriv_eq_of_gt (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    {t : ℝ} (ht : t₀ < t) :
    deriv (deriv x) t = -(a / t ^ p) • x t - (α / t ^ q) • deriv x t - gradient g (x t) := by
  have h := hx.derivWithin_two_eq_of_ge ht.le
  rwa [hx.derivWithin_eq_deriv_of_gt ht, hx.derivWithin_two_eq_deriv_deriv_of_gt ht] at h

end IsTikhonovDynSysSolution

end Solution

end Papers.arxiv_2202_08980
