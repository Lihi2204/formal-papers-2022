module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Beier Chen and Hui Zhang,
"On proximal gradient mapping and its minimization in norm via potential function-based
acceleration", arXiv:2212.07149 (v1), https://arxiv.org/abs/2212.07149v1.
Original paper copyright (c) 2022 Beier Chen and Hui Zhang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors or copyright holders is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Preliminaries on Function Classes, Proximal Gradient Mapping, and Gradient Descent Potential

This module formalizes the preliminary theory of Beier Chen and Hui Zhang, *On proximal gradient
mapping and its minimization in norm via potential function-based acceleration*
(`arXiv:2212.07149v1`). It introduces the smooth convex class $\mathcal{F}^{1,1}_L$ and the smooth
strongly convex class $\mathcal{S}^{1,1}_{\mu, L}$ on real inner product spaces, establishes their
Baillon–Haddad, Nesterov coercivity, and Bregman characterizations (together with the
convexity-repaired two-sided Lipschitz gradient characterization and an explicit counterexample on
$\mathbb{R}^n$ when convexity is omitted), develops the proper closed convex class $\Gamma_0$,
composite subdifferential calculus, optimal solution set $X^*$ and optimal value $\bar{\varphi}$,
and proximal-gradient step and Euclidean metric-projection specializations, and proves the
Diakonikolas–Wang potential monotonicity and $O(1/(2k+1))$ squared-gradient bound for smooth
gradient descent.

## Main declarations

* `Papers.arxiv_2212_07149.IsSmoothConvex`,
  `Papers.arxiv_2212_07149.isSmoothConvex_iff_convexOn_and_hasLipschitzGrad`,
  `Papers.arxiv_2212_07149.isSmoothConvex_iff_bregman_ge`,
  `Papers.arxiv_2212_07149.isSmoothConvex_iff_cocoercive`:
  the class $\mathcal{F}^{1,1}_L$ and its Bregman and cocoercivity characterizations.
* `Papers.arxiv_2212_07149.IsSmoothStronglyConvex`,
  `Papers.arxiv_2212_07149.isSmoothStronglyConvex_zero_iff`,
  `Papers.arxiv_2212_07149.isSmoothStronglyConvex_iff_strongConvexOn_and_hasLipschitzGrad`:
  the class $\mathcal{S}^{1,1}_{\mu, L}$ and its identification $\mathcal{S}^{1,1}_{0, L} =
  \mathcal{F}^{1,1}_L$.
* `Papers.arxiv_2212_07149.IsSmoothStronglyConvex.inner_grad_sub_ge`,
  `Papers.arxiv_2212_07149.IsSmoothStronglyConvex.bregman_coercive_ge`,
  `Papers.arxiv_2212_07149.IsSmoothStronglyConvex.norm_grad_sub_bounds`,
  `Papers.arxiv_2212_07149.isSmoothStronglyConvex_iff_inner_grad_sub_ge`,
  `Papers.arxiv_2212_07149.isSmoothStronglyConvex_iff_bregman_coercive_ge`,
  `Papers.arxiv_2212_07149.isSmoothStronglyConvex_iff_convexOn_and_norm_grad_sub_bounds`,
  `Papers.arxiv_2212_07149.exists_norm_grad_sub_bounds_not_isSmoothStronglyConvex`:
  interpolation, Bregman, and two-sided Lipschitz gradient characterizations of
  $\mathcal{S}^{1,1}_{\mu, L}$ together with the concave quadratic counterexample on
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2212_07149.IsProperClosedConvex`,
  `Papers.arxiv_2212_07149.subdifferential_erealCompositeObj_eq`,
  `Papers.arxiv_2212_07149.compositeOptSet`, `Papers.arxiv_2212_07149.compositeOptVal`,
  `Papers.arxiv_2212_07149.proxGradIter_succ_eq_sub_smul_gradMapping`,
  `Papers.arxiv_2212_07149.proximalMap_charIndicator_mem`,
  `Papers.arxiv_2212_07149.norm_sub_proximalMap_charIndicator_le`:
  the class $\Gamma_0$, exact composite subdifferential sum rule, optimal set and value, and
  proximal-gradient and indicator projection properties.
* `Papers.arxiv_2212_07149.smoothGdPotential`,
  `Papers.arxiv_2212_07149.smoothGdPotential_succ_le`,
  `Papers.arxiv_2212_07149.norm_grad_proxGradIter_zero_sq_le`:
  potential-based gradient norm minimization for smooth gradient descent.

## Source correspondence

Read against `main.tex` (`arXiv:2212.07149v1`):

* `\label{eq:GI}`, `\label{unif1p}`:
  `Papers.arxiv_2212_07149.IsSmoothConvex`,
  `Papers.arxiv_2212_07149.isSmoothConvex_iff_convexOn_and_hasLipschitzGrad`,
  `Papers.arxiv_2212_07149.isSmoothConvex_iff_bregman_ge`,
  `Papers.arxiv_2212_07149.isSmoothConvex_iff_cocoercive`,
  `Papers.arxiv_2212_07149.IsSmoothStronglyConvex`,
  `Papers.arxiv_2212_07149.isSmoothStronglyConvex_zero_iff`,
  `Papers.arxiv_2212_07149.isSmoothStronglyConvex_iff_strongConvexOn_and_hasLipschitzGrad`.
* `\label{fac:ML}`, `\label{unif4}`:
  `Papers.arxiv_2212_07149.IsSmoothStronglyConvex.inner_grad_sub_ge`,
  `Papers.arxiv_2212_07149.IsSmoothStronglyConvex.bregman_coercive_ge`,
  `Papers.arxiv_2212_07149.IsSmoothStronglyConvex.norm_grad_sub_bounds`,
  `Papers.arxiv_2212_07149.isSmoothStronglyConvex_iff_inner_grad_sub_ge`,
  `Papers.arxiv_2212_07149.isSmoothStronglyConvex_iff_bregman_coercive_ge`,
  `Papers.arxiv_2212_07149.isSmoothStronglyConvex_iff_convexOn_and_norm_grad_sub_bounds`,
  `Papers.arxiv_2212_07149.exists_norm_grad_sub_bounds_not_isSmoothStronglyConvex`.
* $\Gamma_0$ and `\label{eg:CO}`,
  `\label{eq:PGMM}`:
  `Papers.arxiv_2212_07149.IsProperClosedConvex`,
  `Papers.arxiv_2212_07149.isProperClosedConvex_zero`,
  `Papers.arxiv_2212_07149.isProperClosedConvex_charIndicator`,
  `Papers.arxiv_2212_07149.subdifferential_erealCompositeObj_eq`,
  `Papers.arxiv_2212_07149.mem_subdifferential_erealCompositeObj_iff`,
  `Papers.arxiv_2212_07149.compositeOptSet`, `Papers.arxiv_2212_07149.compositeOptVal`,
  `Papers.arxiv_2212_07149.mem_compositeOptSet_iff_neg_grad_mem_subdifferential`,
  `Papers.arxiv_2212_07149.mem_compositeOptSet_iff_gradMapping_eq_zero`,
  `Papers.arxiv_2212_07149.proxGradIter_succ_eq_sub_smul_gradMapping`,
  `Papers.arxiv_2212_07149.proximalMap_charIndicator_mem`,
  `Papers.arxiv_2212_07149.norm_sub_proximalMap_charIndicator_le`.
* Smooth gradient descent potential (`\label{pfun}` preamble):
  `Papers.arxiv_2212_07149.smoothGdPotential`,
  `Papers.arxiv_2212_07149.smoothGdPotential_succ_le`,
  `Papers.arxiv_2212_07149.norm_grad_proxGradIter_zero_sq_le`.

## Formalization notes

In `arXiv:2212.07149v1`, `\label{unif1}` and `\label{unif1p}` display `1 / L` and `1 / (2 * L)`
with swapped positions relative to the standard Nesterov identities; the exact constants
`1 / (2 * L)` in the Bregman lower bound and `1 / L` in gradient cocoercivity are formalized in
`Papers.arxiv_2212_07149.isSmoothConvex_iff_bregman_ge` and
`Papers.arxiv_2212_07149.isSmoothConvex_iff_cocoercive`. In addition, the reverse implication from
the two-sided norm bound `\label{unif4}` in `\label{fac:ML}` requires convexity of `f`, because
`f(x) = -((μ + L) / 4) ‖x‖^2` satisfies `\label{unif4}` while being strictly concave; this is
demonstrated in `Papers.arxiv_2212_07149.exists_norm_grad_sub_bounds_not_isSmoothStronglyConvex`
and repaired by adjoining `ConvexOn ℝ Set.univ f` in
`Papers.arxiv_2212_07149.isSmoothStronglyConvex_iff_convexOn_and_norm_grad_sub_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2212_07149

open Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### Smooth convex and smooth strongly convex function classes -/

section SmoothFunctionClasses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Smooth convex function class $\mathcal{F}^{1,1}_L$ on a real inner product space `H`:
`0 < L`, `f` has Fréchet derivative `innerSL ℝ (gradf x)` everywhere, satisfies the first-order
convexity lower bound, and satisfies the `L`-quadratic smoothness upper bound. -/
def IsSmoothConvex (L : ℝ) (f : H → ℝ) (gradf : H → H) : Prop :=
  0 < L ∧ (∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
    (∀ x y : H, f x + ⟪gradf x, y - x⟫_ℝ ≤ f y) ∧
    (∀ x y : H, f y ≤ f x + ⟪gradf x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)

/-- Defining formula for `Papers.arxiv_2212_07149.IsSmoothConvex`. -/
theorem isSmoothConvex_def (L : ℝ) (f : H → ℝ) (gradf : H → H) :
    IsSmoothConvex L f gradf =
      (0 < L ∧ (∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
        (∀ x y : H, f x + ⟪gradf x, y - x⟫_ℝ ≤ f y) ∧
        (∀ x y : H, f y ≤ f x + ⟪gradf x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)) := rfl

@[simp, grind =]
theorem isSmoothConvex_iff {L : ℝ} {f : H → ℝ} {gradf : H → H} :
    IsSmoothConvex L f gradf ↔
      0 < L ∧ (∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
        (∀ x y : H, f x + ⟪gradf x, y - x⟫_ℝ ≤ f y) ∧
        (∀ x y : H, f y ≤ f x + ⟪gradf x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) := Iff.rfl

namespace IsSmoothConvex

/-- The smoothness parameter `L` of `IsSmoothConvex L f gradf` is strictly positive. -/
theorem pos_lip {L : ℝ} {f : H → ℝ} {gradf : H → H} (h : IsSmoothConvex L f gradf) :
    0 < L := h.1

/-- Fréchet derivative representation `HasFDerivAt f (innerSL ℝ (gradf x)) x`. -/
theorem hasFDerivAt {L : ℝ} {f : H → ℝ} {gradf : H → H} (h : IsSmoothConvex L f gradf) (x : H) :
    HasFDerivAt f (innerSL ℝ (gradf x)) x := h.2.1 x

/-- First-order supporting-hyperplane lower bound `f x + ⟪gradf x, y - x⟫_ℝ ≤ f y`. -/
theorem convex_lower {L : ℝ} {f : H → ℝ} {gradf : H → H} (h : IsSmoothConvex L f gradf)
    (x y : H) : f x + ⟪gradf x, y - x⟫_ℝ ≤ f y := h.2.2.1 x y

/-- Quadratic smoothness upper bound `f y ≤ f x + ⟪gradf x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem smooth_upper {L : ℝ} {f : H → ℝ} {gradf : H → H} (h : IsSmoothConvex L f gradf)
    (x y : H) : f y ≤ f x + ⟪gradf x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := h.2.2.2 x y

/-- Global convexity `ConvexOn ℝ Set.univ f` from `IsSmoothConvex L f gradf`. -/
theorem convexOn {L : ℝ} {f : H → ℝ} {gradf : H → H} (h : IsSmoothConvex L f gradf) :
    ConvexOn ℝ univ f := by
  rw [convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (h.hasFDerivAt x).hasFDerivWithinAt)]
  intro x _ y _
  simpa only [innerSL_apply_apply] using h.convex_lower y x

/-- Global `L`-Lipschitz gradient property `TauCeti.HasLipschitzGrad L f gradf` from
`IsSmoothConvex L f gradf`. -/
theorem hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gradf : H → H} (h : IsSmoothConvex L f gradf) :
    TauCeti.HasLipschitzGrad L f gradf := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨h.pos_lip.le, h.hasFDerivAt, fun x y ↦ ?_⟩
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound h.pos_lip h.convexOn
    h.hasFDerivAt h.smooth_upper x y
  have hcs : L * ⟪gradf x - gradf y, x - y⟫_ℝ ≤ L * (‖gradf x - gradf y‖ * ‖x - y‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) h.pos_lip.le
  have hsq : ‖gradf x - gradf y‖ ^ 2 ≤ ‖gradf x - gradf y‖ * (L * ‖x - y‖) := by linarith
  by_cases h0 : ‖gradf x - gradf y‖ = 0
  · rw [h0]
    exact mul_nonneg h.pos_lip.le (norm_nonneg _)
  · have hpos : 0 < ‖gradf x - gradf y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact le_of_mul_le_mul_left (by simpa [sq] using hsq) hpos

end IsSmoothConvex

/-- Equivalence between `IsSmoothConvex L f gradf` and `0 < L`, `ConvexOn ℝ Set.univ f`, and
`TauCeti.HasLipschitzGrad L f gradf`. -/
theorem isSmoothConvex_iff_convexOn_and_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {gradf : H → H} :
    IsSmoothConvex L f gradf ↔
      0 < L ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L f gradf :=
  ⟨fun h ↦ ⟨h.pos_lip, h.convexOn, h.hasLipschitzGrad⟩,
    fun ⟨hL, hconv, hlip⟩ ↦ ⟨hL, hlip.hasFDerivAt,
      fun x y ↦ hconv.add_inner_le_of_hasFDerivAt (hlip.hasFDerivAt x) y,
      hlip.apply_le_add_inner_add_div_norm_sq⟩⟩

/-- Characterization of `IsSmoothConvex L f gradf` (for `0 < L` and differentiable `f`) by the
single Bregman cocoercivity inequality
`f x + ⟪gradf x, y - x⟫_ℝ + 1 / (2 * L) * ‖gradf x - gradf y‖ ^ 2 ≤ f y`. -/
theorem isSmoothConvex_iff_bregman_ge {L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hL : 0 < L) (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x) :
    IsSmoothConvex L f gradf ↔
      ∀ x y : H, f x + ⟪gradf x, y - x⟫_ℝ + 1 / (2 * L) * ‖gradf x - gradf y‖ ^ 2 ≤ f y := by
  constructor
  · intro h x y
    have hb := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman h.pos_lip h.convexOn h.hasFDerivAt
      h.smooth_upper x y
    rw [norm_sub_rev (gradf y) (gradf x)] at hb
    linarith
  · intro hb
    have hlow : ∀ x y : H, f x + ⟪gradf x, y - x⟫_ℝ ≤ f y := fun x y ↦ by
      have hnn : 0 ≤ 1 / (2 * L) * ‖gradf x - gradf y‖ ^ 2 := by positivity
      linarith [hb x y]
    have hlip : ∀ x y : H, ‖gradf x - gradf y‖ ≤ L * ‖x - y‖ := fun x y ↦ by
      have h1 := hb x y
      have h2 := hb y x
      rw [norm_sub_rev (gradf y) (gradf x)] at h2
      have hin : -⟪gradf x, y - x⟫_ℝ - ⟪gradf y, x - y⟫_ℝ = ⟪gradf x - gradf y, x - y⟫_ℝ := by
        rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
        ring
      have htwo : 1 / (2 * L) * ‖gradf x - gradf y‖ ^ 2 +
          1 / (2 * L) * ‖gradf x - gradf y‖ ^ 2 = 1 / L * ‖gradf x - gradf y‖ ^ 2 := by
        have hL0 : L ≠ 0 := hL.ne'
        field_simp
        ring
      have hcoco : 1 / L * ‖gradf x - gradf y‖ ^ 2 ≤ ⟪gradf x - gradf y, x - y⟫_ℝ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcoco hL.le
      rw [← mul_assoc, mul_one_div_cancel hL.ne', one_mul] at hmul
      have hcs : L * ⟪gradf x - gradf y, x - y⟫_ℝ ≤ L * (‖gradf x - gradf y‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hL.le
      by_cases h0 : ‖gradf x - gradf y‖ = 0
      · rw [h0]; exact mul_nonneg hL.le (norm_nonneg _)
      · have hpos : 0 < ‖gradf x - gradf y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        exact le_of_mul_le_mul_left (by nlinarith) hpos
    exact ⟨hL, hd, hlow, TauCeti.apply_le_add_inner_add_div_norm_sq hd hlip⟩

/-- Characterization of `IsSmoothConvex L f gradf` (for `0 < L` and differentiable `f`) by
`(1 / L)`-cocoercivity of `gradf`:
`1 / L * ‖gradf x - gradf y‖ ^ 2 ≤ ⟪gradf x - gradf y, x - y⟫_ℝ`. -/
theorem isSmoothConvex_iff_cocoercive {L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hL : 0 < L) (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x) :
    IsSmoothConvex L f gradf ↔
      ∀ x y : H, 1 / L * ‖gradf x - gradf y‖ ^ 2 ≤ ⟪gradf x - gradf y, x - y⟫_ℝ := by
  rw [isSmoothConvex_iff_convexOn_and_hasLipschitzGrad]
  have hbh := baillon_haddad_iff hL hd
  refine ⟨fun ⟨_, hconv, hlip⟩ x y ↦ (hbh.mp ⟨hconv, hlip.lipschitz⟩) x y, fun hcoco ↦ ?_⟩
  obtain ⟨hconv, hlip⟩ := hbh.mpr hcoco
  exact ⟨hL, hconv, ⟨hL.le, hd, hlip⟩⟩

/-- Smooth strongly convex function class $\mathcal{S}^{1,1}_{\mu, L}$ on a real inner product
space `H`: `0 ≤ μ`, `0 < L`, `f` has Fréchet derivative `innerSL ℝ (gradf x)` everywhere,
satisfies the `μ`-quadratic lower bound, and satisfies the `L`-quadratic upper bound. -/
def IsSmoothStronglyConvex (μ L : ℝ) (f : H → ℝ) (gradf : H → H) : Prop :=
  0 ≤ μ ∧ 0 < L ∧ (∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
    (∀ x y : H, f x + ⟪gradf x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) ∧
    (∀ x y : H, f y ≤ f x + ⟪gradf x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)

/-- Defining formula for `Papers.arxiv_2212_07149.IsSmoothStronglyConvex`. -/
theorem isSmoothStronglyConvex_def (μ L : ℝ) (f : H → ℝ) (gradf : H → H) :
    IsSmoothStronglyConvex μ L f gradf =
      (0 ≤ μ ∧ 0 < L ∧ (∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
        (∀ x y : H, f x + ⟪gradf x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) ∧
        (∀ x y : H, f y ≤ f x + ⟪gradf x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)) := rfl

@[simp, grind =]
theorem isSmoothStronglyConvex_iff {μ L : ℝ} {f : H → ℝ} {gradf : H → H} :
    IsSmoothStronglyConvex μ L f gradf ↔
      0 ≤ μ ∧ 0 < L ∧ (∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
        (∀ x y : H, f x + ⟪gradf x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) ∧
        (∀ x y : H, f y ≤ f x + ⟪gradf x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) := Iff.rfl

/-- At `μ = 0`, `IsSmoothStronglyConvex 0 L f gradf` coincides with `IsSmoothConvex L f gradf`
($\mathcal{S}^{1,1}_{0, L} = \mathcal{F}^{1,1}_L$). -/
@[simp high, grind =]
theorem isSmoothStronglyConvex_zero_iff {L : ℝ} {f : H → ℝ} {gradf : H → H} :
    IsSmoothStronglyConvex 0 L f gradf ↔ IsSmoothConvex L f gradf := by
  simp [isSmoothStronglyConvex_iff, isSmoothConvex_iff]

namespace IsSmoothStronglyConvex

/-- The strong convexity parameter `μ` is nonnegative. -/
theorem nonneg_mu {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (h : IsSmoothStronglyConvex μ L f gradf) : 0 ≤ μ := h.1

/-- The smoothness parameter `L` is strictly positive. -/
theorem pos_lip {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (h : IsSmoothStronglyConvex μ L f gradf) : 0 < L := h.2.1

/-- Fréchet derivative representation `HasFDerivAt f (innerSL ℝ (gradf x)) x`. -/
theorem hasFDerivAt {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (h : IsSmoothStronglyConvex μ L f gradf) (x : H) :
    HasFDerivAt f (innerSL ℝ (gradf x)) x := h.2.2.1 x

/-- Quadratic strong-convexity lower bound
`f x + ⟪gradf x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y`. -/
theorem strong_lower {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (h : IsSmoothStronglyConvex μ L f gradf) (x y : H) :
    f x + ⟪gradf x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := h.2.2.2.1 x y

/-- Quadratic smoothness upper bound
`f y ≤ f x + ⟪gradf x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem smooth_upper {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (h : IsSmoothStronglyConvex μ L f gradf) (x y : H) :
    f y ≤ f x + ⟪gradf x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := h.2.2.2.2 x y

/-- Every function in `IsSmoothStronglyConvex μ L f gradf` belongs to `IsSmoothConvex L f gradf`. -/
theorem isSmoothConvex {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (h : IsSmoothStronglyConvex μ L f gradf) : IsSmoothConvex L f gradf := by
  refine ⟨h.pos_lip, h.hasFDerivAt, fun x y ↦ ?_, h.smooth_upper⟩
  have hnn : 0 ≤ μ / 2 * ‖y - x‖ ^ 2 :=
    mul_nonneg (div_nonneg h.nonneg_mu zero_le_two) (sq_nonneg _)
  linarith [h.strong_lower x y]

/-- Global convexity `ConvexOn ℝ Set.univ f` from `IsSmoothStronglyConvex μ L f gradf`. -/
theorem convexOn {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (h : IsSmoothStronglyConvex μ L f gradf) : ConvexOn ℝ univ f :=
  h.isSmoothConvex.convexOn

/-- Global strong convexity `StrongConvexOn Set.univ μ f` from
`IsSmoothStronglyConvex μ L f gradf`. -/
theorem strongConvexOn {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (h : IsSmoothStronglyConvex μ L f gradf) : StrongConvexOn univ μ f := by
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (h.hasFDerivAt x).hasFDerivWithinAt)]
  intro x _ y _
  simpa only [innerSL_apply_apply] using h.strong_lower y x

/-- Global `L`-Lipschitz gradient property `TauCeti.HasLipschitzGrad L f gradf` from
`IsSmoothStronglyConvex μ L f gradf`. -/
theorem hasLipschitzGrad {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (h : IsSmoothStronglyConvex μ L f gradf) : TauCeti.HasLipschitzGrad L f gradf :=
  h.isSmoothConvex.hasLipschitzGrad

/-- On a nontrivial real inner product space, `μ ≤ L` holds whenever
`IsSmoothStronglyConvex μ L f gradf`. -/
theorem le_lip [Nontrivial H] {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (h : IsSmoothStronglyConvex μ L f gradf) : μ ≤ L :=
  h.strongConvexOn.le_of_hasLipschitzGrad h.hasLipschitzGrad

/-- Parameter monotonicity: decreasing `μ` to `0 ≤ μ' ≤ μ` and increasing `L` to `L ≤ L'`
preserves `IsSmoothStronglyConvex`. -/
theorem mono {μ μ' L L' : ℝ} {f : H → ℝ} {gradf : H → H}
    (h : IsSmoothStronglyConvex μ L f gradf) (hμ'0 : 0 ≤ μ') (hμ : μ' ≤ μ) (hL : L ≤ L') :
    IsSmoothStronglyConvex μ' L' f gradf := by
  refine ⟨hμ'0, h.pos_lip.trans_le hL, h.hasFDerivAt, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hle : μ' / 2 * ‖y - x‖ ^ 2 ≤ μ / 2 * ‖y - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith [h.strong_lower x y]
  · have hle : L / 2 * ‖y - x‖ ^ 2 ≤ L' / 2 * ‖y - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith [h.smooth_upper x y]

end IsSmoothStronglyConvex

/-- Equivalence between `IsSmoothStronglyConvex μ L f gradf` and `0 ≤ μ`, `0 < L`,
`StrongConvexOn Set.univ μ f`, and `TauCeti.HasLipschitzGrad L f gradf`. -/
theorem isSmoothStronglyConvex_iff_strongConvexOn_and_hasLipschitzGrad
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H} :
    IsSmoothStronglyConvex μ L f gradf ↔
      0 ≤ μ ∧ 0 < L ∧ StrongConvexOn univ μ f ∧ TauCeti.HasLipschitzGrad L f gradf :=
  ⟨fun h ↦ ⟨h.nonneg_mu, h.pos_lip, h.strongConvexOn, h.hasLipschitzGrad⟩,
    fun ⟨hμ, hL, hsc, hlip⟩ ↦ ⟨hμ, hL, hlip.hasFDerivAt,
      fun x y ↦ hsc.add_inner_add_half_le_of_hasFDerivAt (hlip.hasFDerivAt x) y,
      hlip.apply_le_add_inner_add_div_norm_sq⟩⟩

/-! ### Characterizations of $\mathcal{S}^{1,1}_{\mu, L}$ and concave counterexample -/

/-- Forward Nesterov interpolation inequality for `IsSmoothStronglyConvex μ L f gradf`
(covering both `μ = 0` and `0 < μ`). -/
theorem IsSmoothStronglyConvex.inner_grad_sub_ge {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hf : IsSmoothStronglyConvex μ L f gradf) (x y : H) :
    μ * L / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖gradf x - gradf y‖ ^ 2 ≤
      ⟪gradf x - gradf y, x - y⟫_ℝ := by
  rcases hf.nonneg_mu.eq_or_lt with rfl | hμ_pos
  · simpa using (isSmoothConvex_iff_cocoercive hf.pos_lip hf.hasFDerivAt).mp hf.isSmoothConvex x y
  · exact TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
      hμ_pos hf.pos_lip hf.strongConvexOn hf.hasLipschitzGrad x y

/-- Forward refined Bregman coercivity inequality for `IsSmoothStronglyConvex μ L f gradf` when
`μ < L`. -/
theorem IsSmoothStronglyConvex.bregman_coercive_ge {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hf : IsSmoothStronglyConvex μ L f gradf) (hμL : μ < L) (x y : H) :
    f y + ⟪gradf y, x - y⟫_ℝ + 1 / (2 * L) * ‖gradf x - gradf y‖ ^ 2 +
        μ * L / (2 * (L - μ)) * ‖(x - y) - (1 / L) • (gradf x - gradf y)‖ ^ 2 ≤
      f x := by
  set φ : H → ℝ := fun z ↦ f z - μ / 2 * ‖z‖ ^ 2
  set h : H → H := fun z ↦ gradf z - μ • z
  have hLμ : 0 < L - μ := sub_pos.mpr hμL
  have hφ_conv : ConvexOn ℝ univ φ :=
    TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hf.strongConvexOn
  have hφ_deriv : ∀ z : H, HasFDerivAt φ (innerSL ℝ (h z)) z := fun z ↦
    TauCeti.hasFDerivAt_sub_half_mul_norm_sq (hf.hasFDerivAt z)
  have hφ_ub : ∀ u v : H, φ v ≤ φ u + ⟪h u, v - u⟫_ℝ + (L - μ) / 2 * ‖v - u‖ ^ 2 := by
    intro u v
    have hfu := hf.smooth_upper u v
    have hnsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)
    have hhu : ⟪h u, v - u⟫_ℝ = ⟪gradf u, v - u⟫_ℝ - μ * ⟪u, v - u⟫_ℝ := by
      dsimp only [h]
      rw [inner_sub_left, real_inner_smul_left]
    dsimp only [φ]
    rw [hnsq, hhu]
    linarith
  have hb := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hLμ hφ_conv hφ_deriv hφ_ub y x
  have hφ_breg : φ x - φ y - ⟪h y, x - y⟫_ℝ =
      f x - f y - ⟪gradf y, x - y⟫_ℝ - μ / 2 * ‖x - y‖ ^ 2 := by
    have hnsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, x - y⟫_ℝ + ‖x - y‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real y (x - y)
    dsimp only [φ, h]
    rw [hnsq, inner_sub_left, real_inner_smul_left]
    ring
  have hh_sub : h x - h y = (gradf x - gradf y) - μ • (x - y) := by
    dsimp only [h]
    rw [smul_sub]
    abel
  have hL_ne : L ≠ 0 := hf.pos_lip.ne'
  have hLμ_ne : L - μ ≠ 0 := hLμ.ne'
  have hh_norm : ‖h x - h y‖ ^ 2 =
      ‖gradf x - gradf y‖ ^ 2 - 2 * μ * ⟪gradf x - gradf y, x - y⟫_ℝ + μ ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hh_sub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hf.nonneg_mu,
      real_inner_smul_right, mul_pow]
    ring
  have hvec_norm : ‖(x - y) - (1 / L) • (gradf x - gradf y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * (1 / L) * ⟪gradf x - gradf y, x - y⟫_ℝ +
        (1 / L) ^ 2 * ‖gradf x - gradf y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hf.pos_lip.le),
      real_inner_smul_right, real_inner_comm (x - y) (gradf x - gradf y), mul_pow]
    ring
  have halg : 1 / (2 * L) * ‖gradf x - gradf y‖ ^ 2 +
      μ * L / (2 * (L - μ)) * ‖(x - y) - (1 / L) • (gradf x - gradf y)‖ ^ 2 =
      μ / 2 * ‖x - y‖ ^ 2 + 1 / (2 * (L - μ)) * ‖h x - h y‖ ^ 2 := by
    rw [hh_norm, hvec_norm]
    field_simp
    ring
  linarith

/-- Forward two-sided gradient Lipschitz bounds
`μ * ‖x - y‖ ≤ ‖gradf x - gradf y‖ ∧ ‖gradf x - gradf y‖ ≤ L * ‖x - y‖` for
`IsSmoothStronglyConvex μ L f gradf`. -/
theorem IsSmoothStronglyConvex.norm_grad_sub_bounds {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hf : IsSmoothStronglyConvex μ L f gradf) (x y : H) :
    μ * ‖x - y‖ ≤ ‖gradf x - gradf y‖ ∧ ‖gradf x - gradf y‖ ≤ L * ‖x - y‖ :=
  ⟨TauCeti.mul_norm_le_norm_grad_sub_of_strongConvexOn hf.strongConvexOn hf.hasFDerivAt x y,
    hf.hasLipschitzGrad.lipschitz x y⟩

/-- Characterization of `IsSmoothStronglyConvex μ L f gradf` (for `0 ≤ μ`, `0 < L`, `μ ≤ L`, and
differentiable `f`) by the Nesterov interpolation inequality. -/
theorem isSmoothStronglyConvex_iff_inner_grad_sub_ge {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hμ : 0 ≤ μ) (hL : 0 < L) (hμL : μ ≤ L)
    (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x) :
    IsSmoothStronglyConvex μ L f gradf ↔
      ∀ x y : H, μ * L / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖gradf x - gradf y‖ ^ 2 ≤
        ⟪gradf x - gradf y, x - y⟫_ℝ := by
  refine ⟨fun hf ↦ hf.inner_grad_sub_ge, fun hineq ↦ ?_⟩
  have hsum_pos : 0 < μ + L := add_pos_of_nonneg_of_pos hμ hL
  have hsum_ne : μ + L ≠ 0 := hsum_pos.ne'
  have hmono_lip : ∀ x y : H,
      μ * ‖x - y‖ ^ 2 ≤ ⟪gradf x - gradf y, x - y⟫_ℝ ∧ ‖gradf x - gradf y‖ ≤ L * ‖x - y‖ := by
    intro x y
    have hmul := mul_le_mul_of_nonneg_left (hineq x y) hsum_pos.le
    have hlhs : (μ + L) * (μ * L / (μ + L) * ‖x - y‖ ^ 2 +
        1 / (μ + L) * ‖gradf x - gradf y‖ ^ 2) =
        μ * L * ‖x - y‖ ^ 2 + ‖gradf x - gradf y‖ ^ 2 := by
      field_simp
    rw [hlhs] at hmul
    have hcs := real_inner_le_norm (gradf x - gradf y) (x - y)
    have hprod_le : (‖gradf x - gradf y‖ - μ * ‖x - y‖) *
        (‖gradf x - gradf y‖ - L * ‖x - y‖) ≤ 0 := by nlinarith
    have hupper : ‖gradf x - gradf y‖ ≤ L * ‖x - y‖ := by
      by_contra hgt
      push Not at hgt
      have hgt1 : 0 < ‖gradf x - gradf y‖ - L * ‖x - y‖ := sub_pos.mpr hgt
      have hgt2 : 0 < ‖gradf x - gradf y‖ - μ * ‖x - y‖ := by
        linarith [mul_le_mul_of_nonneg_right hμL (norm_nonneg (x - y))]
      nlinarith [mul_pos hgt2 hgt1]
    have hlower : μ * ‖x - y‖ ≤ ‖gradf x - gradf y‖ := by
      by_cases hltL : ‖gradf x - gradf y‖ = L * ‖x - y‖
      · rw [hltL]
        exact mul_le_mul_of_nonneg_right hμL (norm_nonneg _)
      · have hneg : ‖gradf x - gradf y‖ - L * ‖x - y‖ < 0 :=
          sub_neg.mpr (lt_of_le_of_ne hupper hltL)
        by_contra hltμ
        push Not at hltμ
        have hnegμ : ‖gradf x - gradf y‖ - μ * ‖x - y‖ < 0 := sub_neg.mpr hltμ
        nlinarith [mul_pos_of_neg_of_neg hnegμ hneg]
    have hsq_ge : ‖gradf x - gradf y‖ ^ 2 ≥ μ ^ 2 * ‖x - y‖ ^ 2 := by
      have hnn : 0 ≤ μ * ‖x - y‖ := mul_nonneg hμ (norm_nonneg _)
      nlinarith
    refine ⟨?_, hupper⟩
    have hsum_in : (μ + L) * (μ * ‖x - y‖ ^ 2) ≤ (μ + L) * ⟪gradf x - gradf y, x - y⟫_ℝ := by
      nlinarith
    exact le_of_mul_le_mul_left hsum_in hsum_pos
  have hsc : StrongConvexOn univ μ f := by
    rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
      (fun x _ ↦ (hd x).hasFDerivWithinAt)]
    intro x _ y _
    simpa only [sub_apply, innerSL_apply_apply, inner_sub_left] using (hmono_lip x y).1
  rw [isSmoothStronglyConvex_iff_strongConvexOn_and_hasLipschitzGrad]
  exact ⟨hμ, hL, hsc, ⟨hL.le, hd, fun x y ↦ (hmono_lip x y).2⟩⟩

/-- Characterization of `IsSmoothStronglyConvex μ L f gradf` (for `0 ≤ μ`, `μ < L`, and
differentiable `f`) by the refined Bregman coercivity inequality. -/
theorem isSmoothStronglyConvex_iff_bregman_coercive_ge {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hμ : 0 ≤ μ) (hμL : μ < L) (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x) :
    IsSmoothStronglyConvex μ L f gradf ↔
      ∀ x y : H, f y + ⟪gradf y, x - y⟫_ℝ + 1 / (2 * L) * ‖gradf x - gradf y‖ ^ 2 +
        μ * L / (2 * (L - μ)) * ‖(x - y) - (1 / L) • (gradf x - gradf y)‖ ^ 2 ≤ f x := by
  have hL : 0 < L := hμ.trans_lt hμL
  have hLμ : 0 < L - μ := sub_pos.mpr hμL
  refine ⟨fun hf ↦ hf.bregman_coercive_ge hμL, fun hb ↦ ?_⟩
  rw [isSmoothStronglyConvex_iff_inner_grad_sub_ge hμ hL hμL.le hd]
  intro x y
  have h1 := hb x y
  have h2 := hb y x
  rw [norm_sub_rev (gradf y) (gradf x)] at h2
  have hvec_symm : ‖(y - x) - (1 / L) • (gradf y - gradf x)‖ ^ 2 =
      ‖(x - y) - (1 / L) • (gradf x - gradf y)‖ ^ 2 := by
    have hneg : (y - x) - (1 / L) • (gradf y - gradf x) =
        -((x - y) - (1 / L) • (gradf x - gradf y)) := by
      rw [smul_sub, smul_sub]
      abel
    rw [hneg, norm_neg]
  rw [hvec_symm] at h2
  have hin : -⟪gradf y, x - y⟫_ℝ - ⟪gradf x, y - x⟫_ℝ = ⟪gradf x - gradf y, x - y⟫_ℝ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  have hsum : 1 / L * ‖gradf x - gradf y‖ ^ 2 +
      μ * L / (L - μ) * ‖(x - y) - (1 / L) • (gradf x - gradf y)‖ ^ 2 ≤
      ⟪gradf x - gradf y, x - y⟫_ℝ := by
    have hL0 : L ≠ 0 := hL.ne'
    have hLμ0 : L - μ ≠ 0 := hLμ.ne'
    have hdouble1 : 1 / (2 * L) * ‖gradf x - gradf y‖ ^ 2 +
        1 / (2 * L) * ‖gradf x - gradf y‖ ^ 2 = 1 / L * ‖gradf x - gradf y‖ ^ 2 := by
      field_simp; ring
    have hdouble2 : μ * L / (2 * (L - μ)) * ‖(x - y) - (1 / L) • (gradf x - gradf y)‖ ^ 2 +
        μ * L / (2 * (L - μ)) * ‖(x - y) - (1 / L) • (gradf x - gradf y)‖ ^ 2 =
        μ * L / (L - μ) * ‖(x - y) - (1 / L) • (gradf x - gradf y)‖ ^ 2 := by
      field_simp; ring
    linarith
  have hvec_norm : ‖(x - y) - (1 / L) • (gradf x - gradf y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * (1 / L) * ⟪gradf x - gradf y, x - y⟫_ℝ +
        (1 / L) ^ 2 * ‖gradf x - gradf y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hL.le),
      real_inner_smul_right, real_inner_comm (x - y) (gradf x - gradf y), mul_pow]
    ring
  rw [hvec_norm] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hLμ.le
  have hL0 : L ≠ 0 := hL.ne'
  have hLμ0 : L - μ ≠ 0 := hLμ.ne'
  have hsum_pos : 0 < μ + L := add_pos_of_nonneg_of_pos hμ hL
  have hsum_ne : μ + L ≠ 0 := hsum_pos.ne'
  have hlin : μ * L * ‖x - y‖ ^ 2 + ‖gradf x - gradf y‖ ^ 2 ≤
      (μ + L) * ⟪gradf x - gradf y, x - y⟫_ℝ := by
    have hsimp : (L - μ) * (1 / L * ‖gradf x - gradf y‖ ^ 2 +
        μ * L / (L - μ) * (‖x - y‖ ^ 2 - 2 * (1 / L) * ⟪gradf x - gradf y, x - y⟫_ℝ +
          (1 / L) ^ 2 * ‖gradf x - gradf y‖ ^ 2)) =
        ‖gradf x - gradf y‖ ^ 2 + μ * L * ‖x - y‖ ^ 2 -
          2 * μ * ⟪gradf x - gradf y, x - y⟫_ℝ := by
      field_simp
      ring
    linarith
  have hdiv := (div_le_iff₀ hsum_pos).mpr (by linarith :
    μ * L * ‖x - y‖ ^ 2 + ‖gradf x - gradf y‖ ^ 2 ≤ ⟪gradf x - gradf y, x - y⟫_ℝ * (μ + L))
  have hlhs : (μ * L * ‖x - y‖ ^ 2 + ‖gradf x - gradf y‖ ^ 2) / (μ + L) =
      μ * L / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖gradf x - gradf y‖ ^ 2 := by
    field_simp
  rwa [hlhs] at hdiv

/-- Existence of Tikhonov-regularized solutions `gradf u + ε • u = v` for a convex differentiable
potential `f` on a real Hilbert space and `0 < ε`. -/
private lemma exists_grad_add_smul_eq [CompleteSpace H] {f : H → ℝ} {gradf : H → H}
    (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x) (hconv : ConvexOn ℝ univ f)
    {ε : ℝ} (hε : 0 < ε) (v : H) :
    ∃ u : H, gradf u + ε • u = v := by
  let φ : H → EReal := fun u ↦ ((f u - ⟪v, u⟫_ℝ : ℝ) : EReal)
  have hφ_prop : TauCeti.IsProper φ := TauCeti.isProper_coe (fun u ↦ f u - ⟪v, u⟫_ℝ)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hφ_lsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp
      (hf_cont.sub ((innerSL ℝ v).continuous))).lowerSemicontinuous
  have hφ_conv_real : ConvexOn ℝ univ (fun u ↦ f u - ⟪v, u⟫_ℝ) := by
    have hφ_d : ∀ x : H, HasFDerivAt (fun u ↦ f u - ⟪v, u⟫_ℝ)
        (innerSL ℝ (gradf x - v)) x := fun x ↦ by
      refine (HasFDerivAt.sub (hd x) (innerSL ℝ v).hasFDerivAt).congr_fderiv ?_
      ext w
      simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
    rw [convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
      (fun x _ ↦ (hφ_d x).hasFDerivWithinAt)]
    intro x _ y _
    have hc := hconv.add_inner_le_of_hasFDerivAt (hd y) x
    rw [inner_sub_right] at hc
    simp only [innerSL_apply_apply, inner_sub_left, inner_sub_right]
    linarith
  have hφ_epi : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, φ, EReal.coe_le_coe_iff] at hp hq ⊢
    have hc := hφ_conv_real.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd] at hc ⊢
    linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]
  let τ : ℝ≥0 := Real.toNNReal ε⁻¹
  have hτ_pos : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hε)
  have hτ_coe : (τ : ℝ) = ε⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hε.le)
  let u₀ : H := TauCeti.proximalMap φ τ 0
  refine ⟨u₀, ?_⟩
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hφ_prop hφ_epi hφ_lsc hτ_pos 0
  change ((τ : ℝ)⁻¹ • ((0 : H) - u₀)) ∈ TauCeti.subdifferential (innerₗ H) φ u₀ at hsub
  rw [hτ_coe, inv_inv, zero_sub, smul_neg] at hsub
  have hreal := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun z ↦ f z - ⟪v, z⟫_ℝ)).mp hsub
  let w := gradf u₀ - v + ε • u₀
  have hpath : HasDerivAt (fun t : ℝ ↦ u₀ + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u₀
  have hderiv_phi : HasDerivAt
      (fun t : ℝ ↦ f (u₀ + t • w) - ⟪v, u₀ + t • w⟫_ℝ + ⟪ε • u₀, u₀ + t • w⟫_ℝ)
      (‖w‖ ^ 2) 0 := by
    have hd_f : HasFDerivAt f (innerSL ℝ (gradf u₀)) (u₀ + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using hd u₀
    have hd_tot := ((hd_f.sub (innerSL ℝ v).hasFDerivAt).add
      (innerSL ℝ (ε • u₀)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hpath
    refine hd_tot.congr_deriv ?_
    simp only [sub_apply, add_apply, innerSL_apply_apply]
    rw [← inner_sub_left, ← inner_add_left]
    exact real_inner_self_eq_norm_sq w
  have hloc_phi : IsLocalMin
      (fun t : ℝ ↦ f (u₀ + t • w) - ⟪v, u₀ + t • w⟫_ℝ + ⟪ε • u₀, u₀ + t • w⟫_ℝ) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    dsimp only
    have hz := hreal (u₀ + t • w)
    rw [innerₗ_apply_apply, add_sub_cancel_left, inner_neg_right,
      real_inner_comm (ε • u₀) (t • w)] at hz
    simp only [zero_smul, add_zero]
    rw [inner_add_right (ε • u₀)]
    linarith
  have hw_sq : ‖w‖ ^ 2 = 0 := hloc_phi.hasDerivAt_eq_zero hderiv_phi
  have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq)
  have hweq : gradf u₀ + ε • u₀ - v = w := by simp only [w]; abel
  exact sub_eq_zero.mp (hweq.trans hw0)

/-- Surjectivity of a continuous coercive Lipschitz gradient of a convex potential on a real
Hilbert space, proved by passing to the vanishing-regularization limit in
`exists_grad_add_smul_eq`. -/
private lemma surjective_grad_of_convexOn_of_norm_grad_sub_bounds [CompleteSpace H]
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hμ : 0 < μ) (hL : 0 < L) (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hconv : ConvexOn ℝ univ f)
    (hbds : ∀ x y : H, μ * ‖x - y‖ ≤ ‖gradf x - gradf y‖ ∧ ‖gradf x - gradf y‖ ≤ L * ‖x - y‖) :
    Function.Surjective gradf := by
  intro v
  let ε : ℕ → ℝ := fun n ↦ μ / (2 * ((n : ℝ) + 2))
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ div_pos hμ (by positivity)
  have hε_le : ∀ n : ℕ, ε n ≤ μ / 4 := fun n ↦ by
    dsimp only [ε]
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith)
  choose u hu_eq using fun n ↦ exists_grad_add_smul_eq hd hconv (hε_pos n) v
  -- Uniform bound `μ * ‖u n‖ ≤ ‖gradf (u n) - gradf 0‖ ≤ ‖v - gradf 0‖ + (μ / 4) * ‖u n‖`.
  let R : ℝ := 4 / (3 * μ) * ‖v - gradf 0‖
  have hR_nonneg : 0 ≤ R := by positivity
  have hu_bdd : ∀ n : ℕ, ‖u n‖ ≤ R := fun n ↦ by
    have hlow : μ * ‖u n‖ ≤ ‖gradf (u n) - gradf 0‖ := by
      simpa using (hbds (u n) 0).1
    have hid_eq : gradf (u n) - gradf 0 = (v - gradf 0) - ε n • u n := by
      have := hu_eq n
      calc gradf (u n) - gradf 0 = (gradf (u n) + ε n • u n) - gradf 0 - ε n • u n := by abel
        _ = (v - gradf 0) - ε n • u n := by rw [this]
    have htri : ‖gradf (u n) - gradf 0‖ ≤ ‖v - gradf 0‖ + (μ / 4) * ‖u n‖ := by
      rw [hid_eq]
      calc ‖(v - gradf 0) - ε n • u n‖
          ≤ ‖v - gradf 0‖ + ‖ε n • u n‖ := norm_sub_le _ _
        _ = ‖v - gradf 0‖ + ε n * ‖u n‖ := by
            rw [norm_smul, Real.norm_of_nonneg (hε_pos n).le]
        _ ≤ ‖v - gradf 0‖ + (μ / 4) * ‖u n‖ := by
            linarith [mul_le_mul_of_nonneg_right (hε_le n) (norm_nonneg (u n))]
    have h34 : 3 * μ / 4 * ‖u n‖ ≤ ‖v - gradf 0‖ := by linarith
    have hmul := mul_le_mul_of_nonneg_left h34 (by positivity : 0 ≤ 4 / (3 * μ))
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hlhs : 4 / (3 * μ) * (3 * μ / 4 * ‖u n‖) = ‖u n‖ := by field_simp
    rwa [hlhs] at hmul
  -- Show `u` is Cauchy: `μ * ‖u n - u m‖ ≤ ‖gradf (u n) - gradf (u m)‖ = ‖ε m • u m - ε n • u n‖`.
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt ((R + 1) / δ)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hlow := (hbds (u n) (u m)).1
    have hdiff : gradf (u n) - gradf (u m) = ε m • u m - ε n • u n := by
      have hn_eq := hu_eq n
      have hm_eq := hu_eq m
      calc gradf (u n) - gradf (u m)
          = (gradf (u n) + ε n • u n) - (gradf (u m) + ε m • u m) + (ε m • u m - ε n • u n) := by
              abel
        _ = ε m • u m - ε n • u n := by rw [hn_eq, hm_eq, sub_self, zero_add]
    have hεn : ε n ≤ μ / (2 * ((N : ℝ) + 2)) := by
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      exact div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith)
    have hεm : ε m ≤ μ / (2 * ((N : ℝ) + 2)) := by
      have hm' : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      exact div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith)
    have hnorm_diff : ‖gradf (u n) - gradf (u m)‖ ≤ μ * R / ((N : ℝ) + 2) := by
      rw [hdiff]
      calc ‖ε m • u m - ε n • u n‖
          ≤ ‖ε m • u m‖ + ‖ε n • u n‖ := norm_sub_le _ _
        _ = ε m * ‖u m‖ + ε n * ‖u n‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (hε_pos m).le,
              Real.norm_of_nonneg (hε_pos n).le]
        _ ≤ (μ / (2 * ((N : ℝ) + 2))) * R + (μ / (2 * ((N : ℝ) + 2))) * R := by
            have h1 := mul_le_mul hεm (hu_bdd m) (norm_nonneg _) (by positivity)
            have h2 := mul_le_mul hεn (hu_bdd n) (norm_nonneg _) (by positivity)
            linarith
        _ = μ * R / ((N : ℝ) + 2) := by
            have hN_ne : (N : ℝ) + 2 ≠ 0 := by positivity
            field_simp
            ring
    have hdist_le : ‖u n - u m‖ ≤ R / ((N : ℝ) + 2) := by
      have hcomb : μ * ‖u n - u m‖ ≤ μ * (R / ((N : ℝ) + 2)) := by
        linarith [show μ * R / ((N : ℝ) + 2) = μ * (R / ((N : ℝ) + 2)) by ring]
      exact le_of_mul_le_mul_left hcomb hμ
    rw [dist_eq_norm]
    have hlt : R / ((N : ℝ) + 2) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have hN' : R + 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
      nlinarith
    exact hdist_le.trans_lt hlt
  obtain ⟨x_v, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x_v, ?_⟩
  have hgrad_cont : Continuous gradf :=
    (TauCeti.HasLipschitzGrad.continuous_grad ⟨hL.le, hd, fun x y ↦ (hbds x y).2⟩)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1 + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add, add_assoc] using this
    have heq : ε = fun n : ℕ ↦ (μ / 2) * (1 / ((n : ℝ) + 1 + 1)) := by
      ext n
      dsimp only [ε]
      have hn_ne : (n : ℝ) + 2 ≠ 0 := by positivity
      have hn_ne' : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [heq]
    simpa using h1.const_mul (μ / 2)
  have hsmul_lim : Tendsto (fun n ↦ ε n • u n) atTop (𝓝 0) := by
    simpa using hε_lim.smul hlim
  have hlhs_lim : Tendsto (fun n ↦ gradf (u n) + ε n • u n) atTop (𝓝 (gradf x_v)) := by
    simpa using (hgrad_cont.tendsto x_v |>.comp hlim).add hsmul_lim
  have hrhs_lim : Tendsto (fun n ↦ gradf (u n) + ε n • u n) atTop (𝓝 v) := by
    simp [hu_eq]
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

/-- Repaired two-sided gradient norm characterization of `IsSmoothStronglyConvex μ L f gradf` on a
complete real inner product space `H`: adjoining `ConvexOn ℝ Set.univ f` makes the two-sided
gradient Lipschitz bounds equivalent to `IsSmoothStronglyConvex μ L f gradf`. -/
theorem isSmoothStronglyConvex_iff_convexOn_and_norm_grad_sub_bounds [CompleteSpace H]
    {μ L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hμ : 0 ≤ μ) (hL : 0 < L) (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x) :
    IsSmoothStronglyConvex μ L f gradf ↔
      ConvexOn ℝ univ f ∧
        ∀ x y : H, μ * ‖x - y‖ ≤ ‖gradf x - gradf y‖ ∧ ‖gradf x - gradf y‖ ≤ L * ‖x - y‖ := by
  refine ⟨fun hf ↦ ⟨hf.convexOn, hf.norm_grad_sub_bounds⟩, fun ⟨hconv, hbds⟩ ↦ ?_⟩
  have hlip : TauCeti.HasLipschitzGrad L f gradf := ⟨hL.le, hd, fun x y ↦ (hbds x y).2⟩
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · rw [isSmoothStronglyConvex_zero_iff, isSmoothConvex_iff_convexOn_and_hasLipschitzGrad]
    exact ⟨hL, hconv, hlip⟩
  · have hsurj := surjective_grad_of_convexOn_of_norm_grad_sub_bounds hμ_pos hL hd hconv hbds
    choose sec hsec using hsurj
    -- Conjugate potential `h v = ⟪sec v, v⟫ - f (sec v)` has `(1 / μ)`-Lipschitz gradient `sec`,
    -- so Baillon–Haddad on `h` yields strong monotonicity of `gradf`.
    let h : H → ℝ := fun v ↦ ⟪sec v, v⟫_ℝ - f (sec v)
    have hsec_lip : ∀ v w : H, ‖sec w - sec v‖ ≤ (1 / μ) * ‖w - v‖ := fun v w ↦ by
      have hlow := (hbds (sec w) (sec v)).1
      rw [hsec w, hsec v] at hlow
      exact (le_div_iff₀ hμ_pos).mpr (by simpa [mul_comm] using hlow) |>.trans_eq (by ring)
    have hh_sandwich : ∀ v w : H,
        0 ≤ h w - h v - ⟪sec v, w - v⟫_ℝ ∧
          h w - h v - ⟪sec v, w - v⟫_ℝ ≤ (1 / μ) * ‖w - v‖ ^ 2 := by
      intro v w
      have hlow : 0 ≤ h w - h v - ⟪sec v, w - v⟫_ℝ := by
        have hc := hconv.add_inner_le_of_hasFDerivAt (hd (sec w)) (sec v)
        rw [hsec w] at hc
        dsimp only [h]
        have hin : ⟪sec w, w⟫_ℝ - (⟪sec v, v⟫_ℝ + ⟪sec v, w - v⟫_ℝ) = ⟪w, sec w - sec v⟫_ℝ := by
          rw [inner_sub_right, inner_sub_right, real_inner_comm (sec w) w,
            real_inner_comm (sec v) w]
          ring
        have hcomm : ⟪w, sec v - sec w⟫_ℝ = -⟪w, sec w - sec v⟫_ℝ := by
          rw [show sec v - sec w = -(sec w - sec v) by abel, inner_neg_right]
        linarith
      have hupp : h w - h v - ⟪sec v, w - v⟫_ℝ ≤ (1 / μ) * ‖w - v‖ ^ 2 := by
        have hc := hconv.add_inner_le_of_hasFDerivAt (hd (sec v)) (sec w)
        rw [hsec v] at hc
        dsimp only [h]
        have hin : ⟪sec w, w⟫_ℝ - ⟪sec v, v⟫_ℝ - ⟪sec v, w - v⟫_ℝ - ⟪v, sec w - sec v⟫_ℝ =
            ⟪sec w - sec v, w - v⟫_ℝ := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right,
            real_inner_comm v (sec w), real_inner_comm v (sec v)]
          ring
        have hstep1 : h w - h v - ⟪sec v, w - v⟫_ℝ ≤ ⟪sec w - sec v, w - v⟫_ℝ := by
          dsimp only [h]
          linarith
        have hcs : ⟪sec w - sec v, w - v⟫_ℝ ≤ (1 / μ) * ‖w - v‖ ^ 2 := by
          calc ⟪sec w - sec v, w - v⟫_ℝ
              ≤ ‖sec w - sec v‖ * ‖w - v‖ := real_inner_le_norm _ _
            _ ≤ ((1 / μ) * ‖w - v‖) * ‖w - v‖ :=
                mul_le_mul_of_nonneg_right (hsec_lip v w) (norm_nonneg _)
            _ = (1 / μ) * ‖w - v‖ ^ 2 := by ring
        exact hstep1.trans hcs
      exact ⟨hlow, hupp⟩
    have hh_deriv : ∀ v : H, HasFDerivAt h (innerSL ℝ (sec v)) v := fun v ↦ by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hpos : 0 < c * μ := mul_pos hc hμ_pos
      filter_upwards [Metric.ball_mem_nhds (0 : H) hpos] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      obtain ⟨h0, h1⟩ := hh_sandwich v (v + z)
      rw [add_sub_cancel_left] at h0 h1
      simp only [innerSL_apply_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg h0]
      calc h (v + z) - h v - ⟪sec v, z⟫_ℝ
          ≤ (1 / μ) * ‖z‖ ^ 2 := h1
        _ = ((1 / μ) * ‖z‖) * ‖z‖ := by ring
        _ ≤ ((1 / μ) * (c * μ)) * ‖z‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hz.le (by positivity)) (norm_nonneg z)
        _ = c * ‖z‖ := by
            have hμ_ne : μ ≠ 0 := hμ_pos.ne'
            field_simp
    have hh_conv : ConvexOn ℝ univ h := by
      rw [convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
        (fun v _ ↦ (hh_deriv v).hasFDerivWithinAt)]
      intro w _ v _
      simp only [innerSL_apply_apply]
      linarith [(hh_sandwich v w).1]
    have hh_smooth : TauCeti.HasLipschitzGrad (1 / μ) h sec :=
      ⟨by positivity, hh_deriv, fun v w ↦ by simpa [norm_sub_rev] using hsec_lip w v⟩
    have hh_coco : ∀ v w : H, μ * ‖sec v - sec w‖ ^ 2 ≤ ⟪sec v - sec w, v - w⟫_ℝ := fun v w ↦ by
      have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound (one_div_pos.mpr hμ_pos)
        hh_conv hh_deriv hh_smooth.apply_le_add_inner_add_div_norm_sq v w
      have hmul := mul_le_mul_of_nonneg_left hbh hμ_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hμ_pos.ne', one_mul] at hmul
    have hgrad_inj : Function.Injective gradf := fun x y hxy ↦ by
      have hlow := (hbds x y).1
      rw [hxy, sub_self, norm_zero] at hlow
      have h0 : ‖x - y‖ ≤ 0 := nonpos_of_mul_nonpos_right hlow hμ_pos
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
    have hsec_grad : ∀ x : H, sec (gradf x) = x := fun x ↦ hgrad_inj (hsec (gradf x))
    have hsc : StrongConvexOn univ μ f := by
      rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
        (fun x _ ↦ (hd x).hasFDerivWithinAt)]
      intro x _ y _
      simp only [sub_apply, innerSL_apply_apply]
      rw [← inner_sub_left]
      have hc := hh_coco (gradf x) (gradf y)
      rwa [hsec_grad x, hsec_grad y, real_inner_comm] at hc
    rw [isSmoothStronglyConvex_iff_strongConvexOn_and_hasLipschitzGrad]
    exact ⟨hμ_pos.le, hL, hsc, hlip⟩

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) showing that the two-sided
gradient norm bound `μ * ‖x - y‖ ≤ ‖gradf x - gradf y‖ ≤ L * ‖x - y‖` alone does not imply
`ConvexOn ℝ Set.univ f` or `IsSmoothStronglyConvex μ L f gradf`: the concave quadratic
`f x = -((μ + L) / 4) * ‖x‖ ^ 2` with `gradf x = -((μ + L) / 2) • x` satisfies the two-sided
norm bounds for every `0 ≤ μ`, `0 < L`, `μ ≤ L`, yet is neither convex nor in
`IsSmoothStronglyConvex μ L`. -/
theorem exists_norm_grad_sub_bounds_not_isSmoothStronglyConvex {n : ℕ} [NeZero n]
    {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) (hμL : μ ≤ L) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -((μ + L) / 4) * ‖x‖ ^ 2
    let gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ -((μ + L) / 2) • x
    (∀ x, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
      (∀ x y, μ * ‖x - y‖ ≤ ‖gradf x - gradf y‖ ∧ ‖gradf x - gradf y‖ ≤ L * ‖x - y‖) ∧
      ¬ ConvexOn ℝ univ f ∧
      ¬ IsSmoothStronglyConvex μ L f gradf := by
  intro f gradf
  have hc_pos : 0 < (μ + L) / 2 := by linarith
  have hd : ∀ x : EuclideanSpace ℝ (Fin n), HasFDerivAt f (innerSL ℝ (gradf x)) x := fun x ↦ by
    have hq := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-((μ + L) / 4))
    refine hq.congr_fderiv ?_
    ext v
    simp only [gradf, smul_apply, innerSL_apply_apply,
      real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]
    ring
  have hbds : ∀ x y : EuclideanSpace ℝ (Fin n),
      μ * ‖x - y‖ ≤ ‖gradf x - gradf y‖ ∧ ‖gradf x - gradf y‖ ≤ L * ‖x - y‖ := fun x y ↦ by
    have hsub : gradf x - gradf y = -(((μ + L) / 2) • (x - y)) := by
      simp only [gradf]
      module
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hc_pos.le]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _),
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)⟩
  have hnot_conv : ¬ ConvexOn ℝ univ f := by
    intro hconv
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have htan := hconv.add_inner_le_of_hasFDerivAt (hd 0) e₀
    simp only [f, gradf, norm_zero, zero_pow two_ne_zero, mul_zero, smul_zero,
      inner_zero_left, add_zero, he₀, one_pow, mul_one] at htan
    linarith
  exact ⟨hd, hbds, hnot_conv, fun hsc ↦ hnot_conv hsc.convexOn⟩

end SmoothFunctionClasses

/-! ### Class $\Gamma_0$, composite subdifferentials, optimal set/value, and PG mapping -/

section CompositeOptimization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The class $\Gamma_0(H)$ of proper, lower semicontinuous (closed), convex extended-real
functions `g : H → EReal`. -/
def IsProperClosedConvex (g : H → EReal) : Prop :=
  TauCeti.IsProper g ∧ LowerSemicontinuous g ∧ Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}

/-- Defining formula for `Papers.arxiv_2212_07149.IsProperClosedConvex`. -/
theorem isProperClosedConvex_def (g : H → EReal) :
    IsProperClosedConvex g =
      (TauCeti.IsProper g ∧ LowerSemicontinuous g ∧
        Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) := rfl

@[simp, grind =]
theorem isProperClosedConvex_iff {g : H → EReal} :
    IsProperClosedConvex g ↔
      TauCeti.IsProper g ∧ LowerSemicontinuous g ∧
        Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} := Iff.rfl

namespace IsProperClosedConvex

/-- Properness projection `TauCeti.IsProper g`. -/
theorem isProper {g : H → EReal} (h : IsProperClosedConvex g) : TauCeti.IsProper g := h.1

/-- Lower semicontinuity projection `LowerSemicontinuous g`. -/
theorem lowerSemicontinuous {g : H → EReal} (h : IsProperClosedConvex g) :
    LowerSemicontinuous g := h.2.1

/-- Convexity of the real epigraph `{p : H × ℝ | g p.1 ≤ p.2}`. -/
theorem convex_epigraph {g : H → EReal} (h : IsProperClosedConvex g) :
    Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} := h.2.2

end IsProperClosedConvex

/-- The zero functional `0 : H → EReal` belongs to $\Gamma_0(H)$. -/
theorem isProperClosedConvex_zero : IsProperClosedConvex (0 : H → EReal) := by
  refine ⟨TauCeti.isProper_coe (fun _ : H ↦ (0 : ℝ)), continuous_const.lowerSemicontinuous, ?_⟩
  intro p hp q hq a b ha hb _
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp hq ⊢
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

/-- For any nonempty closed convex subset `Q ⊆ H`, the characteristic indicator
`VariationalAnalysis.charIndicator Q` belongs to $\Gamma_0(H)$. -/
theorem isProperClosedConvex_charIndicator {Q : Set H}
    (hQne : Q.Nonempty) (hQcl : IsClosed Q) (hQconv : Convex ℝ Q) :
    IsProperClosedConvex (VariationalAnalysis.charIndicator Q) := by
  obtain ⟨q₀, hq₀⟩ := hQne
  refine ⟨TauCeti.isProper_iff.mpr ⟨VariationalAnalysis.charIndicator_ne_bot Q,
      ⟨q₀, by simp [VariationalAnalysis.charIndicator_of_mem hq₀]⟩⟩,
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hQcl,
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hQconv⟩

/-- Membership characterization for the composite subdifferential
`∂(f + g)(x) = ∇f(x) + ∂g(x)`: for convex differentiable `f` and proper convex `g`,
`v ∈ ∂(erealCompositeObj f g)(x)` iff `v - gradf x ∈ ∂g(x)`. -/
theorem mem_subdifferential_erealCompositeObj_iff {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) (x v : H) :
    v ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x ↔
      v - gradf x ∈ TauCeti.subdifferential (innerₗ H) g x := by
  let f_tilt : H → ℝ := fun z ↦ f z - ⟪v, z⟫_ℝ
  have hft_deriv : ∀ z : H, HasFDerivAt f_tilt (innerSL ℝ (gradf z - v)) z := fun z ↦ by
    refine (HasFDerivAt.sub (hf_deriv z) (innerSL ℝ v).hasFDerivAt).congr_fderiv ?_
    ext w
    simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
  have hft_conv : ConvexOn ℝ univ f_tilt := by
    rw [convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
      (fun z _ ↦ (hft_deriv z).hasFDerivWithinAt)]
    intro u _ w _
    have hc := hf_conv.add_inner_le_of_hasFDerivAt (hf_deriv w) u
    rw [inner_sub_right] at hc
    simp only [f_tilt, innerSL_apply_apply, inner_sub_left, inner_sub_right]
    linarith
  have hfermat := TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le
    hg_prop hg_conv hft_conv hft_deriv x
  rw [neg_sub] at hfermat
  rw [TauCeti.mem_subdifferential_iff, hfermat]
  simp only [ne_eq, TauCeti.erealCompositeObj_eq_bot_iff, hg_prop.ne_bot x, not_false_eq_true,
    true_and, TauCeti.erealCompositeObj_eq_top_iff]
  constructor
  · rintro ⟨hx_top, hle⟩ z
    have hz := hle z
    rcases eq_or_ne (g z) ⊤ with hz_top | hz_top
    · simp [TauCeti.erealCompositeObj_def, hz_top]
    · rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot x) hx_top,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot z) hz_top,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hz
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot x) hx_top,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot z) hz_top,
        EReal.coe_le_coe_iff]
      simp only [TauCeti.compositeObj_def, f_tilt, innerₗ_apply_apply, inner_sub_left,
        real_inner_comm _ v] at hz ⊢
      linarith
  · intro hmin
    obtain ⟨z₀, hz₀⟩ := hg_prop.exists_ne_top
    have hx_top : g x ≠ ⊤ := fun htop ↦ by
      have hle := hmin z₀
      rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def, htop, EReal.coe_add_top,
        top_le_iff] at hle
      exact EReal.add_ne_top (EReal.coe_ne_top _) hz₀ hle
    refine ⟨hx_top, fun z ↦ ?_⟩
    rcases eq_or_ne (g z) ⊤ with hz_top | hz_top
    · simp [TauCeti.erealCompositeObj_def, hz_top]
    · have hz := hmin z
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot x) hx_top,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot z) hz_top,
        EReal.coe_le_coe_iff] at hz
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot x) hx_top,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot z) hz_top,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [TauCeti.compositeObj_def, f_tilt, innerₗ_apply_apply, inner_sub_left,
        real_inner_comm _ v] at hz ⊢
      linarith

/-- Exact composite subdifferential sum rule $\partial(f + g)(x) = \nabla f(x) + \partial g(x)$
for convex differentiable `f` and proper convex `g`. -/
theorem subdifferential_erealCompositeObj_eq {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) (x : H) :
    TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f g) x =
      (fun s ↦ gradf x + s) '' TauCeti.subdifferential (innerₗ H) g x := by
  ext v
  rw [mem_subdifferential_erealCompositeObj_iff hf_conv hf_deriv hg_prop hg_conv, Set.mem_image]
  refine ⟨fun hv ↦ ⟨v - gradf x, hv, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨s, hs, rfl⟩
  rwa [add_sub_cancel_left]

end CompositeOptimization

section CompositeOptDefs

variable {H : Type*}

/-- Optimal solution set $X^* := \{x^* \in H \mid x^* \text{ minimizes } f + g\}$ of the composite
optimization problem. -/
def compositeOptSet (f : H → ℝ) (g : H → EReal) : Set H :=
  {xStar : H | IsMinOn (TauCeti.erealCompositeObj f g) univ xStar}

/-- Defining formula for `Papers.arxiv_2212_07149.compositeOptSet`. -/
theorem compositeOptSet_def (f : H → ℝ) (g : H → EReal) :
    compositeOptSet f g = {xStar : H | IsMinOn (TauCeti.erealCompositeObj f g) univ xStar} := rfl

@[simp, grind =]
theorem mem_compositeOptSet_iff {f : H → ℝ} {g : H → EReal} {xStar : H} :
    xStar ∈ compositeOptSet f g ↔ IsMinOn (TauCeti.erealCompositeObj f g) univ xStar := Iff.rfl

/-- Optimal objective value $\bar{\varphi} := (\inf_{x \in H} (f(x) + g(x))).\mathrm{toReal}$ of
the composite optimization problem. -/
noncomputable def compositeOptVal (f : H → ℝ) (g : H → EReal) : ℝ :=
  (⨅ x : H, TauCeti.erealCompositeObj f g x).toReal

/-- Defining formula for `Papers.arxiv_2212_07149.compositeOptVal`. -/
theorem compositeOptVal_def (f : H → ℝ) (g : H → EReal) :
    compositeOptVal f g = (⨅ x : H, TauCeti.erealCompositeObj f g x).toReal := rfl

/-- Every optimal solution `xStar ∈ compositeOptSet f g` of a composite problem with proper `g`
belongs to the effective domain `g xStar ≠ ⊤`. -/
theorem apply_ne_top_of_mem_compositeOptSet {f : H → ℝ} {g : H → EReal} {xStar : H}
    (hg : TauCeti.IsProper g) (hxStar : xStar ∈ compositeOptSet f g) :
    g xStar ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hg.exists_ne_top
  intro htop
  have hle := isMinOn_univ_iff.mp (mem_compositeOptSet_iff.mp hxStar) z₀
  rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def, htop, EReal.coe_add_top,
    top_le_iff] at hle
  exact EReal.add_ne_top (EReal.coe_ne_top _) hz₀ hle

/-- At any optimal solution `xStar ∈ compositeOptSet f g` (with proper `g`), `compositeOptVal f g`
equals `TauCeti.compositeObj f g xStar`. -/
theorem compositeOptVal_eq_compositeObj {f : H → ℝ} {g : H → EReal} {xStar : H}
    (hg : TauCeti.IsProper g) (hxStar : xStar ∈ compositeOptSet f g) :
    compositeOptVal f g = TauCeti.compositeObj f g xStar := by
  have hmin := isMinOn_univ_iff.mp (mem_compositeOptSet_iff.mp hxStar)
  have hiInf : (⨅ x : H, TauCeti.erealCompositeObj f g x) =
      TauCeti.erealCompositeObj f g xStar :=
    le_antisymm (iInf_le _ xStar) (le_iInf hmin)
  rw [compositeOptVal_def, hiInf,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hg.ne_bot xStar)
      (apply_ne_top_of_mem_compositeOptSet hg hxStar),
    EReal.toReal_coe]

/-- Coercing `compositeOptVal f g` to `EReal` equals `TauCeti.erealCompositeObj f g xStar` at any
`xStar ∈ compositeOptSet f g` when `g` is proper. -/
theorem ereal_compositeOptVal_eq {f : H → ℝ} {g : H → EReal} {xStar : H}
    (hg : TauCeti.IsProper g) (hxStar : xStar ∈ compositeOptSet f g) :
    (compositeOptVal f g : EReal) = TauCeti.erealCompositeObj f g xStar := by
  rw [compositeOptVal_eq_compositeObj hg hxStar,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hg.ne_bot xStar)
      (apply_ne_top_of_mem_compositeOptSet hg hxStar)]

/-- Whenever `compositeOptSet f g` is nonempty and `g` is proper, `(compositeOptVal f g : EReal)`
bounds `TauCeti.erealCompositeObj f g x` below for every `x : H`. -/
theorem ereal_compositeOptVal_le {f : H → ℝ} {g : H → EReal}
    (hg : TauCeti.IsProper g) (hopt : (compositeOptSet f g).Nonempty) (x : H) :
    (compositeOptVal f g : EReal) ≤ TauCeti.erealCompositeObj f g x := by
  obtain ⟨xStar, hxStar⟩ := hopt
  rw [ereal_compositeOptVal_eq hg hxStar]
  exact isMinOn_univ_iff.mp (mem_compositeOptSet_iff.mp hxStar) x

/-- Whenever `compositeOptSet f g` is nonempty and `g` is proper, `compositeOptVal f g ≤
TauCeti.compositeObj f g x` for every `x` in the effective domain `g x ≠ ⊤`. -/
theorem compositeOptVal_le_compositeObj {f : H → ℝ} {g : H → EReal} {x : H}
    (hg : TauCeti.IsProper g) (hopt : (compositeOptSet f g).Nonempty) (hx : g x ≠ ⊤) :
    compositeOptVal f g ≤ TauCeti.compositeObj f g x := by
  have hle := ereal_compositeOptVal_le hg hopt x
  rwa [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg.ne_bot x) hx, EReal.coe_le_coe_iff] at hle

end CompositeOptDefs

section CompositeProxGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Subdifferential optimality characterization of `compositeOptSet f g`: for convex differentiable
`f` and proper convex `g`, `xStar ∈ compositeOptSet f g ↔ -gradf xStar ∈ ∂g(xStar)`. -/
theorem mem_compositeOptSet_iff_neg_grad_mem_subdifferential {f : H → ℝ} {gradf : H → H}
    {g : H → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (xStar : H) :
    xStar ∈ compositeOptSet f g ↔
      -gradf xStar ∈ TauCeti.subdifferential (innerₗ H) g xStar := by
  rw [mem_compositeOptSet_iff, isMinOn_univ_iff,
    ← TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le
      hg_prop hg_conv hf_conv hf_deriv xStar]

/-- Proximal-gradient mapping optimality characterization: on a complete real inner product space,
for convex differentiable `f`, `g ∈ Γ₀(H)`, and `0 < t`, `xStar ∈ compositeOptSet f g` iff
`TauCeti.gradMapping gradf g (Real.toNNReal t) xStar = 0`. -/
theorem mem_compositeOptSet_iff_gradMapping_eq_zero [CompleteSpace H]
    {f : H → ℝ} {gradf : H → H} {g : H → EReal} {t : ℝ}
    (hg : IsProperClosedConvex g) (ht : 0 < t)
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (xStar : H) :
    xStar ∈ compositeOptSet f g ↔
      TauCeti.gradMapping gradf g (Real.toNNReal t) xStar = 0 := by
  have hγ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have htfae := TauCeti.proxGradStep_fixedPoint_tfae hg.isProper hg.lowerSemicontinuous
    hg.convex_epigraph hγ hf_conv hf_deriv xStar
  rw [mem_compositeOptSet_iff, isMinOn_univ_iff]
  exact htfae.out 4 2

/-- Gradient-mapping update reformulation `x^{k+1} = x^k - t • G(x^k, t)` for constant real step
size `0 < t`. -/
theorem proxGradIter_succ_eq_sub_smul_gradMapping (gradf : H → H) (g : H → EReal)
    {t : ℝ} (ht : 0 < t) (x₀ : H) (k : ℕ) :
    TauCeti.proxGradIter gradf g (Real.toNNReal t) x₀ (k + 1) =
      TauCeti.proxGradIter gradf g (Real.toNNReal t) x₀ k -
        t • TauCeti.gradMapping gradf g (Real.toNNReal t)
          (TauCeti.proxGradIter gradf g (Real.toNNReal t) x₀ k) := by
  have hγ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  rw [TauCeti.proxGradIter_succ, TauCeti.proxGradStep_eq_sub_smul_gradMapping gradf g hγ,
    Real.coe_toNNReal t ht.le]

/-- For a nonempty closed convex subset `Q ⊆ H` of a real Hilbert space and `0 < t`, the proximal
operator of `VariationalAnalysis.charIndicator Q` maps every point `u : H` into `Q`. -/
theorem proximalMap_charIndicator_mem [CompleteSpace H] {Q : Set H} {t : ℝ}
    (hQne : Q.Nonempty) (hQcl : IsClosed Q) (hQconv : Convex ℝ Q) (ht : 0 < t) (u : H) :
    TauCeti.proximalMap (VariationalAnalysis.charIndicator Q) (Real.toNNReal t) u ∈ Q := by
  have hg := isProperClosedConvex_charIndicator hQne hQcl hQconv
  have hγ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have hne_top := TauCeti.apply_proximalMap_ne_top hg.isProper hg.convex_epigraph
    hg.lowerSemicontinuous hγ u
  by_contra hnot
  exact hne_top (VariationalAnalysis.charIndicator_of_notMem hnot)

/-- Metric-projection optimality of `proximalMap (VariationalAnalysis.charIndicator Q)`: for a
nonempty closed convex subset `Q ⊆ H` of a real Hilbert space, `0 < t`, `u : H`, and any `y ∈ Q`,
`‖u - proximalMap (charIndicator Q) (Real.toNNReal t) u‖ ≤ ‖u - y‖`. -/
theorem norm_sub_proximalMap_charIndicator_le [CompleteSpace H] {Q : Set H} {t : ℝ}
    (hQne : Q.Nonempty) (hQcl : IsClosed Q) (hQconv : Convex ℝ Q) (ht : 0 < t) (u : H)
    {y : H} (hy : y ∈ Q) :
    ‖u - TauCeti.proximalMap (VariationalAnalysis.charIndicator Q) (Real.toNNReal t) u‖ ≤
      ‖u - y‖ := by
  have hg := isProperClosedConvex_charIndicator hQne hQcl hQconv
  have hγ : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have hp_mem : TauCeti.proximalMap (VariationalAnalysis.charIndicator Q) (Real.toNNReal t) u ∈ Q :=
    proximalMap_charIndicator_mem hQne hQcl hQconv ht u
  have hle := TauCeti.apply_proximalMap_add_add_le_apply_add hg.isProper hg.convex_epigraph
    hg.lowerSemicontinuous hγ u y
  rw [VariationalAnalysis.charIndicator_of_mem hp_mem, VariationalAnalysis.charIndicator_of_mem hy,
    zero_add, zero_add, ← EReal.coe_add, EReal.coe_le_coe_iff, Real.coe_toNNReal t ht.le] at hle
  have hsq : ‖u - TauCeti.proximalMap (VariationalAnalysis.charIndicator Q) (Real.toNNReal t) u‖ ^ 2
      ≤ ‖u - y‖ ^ 2 := by
    have hnn : 0 ≤ ‖y - TauCeti.proximalMap (VariationalAnalysis.charIndicator Q)
        (Real.toNNReal t) u‖ ^ 2 / (2 * t) := by positivity
    have h1 : ‖u - TauCeti.proximalMap (VariationalAnalysis.charIndicator Q)
        (Real.toNNReal t) u‖ ^ 2 / (2 * t) ≤ ‖u - y‖ ^ 2 / (2 * t) := by linarith
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * t)).mp h1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end CompositeProxGrad

/-! ### Potential-based gradient norm bound for smooth gradient descent -/

section SmoothGradientDescentPotential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Diakonikolas–Wang potential function
$\mathcal{C}_k := \frac{k}{L} \|\nabla f(x^k)\|^2 + f(x^k)$ along smooth gradient descent iterates
$x^{k+1} = x^k - \frac{1}{L} \nabla f(x^k)$. -/
noncomputable def smoothGdPotential (L : ℝ) (f : H → ℝ) (gradf : H → H) (x₀ : H) (k : ℕ) : ℝ :=
  (k : ℝ) / L * ‖gradf (TauCeti.proxGradIter gradf 0 (Real.toNNReal (1 / L)) x₀ k)‖ ^ 2 +
    f (TauCeti.proxGradIter gradf 0 (Real.toNNReal (1 / L)) x₀ k)

/-- Defining formula for `Papers.arxiv_2212_07149.smoothGdPotential`. -/
theorem smoothGdPotential_def (L : ℝ) (f : H → ℝ) (gradf : H → H) (x₀ : H) (k : ℕ) :
    smoothGdPotential L f gradf x₀ k =
      (k : ℝ) / L * ‖gradf (TauCeti.proxGradIter gradf 0 (Real.toNNReal (1 / L)) x₀ k)‖ ^ 2 +
        f (TauCeti.proxGradIter gradf 0 (Real.toNNReal (1 / L)) x₀ k) := rfl

@[simp, grind =]
theorem smoothGdPotential_zero (L : ℝ) (f : H → ℝ) (gradf : H → H) (x₀ : H) :
    smoothGdPotential L f gradf x₀ 0 = f x₀ := by
  simp [smoothGdPotential_def]

/-- Gradient-norm monotonicity and refined two-point descent along a single `(1 / L)`-gradient step
of `f ∈ F^{1,1}_L`: both `‖gradf x⁺‖ ^ 2 ≤ ‖gradf x‖ ^ 2` and
`f x⁺ + 1 / (2 * L) * ‖gradf x‖ ^ 2 + 1 / (2 * L) * ‖gradf x⁺‖ ^ 2 ≤ f x` hold. -/
private lemma smooth_gd_step_descent_and_norm_le {L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hf : IsSmoothConvex L f gradf) (x : H) :
    let xPlus := x - (1 / L) • gradf x
    ‖gradf xPlus‖ ^ 2 ≤ ‖gradf x‖ ^ 2 ∧
      f xPlus + 1 / (2 * L) * ‖gradf x‖ ^ 2 + 1 / (2 * L) * ‖gradf xPlus‖ ^ 2 ≤ f x := by
  intro xPlus
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  have hdiff : x - xPlus = (1 / L) • gradf x := by
    simp only [xPlus]
    abel
  -- Bregman bound from `xPlus` to `x`:
  -- `f xPlus + ⟪gradf xPlus, x - xPlus⟫ + 1 / (2 * L) * ‖gradf xPlus - gradf x‖ ^ 2 ≤ f x`.
  have hbreg := (isSmoothConvex_iff_bregman_ge hL hf.hasFDerivAt).mp hf xPlus x
  rw [hdiff, real_inner_smul_right] at hbreg
  have hnorm_diff : ‖gradf xPlus - gradf x‖ ^ 2 =
      ‖gradf xPlus‖ ^ 2 - 2 * ⟪gradf xPlus, gradf x⟫_ℝ + ‖gradf x‖ ^ 2 := norm_sub_sq_real _ _
  rw [hnorm_diff] at hbreg
  have hdesc : f xPlus + 1 / (2 * L) * ‖gradf x‖ ^ 2 + 1 / (2 * L) * ‖gradf xPlus‖ ^ 2 ≤ f x := by
    have halg : 1 / L * ⟪gradf xPlus, gradf x⟫_ℝ +
        1 / (2 * L) * (‖gradf xPlus‖ ^ 2 - 2 * ⟪gradf xPlus, gradf x⟫_ℝ + ‖gradf x‖ ^ 2) =
        1 / (2 * L) * ‖gradf x‖ ^ 2 + 1 / (2 * L) * ‖gradf xPlus‖ ^ 2 := by
      field_simp
      ring
    linarith
  -- Cocoercivity gives `1 / L * ‖gradf x - gradf xPlus‖ ^ 2 ≤ ⟪gradf x - gradf xPlus, x - xPlus⟫`.
  have hcoco := (isSmoothConvex_iff_cocoercive hL hf.hasFDerivAt).mp hf x xPlus
  rw [hdiff, real_inner_smul_right] at hcoco
  have hmul := mul_le_mul_of_nonneg_left hcoco hL.le
  have hlhs : L * (1 / L * ‖gradf x - gradf xPlus‖ ^ 2) = ‖gradf x - gradf xPlus‖ ^ 2 := by
    field_simp
  have hrhs : L * (1 / L * ⟪gradf x - gradf xPlus, gradf x⟫_ℝ) =
      ⟪gradf x, gradf x⟫_ℝ - ⟪gradf xPlus, gradf x⟫_ℝ := by
    rw [inner_sub_left]
    field_simp
  rw [hlhs, hrhs, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_comm (gradf x) (gradf xPlus)] at hmul
  have hcs_g := real_inner_le_norm (gradf x) (gradf xPlus)
  have hnorm_le : ‖gradf xPlus‖ ^ 2 ≤ ‖gradf x‖ ^ 2 := by
    nlinarith [norm_nonneg (gradf x), norm_nonneg (gradf xPlus)]
  exact ⟨hnorm_le, hdesc⟩

/-- Monotonicity of the Diakonikolas–Wang potential: for `hf : IsSmoothConvex L f gradf` and every
`k : ℕ`, `smoothGdPotential L f gradf x₀ (k + 1) ≤ smoothGdPotential L f gradf x₀ k`. -/
theorem smoothGdPotential_succ_le {L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hf : IsSmoothConvex L f gradf) (x₀ : H) (k : ℕ) :
    smoothGdPotential L f gradf x₀ (k + 1) ≤ smoothGdPotential L f gradf x₀ k := by
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  set xk := TauCeti.proxGradIter gradf 0 (Real.toNNReal (1 / L)) x₀ k
  have hstep_eq : TauCeti.proxGradIter gradf 0 (Real.toNNReal (1 / L)) x₀ (k + 1) =
      xk - (1 / L) • gradf xk := by
    rw [TauCeti.proxGradIter_zero_regularizer_succ, Real.coe_toNNReal (1 / L) (by positivity)]
  obtain ⟨hnorm_le, hdesc⟩ := smooth_gd_step_descent_and_norm_le hf xk
  rw [smoothGdPotential_def, smoothGdPotential_def, hstep_eq]
  change ((k + 1 : ℕ) : ℝ) / L * ‖gradf (xk - (1 / L) • gradf xk)‖ ^ 2 +
      f (xk - (1 / L) • gradf xk) ≤ (k : ℝ) / L * ‖gradf xk‖ ^ 2 + f xk
  push_cast
  have hdiff_le : ((k : ℝ) + 1 / 2) / L *
      (‖gradf (xk - (1 / L) • gradf xk)‖ ^ 2 - ‖gradf xk‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hnorm_le)
  have hid : ((k : ℝ) + 1) / L * ‖gradf (xk - (1 / L) • gradf xk)‖ ^ 2 -
      (k : ℝ) / L * ‖gradf xk‖ ^ 2 -
      (1 / (2 * L) * ‖gradf xk‖ ^ 2 + 1 / (2 * L) * ‖gradf (xk - (1 / L) • gradf xk)‖ ^ 2) =
      ((k : ℝ) + 1 / 2) / L * (‖gradf (xk - (1 / L) • gradf xk)‖ ^ 2 - ‖gradf xk‖ ^ 2) := by
    field_simp
    ring
  linarith

/-- Global $O(1 / (2k + 1))$ squared-gradient convergence bound for smooth gradient descent:
for `hf : IsSmoothConvex L f gradf`, a global minimizer `xStar` of `f`, and all `k : ℕ`,
`‖gradf (proxGradIter gradf 0 (Real.toNNReal (1 / L)) x₀ k)‖ ^ 2 ≤
  2 * L * (f x₀ - f xStar) / (2 * (k : ℝ) + 1)`. -/
theorem norm_grad_proxGradIter_zero_sq_le {L : ℝ} {f : H → ℝ} {gradf : H → H} {xStar : H}
    (hf : IsSmoothConvex L f gradf) (hmin : IsMinOn f univ xStar) (x₀ : H) (k : ℕ) :
    ‖gradf (TauCeti.proxGradIter gradf 0 (Real.toNNReal (1 / L)) x₀ k)‖ ^ 2 ≤
      2 * L * (f x₀ - f xStar) / (2 * (k : ℝ) + 1) := by
  have hL : 0 < L := hf.pos_lip
  have hL_ne : L ≠ 0 := hL.ne'
  have hpot_le : ∀ n : ℕ, smoothGdPotential L f gradf x₀ n ≤ f x₀ := fun n ↦ by
    induction n with
    | zero => exact (smoothGdPotential_zero L f gradf x₀).le
    | succ m ih => exact (smoothGdPotential_succ_le hf x₀ m).trans ih
  set xk := TauCeti.proxGradIter gradf 0 (Real.toNNReal (1 / L)) x₀ k
  -- Self-bounding smoothness inequality at `xk` relative to `xStar`:
  -- `1 / (2 * L) * ‖gradf xk‖ ^ 2 ≤ f xk - f xStar`.
  have hself : 1 / (2 * L) * ‖gradf xk‖ ^ 2 ≤ f xk - f xStar := by
    have hsq := hf.hasLipschitzGrad.norm_grad_sq_le_two_mul_sub_of_isMin hmin xk
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (2 * L))
    rwa [← mul_assoc, one_div_mul_cancel (by positivity), one_mul] at hmul
  have hpot := hpot_le k
  rw [smoothGdPotential_def] at hpot
  change (k : ℝ) / L * ‖gradf xk‖ ^ 2 + f xk ≤ f x₀ at hpot
  have hcomb : (2 * (k : ℝ) + 1) / (2 * L) * ‖gradf xk‖ ^ 2 ≤ f x₀ - f xStar := by
    have hid : (k : ℝ) / L * ‖gradf xk‖ ^ 2 + 1 / (2 * L) * ‖gradf xk‖ ^ 2 =
        (2 * (k : ℝ) + 1) / (2 * L) * ‖gradf xk‖ ^ 2 := by
      field_simp
    linarith
  rw [le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ) + 1)]
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * L)
  have hlhs : 2 * L * ((2 * (k : ℝ) + 1) / (2 * L) * ‖gradf xk‖ ^ 2) =
      ‖gradf xk‖ ^ 2 * (2 * (k : ℝ) + 1) := by
    field_simp
  linarith

end SmoothGradientDescentPotential

end Papers.arxiv_2212_07149
