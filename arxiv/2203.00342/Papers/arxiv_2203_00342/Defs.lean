module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Adam Ibrahim,
   Baptiste Goujaud, and Ioannis Mitliagkas, "Gradient Descent Is Optimal Under Lower Restricted
   Secant Inequality And Upper Error Bound", arXiv:2203.00342, https://arxiv.org/abs/2203.00342.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2203_00342.Projections

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Global Minimizer Sets, $\mathcal{F}$, $\mathrm{RSI}^-(\mu)$, and $\mathrm{EB}^+(L)$

This module formalizes global minimizer sets, the ambient differentiable function class
$\mathcal{F}$, metric projections onto global minimizers, the lower restricted secant
inequality $\mathrm{RSI}^-(\mu)$, the upper error bound $\mathrm{EB}^+(L)$, quadratic growth
via the ray mean value theorem, minimizer-set identification, and parameter compatibility
($\mu \le L$) from Sections 1 and 2 of Guille-Escuret, Ibrahim, Goujaud, and Mitliagkas
(arXiv:2203.00342).

## Main declarations

- `Papers.arxiv_2203_00342.globalMinSet`, `Papers.arxiv_2203_00342.globalMinSet_def`,
  `Papers.arxiv_2203_00342.mem_globalMinSet_iff`,
  `Papers.arxiv_2203_00342.apply_eq_of_mem_globalMinSet`,
  `Papers.arxiv_2203_00342.globalMinSet_const`,
  `Papers.arxiv_2203_00342.isClosed_globalMinSet`,
  `Papers.arxiv_2203_00342.gradient_eq_zero_of_mem_globalMinSet`,
  `Papers.arxiv_2203_00342.half_mul_norm_sub_hilbertProjection_sq_le_sub`,
  `Papers.arxiv_2203_00342.globalMinSet_eq_of_const_of_inner_gradient_ge`,
  `Papers.arxiv_2203_00342.convexMinClass`, `Papers.arxiv_2203_00342.projGlobalMin`,
  `Papers.arxiv_2203_00342.lowerRSI`, `Papers.arxiv_2203_00342.upperEB`,
  `Papers.arxiv_2203_00342.half_mul_norm_sub_projGlobalMin_sq_le_sub_of_mem_lowerRSI`,
  `Papers.arxiv_2203_00342.mem_globalMinSet_iff_gradient_eq_zero_of_mem_lowerRSI`,
  `Papers.arxiv_2203_00342.mem_lowerRSI_inter_upperEB_of_set`,
  `Papers.arxiv_2203_00342.mem_lowerRSI_inter_upperEB_of_singleton`,
  `Papers.arxiv_2203_00342.le_of_mem_lowerRSI_inter_upperEB_of_ne_univ`,
  `Papers.arxiv_2203_00342.globalMinSet_eq_univ_of_mem_lowerRSI_inter_upperEB_of_lt`,
  `Papers.arxiv_2203_00342.const_mem_lowerRSI_inter_upperEB`.

## Source correspondence

- `sections/introduction.tex`:
  `Papers.arxiv_2203_00342.globalMinSet`, `Papers.arxiv_2203_00342.convexMinClass`,
  `Papers.arxiv_2203_00342.projGlobalMin`.
- `sections/RSI_EB.tex`:
  `Papers.arxiv_2203_00342.lowerRSI`, `Papers.arxiv_2203_00342.upperEB`,
  `Papers.arxiv_2203_00342.half_mul_norm_sub_projGlobalMin_sq_le_sub_of_mem_lowerRSI`.
- `sections/interpolation.tex`:
  `Papers.arxiv_2203_00342.mem_lowerRSI_inter_upperEB_of_set`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2203_00342

/-! ### Global Minimizers, Ray MVT, $\mathcal{F}$, $\mathrm{RSI}^-$, and $\mathrm{EB}^+$ -/

section GlobalMinBasic

/-- The set $X_f^* = \{x \in E \mid \forall y \in E,\, f(x) \le f(y)\}$ of global minimizers of an
objective `f : E → ℝ`. -/
def globalMinSet {E : Type*} (f : E → ℝ) : Set E :=
  {x : E | ∀ y : E, f x ≤ f y}

/-- Definitional unfolding of `Papers.arxiv_2203_00342.globalMinSet`. -/
theorem globalMinSet_def {E : Type*} (f : E → ℝ) :
    globalMinSet f = {x : E | ∀ y : E, f x ≤ f y} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2203_00342.globalMinSet`. -/
@[simp, grind =]
theorem mem_globalMinSet_iff {E : Type*} {f : E → ℝ} {x : E} :
    x ∈ globalMinSet f ↔ ∀ y : E, f x ≤ f y :=
  Iff.rfl

/-- Any two global minimizers of `f` attain the same objective value. -/
theorem apply_eq_of_mem_globalMinSet {E : Type*} {f : E → ℝ} {x y : E}
    (hx : x ∈ globalMinSet f) (hy : y ∈ globalMinSet f) : f x = f y :=
  le_antisymm (hx y) (hy x)

/-- Every point is a global minimizer of a constant function `fun _ ↦ c`. -/
@[simp]
theorem globalMinSet_const {E : Type*} (c : ℝ) :
    globalMinSet (fun _ : E ↦ c) = Set.univ := by
  ext x
  simp

/-- For any continuous objective `f : E → ℝ`, the global minimizer set `globalMinSet f` is
closed. -/
theorem isClosed_globalMinSet {E : Type*} [TopologicalSpace E] {f : E → ℝ} (hf : Continuous f) :
    IsClosed (globalMinSet f) := by
  have heq : globalMinSet f = ⋂ y : E, {x : E | f x ≤ f y} := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun _ ↦ isClosed_le hf continuous_const

end GlobalMinBasic

section FunctionClasses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fermat's stationary-point condition for global minimizers: if `f : E → ℝ` is differentiable on
a real Hilbert space `E` and `x ∈ globalMinSet f`, then `gradient f x = 0`. -/
theorem gradient_eq_zero_of_mem_globalMinSet [CompleteSpace E] {f : E → ℝ}
    (hf : Differentiable ℝ f) {x : E} (hx : x ∈ globalMinSet f) :
    gradient f x = 0 := by
  have hloc : IsLocalMin f x := Filter.Eventually.of_forall hx
  have hfd : fderiv ℝ f x = 0 := hloc.hasFDerivAt_eq_zero (hf x).hasFDerivAt
  exact (InnerProductSpace.toDual ℝ E).injective (by rw [toDual_gradient, hfd, map_zero])

/-- Ray mean-value quadratic-growth inequality: if a differentiable function `f : E → ℝ` on a real
Hilbert space `E` takes constant value `v₀` on a nonempty closed convex set `K` and satisfies
`μ * ‖x - p(x)‖ ^ 2 ≤ inner ℝ (gradient f x) (x - p(x))` (`0 < μ`) with respect to
`p(x) = hilbertProjection K hne hcl.isComplete hconv x`, then
`(μ / 2) * ‖x - p(x)‖ ^ 2 ≤ f x - v₀` for all `x : E`. -/
theorem half_mul_norm_sub_hilbertProjection_sq_le_sub [CompleteSpace E] {K : Set E}
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) {f : E → ℝ}
    (hf : Differentiable ℝ f) {v₀ : ℝ} (hconst : ∀ z ∈ K, f z = v₀) {μ : ℝ}
    (hRSI : ∀ x : E,
      μ * ‖x - GameTheory.hilbertProjection K hne hcl.isComplete hconv x‖ ^ 2 ≤
        inner ℝ (gradient f x) (x - GameTheory.hilbertProjection K hne hcl.isComplete hconv x))
    (x : E) :
    (μ / 2) * ‖x - GameTheory.hilbertProjection K hne hcl.isComplete hconv x‖ ^ 2 ≤ f x - v₀ := by
  set p := GameTheory.hilbertProjection K hne hcl.isComplete hconv x
  let γ : ℝ → E := fun t ↦ p + t • (x - p)
  let g : ℝ → ℝ := fun t ↦ f (γ t) - (μ / 2) * ‖x - p‖ ^ 2 * t ^ 2
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (inner ℝ (gradient f (γ t)) (x - p) - μ * t * ‖x - p‖ ^ 2) t := by
    intro t
    have hγ : HasDerivAt γ (x - p) t := by
      have hid : HasDerivAt (fun s : ℝ ↦ s • (x - p)) (x - p) t := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (x - p)
      exact hid.const_add p
    have hfγ : HasDerivAt (fun s : ℝ ↦ f (γ s)) (inner ℝ (gradient f (γ t)) (x - p)) t := by
      have hcomp := HasFDerivAt.comp_hasDerivAt t (hf (γ t)).hasFDerivAt hγ
      rwa [← inner_gradient_left] at hcomp
    have hquad : HasDerivAt (fun s : ℝ ↦ (μ / 2) * ‖x - p‖ ^ 2 * s ^ 2)
        (μ * t * ‖x - p‖ ^ 2) t := by
      convert (hasDerivAt_pow 2 t).const_mul ((μ / 2) * ‖x - p‖ ^ 2) using 1
      ring
    exact hfγ.sub hquad
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 1)) :=
    fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt
  have hg_nonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ deriv g t := by
    intro t ht
    rw [interior_Icc] at ht
    rw [(hg_deriv t).deriv]
    have hp_ray : GameTheory.hilbertProjection K hne hcl.isComplete hconv (γ t) = p :=
      hilbertProjection_add_smul_sub_eq hne hcl.isComplete hconv x ht.1.le
    have hstep := hRSI (γ t)
    have hdiff_ray : γ t - GameTheory.hilbertProjection K hne hcl.isComplete hconv (γ t) =
        t • (x - p) := by
      rw [hp_ray]
      exact add_sub_cancel_left p (t • (x - p))
    rw [hdiff_ray, norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow, real_inner_smul_right] at hstep
    have hdiv : μ * t * ‖x - p‖ ^ 2 ≤ inner ℝ (gradient f (γ t)) (x - p) := by
      have hmul : t * (μ * t * ‖x - p‖ ^ 2) ≤ t * inner ℝ (gradient f (γ t)) (x - p) := by
        linarith
      exact le_of_mul_le_mul_left hmul ht.1
    linarith
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont hg_diff hg_nonneg
  have hg01 : g 0 ≤ g 1 := hmono (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hg0 : g 0 = v₀ := by
    dsimp only [g, γ]
    rw [zero_smul, add_zero,
      hconst p (GameTheory.hilbertProjection_mem K hne hcl.isComplete hconv x)]
    ring
  have hg1 : g 1 = f x - (μ / 2) * ‖x - p‖ ^ 2 := by
    dsimp only [g, γ]
    rw [one_smul, add_sub_cancel]
    ring
  linarith

/-- Minimizer-set identification via the ray mean value theorem: if `f : E → ℝ` is differentiable,
constant equal to `v₀` on a nonempty closed convex set `K`, and satisfies the `μ`-secant lower bound
(`0 < μ`) with respect to `hilbertProjection K hne hcl.isComplete hconv`, then
`globalMinSet f = K`. -/
theorem globalMinSet_eq_of_const_of_inner_gradient_ge [CompleteSpace E] {K : Set E}
    (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K) {f : E → ℝ}
    (hf : Differentiable ℝ f) {v₀ : ℝ} (hconst : ∀ z ∈ K, f z = v₀) {μ : ℝ} (hμ : 0 < μ)
    (hRSI : ∀ x : E,
      μ * ‖x - GameTheory.hilbertProjection K hne hcl.isComplete hconv x‖ ^ 2 ≤
        inner ℝ (gradient f x) (x - GameTheory.hilbertProjection K hne hcl.isComplete hconv x)) :
    globalMinSet f = K := by
  have hqg : ∀ x : E,
      (μ / 2) * ‖x - GameTheory.hilbertProjection K hne hcl.isComplete hconv x‖ ^ 2 ≤ f x - v₀ :=
    half_mul_norm_sub_hilbertProjection_sq_le_sub hne hcl hconv hf hconst hRSI
  ext x
  refine ⟨fun hx ↦ ?_, fun hx y ↦ ?_⟩
  · have ⟨z₀, hz₀⟩ := hne
    set px := GameTheory.hilbertProjection K hne hcl.isComplete hconv x
    have hfx_le : f x ≤ v₀ := hconst z₀ hz₀ ▸ hx z₀
    have hsq_nonpos : (μ / 2) * ‖x - px‖ ^ 2 ≤ 0 := by
      linarith [hqg x]
    have hnorm_zero : ‖x - px‖ = 0 := by
      by_contra hne0
      linarith [mul_pos (half_pos hμ) (sq_pos_of_ne_zero hne0)]
    have heq : x = px := sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
    rw [heq]
    exact GameTheory.hilbertProjection_mem K hne hcl.isComplete hconv x
  · rw [hconst x hx]
    have hnonneg : 0 ≤
        (μ / 2) * ‖y - GameTheory.hilbertProjection K hne hcl.isComplete hconv y‖ ^ 2 :=
      mul_nonneg (half_pos hμ).le (sq_nonneg _)
    linarith [hqg y]

end FunctionClasses

/-- The ambient function class $\mathcal{F}$ of differentiable objectives `f : E → ℝ` admitting a
nonempty convex set `globalMinSet f` of global minimizers. -/
def convexMinClass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Set (E → ℝ) :=
  {f | Differentiable ℝ f ∧ (globalMinSet f).Nonempty ∧ Convex ℝ (globalMinSet f)}

/-- Definitional unfolding of `Papers.arxiv_2203_00342.convexMinClass`. -/
theorem convexMinClass_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    convexMinClass E =
      {f | Differentiable ℝ f ∧ (globalMinSet f).Nonempty ∧ Convex ℝ (globalMinSet f)} :=
  rfl

section ConvexMinAccessors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Membership characterization for `Papers.arxiv_2203_00342.convexMinClass`. -/
@[simp, grind =]
theorem mem_convexMinClass_iff {f : E → ℝ} :
    f ∈ convexMinClass E ↔
      Differentiable ℝ f ∧ (globalMinSet f).Nonempty ∧ Convex ℝ (globalMinSet f) :=
  Iff.rfl

/-- Differentiability accessor for `f ∈ convexMinClass E`. -/
theorem differentiable_of_mem_convexMinClass {f : E → ℝ} (hf : f ∈ convexMinClass E) :
    Differentiable ℝ f :=
  hf.1

/-- Nonemptiness of `globalMinSet f` for `f ∈ convexMinClass E`. -/
theorem globalMinSet_nonempty_of_mem_convexMinClass {f : E → ℝ} (hf : f ∈ convexMinClass E) :
    (globalMinSet f).Nonempty :=
  hf.2.1

/-- Convexity of `globalMinSet f` for `f ∈ convexMinClass E`. -/
theorem convex_globalMinSet_of_mem_convexMinClass {f : E → ℝ} (hf : f ∈ convexMinClass E) :
    Convex ℝ (globalMinSet f) :=
  hf.2.2

/-- Closedness of `globalMinSet f` for `f ∈ convexMinClass E`. -/
theorem isClosed_globalMinSet_of_mem_convexMinClass {f : E → ℝ} (hf : f ∈ convexMinClass E) :
    IsClosed (globalMinSet f) :=
  isClosed_globalMinSet hf.1.continuous

end ConvexMinAccessors

section RSIAndEB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Orthogonal projection $x_f^*$ of `x : E` onto the nonempty closed convex global minimizer set
`globalMinSet f` of `f ∈ convexMinClass E`. -/
noncomputable def projGlobalMin {f : E → ℝ} (hf : f ∈ convexMinClass E) (x : E) : E :=
  GameTheory.hilbertProjection (globalMinSet f) hf.2.1
    (isClosed_globalMinSet hf.1.continuous).isComplete hf.2.2 x

/-- Definitional unfolding of `Papers.arxiv_2203_00342.projGlobalMin`. -/
theorem projGlobalMin_def {f : E → ℝ} (hf : f ∈ convexMinClass E) (x : E) :
    projGlobalMin hf x =
      GameTheory.hilbertProjection (globalMinSet f) hf.2.1
        (isClosed_globalMinSet hf.1.continuous).isComplete hf.2.2 x :=
  rfl

/-- `projGlobalMin hf x` belongs to `globalMinSet f`. -/
theorem projGlobalMin_mem {f : E → ℝ} (hf : f ∈ convexMinClass E) (x : E) :
    projGlobalMin hf x ∈ globalMinSet f :=
  GameTheory.hilbertProjection_mem (globalMinSet f) hf.2.1
    (isClosed_globalMinSet hf.1.continuous).isComplete hf.2.2 x

/-- `projGlobalMin hf x` minimizes `f` globally: `f (projGlobalMin hf x) ≤ f y` for all `y : E`. -/
theorem apply_projGlobalMin_le {f : E → ℝ} (hf : f ∈ convexMinClass E) (x y : E) :
    f (projGlobalMin hf x) ≤ f y :=
  projGlobalMin_mem hf x y

/-- `projGlobalMin hf x` satisfies `IsOrthogonalProjOn (globalMinSet f) x`. -/
theorem isOrthogonalProjOn_projGlobalMin {f : E → ℝ} (hf : f ∈ convexMinClass E) (x : E) :
    IsOrthogonalProjOn (globalMinSet f) x (projGlobalMin hf x) :=
  isOrthogonalProjOn_hilbertProjection hf.2.1
    (isClosed_globalMinSet hf.1.continuous).isComplete hf.2.2 x

/-- Variational characterization of `Papers.arxiv_2203_00342.projGlobalMin`: `p = projGlobalMin hf
x` if and
only if `p ∈ globalMinSet f` and `inner ℝ (x - p) (y - p) ≤ 0` for all `y ∈ globalMinSet f`. -/
theorem eq_projGlobalMin_iff {f : E → ℝ} (hf : f ∈ convexMinClass E) {x p : E} :
    p = projGlobalMin hf x ↔
      p ∈ globalMinSet f ∧ ∀ y ∈ globalMinSet f, inner ℝ (x - p) (y - p) ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff hf.2.1
    (isClosed_globalMinSet hf.1.continuous).isComplete hf.2.2

/-- Any global minimizer `x ∈ globalMinSet f` is fixed by `projGlobalMin hf`. -/
@[simp]
theorem projGlobalMin_eq_self {f : E → ℝ} (hf : f ∈ convexMinClass E) {x : E}
    (hx : x ∈ globalMinSet f) : projGlobalMin hf x = x :=
  GameTheory.hilbertProjection_eq_self hf.2.1
    (isClosed_globalMinSet hf.1.continuous).isComplete hf.2.2 hx

/-- Idempotence of `Papers.arxiv_2203_00342.projGlobalMin`. -/
@[simp]
theorem projGlobalMin_idem {f : E → ℝ} (hf : f ∈ convexMinClass E) (x : E) :
    projGlobalMin hf (projGlobalMin hf x) = projGlobalMin hf x :=
  projGlobalMin_eq_self hf (projGlobalMin_mem hf x)

/-- Whenever `globalMinSet f = K`, `projGlobalMin hf x` agrees with
`GameTheory.hilbertProjection K hne hcomp hconv x`. -/
theorem projGlobalMin_eq_of_globalMinSet_eq {f : E → ℝ} (hf : f ∈ convexMinClass E) {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) (hK : globalMinSet f = K)
    (x : E) :
    projGlobalMin hf x = GameTheory.hilbertProjection K hne hcomp hconv x := by
  refine eq_comm.mp ((eq_projGlobalMin_iff hf).mpr ⟨?_, fun y hy ↦ ?_⟩)
  · rw [hK]
    exact GameTheory.hilbertProjection_mem K hne hcomp hconv x
  · rw [hK] at hy
    exact GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv x hy

/-- When `globalMinSet f = {xStar}` is a singleton, `projGlobalMin hf x = xStar` for every `x`. -/
theorem projGlobalMin_of_globalMinSet_singleton {f : E → ℝ} (hf : f ∈ convexMinClass E)
    {xStar : E} (hmin : globalMinSet f = {xStar}) (x : E) :
    projGlobalMin hf x = xStar := by
  have hmem : projGlobalMin hf x ∈ ({xStar} : Set E) := hmin ▸ projGlobalMin_mem hf x
  exact Set.mem_singleton_iff.mp hmem

/-- Distance-minimality of `projGlobalMin hf x`: for any `y ∈ globalMinSet f`,
`‖x - projGlobalMin hf x‖ ≤ ‖x - y‖`. -/
theorem norm_sub_projGlobalMin_le {f : E → ℝ} (hf : f ∈ convexMinClass E) (x : E) {y : E}
    (hy : y ∈ globalMinSet f) :
    ‖x - projGlobalMin hf x‖ ≤ ‖x - y‖ :=
  (isOrthogonalProjOn_projGlobalMin hf x).norm_sub_le hy

/-- Obtuse-angle inequality `0 ≤ inner ℝ (projGlobalMin hf x - y) (x - projGlobalMin hf x)` for
`y ∈ globalMinSet f`. -/
theorem inner_projGlobalMin_sub_nonneg {f : E → ℝ} (hf : f ∈ convexMinClass E) (x : E) {y : E}
    (hy : y ∈ globalMinSet f) :
    0 ≤ inner ℝ (projGlobalMin hf x - y) (x - projGlobalMin hf x) :=
  inner_hilbertProjection_sub_nonneg hf.2.1 (isClosed_globalMinSet hf.1.continuous) hf.2.2 x hy

/-- `1`-Lipschitzness of `x ↦ x - projGlobalMin hf x`. -/
theorem norm_sub_projGlobalMin_sub_le_norm {f : E → ℝ} (hf : f ∈ convexMinClass E) (x y : E) :
    ‖x - projGlobalMin hf x - (y - projGlobalMin hf y)‖ ≤ ‖x - y‖ :=
  norm_sub_hilbertProjection_sub_le_norm hf.2.1
    (isClosed_globalMinSet hf.1.continuous).isComplete hf.2.2 x y

/-- `2`-Lipschitz bound `‖x - projGlobalMin hf x - (y - projGlobalMin hf y)‖ ≤ 2 * ‖x - y‖`. -/
theorem norm_sub_projGlobalMin_sub_le_two_mul_norm {f : E → ℝ} (hf : f ∈ convexMinClass E)
    (x y : E) :
    ‖x - projGlobalMin hf x - (y - projGlobalMin hf y)‖ ≤ 2 * ‖x - y‖ :=
  norm_sub_hilbertProjection_sub_le_two_mul_norm hf.2.1
    (isClosed_globalMinSet hf.1.continuous).isComplete hf.2.2 x y

/-- The lower restricted secant inequality function class $\mathrm{RSI}^-(\mu)$: functions
`f ∈ convexMinClass E` (with `0 < μ`) satisfying
`μ * ‖x - projGlobalMin hf x‖ ^ 2 ≤ inner ℝ (gradient f x) (x - projGlobalMin hf x)` for all
`x : E`. -/
def lowerRSI (μ : ℝ) : Set (E → ℝ) :=
  {f | 0 < μ ∧ ∃ hf : f ∈ convexMinClass E,
    ∀ x : E, μ * ‖x - projGlobalMin hf x‖ ^ 2 ≤ inner ℝ (gradient f x) (x - projGlobalMin hf x)}

/-- Definitional unfolding of `Papers.arxiv_2203_00342.lowerRSI`. -/
theorem lowerRSI_def (μ : ℝ) :
    lowerRSI (E := E) μ =
      {f | 0 < μ ∧ ∃ hf : f ∈ convexMinClass E,
        ∀ x : E,
          μ * ‖x - projGlobalMin hf x‖ ^ 2 ≤ inner ℝ (gradient f x) (x - projGlobalMin hf x)} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2203_00342.lowerRSI`. -/
@[simp, grind =]
theorem mem_lowerRSI_iff {μ : ℝ} {f : E → ℝ} :
    f ∈ lowerRSI μ ↔
      0 < μ ∧ ∃ hf : f ∈ convexMinClass E,
        ∀ x : E,
          μ * ‖x - projGlobalMin hf x‖ ^ 2 ≤ inner ℝ (gradient f x) (x - projGlobalMin hf x) :=
  Iff.rfl

/-- Positivity of the secant parameter `μ` from `f ∈ lowerRSI μ`. -/
theorem pos_of_mem_lowerRSI {μ : ℝ} {f : E → ℝ} (h : f ∈ lowerRSI μ) : 0 < μ :=
  h.1

/-- Membership in `convexMinClass E` extracted from `f ∈ lowerRSI μ`. -/
theorem mem_convexMinClass_of_mem_lowerRSI {μ : ℝ} {f : E → ℝ} (h : f ∈ lowerRSI μ) :
    f ∈ convexMinClass E :=
  h.2.choose

/-- Secant inequality `μ * ‖x - x_f^*‖ ^ 2 ≤ inner ℝ (gradient f x) (x - x_f^*)` extracted from
`f ∈ lowerRSI μ`. -/
theorem mul_norm_sub_projGlobalMin_sq_le_inner_of_mem_lowerRSI {μ : ℝ} {f : E → ℝ}
    (h : f ∈ lowerRSI μ) (x : E) :
    μ * ‖x - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI h) x‖ ^ 2 ≤
      inner ℝ (gradient f x) (x - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI h) x) :=
  h.2.choose_spec x

/-- Antitone parameter inclusion for `Papers.arxiv_2203_00342.lowerRSI`: if `0 < μ₁ ≤ μ₂`, then
`lowerRSI μ₂ ⊆ lowerRSI μ₁`. -/
theorem lowerRSI_mono {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hle : μ₁ ≤ μ₂) :
    lowerRSI (E := E) μ₂ ⊆ lowerRSI μ₁ := by
  intro f ⟨_, hf, hsec⟩
  refine ⟨hμ₁, hf, fun x ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (hsec x)

/-- Quadratic growth of functions in `lowerRSI μ`: for every `x : E`,
`(μ / 2) * ‖x - x_f^*‖ ^ 2 ≤ f x - f x_f^*`. -/
theorem half_mul_norm_sub_projGlobalMin_sq_le_sub_of_mem_lowerRSI {μ : ℝ} {f : E → ℝ}
    (h : f ∈ lowerRSI μ) (x : E) :
    (μ / 2) * ‖x - projGlobalMin (mem_convexMinClass_of_mem_lowerRSI h) x‖ ^ 2 ≤
      f x - f (projGlobalMin (mem_convexMinClass_of_mem_lowerRSI h) x) := by
  let hf := mem_convexMinClass_of_mem_lowerRSI h
  set xStar := projGlobalMin hf x
  have hconst : ∀ z ∈ globalMinSet f, f z = f xStar :=
    fun z hz ↦ apply_eq_of_mem_globalMinSet hz (projGlobalMin_mem hf x)
  exact half_mul_norm_sub_hilbertProjection_sq_le_sub hf.2.1
    (isClosed_globalMinSet hf.1.continuous) hf.2.2 hf.1 hconst
    (fun z ↦ mul_norm_sub_projGlobalMin_sq_le_inner_of_mem_lowerRSI h z) x

/-- Under `f ∈ lowerRSI μ`, stationary points coincide with global minimizers:
`x ∈ globalMinSet f ↔ gradient f x = 0`. -/
theorem mem_globalMinSet_iff_gradient_eq_zero_of_mem_lowerRSI {μ : ℝ} {f : E → ℝ}
    (h : f ∈ lowerRSI μ) {x : E} :
    x ∈ globalMinSet f ↔ gradient f x = 0 := by
  refine ⟨gradient_eq_zero_of_mem_globalMinSet (mem_convexMinClass_of_mem_lowerRSI h).1,
    fun hgrad ↦ ?_⟩
  have hsec := mul_norm_sub_projGlobalMin_sq_le_inner_of_mem_lowerRSI h x
  set p := projGlobalMin (mem_convexMinClass_of_mem_lowerRSI h) x
  rw [hgrad, inner_zero_left] at hsec
  have hnorm_zero : ‖x - p‖ = 0 := by
    by_contra hne0
    linarith [mul_pos (pos_of_mem_lowerRSI h) (sq_pos_of_ne_zero hne0)]
  rw [sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)]
  exact projGlobalMin_mem (mem_convexMinClass_of_mem_lowerRSI h) x

/-- The upper error bound function class $\mathrm{EB}^+(L)$: functions `f ∈ convexMinClass E` (with
`0 < L`) satisfying `‖gradient f x‖ ≤ L * ‖x - projGlobalMin hf x‖` for all `x : E`. -/
def upperEB (L : ℝ) : Set (E → ℝ) :=
  {f | 0 < L ∧ ∃ hf : f ∈ convexMinClass E,
    ∀ x : E, ‖gradient f x‖ ≤ L * ‖x - projGlobalMin hf x‖}

/-- Definitional unfolding of `Papers.arxiv_2203_00342.upperEB`. -/
theorem upperEB_def (L : ℝ) :
    upperEB (E := E) L =
      {f | 0 < L ∧ ∃ hf : f ∈ convexMinClass E,
        ∀ x : E, ‖gradient f x‖ ≤ L * ‖x - projGlobalMin hf x‖} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2203_00342.upperEB`. -/
@[simp, grind =]
theorem mem_upperEB_iff {L : ℝ} {f : E → ℝ} :
    f ∈ upperEB L ↔
      0 < L ∧ ∃ hf : f ∈ convexMinClass E,
        ∀ x : E, ‖gradient f x‖ ≤ L * ‖x - projGlobalMin hf x‖ :=
  Iff.rfl

/-- Positivity of the error-bound parameter `L` from `f ∈ upperEB L`. -/
theorem pos_of_mem_upperEB {L : ℝ} {f : E → ℝ} (h : f ∈ upperEB L) : 0 < L :=
  h.1

/-- Membership in `convexMinClass E` extracted from `f ∈ upperEB L`. -/
theorem mem_convexMinClass_of_mem_upperEB {L : ℝ} {f : E → ℝ} (h : f ∈ upperEB L) :
    f ∈ convexMinClass E :=
  h.2.choose

/-- Gradient norm upper bound `‖gradient f x‖ ≤ L * ‖x - x_f^*‖` extracted from `f ∈ upperEB L`. -/
theorem norm_gradient_le_mul_norm_sub_projGlobalMin_of_mem_upperEB {L : ℝ} {f : E → ℝ}
    (h : f ∈ upperEB L) (x : E) :
    ‖gradient f x‖ ≤ L * ‖x - projGlobalMin (mem_convexMinClass_of_mem_upperEB h) x‖ :=
  h.2.choose_spec x

/-- Monotone parameter inclusion for `Papers.arxiv_2203_00342.upperEB`: if `L₁ ≤ L₂`, then
`upperEB L₁ ⊆ upperEB L₂`. -/
theorem upperEB_mono {L₁ L₂ : ℝ} (hle : L₁ ≤ L₂) :
    upperEB (E := E) L₁ ⊆ upperEB L₂ := by
  intro f ⟨hL₁, hf, heb⟩
  refine ⟨lt_of_lt_of_le hL₁ hle, hf, fun x ↦ ?_⟩
  exact (heb x).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- Constructor for `lowerRSI μ ∩ upperEB L` from an explicit nonempty closed convex candidate
minimizer set `K`: if `f` is differentiable, takes constant value `v₀` on `K`, and satisfies both
the `μ`-secant lower bound (`0 < μ`) and `L`-error upper bound (`0 < L`) relative to
`hilbertProjection K hne hcl.isComplete hconv`, then `globalMinSet f = K` and
`f ∈ lowerRSI μ ∩ upperEB L`. -/
theorem mem_lowerRSI_inter_upperEB_of_set {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) {f : E → ℝ} (hf_diff : Differentiable ℝ f) {v₀ : ℝ}
    (hf_const : ∀ z ∈ K, f z = v₀) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hRSI : ∀ x : E,
      μ * ‖x - GameTheory.hilbertProjection K hne hcl.isComplete hconv x‖ ^ 2 ≤
        inner ℝ (gradient f x)
          (x - GameTheory.hilbertProjection K hne hcl.isComplete hconv x))
    (hEB : ∀ x : E,
      ‖gradient f x‖ ≤
        L * ‖x - GameTheory.hilbertProjection K hne hcl.isComplete hconv x‖) :
    globalMinSet f = K ∧ f ∈ lowerRSI μ ∩ upperEB L := by
  have hK : globalMinSet f = K :=
    globalMinSet_eq_of_const_of_inner_gradient_ge hne hcl hconv hf_diff hf_const hμ hRSI
  have hf_mem : f ∈ convexMinClass E := ⟨hf_diff, hK.symm ▸ hne, hK.symm ▸ hconv⟩
  have hproj : ∀ x : E,
      projGlobalMin hf_mem x = GameTheory.hilbertProjection K hne hcl.isComplete hconv x :=
    projGlobalMin_eq_of_globalMinSet_eq hf_mem hne hcl.isComplete hconv hK
  refine ⟨hK, ⟨hμ, hf_mem, fun x ↦ ?_⟩, ⟨hL, hf_mem, fun x ↦ ?_⟩⟩
  · simpa only [hproj x] using hRSI x
  · simpa only [hproj x] using hEB x

/-- Singleton specialization of `Papers.arxiv_2203_00342.mem_lowerRSI_inter_upperEB_of_set`: if
`f` is
differentiable and satisfies `μ * ‖x - xStar‖ ^ 2 ≤ inner ℝ (gradient f x) (x - xStar)` (`0 < μ`)
and `‖gradient f x‖ ≤ L * ‖x - xStar‖` (`0 < L`) for all `x : E`, then
`globalMinSet f = {xStar}` and `f ∈ lowerRSI μ ∩ upperEB L`. -/
theorem mem_lowerRSI_inter_upperEB_of_singleton {xStar : E} {f : E → ℝ}
    (hf_diff : Differentiable ℝ f) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hRSI : ∀ x : E, μ * ‖x - xStar‖ ^ 2 ≤ inner ℝ (gradient f x) (x - xStar))
    (hEB : ∀ x : E, ‖gradient f x‖ ≤ L * ‖x - xStar‖) :
    globalMinSet f = {xStar} ∧ f ∈ lowerRSI μ ∩ upperEB L := by
  refine mem_lowerRSI_inter_upperEB_of_set (Set.singleton_nonempty xStar) isClosed_singleton
    (convex_singleton xStar) hf_diff (v₀ := f xStar)
    (fun z hz ↦ congrArg f (Set.mem_singleton_iff.mp hz)) hμ hL (fun x ↦ ?_) (fun x ↦ ?_)
  · simpa only [hilbertProjection_singleton] using hRSI x
  · simpa only [hilbertProjection_singleton] using hEB x

/-- Parameter compatibility: if `f ∈ lowerRSI μ ∩ upperEB L` is not globally constant
(`globalMinSet f ≠ Set.univ`), then `μ ≤ L`. -/
theorem le_of_mem_lowerRSI_inter_upperEB_of_ne_univ {μ L : ℝ} {f : E → ℝ}
    (hf : f ∈ lowerRSI μ ∩ upperEB L) (hne : globalMinSet f ≠ Set.univ) :
    μ ≤ L := by
  have ⟨x, hx⟩ : ∃ x : E, x ∉ globalMinSet f := by
    by_contra! hall
    exact hne (Set.eq_univ_of_forall hall)
  set p := projGlobalMin (mem_convexMinClass_of_mem_lowerRSI hf.1) x
  have hxp : x ≠ p := fun heq ↦
    hx (heq ▸ projGlobalMin_mem (mem_convexMinClass_of_mem_lowerRSI hf.1) x)
  have hpos : 0 < ‖x - p‖ := norm_sub_pos_iff.mpr hxp
  have hsec : μ * ‖x - p‖ ^ 2 ≤ inner ℝ (gradient f x) (x - p) :=
    mul_norm_sub_projGlobalMin_sq_le_inner_of_mem_lowerRSI hf.1 x
  have heb : ‖gradient f x‖ ≤ L * ‖x - p‖ :=
    norm_gradient_le_mul_norm_sub_projGlobalMin_of_mem_upperEB hf.2 x
  have hchain : μ * ‖x - p‖ ^ 2 ≤ L * ‖x - p‖ ^ 2 := by
    calc μ * ‖x - p‖ ^ 2
        ≤ inner ℝ (gradient f x) (x - p) := hsec
      _ ≤ ‖gradient f x‖ * ‖x - p‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖x - p‖) * ‖x - p‖ := mul_le_mul_of_nonneg_right heb hpos.le
      _ = L * ‖x - p‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right hchain (sq_pos_of_pos hpos)

/-- Degenerate regime `L < μ`: any function `f ∈ lowerRSI μ ∩ upperEB L` with `L < μ` has
`globalMinSet f = Set.univ` and identically zero gradient. -/
theorem globalMinSet_eq_univ_of_mem_lowerRSI_inter_upperEB_of_lt {μ L : ℝ} (hlt : L < μ)
    {f : E → ℝ} (hf : f ∈ lowerRSI μ ∩ upperEB L) :
    globalMinSet f = Set.univ ∧ ∀ x : E, gradient f x = 0 := by
  have huniv : globalMinSet f = Set.univ := by
    by_contra hne
    linarith [le_of_mem_lowerRSI_inter_upperEB_of_ne_univ hf hne]
  refine ⟨huniv, fun x ↦ gradient_eq_zero_of_mem_globalMinSet
    (mem_convexMinClass_of_mem_lowerRSI hf.1).1 ?_⟩
  rw [huniv]
  exact Set.mem_univ x

/-- Every constant function `fun _ : E ↦ c` on a nonempty Hilbert space `E` belongs to
`lowerRSI μ ∩ upperEB L` whenever `0 < μ` and `0 < L`. -/
theorem const_mem_lowerRSI_inter_upperEB [Nonempty E] {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (c : ℝ) :
    (fun _ : E ↦ c) ∈ lowerRSI (E := E) μ ∩ upperEB L := by
  have hf_mem : (fun _ : E ↦ c) ∈ convexMinClass E := by
    refine ⟨differentiable_const c, ?_, ?_⟩
    · rw [globalMinSet_const]
      exact Set.univ_nonempty
    · rw [globalMinSet_const]
      exact convex_univ
  refine ⟨⟨hμ, hf_mem, fun _ ↦ ?_⟩, ⟨hL, hf_mem, fun _ ↦ ?_⟩⟩
  · simp
  · simp [gradient_fun_const]

end RSIAndEB

end Papers.arxiv_2203_00342
