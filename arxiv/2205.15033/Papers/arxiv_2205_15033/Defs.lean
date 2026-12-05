module

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.FirstOrder.ExactLineSearch
public import PaperLib.Optimization.FirstOrder.RestartedFastGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StringAveraging
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Continuous

/-!
# Core Definitions for Convex Functions with a Quadratic Upper Bound

Shared definitions and foundational APIs for the formalization of Baptiste Goujaud, Adrien Taylor,
and Aymeric Dieuleveut, *Optimal first-order methods for convex functions with a quadratic upper
bound* (`arXiv:2205.15033`, math.OC, 2022).

## Main declarations

* `Papers.arxiv_2205_15033.minimizerSet`: the global minimizer set `𝒳_⋆` of a real-valued
  function, with convexity, closedness, and Hilbert metric-projection APIs.
* `Papers.arxiv_2205_15033.IsQuadUpperBounded`: the `L`-`QG⁺` condition
  `f x - f_⋆ ≤ (L / 2) * d(x, 𝒳_⋆) ^ 2`, equivalence with pointwise squared-norm bounds,
  uniqueness of the zero subgradient at minimizers, the fundamental co-coercive subgradient
  inequality, and inclusion of `L`-smooth functions.
* `Papers.arxiv_2205_15033.IsRelUpperBounded`: the `h`-`RG⁺` condition
  `f x - f_⋆ ≤ h (d(x, 𝒳_⋆) ^ 2)`, with characterizations for `h(z) = L z / 2` (`QG⁺(L)`),
  `h(z) = M √z` (`M`-Lipschitz convex functions), and `h(z) = M √z + L z / 2`.
* `Papers.arxiv_2205_15033.IsRelLowerBounded`: the lower growth condition
  `h (d(x, 𝒳_⋆) ^ 2 / κ) ≤ f x - f_⋆` and its equivalence with quadratic growth for linear `h`.
* `Papers.arxiv_2205_15033.linfNorm`, `Papers.arxiv_2205_15033.linfNormSq`: the `ℓ_∞` norm
  and half-squared `ℓ_∞` objective on `EuclideanSpace ℝ (Fin d)` used in lower bounds and exact
  line-search counterexamples.
* `Papers.arxiv_2205_15033.IsSubgradTraj`, `Papers.arxiv_2205_15033.polyakRuppertAvg`,
  `Papers.arxiv_2205_15033.IsHeavyBallQGTraj`, `Papers.arxiv_2205_15033.IsHeavyBallLSTraj`,
  `Papers.arxiv_2205_15033.IsSubgradELSTraj`: trajectory predicates for the paper's first-order
  algorithms.

## Source correspondence

From `core.tex` and `appendix.tex` (`arXiv:2205.15033`):

* Section `\label{sec:introduction}` (Definition 1.1, `core.tex:48-52`): `IsQuadUpperBounded`,
  `isQuadUpperBounded_of_hasLipschitzGrad`, `IsQuadUpperBounded.hilbertSubdiff_eq_singleton_zero`.
* Algorithm `\label{alg:subgrad}` (`core.tex:148-156`): `IsSubgradTraj`, `polyakRuppertAvg`.
* Algorithm `\label{alg:ogm}` (`core.tex:251-259`): `IsHeavyBallQGTraj`.
* Algorithm `\label{alg:ogm_ls}` (`core.tex:274-289`): `IsHeavyBallLSTraj`.
* Definition `\label{def:h_rg}` & Remark `\label{rem:h_linear}` (`core.tex:482-496`):
  `IsRelUpperBounded`, `isRelUpperBounded_linear_iff_isQuadUpperBounded`,
  `isRelUpperBounded_sqrt_iff_lipschitzWith`, `isRelUpperBounded_sqrt_add_linear`.
* Algorithm `\label{alg:subgrad_els}` (`appendix.tex:408-418`): `IsSubgradELSTraj`.
* Assumption `\label{assump:h_kappa}` & Remark (`appendix.tex:541-548`): `IsRelLowerBounded`,
  `isRelLowerBounded_linear_iff_hasQuadraticGrowthOn`.
-/

public section

open Filter Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_15033

/-! ### Global minimizer set -/

section MinimizerSet

variable {E : Type*}

/-- The set of global minimizers `𝒳_⋆ = {x | ∀ y, f x ≤ f y}` of a real-valued function `f`. -/
def minimizerSet (f : E → ℝ) : Set E :=
  {x | IsMinOn f Set.univ x}

/-- Definitional unfolding of `minimizerSet`. -/
theorem minimizerSet_def (f : E → ℝ) : minimizerSet f = {x | IsMinOn f Set.univ x} := by
  rfl

/-- Characterization of membership in `minimizerSet f`. -/
@[simp]
theorem mem_minimizerSet_iff {f : E → ℝ} {x : E} : x ∈ minimizerSet f ↔ ∀ y, f x ≤ f y := by
  simp [minimizerSet_def, IsMinOn, IsMinFilter]

/-- Every global minimizer satisfies `f xStar ≤ f y` for all `y`. -/
theorem le_of_mem_minimizerSet {f : E → ℝ} {xStar : E} (hx : xStar ∈ minimizerSet f) (y : E) :
    f xStar ≤ f y :=
  mem_minimizerSet_iff.mp hx y

/-- All global minimizers of `f` attain the same value. -/
theorem eq_of_mem_minimizerSet {f : E → ℝ} {x₁ x₂ : E} (h₁ : x₁ ∈ minimizerSet f)
    (h₂ : x₂ ∈ minimizerSet f) : f x₁ = f x₂ :=
  le_antisymm (le_of_mem_minimizerSet h₁ x₂) (le_of_mem_minimizerSet h₂ x₁)

/-- Adding a constant does not change the global minimizer set. -/
@[simp]
theorem minimizerSet_add_const (f : E → ℝ) (c : ℝ) :
    minimizerSet (fun x ↦ f x + c) = minimizerSet f := by
  ext x
  simp [mem_minimizerSet_iff]

/-- Scaling by a strictly positive constant preserves the global minimizer set. -/
theorem minimizerSet_const_mul {f : E → ℝ} {c : ℝ} (hc : 0 < c) :
    minimizerSet (fun x ↦ c * f x) = minimizerSet f := by
  ext x
  simp only [mem_minimizerSet_iff]
  exact ⟨fun h y ↦ le_of_mul_le_mul_left (h y) hc, fun h y ↦ mul_le_mul_of_nonneg_left (h y) hc.le⟩

end MinimizerSet

section MinimizerSetGeometry

/-- The global minimizer set of a convex function is convex. -/
theorem convex_minimizerSet {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : Convex ℝ (minimizerSet f) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_minimizerSet_iff] at hx₁ hx₂ ⊢
  intro y
  have hconv := hf.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hconv
  calc f (a • x₁ + b • x₂)
      ≤ a * f x₁ + b * f x₂ := hconv
    _ ≤ a * f y + b * f y :=
        add_le_add (mul_le_mul_of_nonneg_left (hx₁ y) ha) (mul_le_mul_of_nonneg_left (hx₂ y) hb)
    _ = (a + b) * f y := by ring
    _ = f y := by rw [hab, one_mul]

/-- The global minimizer set of a continuous function is closed. -/
theorem isClosed_minimizerSet {E : Type*} [TopologicalSpace E] {f : E → ℝ} (hf : Continuous f) :
    IsClosed (minimizerSet f) := by
  have heq : minimizerSet f = ⋂ y : E, {x : E | f x ≤ f y} := by
    ext x
    simp [mem_minimizerSet_iff]
  rw [heq]
  exact isClosed_iInter fun y ↦ isClosed_le hf continuous_const

/-- On an inner product space, `x ∈ minimizerSet f` if and only if `0 ∈ ∂f(x)`. -/
theorem mem_minimizerSet_iff_zero_mem_hilbertSubdiff {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {x : E} :
    x ∈ minimizerSet f ↔ (0 : E) ∈ Optimization.hilbertSubdiff f x := by
  rw [mem_minimizerSet_iff, Optimization.zero_mem_hilbertSubdiff_iff]

/-- In a Hilbert space, the distance to the minimizer set of a continuous convex function with
nonempty minimizers equals the residual to `Metric.nearestPointProj (minimizerSet f) x`. -/
theorem infDist_minimizerSet_eq_norm_sub_metricProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hne : (minimizerSet f).Nonempty) (x : H) :
    Metric.infDist x (minimizerSet f) = ‖x - Metric.nearestPointProj (minimizerSet f) x‖ :=
  (Metric.norm_sub_nearestPointProj_eq_infDist hne (isClosed_minimizerSet hf_cont)
    (convex_minimizerSet hf_conv) x).symm

end MinimizerSetGeometry

/-! ### Quadratic upper bound (`L`-`QG⁺`) -/

section QuadUpperBoundedBasic

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A real-valued function `f : E → ℝ` is `L`-quadratically upper bounded (`L`-`QG⁺`) if `0 ≤ L`,
its global minimizer set `𝒳_⋆` is nonempty, and `f x - f_⋆ ≤ (L / 2) * d(x, 𝒳_⋆) ^ 2` for every
`x : E`. -/
def IsQuadUpperBounded (L : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ L ∧ (minimizerSet f).Nonempty ∧
    ∀ x, ∀ xStar ∈ minimizerSet f,
      f x - f xStar ≤ (L / 2) * (Metric.infDist x (minimizerSet f)) ^ 2

/-- Definitional unfolding of `IsQuadUpperBounded`. -/
theorem isQuadUpperBounded_def (L : ℝ) (f : E → ℝ) :
    IsQuadUpperBounded L f =
      (0 ≤ L ∧ (minimizerSet f).Nonempty ∧
        ∀ x, ∀ xStar ∈ minimizerSet f,
          f x - f xStar ≤ (L / 2) * (Metric.infDist x (minimizerSet f)) ^ 2) := by
  rfl

/-- Unfolding equivalence for `IsQuadUpperBounded`. -/
@[simp]
theorem isQuadUpperBounded_iff {L : ℝ} {f : E → ℝ} :
    IsQuadUpperBounded L f ↔
      0 ≤ L ∧ (minimizerSet f).Nonempty ∧
        ∀ x, ∀ xStar ∈ minimizerSet f,
          f x - f xStar ≤ (L / 2) * (Metric.infDist x (minimizerSet f)) ^ 2 := by
  rfl

/-- The parameter `L` of an `L`-`QG⁺` function is nonnegative. -/
theorem IsQuadUpperBounded.nonneg {L : ℝ} {f : E → ℝ} (h : IsQuadUpperBounded L f) : 0 ≤ L :=
  h.1

/-- An `L`-`QG⁺` function has a nonempty global minimizer set. -/
theorem IsQuadUpperBounded.nonempty_minimizerSet {L : ℝ} {f : E → ℝ}
    (h : IsQuadUpperBounded L f) : (minimizerSet f).Nonempty :=
  h.2.1

/-- Pointwise quadratic upper bound in terms of `Metric.infDist`. -/
theorem IsQuadUpperBounded.sub_le_infDist_sq {L : ℝ} {f : E → ℝ} (h : IsQuadUpperBounded L f)
    (x : E) {xStar : E} (hxStar : xStar ∈ minimizerSet f) :
    f x - f xStar ≤ (L / 2) * (Metric.infDist x (minimizerSet f)) ^ 2 :=
  h.2.2 x xStar hxStar

/-- Pointwise quadratic upper bound in terms of the norm distance to any global minimizer. -/
theorem IsQuadUpperBounded.sub_le_norm_sq {L : ℝ} {f : E → ℝ} (h : IsQuadUpperBounded L f)
    (x : E) {xStar : E} (hxStar : xStar ∈ minimizerSet f) :
    f x - f xStar ≤ (L / 2) * ‖x - xStar‖ ^ 2 := by
  have hd : Metric.infDist x (minimizerSet f) ≤ ‖x - xStar‖ := by
    simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x) hxStar
  have hsq : (Metric.infDist x (minimizerSet f)) ^ 2 ≤ ‖x - xStar‖ ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg hd 2
  have hL2 : 0 ≤ L / 2 := by linarith [h.nonneg]
  exact (h.sub_le_infDist_sq x hxStar).trans (mul_le_mul_of_nonneg_left hsq hL2)

/-- Monotonicity of `IsQuadUpperBounded` in the constant `L`. -/
theorem IsQuadUpperBounded.mono {L L' : ℝ} {f : E → ℝ} (h : IsQuadUpperBounded L f)
    (hLL' : L ≤ L') : IsQuadUpperBounded L' f := by
  refine ⟨h.nonneg.trans hLL', h.nonempty_minimizerSet, fun x xStar hxStar ↦ ?_⟩
  exact (h.sub_le_infDist_sq x hxStar).trans (by gcongr)

/-- Equivalent characterization of `IsQuadUpperBounded L f` using `‖x - xStar‖ ^ 2` for every
minimizer `xStar ∈ minimizerSet f`. -/
theorem isQuadUpperBounded_iff_forall_norm_sq {L : ℝ} {f : E → ℝ} :
    IsQuadUpperBounded L f ↔
      0 ≤ L ∧ (minimizerSet f).Nonempty ∧
        ∀ x, ∀ xStar ∈ minimizerSet f, f x - f xStar ≤ (L / 2) * ‖x - xStar‖ ^ 2 := by
  refine ⟨fun h ↦ ⟨h.nonneg, h.nonempty_minimizerSet, fun x xStar hxStar ↦
    h.sub_le_norm_sq x hxStar⟩, ?_⟩
  rintro ⟨hL, hne, hbound⟩
  refine ⟨hL, hne, fun x xStar hxStar ↦ ?_⟩
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simpa using hbound x xStar hxStar
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set d : ℝ := Metric.infDist x (minimizerSet f)
    have hd_nn : 0 ≤ d := Metric.infDist_nonneg
    set δ : ℝ := min 1 (ε / (L * (d + 1)))
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
    obtain ⟨z, hz, hxz⟩ := (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right d hδ_pos)
    rw [dist_eq_norm] at hxz
    have hfz : f x - f z ≤ (L / 2) * ‖x - z‖ ^ 2 := hbound x z hz
    have hfx_eq : f z = f xStar := eq_of_mem_minimizerSet hz hxStar
    rw [hfx_eq] at hfz
    have hsq : ‖x - z‖ ^ 2 < (d + δ) ^ 2 :=
      pow_lt_pow_left₀ hxz (norm_nonneg _) two_ne_zero
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le2 : δ ≤ ε / (L * (d + 1)) := min_le_right _ _
    have hprod : L * (d + 1) * δ ≤ ε := by
      have hpos : 0 < L * (d + 1) := by positivity
      exact (le_div_iff₀' hpos).mp hδ_le2
    have hδ_sq : δ ^ 2 ≤ δ := by nlinarith [hδ_pos.le, hδ_le1]
    have hdiff : (L / 2) * (d + δ) ^ 2 - (L / 2) * d ^ 2 ≤ ε := by
      have h1 : (L / 2) * (d + δ) ^ 2 - (L / 2) * d ^ 2 = L * d * δ + (L / 2) * δ ^ 2 := by ring
      rw [h1]
      have h2 : (L / 2) * δ ^ 2 ≤ L * δ := by nlinarith [hδ_sq, hδ_pos.le, hL_pos.le]
      nlinarith
    have hlt : (L / 2) * ‖x - z‖ ^ 2 < (L / 2) * (d + δ) ^ 2 :=
      mul_lt_mul_of_pos_left hsq (by positivity)
    linarith

end QuadUpperBoundedBasic

section QuadUpperBoundedInner

/-- Every `L`-smooth function (`TauCeti.HasLipschitzGrad L f g`) with `0 ≤ L` and a nonempty
minimizer set belongs to `QG⁺(L)` (`core.tex:55`). -/
theorem isQuadUpperBounded_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E} (hL : 0 ≤ L)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hne : (minimizerSet f).Nonempty) :
    IsQuadUpperBounded L f :=
  isQuadUpperBounded_iff_forall_norm_sq.mpr ⟨hL, hne, fun x _ hxStar ↦
    hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hxStar x⟩

/-- If `f` is `L`-`QG⁺`, then at every global minimizer `xStar ∈ minimizerSet f` the subdifferential
is the singleton `{0}` (`core.tex:131`). -/
theorem IsQuadUpperBounded.hilbertSubdiff_eq_singleton_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L : ℝ} {f : H → ℝ} (hf : IsQuadUpperBounded L f) {xStar : H}
    (hxStar : xStar ∈ minimizerSet f) : Optimization.hilbertSubdiff f xStar = {0} := by
  ext g
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hg
    by_contra hg0
    have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    have hsub : ∀ t : ℝ, 0 < t → t * ‖g‖ ^ 2 ≤ (L / 2) * t ^ 2 * ‖g‖ ^ 2 := fun t ht ↦ by
      have h1 := (Optimization.mem_hilbertSubdiff_iff.mp hg) (xStar + t • g)
      have h2 := hf.sub_le_norm_sq (xStar + t • g) hxStar
      rw [add_sub_cancel_left] at h1 h2
      rw [inner_smul_right, real_inner_self_eq_norm_sq] at h1
      rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at h2
      linarith
    have hdiv : ∀ t : ℝ, 0 < t → 1 ≤ (L / 2) * t := fun t ht ↦ by
      have h := hsub t ht
      have hpos : 0 < t * ‖g‖ ^ 2 := by positivity
      have h' : 1 * (t * ‖g‖ ^ 2) ≤ (L / 2 * t) * (t * ‖g‖ ^ 2) := by linarith
      exact le_of_mul_le_mul_right h' hpos
    have hLpos : 0 < L / 2 + 1 := by linarith [hf.nonneg]
    have hbad := hdiv (1 / (L / 2 + 1)) (by positivity)
    have hlt : (L / 2) * (1 / (L / 2 + 1)) < 1 := by
      rw [mul_one_div, div_lt_one hLpos]
      linarith
    linarith
  · rintro rfl
    exact mem_minimizerSet_iff_zero_mem_hilbertSubdiff.mp hxStar

/-- Fundamental `QG⁺` subgradient inequality (`eq:interp_convexity_qg`): for any `L > 0`,
`L`-`QG⁺` function `f`, global minimizer `xStar ∈ minimizerSet f`, point `x`, and subgradient
`g ∈ ∂f(x)`, `f x + ⟪g, xStar - x⟫ + (1 / (2 * L)) * ‖g‖ ^ 2 ≤ f xStar`. -/
theorem IsQuadUpperBounded.subgrad_ineq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} (hL : 0 < L)
    (hf : IsQuadUpperBounded L f) {xStar x g : E} (hxStar : xStar ∈ minimizerSet f)
    (hg : g ∈ Optimization.hilbertSubdiff f x) :
    f x + ⟪g, xStar - x⟫ + (1 / (2 * L)) * ‖g‖ ^ 2 ≤ f xStar := by
  let z : E := xStar + (1 / L) • g
  have h1 : f x + ⟪g, z - x⟫ ≤ f z := Optimization.mem_hilbertSubdiff_iff.mp hg z
  have h2 : f z - f xStar ≤ (L / 2) * ‖z - xStar‖ ^ 2 := hf.sub_le_norm_sq z hxStar
  have hz1 : z - x = (xStar - x) + (1 / L) • g := by
    simp only [z]
    abel
  have hz2 : z - xStar = (1 / L) • g := by
    simp only [z, add_sub_cancel_left]
  rw [hz1, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
  rw [hz2, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at h2
  have hLne : L ≠ 0 := hL.ne'
  have halg : (L / 2) * ((1 / L) ^ 2 * ‖g‖ ^ 2) = (1 / (2 * L)) * ‖g‖ ^ 2 := by
    field_simp [hLne]
  have halg2 : (1 / L) * ‖g‖ ^ 2 - (1 / (2 * L)) * ‖g‖ ^ 2 = (1 / (2 * L)) * ‖g‖ ^ 2 := by
    field_simp [hLne]
    ring
  linarith

end QuadUpperBoundedInner

/-! ### Relative upper bound (`h`-`RG⁺`) and lower growth assumption -/

section RelGrowthBasic

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A function `f : E → ℝ` is `h`-relatively upper bounded (`h`-`RG⁺`, Definition 3.1) if its
global minimizer set `𝒳_⋆` is nonempty and `f x - f_⋆ ≤ h (d(x, 𝒳_⋆) ^ 2)` for all `x : E`. -/
def IsRelUpperBounded (h : ℝ → ℝ) (f : E → ℝ) : Prop :=
  (minimizerSet f).Nonempty ∧
    ∀ x, ∀ xStar ∈ minimizerSet f, f x - f xStar ≤ h ((Metric.infDist x (minimizerSet f)) ^ 2)

/-- Definitional unfolding of `IsRelUpperBounded`. -/
theorem isRelUpperBounded_def (h : ℝ → ℝ) (f : E → ℝ) :
    IsRelUpperBounded h f =
      ((minimizerSet f).Nonempty ∧
        ∀ x, ∀ xStar ∈ minimizerSet f,
          f x - f xStar ≤ h ((Metric.infDist x (minimizerSet f)) ^ 2)) := by
  rfl

/-- Unfolding equivalence for `IsRelUpperBounded`. -/
@[simp]
theorem isRelUpperBounded_iff {h : ℝ → ℝ} {f : E → ℝ} :
    IsRelUpperBounded h f ↔
      (minimizerSet f).Nonempty ∧
        ∀ x, ∀ xStar ∈ minimizerSet f,
          f x - f xStar ≤ h ((Metric.infDist x (minimizerSet f)) ^ 2) := by
  rfl

/-- An `h`-`RG⁺` function has a nonempty global minimizer set. -/
theorem IsRelUpperBounded.nonempty_minimizerSet {h : ℝ → ℝ} {f : E → ℝ}
    (hf : IsRelUpperBounded h f) : (minimizerSet f).Nonempty :=
  hf.1

/-- Pointwise `h`-`RG⁺` inequality. -/
theorem IsRelUpperBounded.sub_le {h : ℝ → ℝ} {f : E → ℝ} (hf : IsRelUpperBounded h f) (x : E)
    {xStar : E} (hxStar : xStar ∈ minimizerSet f) :
    f x - f xStar ≤ h ((Metric.infDist x (minimizerSet f)) ^ 2) :=
  hf.2 x xStar hxStar

/-- Remark 3.2(1) (`rem:h_linear`): for `0 ≤ L`, `RG⁺(z ↦ L z / 2)` coincides with `QG⁺(L)`. -/
theorem isRelUpperBounded_linear_iff_isQuadUpperBounded {L : ℝ} (hL : 0 ≤ L) (f : E → ℝ) :
    IsRelUpperBounded (fun z ↦ L * z / 2) f ↔ IsQuadUpperBounded L f := by
  simp only [isRelUpperBounded_iff, isQuadUpperBounded_iff, hL, true_and]
  constructor <;> rintro ⟨hne, h⟩ <;> refine ⟨hne, fun x xStar hxStar ↦ ?_⟩ <;>
    simpa [mul_div_assoc, div_mul_eq_mul_div] using h x xStar hxStar

/-- Remark 3.2(3) (`rem:h_linear`): the sum of an `M`-Lipschitz function and an `L`-`QG⁺`
function sharing a common minimizer belongs to `RG⁺(z ↦ M √z + L z / 2)`. -/
theorem isRelUpperBounded_sqrt_add_linear {M : ℝ≥0} {L : ℝ} {f₁ f₂ : E → ℝ}
    (hf₁ : LipschitzWith M f₁) (hf₂ : IsQuadUpperBounded L f₂)
    (hcommon : (minimizerSet f₁ ∩ minimizerSet f₂).Nonempty) :
    IsRelUpperBounded (fun z ↦ (M : ℝ) * Real.sqrt z + L * z / 2) (fun x ↦ f₁ x + f₂ x) := by
  have hM : 0 ≤ (M : ℝ) := M.coe_nonneg
  have hsub_min : minimizerSet f₁ ∩ minimizerSet f₂ ⊆ minimizerSet (fun x ↦ f₁ x + f₂ x) := by
    intro x ⟨hx₁, hx₂⟩
    rw [mem_minimizerSet_iff] at hx₁ hx₂ ⊢
    intro y
    linarith [hx₁ y, hx₂ y]
  obtain ⟨z₀, hz₀⟩ := hcommon
  refine ⟨⟨z₀, hsub_min hz₀⟩, fun x xStar hxStar ↦ ?_⟩
  have hxStar_eq : f₁ xStar + f₂ xStar = f₁ z₀ + f₂ z₀ :=
    eq_of_mem_minimizerSet hxStar (hsub_min hz₀)
  have hmin_eq : ∀ z ∈ minimizerSet (fun x ↦ f₁ x + f₂ x),
      z ∈ minimizerSet f₁ ∧ z ∈ minimizerSet f₂ := fun z hz ↦ by
    have h1 : f₁ z₀ ≤ f₁ z := le_of_mem_minimizerSet hz₀.1 z
    have h2 : f₂ z₀ ≤ f₂ z := le_of_mem_minimizerSet hz₀.2 z
    have hsum : f₁ z + f₂ z = f₁ z₀ + f₂ z₀ := eq_of_mem_minimizerSet hz (hsub_min hz₀)
    have he1 : f₁ z = f₁ z₀ := by linarith
    have he2 : f₂ z = f₂ z₀ := by linarith
    refine ⟨mem_minimizerSet_iff.mpr fun y ↦ ?_, mem_minimizerSet_iff.mpr fun y ↦ ?_⟩
    · linarith [le_of_mem_minimizerSet hz₀.1 y]
    · linarith [le_of_mem_minimizerSet hz₀.2 y]
  have hset_eq : minimizerSet (fun x ↦ f₁ x + f₂ x) = minimizerSet f₁ ∩ minimizerSet f₂ :=
    Set.Subset.antisymm (fun z hz ↦ hmin_eq z hz) hsub_min
  have h1 : f₁ x - f₁ z₀ ≤ (M : ℝ) * Metric.infDist x (minimizerSet (fun x ↦ f₁ x + f₂ x)) := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set d := Metric.infDist x (minimizerSet (fun x ↦ f₁ x + f₂ x))
    have hδ : 0 < ε / ((M : ℝ) + 1) := by positivity
    obtain ⟨w, hw, hxw⟩ :=
      (Metric.infDist_lt_iff ⟨z₀, hsub_min hz₀⟩).mp (lt_add_of_pos_right d hδ)
    have hw1 : w ∈ minimizerSet f₁ := (hmin_eq w hw).1
    have hfw1 : f₁ w = f₁ z₀ := eq_of_mem_minimizerSet hw1 hz₀.1
    have hlip : f₁ x - f₁ z₀ ≤ (M : ℝ) * dist x w := by
      have h' : |f₁ x - f₁ w| ≤ (M : ℝ) * dist x w := by
        simpa [Real.dist_eq] using hf₁.dist_le_mul x w
      rw [hfw1] at h'
      exact (le_abs_self _).trans h'
    have hM_mul : (M : ℝ) * dist x w ≤ (M : ℝ) * (d + ε / ((M : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hxw.le hM
    have hM_eps : (M : ℝ) * (ε / ((M : ℝ) + 1)) < ε := by
      have hlt : (M : ℝ) / ((M : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have heq : (M : ℝ) * (ε / ((M : ℝ) + 1)) = ((M : ℝ) / ((M : ℝ) + 1)) * ε := by ring
      rw [heq]
      nlinarith
    linarith
  have h2 : f₂ x - f₂ z₀ ≤
      (L / 2) * (Metric.infDist x (minimizerSet (fun x ↦ f₁ x + f₂ x))) ^ 2 := by
    have hd_mono : Metric.infDist x (minimizerSet f₂) ≤
        Metric.infDist x (minimizerSet (fun x ↦ f₁ x + f₂ x)) := by
      rw [hset_eq]
      exact Metric.infDist_le_infDist_of_subset Set.inter_subset_right ⟨z₀, hz₀⟩
    have hsq := pow_le_pow_left₀ Metric.infDist_nonneg hd_mono 2
    have hL2 : 0 ≤ L / 2 := by linarith [hf₂.nonneg]
    exact (hf₂.sub_le_infDist_sq x hz₀.2).trans (mul_le_mul_of_nonneg_left hsq hL2)
  dsimp only
  rw [hxStar_eq, Real.sqrt_sq Metric.infDist_nonneg]
  linarith

/-- Lower relative growth condition (Assumption G.1, `assump:h_kappa`): `1 ≤ κ`, `𝒳_⋆` is
nonempty, and `h (d(x, 𝒳_⋆) ^ 2 / κ) ≤ f x - f_⋆` for all `x : E`. -/
def IsRelLowerBounded (h : ℝ → ℝ) (κ : ℝ) (f : E → ℝ) : Prop :=
  1 ≤ κ ∧ (minimizerSet f).Nonempty ∧
    ∀ x, ∀ xStar ∈ minimizerSet f,
      h ((Metric.infDist x (minimizerSet f)) ^ 2 / κ) ≤ f x - f xStar

/-- Definitional unfolding of `IsRelLowerBounded`. -/
theorem isRelLowerBounded_def (h : ℝ → ℝ) (κ : ℝ) (f : E → ℝ) :
    IsRelLowerBounded h κ f =
      (1 ≤ κ ∧ (minimizerSet f).Nonempty ∧
        ∀ x, ∀ xStar ∈ minimizerSet f,
          h ((Metric.infDist x (minimizerSet f)) ^ 2 / κ) ≤ f x - f xStar) := by
  rfl

/-- Unfolding equivalence for `IsRelLowerBounded`. -/
@[simp]
theorem isRelLowerBounded_iff {h : ℝ → ℝ} {κ : ℝ} {f : E → ℝ} :
    IsRelLowerBounded h κ f ↔
      1 ≤ κ ∧ (minimizerSet f).Nonempty ∧
        ∀ x, ∀ xStar ∈ minimizerSet f,
          h ((Metric.infDist x (minimizerSet f)) ^ 2 / κ) ≤ f x - f xStar := by
  rfl

/-- The condition number `κ` in `IsRelLowerBounded h κ f` satisfies `1 ≤ κ`. -/
theorem IsRelLowerBounded.one_le {h : ℝ → ℝ} {κ : ℝ} {f : E → ℝ} (hf : IsRelLowerBounded h κ f) :
    1 ≤ κ :=
  hf.1

/-- A function satisfying `IsRelLowerBounded` has a nonempty global minimizer set. -/
theorem IsRelLowerBounded.nonempty_minimizerSet {h : ℝ → ℝ} {κ : ℝ} {f : E → ℝ}
    (hf : IsRelLowerBounded h κ f) : (minimizerSet f).Nonempty :=
  hf.2.1

/-- Pointwise lower growth inequality from `IsRelLowerBounded`. -/
theorem IsRelLowerBounded.le_sub {h : ℝ → ℝ} {κ : ℝ} {f : E → ℝ} (hf : IsRelLowerBounded h κ f)
    (x : E) {xStar : E} (hxStar : xStar ∈ minimizerSet f) :
    h ((Metric.infDist x (minimizerSet f)) ^ 2 / κ) ≤ f x - f xStar :=
  hf.2.2 x xStar hxStar

end RelGrowthBasic

section RelGrowthNormed

/-- Remark 3.2(2) (`rem:h_linear`): for a convex function `f` with nonempty minimizers and
`M : ℝ≥0`, `f` is `(z ↦ M √z)`-`RG⁺` if and only if `f` is `M`-Lipschitz continuous. -/
theorem isRelUpperBounded_sqrt_iff_lipschitzWith {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {M : ℝ≥0} {f : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hne : (minimizerSet f).Nonempty) :
    IsRelUpperBounded (fun z ↦ (M : ℝ) * Real.sqrt z) f ↔ LipschitzWith M f := by
  have hM : 0 ≤ (M : ℝ) := M.coe_nonneg
  constructor
  · intro hrg
    obtain ⟨xStar, hxStar⟩ := hne
    have hstep : ∀ x y : E, f y - f x ≤ (M : ℝ) * ‖y - x‖ := fun x y ↦ by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hpos_num : 0 < (M : ℝ) * ‖x - xStar‖ + 1 := by positivity
      set t : ℝ := max 2 (((M : ℝ) * ‖x - xStar‖ + 1) / ε)
      have ht_ge2 : 2 ≤ t := le_max_left _ _
      have ht_pos : 0 < t := by linarith
      have ht_gt1 : 1 < t := by linarith
      let z : E := x + t • (y - x)
      have hy_eq : y = (1 - 1 / t) • x + (1 / t) • z := by
        simp only [z, smul_add, smul_smul]
        have h1 : 1 / t * t = 1 := one_div_mul_cancel ht_pos.ne'
        rw [h1, one_smul, sub_smul, one_smul]
        abel
      have ha : 0 ≤ 1 - 1 / t := by
        have : 1 / t ≤ 1 := (div_le_one ht_pos).mpr ht_gt1.le
        linarith
      have hb : 0 ≤ 1 / t := by positivity
      have hab : (1 - 1 / t) + 1 / t = 1 := by ring
      have hconv := hf_conv.2 (mem_univ x) (mem_univ z) ha hb hab
      rw [← hy_eq] at hconv
      simp only [smul_eq_mul] at hconv
      have hfz : f z - f xStar ≤ (M : ℝ) * ‖z - xStar‖ := by
        have h1 := hrg.sub_le z hxStar
        rw [Real.sqrt_sq Metric.infDist_nonneg] at h1
        have h2 : Metric.infDist z (minimizerSet f) ≤ ‖z - xStar‖ := by
          simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := z) hxStar
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hM)
      have hzx : ‖z - xStar‖ ≤ ‖x - xStar‖ + t * ‖y - x‖ := by
        have hsplit : z - xStar = (x - xStar) + t • (y - x) := by
          simp only [z]
          abel
        rw [hsplit]
        calc ‖(x - xStar) + t • (y - x)‖
            ≤ ‖x - xStar‖ + ‖t • (y - x)‖ := norm_add_le _ _
          _ = ‖x - xStar‖ + t * ‖y - x‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hfx_ge : f xStar ≤ f x := le_of_mem_minimizerSet hxStar x
      have hfy_sub : f y - f x ≤ (f z - f x) / t := by
        have hmul : t * (f y - f x) ≤ f z - f x := by
          have h' : f y - f x ≤ (1 / t) * (f z - f x) := by linarith
          have h'' := mul_le_mul_of_nonneg_left h' ht_pos.le
          have hc : t * ((1 / t) * (f z - f x)) = f z - f x := by
            field_simp [ht_pos.ne']
          linarith
        exact (le_div_iff₀ ht_pos).mpr (by linarith)
      have hdiv_le : (f z - f x) / t ≤ (M : ℝ) * ‖x - xStar‖ / t + (M : ℝ) * ‖y - x‖ := by
        have hnum : f z - f x ≤ (M : ℝ) * ‖x - xStar‖ + t * ((M : ℝ) * ‖y - x‖) := by
          have hmul_z := mul_le_mul_of_nonneg_left hzx hM
          nlinarith
        have hdiv := div_le_div_of_nonneg_right hnum ht_pos.le
        have hsplit_div : ((M : ℝ) * ‖x - xStar‖ + t * ((M : ℝ) * ‖y - x‖)) / t =
            (M : ℝ) * ‖x - xStar‖ / t + (M : ℝ) * ‖y - x‖ := by
          field_simp [ht_pos.ne']
        linarith
      have hsmall : (M : ℝ) * ‖x - xStar‖ / t < ε := by
        have ht_ge : ((M : ℝ) * ‖x - xStar‖ + 1) / ε ≤ t := le_max_right _ _
        have h1 : (M : ℝ) * ‖x - xStar‖ + 1 ≤ t * ε := (div_le_iff₀ hε).mp ht_ge
        exact (div_lt_iff₀ ht_pos).mpr (by linarith)
      linarith
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
    exact ⟨hstep y x, by simpa only [norm_sub_rev] using hstep x y⟩
  · intro hlip
    refine ⟨hne, fun x xStar hxStar ↦ ?_⟩
    dsimp only
    rw [Real.sqrt_sq Metric.infDist_nonneg]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set d : ℝ := Metric.infDist x (minimizerSet f)
    have hδ_pos : 0 < ε / ((M : ℝ) + 1) := by positivity
    obtain ⟨z, hz, hxz⟩ := (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right d hδ_pos)
    have hfz : f z = f xStar := eq_of_mem_minimizerSet hz hxStar
    have hsub : f x - f xStar ≤ (M : ℝ) * dist x z := by
      have hdist : |f x - f z| ≤ (M : ℝ) * dist x z := by
        simpa [Real.dist_eq] using hlip.dist_le_mul x z
      rw [hfz] at hdist
      exact (le_abs_self _).trans hdist
    have hM_mul : (M : ℝ) * dist x z ≤ (M : ℝ) * (d + ε / ((M : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hxz.le hM
    have hM_eps : (M : ℝ) * (ε / ((M : ℝ) + 1)) < ε := by
      have h1 : (M : ℝ) < (M : ℝ) + 1 := by linarith
      have h2 : (M : ℝ) * (ε / ((M : ℝ) + 1)) = ((M : ℝ) / ((M : ℝ) + 1)) * ε := by ring
      rw [h2]
      have h3 : (M : ℝ) / ((M : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr h1
      nlinarith
    linarith

/-- Remark G.2 (`appendix.tex:546-548`): on a Hilbert space, for continuous convex `f` with
nonempty minimizers, `0 < L`, and `1 ≤ κ`, Assumption G.1 with `h z = L * z / 2` is equivalent to
`(L / κ)`-quadratic growth `Optimization.HasQuadraticGrowthOn f Set.univ (L / κ)`. -/
theorem isRelLowerBounded_linear_iff_hasQuadraticGrowthOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L κ : ℝ} (hL : 0 < L) (hκ : 1 ≤ κ) {f : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) (hne : (minimizerSet f).Nonempty) :
    IsRelLowerBounded (fun z ↦ L * z / 2) κ f ↔
      Optimization.HasQuadraticGrowthOn f Set.univ (L / κ) := by
  have hκ_pos : 0 < κ := by linarith
  have hμ_pos : 0 < L / κ := div_pos hL hκ_pos
  constructor
  · intro hlb
    refine Optimization.hasQuadraticGrowthOn_iff.mpr
      ⟨hμ_pos, convex_univ, isClosed_univ, fun x _ ↦ ?_⟩
    set p := Metric.nearestPointProj (minimizerSet f) x
    have hp_mem : p ∈ minimizerSet f :=
      Metric.nearestPointProj_mem_of_isClosed_convex hne (isClosed_minimizerSet hf_cont)
        (convex_minimizerSet hf_conv) x
    refine ⟨p, mem_univ p, fun y _ ↦ le_of_mem_minimizerSet hp_mem y, ?_⟩
    have hproj := infDist_minimizerSet_eq_norm_sub_metricProj hf_conv hf_cont hne x
    have hbound := hlb.le_sub x hp_mem
    rw [hproj] at hbound
    have halg : L / κ / 2 * ‖x - p‖ ^ 2 = L * (‖x - p‖ ^ 2 / κ) / 2 := by ring
    linarith
  · intro hqg
    refine isRelLowerBounded_iff.mpr ⟨hκ, hne, fun x xStar hxStar ↦ ?_⟩
    obtain ⟨xBar, _, hmin, hgrowth⟩ := hqg.exists_isMinOn (mem_univ x)
    have hxBar : xBar ∈ minimizerSet f := mem_minimizerSet_iff.mpr fun y ↦ hmin y (mem_univ y)
    have hfx : f xBar = f xStar := eq_of_mem_minimizerSet hxBar hxStar
    rw [hfx] at hgrowth
    have hd : Metric.infDist x (minimizerSet f) ≤ ‖x - xBar‖ := by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x) hxBar
    have hsq : (Metric.infDist x (minimizerSet f)) ^ 2 ≤ ‖x - xBar‖ ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg hd 2
    have hle : L * ((Metric.infDist x (minimizerSet f)) ^ 2 / κ) / 2 ≤
        L / κ / 2 * ‖x - xBar‖ ^ 2 := by
      have halg : L * ((Metric.infDist x (minimizerSet f)) ^ 2 / κ) / 2 =
          L / κ / 2 * (Metric.infDist x (minimizerSet f)) ^ 2 := by ring
      rw [halg]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    exact hle.trans hgrowth

end RelGrowthNormed

/-! ### The `ℓ_∞` norm and half-squared `ℓ_∞` objective on `EuclideanSpace ℝ (Fin d)` -/

section LinfObjective

/-- The `ℓ_∞` norm `max_i |x_i|` on `EuclideanSpace ℝ (Fin d)` (equal to `0` when `d = 0`). -/
noncomputable def linfNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((Finset.univ.sup fun i : Fin d ↦ ‖x i‖₊ : ℝ≥0) : ℝ)

/-- Definitional unfolding of `linfNorm`. -/
theorem linfNorm_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    linfNorm x = ((Finset.univ.sup fun i : Fin d ↦ ‖x i‖₊ : ℝ≥0) : ℝ) := by
  rfl

/-- `linfNorm x` is always nonnegative. -/
theorem linfNorm_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ linfNorm x :=
  NNReal.coe_nonneg _

/-- Every coordinate magnitude `|x i|` is bounded by `linfNorm x`. -/
theorem abs_apply_le_linfNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| ≤ linfNorm x := by
  rw [linfNorm_def]
  have h : ‖x i‖₊ ≤ Finset.univ.sup (fun j : Fin d ↦ ‖x j‖₊) :=
    Finset.le_sup (f := fun j : Fin d ↦ ‖x j‖₊) (Finset.mem_univ i)
  exact_mod_cast h

/-- `linfNorm x ≤ c` iff `0 ≤ c` and every coordinate satisfies `|x i| ≤ c`. -/
theorem linfNorm_le_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 ≤ c) :
    linfNorm x ≤ c ↔ ∀ i : Fin d, |x i| ≤ c := by
  constructor
  · intro h i
    exact (abs_apply_le_linfNorm x i).trans h
  · intro h
    rw [linfNorm_def]
    have hnn : (Finset.univ.sup fun i : Fin d ↦ ‖x i‖₊) ≤ (⟨c, hc⟩ : ℝ≥0) :=
      Finset.sup_le fun i _ ↦ by
        change |x i| ≤ c
        exact h i
    exact_mod_cast hnn

/-- `linfNorm 0 = 0`. -/
@[simp]
theorem linfNorm_zero {d : ℕ} : linfNorm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  refine le_antisymm ((linfNorm_le_iff le_rfl).mpr fun i ↦ by simp) (linfNorm_nonneg _)

/-- `linfNorm x = 0` iff `x = 0`. -/
@[simp]
theorem linfNorm_eq_zero_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    linfNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi : |x i| ≤ 0 := h ▸ abs_apply_le_linfNorm x i
    exact abs_nonpos_iff.mp hi
  · rintro rfl
    exact linfNorm_zero

/-- The `ℓ_∞` norm is bounded above by the Euclidean `ℓ_2` norm. -/
theorem linfNorm_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : linfNorm x ≤ ‖x‖ := by
  refine (linfNorm_le_iff (norm_nonneg x)).mpr fun i ↦ ?_
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- Triangle inequality for `linfNorm`. -/
theorem linfNorm_add_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    linfNorm (x + y) ≤ linfNorm x + linfNorm y := by
  refine (linfNorm_le_iff (add_nonneg (linfNorm_nonneg x) (linfNorm_nonneg y))).mpr fun i ↦ ?_
  have h1 : |x i + y i| ≤ |x i| + |y i| := abs_add_le (x i) (y i)
  exact h1.trans (add_le_add (abs_apply_le_linfNorm x i) (abs_apply_le_linfNorm y i))

/-- Homogeneity of `linfNorm` under scalar multiplication. -/
theorem linfNorm_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linfNorm (c • x) = |c| * linfNorm x := by
  refine le_antisymm ?_ ?_
  · refine (linfNorm_le_iff (mul_nonneg (abs_nonneg c) (linfNorm_nonneg x))).mpr fun i ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_linfNorm x i) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcpos]
      refine (linfNorm_le_iff (div_nonneg (linfNorm_nonneg _) hcpos.le)).mpr fun i ↦ ?_
      rw [le_div_iff₀' hcpos, ← abs_mul]
      simpa only [PiLp.smul_apply, smul_eq_mul] using abs_apply_le_linfNorm (c • x) i

/-- `linfNorm` is `1`-Lipschitz with respect to the Euclidean norm on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_one_linfNorm {d : ℕ} :
    LipschitzWith 1 (linfNorm (d := d)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_sub_le_iff]
  have h1 : linfNorm x - linfNorm y ≤ linfNorm (x - y) := by
    have := linfNorm_add_le (x - y) y
    rw [sub_add_cancel] at this
    linarith
  have h2 : linfNorm y - linfNorm x ≤ linfNorm (y - x) := by
    have := linfNorm_add_le (y - x) x
    rw [sub_add_cancel] at this
    linarith
  have hneg : linfNorm (y - x) = linfNorm (x - y) := by
    have h : y - x = (-1 : ℝ) • (x - y) := by simp [sub_eq_add_neg, add_comm]
    rw [h, linfNorm_smul, abs_neg, abs_one, one_mul]
  exact ⟨h1.trans (linfNorm_le_norm (x - y)),
    h2.trans (hneg ▸ linfNorm_le_norm (x - y))⟩

/-- `linfNorm` is convex on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_linfNorm {d : ℕ} : ConvexOn ℝ Set.univ (linfNorm (d := d)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc linfNorm (a • x + b • y)
      ≤ linfNorm (a • x) + linfNorm (b • y) := linfNorm_add_le _ _
    _ = |a| * linfNorm x + |b| * linfNorm y := by rw [linfNorm_smul, linfNorm_smul]
    _ = a * linfNorm x + b * linfNorm y := by rw [abs_of_nonneg ha, abs_of_nonneg hb]

/-- For positive `d`, there exists an index `i : Fin d` attaining `|x i| = linfNorm x`. -/
theorem exists_abs_apply_eq_linfNorm {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ i : Fin d, |x i| = linfNorm x := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin d ↦ ‖x j‖₊)
  refine ⟨i, ?_⟩
  rw [linfNorm_def, hi]
  rfl

/-- The half-squared `ℓ_∞` objective `x ↦ (L / 2) * ‖x‖_∞ ^ 2` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def linfNormSq {d : ℕ} (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (L / 2) * (linfNorm x) ^ 2

/-- Definitional unfolding of `linfNormSq`. -/
theorem linfNormSq_def {d : ℕ} (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linfNormSq L x = (L / 2) * (linfNorm x) ^ 2 := by
  rfl

/-- `linfNormSq L 0 = 0`. -/
@[simp]
theorem linfNormSq_zero {d : ℕ} (L : ℝ) : linfNormSq L (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [linfNormSq_def]

/-- `linfNormSq L` is convex whenever `0 ≤ L`. -/
theorem convexOn_linfNormSq {d : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    ConvexOn ℝ Set.univ (linfNormSq (d := d) L) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [linfNormSq_def, smul_eq_mul]
  have h1 : linfNorm (a • x + b • y) ≤ a * linfNorm x + b * linfNorm y := by
    simpa [smul_eq_mul] using convexOn_linfNorm.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 : (linfNorm (a • x + b • y)) ^ 2 ≤ (a * linfNorm x + b * linfNorm y) ^ 2 :=
    pow_le_pow_left₀ (linfNorm_nonneg _) h1 2
  have h3 : (a * linfNorm x + b * linfNorm y) ^ 2 ≤
      a * (linfNorm x) ^ 2 + b * (linfNorm y) ^ 2 := by
    have : a * (linfNorm x) ^ 2 + b * (linfNorm y) ^ 2 - (a * linfNorm x + b * linfNorm y) ^ 2 =
        a * b * (linfNorm x - linfNorm y) ^ 2 := by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (linfNorm x - linfNorm y)]
  have h4 := h2.trans h3
  nlinarith

/-- For `0 < L`, the unique global minimizer of `linfNormSq L` is `0`. -/
theorem minimizerSet_linfNormSq {d : ℕ} {L : ℝ} (hL : 0 < L) :
    minimizerSet (linfNormSq (d := d) L) = {0} := by
  ext x
  simp only [mem_minimizerSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have h0 := hx 0
    simp only [linfNormSq_def, linfNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero] at h0
    have hsq : (linfNorm x) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h0 (by positivity)
    have hzero : linfNorm x = 0 := by nlinarith [sq_nonneg (linfNorm x)]
    exact linfNorm_eq_zero_iff.mp hzero
  · rintro rfl y
    simp only [linfNormSq_def, linfNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    positivity

/-- For `0 < L`, `linfNormSq L` is `L`-`QG⁺`. -/
theorem isQuadUpperBounded_linfNormSq {d : ℕ} {L : ℝ} (hL : 0 < L) :
    IsQuadUpperBounded L (linfNormSq (d := d) L) := by
  rw [isQuadUpperBounded_iff_forall_norm_sq]
  refine ⟨hL.le, ⟨0, by simp [minimizerSet_linfNormSq hL]⟩, fun x xStar hxStar ↦ ?_⟩
  rw [minimizerSet_linfNormSq hL, Set.mem_singleton_iff] at hxStar
  subst hxStar
  simp only [linfNormSq_def, linfNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (linfNorm_nonneg x) (linfNorm_le_norm x) 2)
    (by positivity)

/-- Canonical coordinate subgradient of `linfNormSq L`: if `|x i| = linfNorm x` and `0 ≤ L`, then
`(L * x i) • EuclideanSpace.single i 1 ∈ ∂(linfNormSq L)(x)`. -/
theorem mem_hilbertSubdiff_linfNormSq_single {d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hi : |x i| = linfNorm x) :
    (L * x i) • EuclideanSpace.single i (1 : ℝ) ∈ Optimization.hilbertSubdiff (linfNormSq L) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  simp only [linfNormSq_def, inner_smul_left, RCLike.conj_to_real,
    EuclideanSpace.inner_single_left, one_mul, PiLp.sub_apply]
  have hxi_sq : (linfNorm x) ^ 2 = (x i) ^ 2 := by rw [← hi, sq_abs]
  have hyi_sq : (y i) ^ 2 ≤ (linfNorm y) ^ 2 := by
    rw [← sq_abs (y i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_linfNorm y i) 2
  rw [hxi_sq]
  have hquad : (L / 2) * (x i) ^ 2 + L * x i * (y i - x i) ≤ (L / 2) * (y i) ^ 2 := by
    have : (L / 2) * (y i) ^ 2 - ((L / 2) * (x i) ^ 2 + L * x i * (y i - x i)) =
        (L / 2) * (y i - x i) ^ 2 := by ring
    nlinarith [sq_nonneg (y i - x i)]
  exact hquad.trans (mul_le_mul_of_nonneg_left hyi_sq (by linarith))

/-- Coordinate subgradient of `x ↦ M * linfNorm x`: if `s * x i = linfNorm x` with `|s| = 1`
and `0 ≤ M`, then `(M * s) • EuclideanSpace.single i 1 ∈ ∂(M * linfNorm)(x)`. -/
theorem mem_hilbertSubdiff_mul_linfNorm_single {d : ℕ} {M s : ℝ} (hM : 0 ≤ M) (hs : |s| = 1)
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hi : s * x i = linfNorm x) :
    (M * s) • EuclideanSpace.single i (1 : ℝ) ∈
      Optimization.hilbertSubdiff (fun z ↦ M * linfNorm z) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  simp only [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left, one_mul,
    PiLp.sub_apply]
  have hsy : s * y i ≤ linfNorm y := by
    calc s * y i ≤ |s * y i| := le_abs_self _
      _ = |s| * |y i| := abs_mul s (y i)
      _ = |y i| := by rw [hs, one_mul]
      _ ≤ linfNorm y := abs_apply_le_linfNorm y i
  have halg : M * linfNorm x + M * s * (y i - x i) = M * (s * y i) := by
    rw [← hi]
    ring
  rw [halg]
  exact mul_le_mul_of_nonneg_left hsy hM

end LinfObjective

/-! ### First-order algorithm trajectory predicates -/

section PolyakAvg

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Polyak–Ruppert averaged iterate `(1 / (n + 1)) ∑_{k=0}^n x_k`. -/
noncomputable def polyakRuppertAvg (x : ℕ → E) (n : ℕ) : E :=
  ((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), x k

/-- Definitional unfolding of `polyakRuppertAvg`. -/
theorem polyakRuppertAvg_def (x : ℕ → E) (n : ℕ) :
    polyakRuppertAvg x n = ((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), x k := by
  rfl

/-- At `n = 0`, the Polyak–Ruppert average equals `x 0`. -/
@[simp]
theorem polyakRuppertAvg_zero (x : ℕ → E) : polyakRuppertAvg x 0 = x 0 := by
  simp [polyakRuppertAvg_def]

end PolyakAvg

section Algorithms

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Trajectory predicate for Algorithm 1 (`alg:subgrad`): subgradient method with step sizes
`(γ_k)_{0 ≤ k < n}`. -/
def IsSubgradTraj (f : E → ℝ) (γ : ℕ → ℝ) (x g : ℕ → E) (n : ℕ) : Prop :=
  (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
    ∀ k < n, x (k + 1) = x k - γ k • g k

/-- Definitional unfolding of `IsSubgradTraj`. -/
theorem isSubgradTraj_def (f : E → ℝ) (γ : ℕ → ℝ) (x g : ℕ → E) (n : ℕ) :
    IsSubgradTraj f γ x g n =
      ((∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        ∀ k < n, x (k + 1) = x k - γ k • g k) := by
  rfl

/-- Unfolding equivalence for `IsSubgradTraj`. -/
@[simp]
theorem isSubgradTraj_iff {f : E → ℝ} {γ : ℕ → ℝ} {x g : ℕ → E} {n : ℕ} :
    IsSubgradTraj f γ x g n ↔
      (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        ∀ k < n, x (k + 1) = x k - γ k • g k := by
  rfl

/-- Trajectory predicate for Algorithm 2 (`alg:ogm`): heavy-ball method for `L`-`QG⁺` convex
functions, `x_k = (k/(k+1)) x_{k-1} + (1/(k+1)) x_0 - (1/(k+1)) ∑_{i=0}^{k-1} (1/L) g_i`. -/
def IsHeavyBallQGTraj (L : ℝ) (f : E → ℝ) (x g : ℕ → E) (n : ℕ) : Prop :=
  (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
    ∀ k, 1 ≤ k → k ≤ n →
      x k = ((k : ℝ) / (k + 1 : ℝ)) • x (k - 1) + (1 / (k + 1 : ℝ)) • x 0 -
        (1 / (k + 1 : ℝ)) • ∑ i ∈ Finset.range k, (1 / L) • g i

/-- Definitional unfolding of `IsHeavyBallQGTraj`. -/
theorem isHeavyBallQGTraj_def (L : ℝ) (f : E → ℝ) (x g : ℕ → E) (n : ℕ) :
    IsHeavyBallQGTraj L f x g n =
      ((∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        ∀ k, 1 ≤ k → k ≤ n →
          x k = ((k : ℝ) / (k + 1 : ℝ)) • x (k - 1) + (1 / (k + 1 : ℝ)) • x 0 -
            (1 / (k + 1 : ℝ)) • ∑ i ∈ Finset.range k, (1 / L) • g i) := by
  rfl

/-- Unfolding equivalence for `IsHeavyBallQGTraj`. -/
@[simp]
theorem isHeavyBallQGTraj_iff {L : ℝ} {f : E → ℝ} {x g : ℕ → E} {n : ℕ} :
    IsHeavyBallQGTraj L f x g n ↔
      (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        ∀ k, 1 ≤ k → k ≤ n →
          x k = ((k : ℝ) / (k + 1 : ℝ)) • x (k - 1) + (1 / (k + 1 : ℝ)) • x 0 -
            (1 / (k + 1 : ℝ)) • ∑ i ∈ Finset.range k, (1 / L) • g i := by
  rfl

/-- Trajectory predicate for Algorithm 3 (`alg:ogm_ls`): heavy-ball method with exact line-search
for convex functions. -/
def IsHeavyBallLSTraj (f : E → ℝ) (x y g v : ℕ → E) (α : ℕ → ℝ) (n : ℕ) : Prop :=
  v 0 = 0 ∧
    (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k) ∧ ⟪g k, v k⟫ = 0) ∧
    ∀ k, 1 ≤ k → k ≤ n →
      y k = ((k : ℝ) / (k + 1 : ℝ)) • x (k - 1) + (1 / (k + 1 : ℝ)) • x 0 ∧
      v k = v (k - 1) + g (k - 1) ∧
      Optimization.IsExactLineSearchStep (fun t ↦ f (y k + t • v k)) (α k) ∧
      x k = y k + α k • v k

/-- Definitional unfolding of `IsHeavyBallLSTraj`. -/
theorem isHeavyBallLSTraj_def (f : E → ℝ) (x y g v : ℕ → E) (α : ℕ → ℝ) (n : ℕ) :
    IsHeavyBallLSTraj f x y g v α n =
      (v 0 = 0 ∧
        (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k) ∧ ⟪g k, v k⟫ = 0) ∧
        ∀ k, 1 ≤ k → k ≤ n →
          y k = ((k : ℝ) / (k + 1 : ℝ)) • x (k - 1) + (1 / (k + 1 : ℝ)) • x 0 ∧
          v k = v (k - 1) + g (k - 1) ∧
          Optimization.IsExactLineSearchStep (fun t ↦ f (y k + t • v k)) (α k) ∧
          x k = y k + α k • v k) := by
  rfl

/-- Unfolding equivalence for `IsHeavyBallLSTraj`. -/
@[simp]
theorem isHeavyBallLSTraj_iff {f : E → ℝ} {x y g v : ℕ → E} {α : ℕ → ℝ} {n : ℕ} :
    IsHeavyBallLSTraj f x y g v α n ↔
      v 0 = 0 ∧
        (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k) ∧ ⟪g k, v k⟫ = 0) ∧
        ∀ k, 1 ≤ k → k ≤ n →
          y k = ((k : ℝ) / (k + 1 : ℝ)) • x (k - 1) + (1 / (k + 1 : ℝ)) • x 0 ∧
          v k = v (k - 1) + g (k - 1) ∧
          Optimization.IsExactLineSearchStep (fun t ↦ f (y k + t • v k)) (α k) ∧
          x k = y k + α k • v k := by
  rfl

/-- Trajectory predicate for Algorithm 7 (`alg:subgrad_els`): subgradient method with exact
line-search. -/
def IsSubgradELSTraj (f : E → ℝ) (x g : ℕ → E) (α : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
    ∀ k, 1 ≤ k → k ≤ n →
      Optimization.IsExactLineSearchStep (fun t ↦ f (x (k - 1) - t • g (k - 1))) (α k) ∧
      x k = x (k - 1) - α k • g (k - 1)

/-- Definitional unfolding of `IsSubgradELSTraj`. -/
theorem isSubgradELSTraj_def (f : E → ℝ) (x g : ℕ → E) (α : ℕ → ℝ) (n : ℕ) :
    IsSubgradELSTraj f x g α n =
      ((∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        ∀ k, 1 ≤ k → k ≤ n →
          Optimization.IsExactLineSearchStep (fun t ↦ f (x (k - 1) - t • g (k - 1))) (α k) ∧
          x k = x (k - 1) - α k • g (k - 1)) := by
  rfl

/-- Unfolding equivalence for `IsSubgradELSTraj`. -/
@[simp]
theorem isSubgradELSTraj_iff {f : E → ℝ} {x g : ℕ → E} {α : ℕ → ℝ} {n : ℕ} :
    IsSubgradELSTraj f x g α n ↔
      (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        ∀ k, 1 ≤ k → k ≤ n →
          Optimization.IsExactLineSearchStep (fun t ↦ f (x (k - 1) - t • g (k - 1))) (α k) ∧
          x k = x (k - 1) - α k • g (k - 1) := by
  rfl

end Algorithms

end Papers.arxiv_2205_15033
