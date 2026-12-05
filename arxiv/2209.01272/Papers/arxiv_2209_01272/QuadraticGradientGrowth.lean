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

public import Papers.arxiv_2209_01272.Defs
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Linear Convergence Without Strong Convexity (Quadratic Gradient Growth)

This module formalizes Section 3 of Zamani, Abbaszadehpeivasti, and de Klerk
(`arXiv:2209.01272`) under standard Lean axioms:

* Product structure of the saddle-point set `S⋆`, coordinate-wise stability of `metricProj S⋆`,
  and smoothness upper bounds `μF ≤ Lx`, `μF ≤ Ly`, `μF ≤ max Lx Ly`.
* Proposition 3.2 (`hasQuadraticGradientGrowth_of_strongConvex`): strong convexity-concavity
  implies quadratic gradient growth with `μF = min μx μy`.
* Examples (`qggExample`, `qggUncoupledExample`) demonstrating that the converse fails.
* Theorem 3.3 (`gdaRateQGG_mem_Ico`, `gda_one_step_rate_qgg`, `gda_iter_rate_qgg`): linear
  convergence of gradient descent-ascent under quadratic gradient growth.
* Theorem 3.4 (`hasQuadraticGradientGrowth_of_linear_convergence`,
  `exists_qgg_of_linear_convergence`): linear convergence implies quadratic gradient growth.
-/

public section

namespace Papers.arxiv_2209_01272

open scoped RealInnerProductSpace Topology
open Set Filter PaperLib.Optimization.FirstOrder

/-! ### Product structure of `S⋆` and smoothness upper bounds -/

section ProductStructure

/-- Saddle-point sets are closed under rectangle formation: if `(x₁, y₁)` and `(x₂, y₂)` are
saddle points of `func`, then `(x₁, y₂)` is also a saddle point. -/
theorem saddlePointSet_prod_mem {E F : Type*} {func : E → F → ℝ}
    {x₁ x₂ : E} {y₁ y₂ : F}
    (h1 : WithLp.toLp 2 (x₁, y₁) ∈ saddlePointSet func)
    (h2 : WithLp.toLp 2 (x₂, y₂) ∈ saddlePointSet func) :
    WithLp.toLp 2 (x₁, y₂) ∈ saddlePointSet func := by
  rw [mem_saddlePointSet_iff_le] at h1 h2 ⊢
  have h12 : func x₁ y₂ ≤ func x₁ y₁ := h1.1 y₂
  have h23 : func x₁ y₁ ≤ func x₂ y₁ := h1.2 x₂
  have h34 : func x₂ y₁ ≤ func x₂ y₂ := h2.1 y₁
  have h41 : func x₂ y₂ ≤ func x₁ y₂ := h2.2 x₁
  have heq1 : func x₁ y₂ = func x₁ y₁ := le_antisymm h12 (h23.trans (h34.trans h41))
  have heq2 : func x₁ y₂ = func x₂ y₂ := le_antisymm (h12.trans (h23.trans h34)) h41
  exact ⟨fun y' ↦ (h1.1 y').trans_eq heq1.symm, fun x' ↦ heq2.trans_le (h2.2 x')⟩

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Coordinate-wise invariance of the metric projection onto `saddlePointSet func`:
if `(xStar, yStar) = metricProj S⋆ (x, y)`, then projecting `(x, yStar)` or `(xStar, y)`
onto `S⋆` yields `(xStar, yStar)`. -/
theorem metricProj_saddlePointSet_fst_snd {Lx Ly Lxy μx μy : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func)
    (hne : (saddlePointSet func).Nonempty) (x : E) (y : F) :
    let p := Optimization.metricProj (saddlePointSet func) (WithLp.toLp 2 (x, y))
    Optimization.metricProj (saddlePointSet func) (WithLp.toLp 2 (x, (WithLp.ofLp p).2)) = p ∧
    Optimization.metricProj (saddlePointSet func) (WithLp.toLp 2 ((WithLp.ofLp p).1, y)) = p := by
  have hcl := isClosed_saddlePointSet h
  have hcv := convex_saddlePointSet h
  set p := Optimization.metricProj (saddlePointSet func) (WithLp.toLp 2 (x, y))
  set xStar : E := (WithLp.ofLp p).1
  set yStar : F := (WithLp.ofLp p).2
  have hp_eq : p = WithLp.toLp 2 (xStar, yStar) := rfl
  have hproj := (Optimization.eq_metricProj_iff hne hcl hcv
    (x := WithLp.toLp 2 (x, y)) (p := p)).1 rfl
  constructor
  · symm
    refine (Optimization.eq_metricProj_iff hne hcl hcv).2 ⟨hproj.1, fun w hw ↦ ?_⟩
    set a : E := (WithLp.ofLp w).1
    have hw' : WithLp.toLp 2 (a, yStar) ∈ saddlePointSet func :=
      saddlePointSet_prod_mem (by simpa [a] using hw) (by simpa [hp_eq] using hproj.1)
    have hinner : ⟪WithLp.toLp 2 (x, yStar) - p, w - p⟫ =
        ⟪WithLp.toLp 2 (x, y) - p, WithLp.toLp 2 (a, yStar) - p⟫ := by
      simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, yStar, a,
        sub_self, inner_zero_left, inner_zero_right, add_zero]
    exact hinner ▸ hproj.2 (WithLp.toLp 2 (a, yStar)) hw'
  · symm
    refine (Optimization.eq_metricProj_iff hne hcl hcv).2 ⟨hproj.1, fun w hw ↦ ?_⟩
    set b : F := (WithLp.ofLp w).2
    have hw' : WithLp.toLp 2 (xStar, b) ∈ saddlePointSet func :=
      saddlePointSet_prod_mem (by simpa [hp_eq] using hproj.1) (by simpa [b] using hw)
    have hinner : ⟪WithLp.toLp 2 (xStar, y) - p, w - p⟫ =
        ⟪WithLp.toLp 2 (x, y) - p, WithLp.toLp 2 (xStar, b) - p⟫ := by
      simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, xStar, b,
        sub_self, inner_zero_left, inner_zero_right, zero_add]
    exact hinner ▸ hproj.2 (WithLp.toLp 2 (xStar, b)) hw'

/-- If `x` differs from the first coordinate of the projection of `(x, y)` onto `S⋆`,
then quadratic gradient growth implies `μF ≤ Lx`. -/
theorem muF_le_lx_of_qgg {Lx Ly Lxy μx μy μF : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func)
    (hne : (saddlePointSet func).Nonempty)
    (hqgg : HasQuadraticGradientGrowth μF func) {x : E} {y : F}
    (hx : x ≠ (WithLp.ofLp (Optimization.metricProj (saddlePointSet func)
      (WithLp.toLp 2 (x, y)))).1) :
    μF ≤ Lx := by
  set p := Optimization.metricProj (saddlePointSet func) (WithLp.toLp 2 (x, y))
  set xStar : E := (WithLp.ofLp p).1
  set yStar : F := (WithLp.ofLp p).2
  have hp_mem : WithLp.toLp 2 (xStar, yStar) ∈ saddlePointSet func :=
    Optimization.metricProj_mem hne (isClosed_saddlePointSet h) (convex_saddlePointSet h) _
  have hproj_x : Optimization.metricProj (saddlePointSet func) (WithLp.toLp 2 (x, yStar)) = p :=
    (metricProj_saddlePointSet_fst_snd h hne x y).1
  have hq := (hasQuadraticGradientGrowth_iff.1 hqgg) x yStar
  dsimp only at hq
  rw [hproj_x] at hq
  have hdist_sq : Metric.infDist (WithLp.toLp 2 (x, yStar)) (saddlePointSet func) ^ 2 =
      ‖x - xStar‖ ^ 2 := by
    rw [← norm_sub_metricProj_saddlePointSet h hne, hproj_x, prodLp_norm_sub_sq']
    simp [xStar, yStar]
  rw [hdist_sq, show (WithLp.ofLp p).1 = xStar from rfl,
    show (WithLp.ofLp p).2 = yStar from rfl, sub_self, inner_zero_right, sub_zero] at hq
  have hgx0 : gradX func xStar yStar = 0 := gradX_eq_zero_of_mem_saddlePointSet h hp_mem
  have hlip : ‖gradX func x yStar‖ ≤ Lx * ‖x - xStar‖ := by
    simpa [hgx0] using (h.hasLipschitzGrad_x yStar).lipschitz x xStar
  have hcs : ⟪gradX func x yStar, x - xStar⟫ ≤ Lx * ‖x - xStar‖ ^ 2 :=
    (real_inner_le_norm _ _).trans <| by
      nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (x - xStar))]
  have hpos : 0 < ‖x - xStar‖ ^ 2 := by positivity [sub_ne_zero.2 hx]
  nlinarith

/-- If `y` differs from the second coordinate of the projection of `(x, y)` onto `S⋆`,
then quadratic gradient growth implies `μF ≤ Ly`. -/
theorem muF_le_ly_of_qgg {Lx Ly Lxy μx μy μF : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func)
    (hne : (saddlePointSet func).Nonempty)
    (hqgg : HasQuadraticGradientGrowth μF func) {x : E} {y : F}
    (hy : y ≠ (WithLp.ofLp (Optimization.metricProj (saddlePointSet func)
      (WithLp.toLp 2 (x, y)))).2) :
    μF ≤ Ly := by
  set p := Optimization.metricProj (saddlePointSet func) (WithLp.toLp 2 (x, y))
  set xStar : E := (WithLp.ofLp p).1
  set yStar : F := (WithLp.ofLp p).2
  have hp_mem : WithLp.toLp 2 (xStar, yStar) ∈ saddlePointSet func :=
    Optimization.metricProj_mem hne (isClosed_saddlePointSet h) (convex_saddlePointSet h) _
  have hproj_y : Optimization.metricProj (saddlePointSet func) (WithLp.toLp 2 (xStar, y)) = p :=
    (metricProj_saddlePointSet_fst_snd h hne x y).2
  have hq := (hasQuadraticGradientGrowth_iff.1 hqgg) xStar y
  dsimp only at hq
  rw [hproj_y] at hq
  have hdist_sq : Metric.infDist (WithLp.toLp 2 (xStar, y)) (saddlePointSet func) ^ 2 =
      ‖y - yStar‖ ^ 2 := by
    rw [← norm_sub_metricProj_saddlePointSet h hne, hproj_y, prodLp_norm_sub_sq']
    simp [xStar, yStar]
  rw [hdist_sq, show (WithLp.ofLp p).1 = xStar from rfl,
    show (WithLp.ofLp p).2 = yStar from rfl, sub_self, inner_zero_right, zero_sub] at hq
  have hgy0 : gradY func xStar yStar = 0 := gradY_eq_zero_of_mem_saddlePointSet h hp_mem
  have hlip : ‖gradY func xStar y‖ ≤ Ly * ‖y - yStar‖ := by
    simpa [hgy0] using (h.hasLipschitzGrad_y xStar).lipschitz y yStar
  have hcs : -⟪gradY func xStar y, y - yStar⟫ ≤ Ly * ‖y - yStar‖ ^ 2 := by
    have h1 : -⟪gradY func xStar y, y - yStar⟫ ≤ ‖gradY func xStar y‖ * ‖y - yStar‖ := by
      rw [← inner_neg_left, ← norm_neg (gradY func xStar y)]; exact real_inner_le_norm _ _
    nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - yStar))]
  have hpos : 0 < ‖y - yStar‖ ^ 2 := by positivity [sub_ne_zero.2 hy]
  nlinarith

/-- Whenever `S⋆` is a proper nonempty subset of the product space, quadratic gradient growth
implies `μF ≤ max Lx Ly`. -/
theorem muF_le_max_of_qgg {Lx Ly Lxy μx μy μF : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func)
    (hne : (saddlePointSet func).Nonempty)
    (hqgg : HasQuadraticGradientGrowth μF func)
    (hproper : ∃ x : E, ∃ y : F, WithLp.toLp 2 (x, y) ∉ saddlePointSet func) :
    μF ≤ max Lx Ly := by
  obtain ⟨x, y, hnot⟩ := hproper
  set p := Optimization.metricProj (saddlePointSet func) (WithLp.toLp 2 (x, y))
  have hp_mem : p ∈ saddlePointSet func :=
    Optimization.metricProj_mem hne (isClosed_saddlePointSet h) (convex_saddlePointSet h) _
  by_cases hx : x = (WithLp.ofLp p).1
  · have hy : y ≠ (WithLp.ofLp p).2 := fun hy ↦ hnot <| by
      have heq : WithLp.toLp 2 (x, y) = p := by
        apply WithLp.ofLp_injective; exact Prod.ext hx hy
      rwa [heq]
    exact (muF_le_ly_of_qgg h hne hqgg hy).trans (le_max_right _ _)
  · exact (muF_le_lx_of_qgg h hne hqgg hx).trans (le_max_left _ _)

/-- Counterexample to the remark on page 11 (`minimax_v_arXiv.tex:503`) claiming `μF ≤ min Lx Ly`
from quadratic gradient growth: `func x y = x ^ 2` belongs to `ℱ(2, 0, 0, 0, 0)` with
`S⋆ = {0} × ℝ` and satisfies quadratic gradient growth with `μF = 2 > min 2 0 = 0`. -/
theorem qgg_min_bound_counterexample :
    let func : ℝ → ℝ → ℝ := fun x _ ↦ x ^ 2
    IsSmoothConvexConcave 2 0 0 0 0 func ∧
    (saddlePointSet func).Nonempty ∧
    (∃ z, z ∉ saddlePointSet func) ∧
    HasQuadraticGradientGrowth 2 func ∧
    (0 : ℝ) < 2 ∧
    min (2 : ℝ) 0 < 2 := by
  intro func
  have hgx : ∀ x y : ℝ, gradX func x y = 2 * x := fun x y ↦ by
    refine gradX_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 ?_)
    have hd : HasDerivAt (fun x' : ℝ ↦ x' ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_id x).fun_pow 2
    convert hd.hasFDerivAt using 1; ext; simp
  have hgy : ∀ x y : ℝ, gradY func x y = 0 := fun x y ↦ by
    refine gradY_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 ?_)
    convert (hasDerivAt_const y (x ^ 2)).hasFDerivAt using 1; ext; simp
  have hsm : IsSmoothConvexConcave 2 0 0 0 0 func := by
    rw [isSmoothConvexConcave_iff]
    refine ⟨by norm_num, le_rfl, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      refine TauCeti.hasLipschitzGrad_iff.2 ⟨by norm_num, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
      · have hd : HasDerivAt (fun x' : ℝ ↦ x' ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_id x).fun_pow 2
        rw [hgx x y]
        convert hd.hasFDerivAt using 1; ext; simp
      · rw [hgx, hgx, Real.norm_eq_abs, Real.norm_eq_abs,
          show 2 * x₁ - 2 * x₂ = 2 * (x₁ - x₂) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · intro x
      refine TauCeti.hasLipschitzGrad_iff.2 ⟨le_rfl, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
      · rw [hgy x y]
        convert (hasDerivAt_const y (x ^ 2)).hasFDerivAt using 1; ext; simp
      · simp [hgy]
    · intro x y₁ y₂; simp [hgx]
    · intro x₁ x₂ y; simp [hgy]
    · intro y
      rw [strongConvexOn_zero]
      refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hid : (a * x₁ + b * x₂) ^ 2 + a * b * (x₁ - x₂) ^ 2 =
          (a + b) * (a * x₁ ^ 2 + b * x₂ ^ 2) := by ring
      rw [hab, one_mul] at hid
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x₁ - x₂))]
    · intro x
      rw [strongConvexOn_zero]
      exact convexOn_const (-(x ^ 2)) convex_univ
  have hsad : saddlePointSet func = {z : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp z).1 = 0} := by
    ext z
    have hz : z = WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2) := rfl
    rw [hz, mem_saddlePointSet_iff_grad_eq_zero hsm]
    simp [hgx, hgy]
  have hne : (saddlePointSet func).Nonempty := ⟨WithLp.toLp 2 (0, 0), by rw [hsad]; simp⟩
  have hproper : ∃ z, z ∉ saddlePointSet func := ⟨WithLp.toLp 2 (1, 0), by rw [hsad]; simp⟩
  have hcl := isClosed_saddlePointSet hsm
  have hcv := convex_saddlePointSet hsm
  refine ⟨hsm, hne, hproper, ?_, by norm_num, by norm_num⟩
  rw [hasQuadraticGradientGrowth_iff]
  intro x y
  set p : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, y)
  have hp_eq : p = Optimization.metricProj (saddlePointSet func) (WithLp.toLp 2 (x, y)) := by
    refine (Optimization.eq_metricProj_iff hne hcl hcv).2 ⟨by rw [hsad]; simp [p], fun w hw ↦ ?_⟩
    rw [hsad] at hw
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, p, mem_ofPred_eq] at hw ⊢
    rw [hw, sub_self, sub_self, inner_zero_left, inner_zero_right]
    norm_num
  have hdist_sq : Metric.infDist (WithLp.toLp 2 (x, y)) (saddlePointSet func) ^ 2 = x ^ 2 := by
    rw [← norm_sub_metricProj_saddlePointSet hsm hne, ← hp_eq, prodLp_norm_sub_sq]
    simp [Real.norm_eq_abs]
  dsimp only
  rw [← hp_eq, hdist_sq, hgx, hgy]
  simp only [p, RCLike.inner_apply, conj_trivial, sub_zero]
  linarith

end ProductStructure

/-! ### Strong convexity-concavity implies quadratic gradient growth -/

section Proposition32

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Every strongly convex-strongly concave smooth function with `min μx μy > 0` satisfies
quadratic gradient growth with constant `μF = min μx μy`. -/
theorem hasQuadraticGradientGrowth_of_strongConvex {Lx Ly Lxy μx μy : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy μx μy func) (hμ : 0 < min μx μy) :
    HasQuadraticGradientGrowth (min μx μy) func := by
  obtain ⟨zStar, hzStar, huniq⟩ := existsUnique_saddlePoint_of_pos h hμ
  have hne : (saddlePointSet func).Nonempty := ⟨zStar, hzStar⟩
  have hcl := isClosed_saddlePointSet h
  have hcv := convex_saddlePointSet h
  set xStar : E := (WithLp.ofLp zStar).1
  set yStar : F := (WithLp.ofLp zStar).2
  have hφ0 : saddleOperator func zStar = 0 := by
    have ⟨hx0, hy0⟩ := (mem_saddlePointSet_iff_grad_eq_zero h xStar yStar).1 hzStar
    apply WithLp.ofLp_injective
    apply Prod.ext
    · rw [saddleOperator_def]; exact hx0
    · rw [saddleOperator_def]; exact neg_eq_zero.2 hy0
  rw [hasQuadraticGradientGrowth_iff]
  intro x y
  set z := WithLp.toLp 2 (x, y)
  have hp : Optimization.metricProj (saddlePointSet func) z = zStar :=
    huniq _ (Optimization.metricProj_mem hne hcl hcv z)
  have hdist : Metric.infDist z (saddlePointSet func) = ‖z - zStar‖ := by
    rw [← norm_sub_metricProj_saddlePointSet h hne z, hp]
  have hmon := saddleOperator_stronglyMonotone h z zStar
  rw [hφ0, sub_zero] at hmon
  have hinner : ⟪saddleOperator func z, z - zStar⟫ =
      ⟪gradX func x y, x - xStar⟫ - ⟪gradY func x y, y - yStar⟫ := by
    rw [WithLp.prod_inner_apply]
    simp only [saddleOperator_def, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
      inner_neg_left, z, xStar, yStar]
    ring
  dsimp only
  rw [hp, hdist, ← hinner]
  exact hmon

end Proposition32

/-! ### Counterexamples to the converse of strong convexity-concavity -/

section Examples

/-- One-dimensional piecewise-quadratic function `f(s)` equal to `0` on `[-1, 1]`,
`(s - 1)²` for `s > 1`, and `(s + 1)²` for `s < -1`. -/
noncomputable def qggPiecewise (s : ℝ) : ℝ :=
  if s < -1 then (s + 1) ^ 2 else if 1 < s then (s - 1) ^ 2 else 0

/-- Defining formula for `qggPiecewise`. -/
theorem qggPiecewise_def (s : ℝ) :
    qggPiecewise s =
      if s < -1 then (s + 1) ^ 2 else if 1 < s then (s - 1) ^ 2 else 0 := by rfl

/-- Derivative `f'(s)` of `qggPiecewise`. -/
noncomputable def qggPiecewiseDeriv (s : ℝ) : ℝ :=
  if s < -1 then 2 * (s + 1) else if 1 < s then 2 * (s - 1) else 0

/-- Defining formula for `qggPiecewiseDeriv`. -/
theorem qggPiecewiseDeriv_def (s : ℝ) :
    qggPiecewiseDeriv s =
      if s < -1 then 2 * (s + 1) else if 1 < s then 2 * (s - 1) else 0 := by rfl

/-- Coupled saddle-point example `F(x, y) = f(x + y) - 2 y²` satisfying quadratic gradient
growth without strong convexity in `x`. -/
noncomputable def qggExample (x y : ℝ) : ℝ :=
  qggPiecewise (x + y) - 2 * y ^ 2

/-- Defining formula for `qggExample`. -/
theorem qggExample_def (x y : ℝ) :
    qggExample x y = qggPiecewise (x + y) - 2 * y ^ 2 := by rfl

/-- Uncoupled saddle-point example `F(x, y) = f(x) - f(y)` satisfying quadratic gradient
growth without strong convexity in `x` or strong concavity in `y`. -/
noncomputable def qggUncoupledExample (x y : ℝ) : ℝ :=
  qggPiecewise x - qggPiecewise y

/-- Defining formula for `qggUncoupledExample`. -/
theorem qggUncoupledExample_def (x y : ℝ) :
    qggUncoupledExample x y = qggPiecewise x - qggPiecewise y := by rfl

private theorem hasDerivAt_zero_of_abs_le_sq {f : ℝ → ℝ} {s : ℝ}
    (hf0 : f s = 0) (hle : ∀ᶠ t in 𝓝 (0 : ℝ), |f (s + t)| ≤ t ^ 2) :
    HasDerivAt f 0 s := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm' ?_
    (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  filter_upwards [hle.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne
  rw [Real.norm_eq_abs, smul_eq_mul, hf0, sub_zero, abs_mul, abs_inv]
  have hpos : 0 < |t| := abs_pos.2 hne
  calc |t|⁻¹ * |f (s + t)| ≤ |t|⁻¹ * |t| ^ 2 := by
        rw [sq_abs]; exact mul_le_mul_of_nonneg_left ht (inv_nonneg.2 hpos.le)
    _ = |t| := by field_simp [hpos.ne']

private theorem hasDerivAt_qggPiecewise (s : ℝ) :
    HasDerivAt qggPiecewise (qggPiecewiseDeriv s) s := by
  rcases lt_trichotomy s (-1) with hlt | rfl | hgt
  · rw [show qggPiecewiseDeriv s = 2 * (s + 1) by
      rw [qggPiecewiseDeriv_def]; split_ifs <;> linarith]
    refine (by simpa using ((hasDerivAt_id s).add_const (1 : ℝ)).fun_pow 2 :
        HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 2) (2 * (s + 1)) s).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht
    rw [qggPiecewise_def]; split_ifs <;> linarith [mem_Iio.1 ht]
  · rw [show qggPiecewiseDeriv (-1) = 0 by rw [qggPiecewiseDeriv_def]; norm_num]
    refine hasDerivAt_zero_of_abs_le_sq (by rw [qggPiecewise_def]; norm_num) ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [qggPiecewise_def]
    split_ifs with h1 h2
    · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
    · linarith [ht.2]
    · simp [sq_nonneg]
  · rcases lt_trichotomy s 1 with hlt1 | rfl | hgt1
    · rw [show qggPiecewiseDeriv s = 0 by rw [qggPiecewiseDeriv_def]; split_ifs <;> linarith]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt hlt1] with t ht
      rw [qggPiecewise_def]; split_ifs <;> linarith [ht.1, ht.2]
    · rw [show qggPiecewiseDeriv 1 = 0 by rw [qggPiecewiseDeriv_def]; norm_num]
      refine hasDerivAt_zero_of_abs_le_sq (by rw [qggPiecewise_def]; norm_num) ?_
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1)] with t ht
      rw [qggPiecewise_def]
      split_ifs with h1 h2
      · linarith [ht.1]
      · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
      · simp [sq_nonneg]
    · rw [show qggPiecewiseDeriv s = 2 * (s - 1) by
        rw [qggPiecewiseDeriv_def]; split_ifs <;> linarith]
      refine (by simpa using ((hasDerivAt_id s).sub_const (1 : ℝ)).fun_pow 2 :
          HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (s - 1)) s).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt1] with t ht
      rw [qggPiecewise_def]; split_ifs <;> linarith [mem_Ioi.1 ht]

private theorem hasFDerivAt_of_hasDerivAt_real {f : ℝ → ℝ} {g s : ℝ}
    (h : HasDerivAt f g s) : HasFDerivAt f (innerSL ℝ g) s := by
  convert h.hasFDerivAt using 1; ext; simp

private theorem qggPiecewiseDeriv_sub_bounds {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    0 ≤ qggPiecewiseDeriv s₂ - qggPiecewiseDeriv s₁ ∧
      qggPiecewiseDeriv s₂ - qggPiecewiseDeriv s₁ ≤ 2 * (s₂ - s₁) := by
  simp only [qggPiecewiseDeriv_def]; split_ifs <;> constructor <;> linarith

private theorem qggPiecewiseDeriv_lipschitz (s₁ s₂ : ℝ) :
    ‖qggPiecewiseDeriv s₁ - qggPiecewiseDeriv s₂‖ ≤ 2 * ‖s₁ - s₂‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total s₁ s₂ with h | h
  · obtain ⟨h0, h2⟩ := qggPiecewiseDeriv_sub_bounds h
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact h2
  · obtain ⟨h0, h2⟩ := qggPiecewiseDeriv_sub_bounds h
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h)]; exact h2

private theorem qggPiecewise_tangent_le (s₁ s₂ : ℝ) :
    qggPiecewise s₁ + qggPiecewiseDeriv s₁ * (s₂ - s₁) ≤ qggPiecewise s₂ := by
  simp only [qggPiecewise_def, qggPiecewiseDeriv_def]; split_ifs <;> nlinarith [sq_nonneg (s₂ - s₁)]

private theorem qggPiecewise_le_quad (s₁ s₂ : ℝ) :
    qggPiecewise s₂ ≤ qggPiecewise s₁ + qggPiecewiseDeriv s₁ * (s₂ - s₁) + (s₂ - s₁) ^ 2 := by
  simp only [qggPiecewise_def, qggPiecewiseDeriv_def]; split_ifs <;> nlinarith [sq_nonneg (s₂ - s₁)]

private theorem convexOn_of_tangent {f g : ℝ → ℝ}
    (htan : ∀ u v : ℝ, f u + g u * (v - u) ≤ f v) : ConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set m := a * x + b * y
  have h1 := mul_le_mul_of_nonneg_left (htan m x) ha
  have h2 := mul_le_mul_of_nonneg_left (htan m y) hb
  have hlin : a * (x - m) + b * (y - m) = 0 := by
    calc a * (x - m) + b * (y - m) = a * x + b * y - (a + b) * m := by ring
      _ = 0 := by rw [hab, one_mul]; dsimp only [m]; ring
  simp only [smul_eq_mul]
  calc f m = (a + b) * f m + g m * (a * (x - m) + b * (y - m)) := by rw [hab, hlin]; ring
    _ = a * (f m + g m * (x - m)) + b * (f m + g m * (y - m)) := by ring
    _ ≤ a * f x + b * f y := add_le_add h1 h2

private theorem not_strongConvexOn_of_flat {f : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {x₀ x₁ : ℝ} (hne : x₀ ≠ x₁)
    (hflat : f ((x₀ + x₁) / 2) = (f x₀ + f x₁) / 2) : ¬ StrongConvexOn univ μ f := by
  intro hsc
  have h := hsc.2 (mem_univ x₀) (mem_univ x₁) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₁ = (x₀ + x₁) / 2 := by
    simp only [smul_eq_mul]; ring
  rw [hmid, hflat] at h
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at h
  have hpos : 0 < μ / 2 * (1 / 2 * (1 / 2)) * (x₀ - x₁) ^ 2 :=
    mul_pos (mul_pos (half_pos hμ) (by norm_num)) (sq_pos_of_ne_zero (sub_ne_zero.2 hne))
  linarith

private theorem hasDerivAt_qggExample_x (x y : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ qggExample x' y) (qggPiecewiseDeriv (x + y)) x := by
  have h1 : HasDerivAt (fun x' : ℝ ↦ qggPiecewise (x' + y)) (qggPiecewiseDeriv (x + y)) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_qggPiecewise (x + y)).comp x ((hasDerivAt_id x).add_const y)
  simpa [qggExample_def] using h1.sub_const (2 * y ^ 2)

private theorem hasDerivAt_qggExample_y (x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ qggExample x y') (qggPiecewiseDeriv (x + y) - 4 * y) y := by
  have h1 : HasDerivAt (fun y' : ℝ ↦ qggPiecewise (x + y')) (qggPiecewiseDeriv (x + y)) y := by
    simpa [Function.comp_def] using
      (hasDerivAt_qggPiecewise (x + y)).comp y ((hasDerivAt_id y).const_add x)
  have hsq : HasDerivAt (fun y' : ℝ ↦ y' ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_id y).fun_pow 2
  have h2 : HasDerivAt (fun y' : ℝ ↦ 2 * y' ^ 2) (4 * y) y := by
    convert hsq.const_mul (2 : ℝ) using 1; ring
  simpa [qggExample_def] using h1.fun_sub h2

private theorem gradX_qggExample (x y : ℝ) :
    gradX qggExample x y = qggPiecewiseDeriv (x + y) :=
  gradX_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2
    (hasFDerivAt_of_hasDerivAt_real (hasDerivAt_qggExample_x x y)))

private theorem gradY_qggExample (x y : ℝ) :
    gradY qggExample x y = qggPiecewiseDeriv (x + y) - 4 * y :=
  gradY_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2
    (hasFDerivAt_of_hasDerivAt_real (hasDerivAt_qggExample_y x y)))

/-- The coupled example `qggExample` belongs to `ℱ(2, 4, 2, 0, 0)`. -/
theorem qggExample_isSmoothConvexConcave :
    IsSmoothConvexConcave 2 4 2 0 0 qggExample := by
  rw [isSmoothConvexConcave_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    refine TauCeti.hasLipschitzGrad_iff.2 ⟨by norm_num,
      fun x ↦ gradX_qggExample x y ▸ hasFDerivAt_of_hasDerivAt_real (hasDerivAt_qggExample_x x y),
      fun x₁ x₂ ↦ ?_⟩
    rw [gradX_qggExample, gradX_qggExample]
    simpa [add_sub_add_right_eq_sub] using qggPiecewiseDeriv_lipschitz (x₁ + y) (x₂ + y)
  · intro x
    refine TauCeti.hasLipschitzGrad_iff.2 ⟨by norm_num,
      fun y ↦ gradY_qggExample x y ▸ hasFDerivAt_of_hasDerivAt_real (hasDerivAt_qggExample_y x y),
      fun y₁ y₂ ↦ ?_⟩
    rw [gradY_qggExample, gradY_qggExample, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total y₁ y₂ with hle | hle
    · obtain ⟨h0, h2⟩ := qggPiecewiseDeriv_sub_bounds (add_le_add_right hle x)
      rw [abs_sub_comm y₁ y₂, abs_of_nonneg (sub_nonneg.2 hle), abs_le]; constructor <;> linarith
    · obtain ⟨h0, h2⟩ := qggPiecewiseDeriv_sub_bounds (add_le_add_right hle x)
      rw [abs_of_nonneg (sub_nonneg.2 hle), abs_le]; constructor <;> linarith
  · intro x y₁ y₂
    rw [gradX_qggExample, gradX_qggExample]
    simpa [add_sub_add_left_eq_sub] using qggPiecewiseDeriv_lipschitz (x + y₂) (x + y₁)
  · intro x₁ x₂ y
    rw [gradY_qggExample, gradY_qggExample,
      show (qggPiecewiseDeriv (x₂ + y) - 4 * y) - (qggPiecewiseDeriv (x₁ + y) - 4 * y) =
        qggPiecewiseDeriv (x₂ + y) - qggPiecewiseDeriv (x₁ + y) by ring]
    simpa [add_sub_add_right_eq_sub] using qggPiecewiseDeriv_lipschitz (x₂ + y) (x₁ + y)
  · intro y
    rw [strongConvexOn_zero]
    refine convexOn_of_tangent (g := fun x ↦ qggPiecewiseDeriv (x + y)) fun x₁ x₂ ↦ ?_
    simp only [qggExample_def]; linarith [qggPiecewise_tangent_le (x₁ + y) (x₂ + y)]
  · intro x
    rw [strongConvexOn_zero]
    refine convexOn_of_tangent (g := fun y ↦ 4 * y - qggPiecewiseDeriv (x + y)) fun y₁ y₂ ↦ ?_
    simp only [qggExample_def]
    nlinarith [qggPiecewise_le_quad (x + y₁) (x + y₂), sq_nonneg (y₂ - y₁)]

/-- The saddle-point set of `qggExample` is `{(x, 0) | |x| ≤ 1}`. -/
theorem qggExample_saddlePointSet :
    saddlePointSet qggExample = {z | |(WithLp.ofLp z).1| ≤ 1 ∧ (WithLp.ofLp z).2 = 0} := by
  ext z
  have hz : z = WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2) := rfl
  rw [hz, mem_saddlePointSet_iff_grad_eq_zero qggExample_isSmoothConvexConcave]
  simp only [gradX_qggExample, gradY_qggExample, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hy⟩
    have hy0 : (WithLp.ofLp z).2 = 0 := by linarith
    rw [hy0, add_zero, qggPiecewiseDeriv_def] at hx
    refine ⟨abs_le.2 ?_, hy0⟩
    split_ifs at hx <;> constructor <;> linarith
  · rintro ⟨hx, hy⟩
    rw [hy, add_zero, mul_zero, sub_zero, qggPiecewiseDeriv_def]; rw [abs_le] at hx
    have h0 : (if (WithLp.ofLp z).1 < -1 then 2 * ((WithLp.ofLp z).1 + 1)
        else if 1 < (WithLp.ofLp z).1 then 2 * ((WithLp.ofLp z).1 - 1) else 0) = 0 := by
      split_ifs <;> linarith
    exact ⟨h0, h0⟩

/-- The coupled example `qggExample` satisfies quadratic gradient growth with constant `μF = 1`. -/
theorem qggExample_hasQuadraticGradientGrowth :
    HasQuadraticGradientGrowth 1 qggExample := by
  have hsm := qggExample_isSmoothConvexConcave
  have hcl := isClosed_saddlePointSet hsm
  have hcv := convex_saddlePointSet hsm
  have hne : (saddlePointSet qggExample).Nonempty :=
    ⟨WithLp.toLp 2 (0, 0), by rw [qggExample_saddlePointSet]; simp⟩
  rw [hasQuadraticGradientGrowth_iff]
  intro x y
  set xStar : ℝ := if x < -1 then -1 else if 1 < x then 1 else x
  set p : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (xStar, 0)
  have hp_eq : p = Optimization.metricProj (saddlePointSet qggExample) (WithLp.toLp 2 (x, y)) := by
    refine (Optimization.eq_metricProj_iff hne hcl hcv).2 ⟨?_, fun w hw ↦ ?_⟩
    · rw [qggExample_saddlePointSet]
      refine ⟨abs_le.2 ?_, rfl⟩
      dsimp only [p, xStar]; split_ifs <;> constructor <;> linarith
    · rw [qggExample_saddlePointSet] at hw; rcases hw with ⟨hw1, hw2⟩; rw [abs_le] at hw1
      rw [WithLp.prod_inner_apply]
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, p, hw2, sub_zero,
        RCLike.inner_apply, conj_trivial]
      dsimp only [xStar]; split_ifs <;> nlinarith
  have hdist_sq : Metric.infDist (WithLp.toLp 2 (x, y)) (saddlePointSet qggExample) ^ 2 =
      (x - xStar) ^ 2 + y ^ 2 := by
    rw [← norm_sub_metricProj_saddlePointSet hsm hne, ← hp_eq, prodLp_norm_sub_sq]
    simp [Real.norm_eq_abs]
  dsimp only
  rw [← hp_eq, hdist_sq, gradX_qggExample, gradY_qggExample]
  simp only [p, RCLike.inner_apply, conj_trivial, sub_zero, one_mul]
  rw [qggPiecewiseDeriv_def]; dsimp only [xStar]; split_ifs <;> nlinarith

/-- The coupled example `qggExample` is not strongly convex in `x` for any fixed `y` and any
`μ > 0`. -/
theorem qggExample_not_strongConvex_x {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    ¬ StrongConvexOn univ μ (fun x ↦ qggExample x y) := by
  refine not_strongConvexOn_of_flat (x₀ := -y - 1) (x₁ := -y + 1) hμ (by linarith) ?_
  have h1 : qggPiecewise ((-y - 1) + y) = 0 := by rw [qggPiecewise_def]; split_ifs <;> linarith
  have h2 : qggPiecewise ((-y + 1) + y) = 0 := by rw [qggPiecewise_def]; split_ifs <;> linarith
  have hmid : qggPiecewise (((-y - 1) + (-y + 1)) / 2 + y) = 0 := by
    rw [qggPiecewise_def]; split_ifs <;> linarith
  simp only [qggExample_def, hmid, h1, h2]
  ring

private theorem hasDerivAt_qggUncoupled_x (x y : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ qggUncoupledExample x' y) (qggPiecewiseDeriv x) x := by
  simpa [qggUncoupledExample_def] using (hasDerivAt_qggPiecewise x).sub_const (qggPiecewise y)

private theorem hasDerivAt_qggUncoupled_y (x y : ℝ) :
    HasDerivAt (fun y' : ℝ ↦ qggUncoupledExample x y') (-qggPiecewiseDeriv y) y := by
  simpa [qggUncoupledExample_def] using (hasDerivAt_qggPiecewise y).const_sub (qggPiecewise x)

private theorem gradX_qggUncoupledExample (x y : ℝ) :
    gradX qggUncoupledExample x y = qggPiecewiseDeriv x :=
  gradX_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2
    (hasFDerivAt_of_hasDerivAt_real (hasDerivAt_qggUncoupled_x x y)))

private theorem gradY_qggUncoupledExample (x y : ℝ) :
    gradY qggUncoupledExample x y = -qggPiecewiseDeriv y :=
  gradY_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2
    (hasFDerivAt_of_hasDerivAt_real (hasDerivAt_qggUncoupled_y x y)))

/-- The uncoupled example `qggUncoupledExample` belongs to `ℱ(2, 2, 0, 0, 0)`. -/
theorem qggUncoupledExample_isSmoothConvexConcave :
    IsSmoothConvexConcave 2 2 0 0 0 qggUncoupledExample := by
  rw [isSmoothConvexConcave_iff]
  refine ⟨by norm_num, by norm_num, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    refine TauCeti.hasLipschitzGrad_iff.2 ⟨by norm_num, fun x ↦
      gradX_qggUncoupledExample x y ▸
        hasFDerivAt_of_hasDerivAt_real (hasDerivAt_qggUncoupled_x x y), fun x₁ x₂ ↦ ?_⟩
    rw [gradX_qggUncoupledExample, gradX_qggUncoupledExample]
    exact qggPiecewiseDeriv_lipschitz x₁ x₂
  · intro x
    refine TauCeti.hasLipschitzGrad_iff.2 ⟨by norm_num, fun y ↦
      gradY_qggUncoupledExample x y ▸
        hasFDerivAt_of_hasDerivAt_real (hasDerivAt_qggUncoupled_y x y), fun y₁ y₂ ↦ ?_⟩
    rw [gradY_qggUncoupledExample, gradY_qggUncoupledExample,
      show -qggPiecewiseDeriv y₁ - -qggPiecewiseDeriv y₂ =
        -(qggPiecewiseDeriv y₁ - qggPiecewiseDeriv y₂) by ring, norm_neg]
    exact qggPiecewiseDeriv_lipschitz y₁ y₂
  · intro x y₁ y₂; simp [gradX_qggUncoupledExample]
  · intro x₁ x₂ y; simp [gradY_qggUncoupledExample]
  · intro y
    rw [strongConvexOn_zero]
    refine convexOn_of_tangent (g := qggPiecewiseDeriv) fun x₁ x₂ ↦ ?_
    simp only [qggUncoupledExample_def]; linarith [qggPiecewise_tangent_le x₁ x₂]
  · intro x
    rw [strongConvexOn_zero]
    refine convexOn_of_tangent (g := qggPiecewiseDeriv) fun y₁ y₂ ↦ ?_
    simp only [qggUncoupledExample_def]; linarith [qggPiecewise_tangent_le y₁ y₂]

/-- The saddle-point set of `qggUncoupledExample` is `[-1, 1] × [-1, 1]`. -/
theorem qggUncoupledExample_saddlePointSet :
    saddlePointSet qggUncoupledExample =
      {z | |(WithLp.ofLp z).1| ≤ 1 ∧ |(WithLp.ofLp z).2| ≤ 1} := by
  ext z
  have hz : z = WithLp.toLp 2 ((WithLp.ofLp z).1, (WithLp.ofLp z).2) := rfl
  rw [hz, mem_saddlePointSet_iff_grad_eq_zero qggUncoupledExample_isSmoothConvexConcave]
  simp only [gradX_qggUncoupledExample, gradY_qggUncoupledExample, neg_eq_zero,
    mem_ofPred_eq, qggPiecewiseDeriv_def, abs_le]
  constructor
  · rintro ⟨hx, hy⟩; constructor <;> (split_ifs at hx hy <;> constructor <;> linarith)
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩; constructor <;> (split_ifs <;> linarith)

/-- The uncoupled example `qggUncoupledExample` satisfies quadratic gradient growth with
constant `μF = 2`. -/
theorem qggUncoupledExample_hasQuadraticGradientGrowth :
    HasQuadraticGradientGrowth 2 qggUncoupledExample := by
  have hsm := qggUncoupledExample_isSmoothConvexConcave
  have hcl := isClosed_saddlePointSet hsm
  have hcv := convex_saddlePointSet hsm
  have hsad := qggUncoupledExample_saddlePointSet
  have hne : (saddlePointSet qggUncoupledExample).Nonempty :=
    ⟨WithLp.toLp 2 (0, 0), by rw [hsad]; simp⟩
  rw [hasQuadraticGradientGrowth_iff]
  intro x y
  set xStar : ℝ := if x < -1 then -1 else if 1 < x then 1 else x
  set yStar : ℝ := if y < -1 then -1 else if 1 < y then 1 else y
  set p : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (xStar, yStar)
  have hp_eq : p = Optimization.metricProj (saddlePointSet qggUncoupledExample)
      (WithLp.toLp 2 (x, y)) := by
    refine (Optimization.eq_metricProj_iff hne hcl hcv).2 ⟨?_, fun w hw ↦ ?_⟩
    · rw [hsad]; simp only [mem_ofPred_eq, p, xStar, yStar, abs_le]
      constructor <;> (split_ifs <;> constructor <;> linarith)
    · rw [hsad] at hw; rcases hw with ⟨hw1, hw2⟩; rw [abs_le] at hw1 hw2
      rw [WithLp.prod_inner_apply]
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, p, RCLike.inner_apply, conj_trivial]
      have hx_le : ((WithLp.ofLp w).1 - xStar) * (x - xStar) ≤ 0 := by
        dsimp only [xStar]; split_ifs <;> nlinarith
      have hy_le : ((WithLp.ofLp w).2 - yStar) * (y - yStar) ≤ 0 := by
        dsimp only [yStar]; split_ifs <;> nlinarith
      linarith
  have hdist_sq : Metric.infDist (WithLp.toLp 2 (x, y)) (saddlePointSet qggUncoupledExample) ^ 2 =
      (x - xStar) ^ 2 + (y - yStar) ^ 2 := by
    rw [← norm_sub_metricProj_saddlePointSet hsm hne, ← hp_eq, prodLp_norm_sub_sq]
    simp [Real.norm_eq_abs]
  dsimp only
  rw [← hp_eq, hdist_sq, gradX_qggUncoupledExample, gradY_qggUncoupledExample]
  simp only [p, RCLike.inner_apply, conj_trivial]
  have h1 : 2 * (x - xStar) ^ 2 ≤ (x - xStar) * qggPiecewiseDeriv x := by
    rw [qggPiecewiseDeriv_def]; dsimp only [xStar]; split_ifs <;> nlinarith
  have h2 : 2 * (y - yStar) ^ 2 ≤ (y - yStar) * qggPiecewiseDeriv y := by
    rw [qggPiecewiseDeriv_def]; dsimp only [yStar]; split_ifs <;> nlinarith
  linarith

/-- The uncoupled example `qggUncoupledExample` is not strongly convex in `x` for any fixed `y`
and any `μ > 0`. -/
theorem qggUncoupledExample_not_strongConvex_x {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    ¬ StrongConvexOn univ μ (fun x ↦ qggUncoupledExample x y) := by
  refine not_strongConvexOn_of_flat (x₀ := -1) (x₁ := 1) hμ (by norm_num) ?_
  have h1 : qggPiecewise (-1) = 0 := by rw [qggPiecewise_def]; norm_num
  have h2 : qggPiecewise 1 = 0 := by rw [qggPiecewise_def]; norm_num
  have hmid : qggPiecewise (((-1 : ℝ) + 1) / 2) = 0 := by
    rw [show ((-1 : ℝ) + 1) / 2 = 0 by norm_num, qggPiecewise_def]; norm_num
  simp only [qggUncoupledExample_def, hmid, h1, h2]
  ring

/-- The uncoupled example `qggUncoupledExample` is not strongly concave in `y` for any fixed `x`
and any `μ > 0`. -/
theorem qggUncoupledExample_not_strongConcave_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    ¬ StrongConvexOn univ μ (fun y ↦ -qggUncoupledExample x y) := by
  refine not_strongConvexOn_of_flat (x₀ := -1) (x₁ := 1) hμ (by norm_num) ?_
  have h1 : qggPiecewise (-1) = 0 := by rw [qggPiecewise_def]; norm_num
  have h2 : qggPiecewise 1 = 0 := by rw [qggPiecewise_def]; norm_num
  have hmid : qggPiecewise (((-1 : ℝ) + 1) / 2) = 0 := by
    rw [show ((-1 : ℝ) + 1) / 2 = 0 by norm_num, qggPiecewise_def]; norm_num
  simp only [qggUncoupledExample_def, hmid, h1, h2]
  ring

end Examples

/-! ### Linear convergence under quadratic gradient growth -/

section Theorem33

/-- The contraction factor `gdaRateQGG L μF Lxy t` lies in `[0, 1)` on the admissible
step-length interval. -/
theorem gdaRateQGG_mem_Ico {L μF Lxy t : ℝ}
    (hμF : 0 < μF) (hμFL : μF ≤ L) (hLxy : 0 ≤ Lxy)
    (ht : t ∈ Ioo 0 (2 * μF / (L * μF + 2 * Lxy * Real.sqrt (μF * (L - μF)) + Lxy ^ 2))) :
    gdaRateQGG L μF Lxy t ∈ Ico 0 1 := by
  set D : ℝ := L * μF + 2 * Lxy * Real.sqrt (μF * (L - μF)) + Lxy ^ 2
  have hμ2_le_D : μF ^ 2 ≤ D := by
    have h1 : μF ^ 2 ≤ L * μF := by nlinarith
    have h2 : 0 ≤ 2 * Lxy * Real.sqrt (μF * (L - μF)) := by positivity
    dsimp only [D]; linarith [sq_nonneg Lxy]
  have hD : 0 < D := (sq_pos_of_pos hμF).trans_le hμ2_le_D
  have hrate : gdaRateQGG L μF Lxy t = D * t ^ 2 - 2 * μF * t + 1 := by
    rw [gdaRateQGG_def]; dsimp only [D]; ring
  rw [hrate, mem_Ico]
  constructor
  · have hmul : 0 ≤ D * (D * t ^ 2 - 2 * μF * t + 1) := by
      rw [show D * (D * t ^ 2 - 2 * μF * t + 1) = (D * t - μF) ^ 2 + (D - μF ^ 2) by ring]
      linarith [sq_nonneg (D * t - μF)]
    nlinarith
  · have ht_lt : D * t < 2 * μF := by linarith [(lt_div_iff₀ hD).1 ht.2]
    linarith [mul_neg_of_pos_of_neg ht.1 (sub_neg.2 ht_lt)]

private theorem qgg_pep_quad_nonpos {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (u g₁ g₂ g₃ : H) :
    let L := a ^ 2 + b ^ 2
    let μ := a ^ 2
    let α := t * (2 * t * a * b + μ * (L * t - 2) + t) + 1
    let γ₁ := a * t ^ 2 * (a * b + 1) / b
    let γ₂ := b * t ^ 2 * (a * b + 1) / a
    let γ₃ := t * (2 * a * b - t * (a ^ 3 * b + a * b ^ 3 + b ^ 2 - a ^ 2)) / (a * b)
    let γ₄ := t ^ 2 * (a * b + 1) / 2
    ‖u - t • g₁‖ ^ 2 - α * ‖u‖ ^ 2 +
      γ₁ * (-⟪g₃, u⟫ - 1 / (2 * L) * ‖g₁ - g₃‖ ^ 2) +
      γ₂ * (⟪g₁, u⟫ - 1 / (2 * L) * ‖g₃ - g₁‖ ^ 2) +
      γ₂ * (-(1 / (2 * L) * ‖g₂‖ ^ 2)) +
      γ₁ * (⟪g₂, u⟫ - 1 / (2 * L) * ‖g₂‖ ^ 2) +
      γ₃ * (⟪g₁, u⟫ - μ * ‖u‖ ^ 2) +
      2 * γ₄ * ‖u‖ ^ 2 - γ₄ * ‖g₁ - g₂‖ ^ 2 - γ₄ * ‖g₃‖ ^ 2 ≤ 0 := by
  dsimp only
  set L := a ^ 2 + b ^ 2
  set ζ₁ := a ^ 3 * t ^ 2 / b
  set ζ₂ := (a * b - 1) / (2 * a ^ 2)
  set ζ₃ := (a * b + 1) / (2 * a ^ 2)
  set ζ₄ := t ^ 2 * (a * b + 1) ^ 2 / (4 * a * b)
  have hid :
      ‖u - t • g₁‖ ^ 2 - (t * (2 * t * a * b + a ^ 2 * (L * t - 2) + t) + 1) * ‖u‖ ^ 2 +
        (a * t ^ 2 * (a * b + 1) / b) * (-⟪g₃, u⟫ - 1 / (2 * L) * ‖g₁ - g₃‖ ^ 2) +
        (b * t ^ 2 * (a * b + 1) / a) * (⟪g₁, u⟫ - 1 / (2 * L) * ‖g₃ - g₁‖ ^ 2) +
        (b * t ^ 2 * (a * b + 1) / a) * (-(1 / (2 * L) * ‖g₂‖ ^ 2)) +
        (a * t ^ 2 * (a * b + 1) / b) * (⟪g₂, u⟫ - 1 / (2 * L) * ‖g₂‖ ^ 2) +
        (t * (2 * a * b - t * (a ^ 3 * b + a * b ^ 3 + b ^ 2 - a ^ 2)) / (a * b)) *
          (⟪g₁, u⟫ - a ^ 2 * ‖u‖ ^ 2) +
        2 * (t ^ 2 * (a * b + 1) / 2) * ‖u‖ ^ 2 -
        (t ^ 2 * (a * b + 1) / 2) * ‖g₁ - g₂‖ ^ 2 -
        (t ^ 2 * (a * b + 1) / 2) * ‖g₃‖ ^ 2 =
      -ζ₁ * ‖u + ζ₂ • g₁ - ζ₃ • (g₂ - g₃)‖ ^ 2 - ζ₄ * ‖g₁ - g₂ - g₃‖ ^ 2 := by
    have h1 : ‖u - t • g₁‖ ^ 2 = ‖u‖ ^ 2 - 2 * t * ⟪u, g₁⟫ + t ^ 2 * ‖g₁‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have h2 : ‖g₁ - g₃‖ ^ 2 = ‖g₁‖ ^ 2 - 2 * ⟪g₁, g₃⟫ + ‖g₃‖ ^ 2 := norm_sub_sq_real g₁ g₃
    have h3 : ‖g₃ - g₁‖ ^ 2 = ‖g₁‖ ^ 2 - 2 * ⟪g₁, g₃⟫ + ‖g₃‖ ^ 2 := by rw [norm_sub_rev]; exact h2
    have h4 : ‖g₁ - g₂‖ ^ 2 = ‖g₁‖ ^ 2 - 2 * ⟪g₁, g₂⟫ + ‖g₂‖ ^ 2 := norm_sub_sq_real g₁ g₂
    have h5 : ‖g₁ - g₂ - g₃‖ ^ 2 =
        ‖g₁‖ ^ 2 + ‖g₂‖ ^ 2 + ‖g₃‖ ^ 2 - 2 * ⟪g₁, g₂⟫ - 2 * ⟪g₁, g₃⟫ + 2 * ⟪g₂, g₃⟫ := by
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]; ring
    have h6 : ‖u + ζ₂ • g₁ - ζ₃ • (g₂ - g₃)‖ ^ 2 =
        ‖u‖ ^ 2 + ζ₂ ^ 2 * ‖g₁‖ ^ 2 + ζ₃ ^ 2 * ‖g₂‖ ^ 2 + ζ₃ ^ 2 * ‖g₃‖ ^ 2 +
          2 * ζ₂ * ⟪u, g₁⟫ - 2 * ζ₃ * ⟪u, g₂⟫ + 2 * ζ₃ * ⟪u, g₃⟫ -
          2 * ζ₂ * ζ₃ * ⟪g₁, g₂⟫ + 2 * ζ₂ * ζ₃ * ⟪g₁, g₃⟫ - 2 * ζ₃ ^ 2 * ⟪g₂, g₃⟫ := by
      rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real,
        inner_add_left, real_inner_smul_right, real_inner_smul_right, inner_sub_right,
        inner_sub_right, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [h1, h2, h3, h4, h5, h6, real_inner_comm g₁ u, real_inner_comm g₂ u, real_inner_comm g₃ u]
    dsimp only [L, ζ₁, ζ₂, ζ₃, ζ₄]
    have hL : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    field_simp [ha.ne', hb.ne', hL]
    ring
  rw [hid]
  have hζ₁ : 0 ≤ ζ₁ := by positivity
  have hζ₄ : 0 ≤ ζ₄ := by positivity
  nlinarith [sq_nonneg ‖u + ζ₂ • g₁ - ζ₃ • (g₂ - g₃)‖, sq_nonneg ‖g₁ - g₂ - g₃‖]

section MainThm33

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem pep0_x {L : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave L L 1 0 0 func) (hL : 0 < L) (y : F) (u v : E) :
    0 ≤ func u y - func v y - ⟪gradX func v y, u - v⟫ -
      1 / (2 * L) * ‖gradX func u y - gradX func v y‖ ^ 2 := by
  have hp := h.pepInterpolationResidual_x_nonpos hL y u v
  rw [Optimization.pepInterpolationResidual_def] at hp
  have hfac : 1 / (2 * (1 - 0 / L)) *
      (1 / L * ‖gradX func u y - gradX func v y‖ ^ 2 + 0 * ‖u - v‖ ^ 2 -
        2 * 0 / L * ⟪gradX func v y - gradX func u y, v - u⟫) =
      1 / (2 * L) * ‖gradX func u y - gradX func v y‖ ^ 2 := by ring
  linarith

private theorem pep0_y {L : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave L L 1 0 0 func) (hL : 0 < L) (x : E) (u v : F) :
    0 ≤ func x v - func x u + ⟪gradY func x v, u - v⟫ -
      1 / (2 * L) * ‖(-gradY func x u) - (-gradY func x v)‖ ^ 2 := by
  have hp := h.pepInterpolationResidual_neg_y_nonpos hL x u v
  rw [Optimization.pepInterpolationResidual_def, inner_neg_left] at hp
  have hfac : 1 / (2 * (1 - 0 / L)) *
      (1 / L * ‖-gradY func x u - -gradY func x v‖ ^ 2 + 0 * ‖u - v‖ ^ 2 -
        2 * 0 / L * ⟪-gradY func x v - -gradY func x u, v - u⟫) =
      1 / (2 * L) * ‖-gradY func x u - -gradY func x v‖ ^ 2 := by ring
  linarith

private theorem sq_sub_sq_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : 0 ≤ v ^ 2 - u ^ 2 := by
  nlinarith

private theorem qgg_pep_linear_cancel
    {lhs rhs γ₁ γ₂ γ₃ γ₄ f11 f01 f10 f00 xA xB xC xD yA yB yC yD qX qY c1 c2 c3 c4
      nx ny : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hγ₃ : 0 ≤ γ₃) (hγ₄ : 0 ≤ γ₄)
    (he1 : 0 ≤ f11 - f01 + xA) (he2 : 0 ≤ f01 - f11 + xB)
    (he3 : 0 ≤ f10 - f00 + xC) (he4 : 0 ≤ f00 - f10 + xD)
    (he5 : 0 ≤ f10 - f11 + yA) (he6 : 0 ≤ f11 - f10 + yB)
    (he7 : 0 ≤ -f01 + f00 + yC) (he8 : 0 ≤ -f00 + f01 + yD)
    (hq : 0 ≤ qX + qY)
    (hc1 : 0 ≤ nx - c1) (hc2 : 0 ≤ nx - c2) (hc3 : 0 ≤ ny - c3) (hc4 : 0 ≤ ny - c4)
    (hsum : lhs - rhs +
      (γ₁ * xA + γ₂ * xB + γ₂ * xC + γ₁ * xD + γ₃ * qX + 2 * γ₄ * nx - γ₄ * c3 - γ₄ * c4) +
      (γ₁ * yA + γ₂ * yB + γ₂ * yC + γ₁ * yD + γ₃ * qY + 2 * γ₄ * ny - γ₄ * c1 - γ₄ * c2) ≤ 0) :
    lhs ≤ rhs := by
  have hpen : 0 ≤ γ₁ * (f11 - f01 + xA) + γ₂ * (f01 - f11 + xB) +
      γ₂ * (f10 - f00 + xC) + γ₁ * (f00 - f10 + xD) +
      γ₁ * (f10 - f11 + yA) + γ₂ * (f11 - f10 + yB) +
      γ₂ * (-f01 + f00 + yC) + γ₁ * (-f00 + f01 + yD) +
      γ₃ * (qX + qY) + γ₄ * (nx - c1) + γ₄ * (nx - c2) +
      γ₄ * (ny - c3) + γ₄ * (ny - c4) := by positivity
  have heq : γ₁ * (f11 - f01 + xA) + γ₂ * (f01 - f11 + xB) +
      γ₂ * (f10 - f00 + xC) + γ₁ * (f00 - f10 + xD) +
      γ₁ * (f10 - f11 + yA) + γ₂ * (f11 - f10 + yB) +
      γ₂ * (-f01 + f00 + yC) + γ₁ * (-f00 + f01 + yD) +
      γ₃ * (qX + qY) + γ₄ * (nx - c1) + γ₄ * (nx - c2) +
      γ₄ * (ny - c3) + γ₄ * (ny - c4) =
      (γ₁ * xA + γ₂ * xB + γ₂ * xC + γ₁ * xD + γ₃ * qX + 2 * γ₄ * nx - γ₄ * c3 - γ₄ * c4) +
      (γ₁ * yA + γ₂ * yB + γ₂ * yC + γ₁ * yD + γ₃ * qY + 2 * γ₄ * ny - γ₄ * c1 - γ₄ * c2) := by
    ring
  linarith

private theorem gda_one_step_rate_qgg_core {L μF t : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave L L 1 0 0 func)
    (h0 : WithLp.toLp 2 ((0 : E), (0 : F)) ∈ saddlePointSet func)
    (hμF : 0 < μF) (hμFL : μF < L)
    (ht : t ∈ Ioo 0 (2 * μF / (L * μF + 2 * Real.sqrt (μF * (L - μF)) + 1)))
    (x₁ : E) (y₁ : F)
    (hqgg1 : μF * (‖x₁‖ ^ 2 + ‖y₁‖ ^ 2) ≤ ⟪gradX func x₁ y₁, x₁⟫ - ⟪gradY func x₁ y₁, y₁⟫) :
    ‖x₁ - t • gradX func x₁ y₁‖ ^ 2 + ‖y₁ + t • gradY func x₁ y₁‖ ^ 2 ≤
      gdaRateQGG L μF 1 t * (‖x₁‖ ^ 2 + ‖y₁‖ ^ 2) := by
  set a : ℝ := Real.sqrt μF
  set b : ℝ := Real.sqrt (L - μF)
  have ha : 0 < a := Real.sqrt_pos.2 hμF
  have hb : 0 < b := Real.sqrt_pos.2 (sub_pos.2 hμFL)
  have ha2 : a ^ 2 = μF := Real.sq_sqrt hμF.le
  have hb2 : b ^ 2 = L - μF := Real.sq_sqrt (sub_pos.2 hμFL).le
  have hL_eq : L = a ^ 2 + b ^ 2 := by linarith
  have hL_pos : 0 < L := hμF.trans hμFL
  have hab : Real.sqrt (μF * (L - μF)) = a * b := Real.sqrt_mul hμF.le _
  have hα_eq : gdaRateQGG L μF 1 t =
      t * (2 * t * a * b + a ^ 2 * ((a ^ 2 + b ^ 2) * t - 2) + t) + 1 := by
    rw [gdaRateQGG_def, hab, ← ha2, hL_eq]; ring
  set γ₁ : ℝ := a * t ^ 2 * (a * b + 1) / b
  set γ₂ : ℝ := b * t ^ 2 * (a * b + 1) / a
  set γ₃ : ℝ := t * (2 * a * b - t * (a ^ 3 * b + a * b ^ 3 + b ^ 2 - a ^ 2)) / (a * b)
  set γ₄ : ℝ := t ^ 2 * (a * b + 1) / 2
  have hγ₁ : 0 ≤ γ₁ := by positivity
  have hγ₂ : 0 ≤ γ₂ := by positivity
  have hγ₄ : 0 ≤ γ₄ := by positivity
  have hγ₃ : 0 ≤ γ₃ := by
    set D : ℝ := a ^ 4 + a ^ 2 * b ^ 2 + 2 * a * b + 1
    have hD_pos : 0 < D := by positivity
    have hDt : D * t < 2 * a ^ 2 := by
      have ht2 := ht.2
      rw [show L * μF + 2 * Real.sqrt (μF * (L - μF)) + 1 = D by
        rw [hab, ← ha2, hL_eq]; dsimp only [D]; ring, ← ha2] at ht2
      linarith [(lt_div_iff₀ hD_pos).1 ht2]
    have hnum : 0 < 2 * a * b - t * (a ^ 3 * b + a * b ^ 3 + b ^ 2 - a ^ 2) := by
      set c : ℝ := a ^ 3 * b + a * b ^ 3 + b ^ 2 - a ^ 2
      rcases le_or_gt c 0 with hc | hc
      · nlinarith [ht.1]
      · have hpos_rhs : 0 < D * (2 * a * b) - 2 * a ^ 2 * c := by
          rw [show D * (2 * a * b) - 2 * a ^ 2 * c =
            2 * a ^ 2 * b ^ 2 + 2 * a * b + 2 * a ^ 4 by dsimp only [D, c]; ring]
          positivity
        nlinarith
    exact div_nonneg (mul_nonneg ht.1.le hnum.le) (mul_pos ha hb).le
  have hgx00 : gradX func 0 0 = 0 := gradX_eq_zero_of_mem_saddlePointSet h h0
  have hgy00 : gradY func 0 0 = 0 := gradY_eq_zero_of_mem_saddlePointSet h h0
  have he1 : 0 ≤ func x₁ y₁ - func 0 y₁ +
      (-⟪gradX func 0 y₁, x₁⟫ - 1 / (2 * L) * ‖gradX func x₁ y₁ - gradX func 0 y₁‖ ^ 2) := by
    have := pep0_x h hL_pos y₁ x₁ 0; simp only [sub_zero] at this; linarith
  have he2 : 0 ≤ func 0 y₁ - func x₁ y₁ +
      (⟪gradX func x₁ y₁, x₁⟫ - 1 / (2 * L) * ‖gradX func 0 y₁ - gradX func x₁ y₁‖ ^ 2) := by
    have := pep0_x h hL_pos y₁ 0 x₁; simp only [zero_sub, inner_neg_right] at this; linarith
  have he3 : 0 ≤ func x₁ 0 - func 0 0 + -(1 / (2 * L) * ‖gradX func x₁ 0‖ ^ 2) := by
    have := pep0_x h hL_pos 0 x₁ 0; simp only [hgx00, inner_zero_left, sub_zero] at this; linarith
  have he4 : 0 ≤ func 0 0 - func x₁ 0 +
      (⟪gradX func x₁ 0, x₁⟫ - 1 / (2 * L) * ‖gradX func x₁ 0‖ ^ 2) := by
    have := pep0_x h hL_pos 0 0 x₁
    simp only [hgx00, zero_sub, inner_neg_right, norm_neg] at this; linarith
  have he5 : 0 ≤ func x₁ 0 - func x₁ y₁ +
      (⟪gradY func x₁ 0, y₁⟫ - 1 / (2 * L) * ‖-gradY func x₁ y₁ - -gradY func x₁ 0‖ ^ 2) := by
    have := pep0_y h hL_pos x₁ y₁ 0; simp only [sub_zero] at this; linarith
  have he6 : 0 ≤ func x₁ y₁ - func x₁ 0 +
      (-⟪gradY func x₁ y₁, y₁⟫ - 1 / (2 * L) * ‖-gradY func x₁ 0 - -gradY func x₁ y₁‖ ^ 2) := by
    have := pep0_y h hL_pos x₁ 0 y₁; simp only [zero_sub, inner_neg_right] at this; linarith
  have he7 : 0 ≤ -func 0 y₁ + func 0 0 + -(1 / (2 * L) * ‖-gradY func 0 y₁‖ ^ 2) := by
    have := pep0_y h hL_pos 0 y₁ 0
    simp only [hgy00, neg_zero, sub_zero, inner_zero_left, add_zero] at this; linarith
  have he8 : 0 ≤ -func 0 0 + func 0 y₁ +
      (-⟪gradY func 0 y₁, y₁⟫ - 1 / (2 * L) * ‖-gradY func 0 y₁‖ ^ 2) := by
    have := pep0_y h hL_pos 0 0 y₁
    simp only [hgy00, neg_zero, zero_sub, inner_neg_right, norm_neg] at this
    rw [norm_neg]; linarith
  have hc1 : 0 ≤ ‖x₁‖ ^ 2 - ‖-gradY func x₁ y₁ - -gradY func 0 y₁‖ ^ 2 := by
    refine sq_sub_sq_nonneg (norm_nonneg _) ?_
    rw [show -gradY func x₁ y₁ - -gradY func 0 y₁ = -(gradY func x₁ y₁ - gradY func 0 y₁) by abel,
      norm_neg]
    simpa using h.gradY_lipschitz_x 0 x₁ y₁
  have hc2 : 0 ≤ ‖x₁‖ ^ 2 - ‖-gradY func x₁ 0‖ ^ 2 := by
    refine sq_sub_sq_nonneg (norm_nonneg _) ?_
    rw [norm_neg]; simpa [hgy00] using h.gradY_lipschitz_x 0 x₁ 0
  have hc3 : 0 ≤ ‖y₁‖ ^ 2 - ‖gradX func x₁ y₁ - gradX func x₁ 0‖ ^ 2 :=
    sq_sub_sq_nonneg (norm_nonneg _) (by simpa using h.gradX_lipschitz_y x₁ 0 y₁)
  have hc4 : 0 ≤ ‖y₁‖ ^ 2 - ‖gradX func 0 y₁‖ ^ 2 :=
    sq_sub_sq_nonneg (norm_nonneg _) (by simpa [hgx00] using h.gradX_lipschitz_y 0 0 y₁)
  have hqx := qgg_pep_quad_nonpos ha hb (t := t)
    x₁ (gradX func x₁ y₁) (gradX func x₁ 0) (gradX func 0 y₁)
  have hqy := qgg_pep_quad_nonpos ha hb (t := t)
    y₁ (-gradY func x₁ y₁) (-gradY func 0 y₁) (-gradY func x₁ 0)
  dsimp only at hqx hqy
  rw [show y₁ - t • -gradY func x₁ y₁ = y₁ + t • gradY func x₁ y₁ by
      rw [smul_neg, sub_neg_eq_add],
    inner_neg_left, inner_neg_left, inner_neg_left, neg_neg] at hqy
  refine qgg_pep_linear_cancel hγ₁ hγ₂ hγ₃ hγ₄ he1 he2 he3 he4 he5 he6 he7 he8
    (by linarith : 0 ≤ (⟪gradX func x₁ y₁, x₁⟫ - μF * ‖x₁‖ ^ 2) +
      (-⟪gradY func x₁ y₁, y₁⟫ - μF * ‖y₁‖ ^ 2))
    hc1 hc2 hc3 hc4 ?_
  rw [hα_eq, hL_eq, ← ha2, mul_add]
  dsimp only [γ₁, γ₂, γ₃, γ₄]
  linarith [hqx, hqy]

private theorem gda_one_step_rate_qgg_strict {L Lxy μF t : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave L L Lxy 0 0 func)
    (hne : (saddlePointSet func).Nonempty)
    (hqgg : HasQuadraticGradientGrowth μF func)
    (hμF : 0 < μF) (hμFL : μF < L) (hLxy : 0 < Lxy)
    (ht : t ∈ Ioo 0 (2 * μF / (L * μF + 2 * Lxy * Real.sqrt (μF * (L - μF)) + Lxy ^ 2)))
    (z₁ : WithLp 2 (E × F)) :
    Metric.infDist (gdaStep func t z₁) (saddlePointSet func) ^ 2 ≤
      gdaRateQGG L μF Lxy t * Metric.infDist z₁ (saddlePointSet func) ^ 2 := by
  set p := Optimization.metricProj (saddlePointSet func) z₁
  set xStar : E := (WithLp.ofLp p).1
  set yStar : F := (WithLp.ofLp p).2
  set x₁ : E := (WithLp.ofLp z₁).1
  set y₁ : F := (WithLp.ofLp z₁).2
  have hp_mem : p ∈ saddlePointSet func :=
    Optimization.metricProj_mem hne (isClosed_saddlePointSet h) (convex_saddlePointSet h) z₁
  set func' : E → F → ℝ := fun x y ↦ (1 / Lxy) * func (x + xStar) (y + yStar)
  have hsc := (h.translate xStar yStar).const_mul (one_div_pos.2 hLxy)
  have h' : IsSmoothConvexConcave (L / Lxy) (L / Lxy) 1 0 0 func' := by
    rwa [show 1 / Lxy * L = L / Lxy by ring, one_div_mul_cancel hLxy.ne', mul_zero] at hsc
  have hgx' : ∀ x y, gradX func' x y = (1 / Lxy) • gradX func (x + xStar) (y + yStar) := by
    intro x y
    have htr : HasFDerivAt (fun x' ↦ func (x' + xStar) (y + yStar))
        (innerSL ℝ (gradX func (x + xStar) (y + yStar))) x := by
      simpa [Function.comp_def] using ((h.hasLipschitzGrad_x (y + yStar)).hasFDerivAt
        (x + xStar)).comp x ((hasFDerivAt_id x).add_const xStar)
    have hfd : HasFDerivAt (fun x' ↦ func' x' y)
        (innerSL ℝ ((1 / Lxy) • gradX func (x + xStar) (y + yStar))) x := by
      convert htr.const_mul (1 / Lxy) using 1; ext v; simp
    exact gradX_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 hfd)
  have hgy' : ∀ x y, gradY func' x y = (1 / Lxy) • gradY func (x + xStar) (y + yStar) := by
    intro x y
    have htr : HasFDerivAt (fun y' ↦ func (x + xStar) (y' + yStar))
        (innerSL ℝ (gradY func (x + xStar) (y + yStar))) y := by
      simpa [Function.comp_def] using ((h.hasLipschitzGrad_y (x + xStar)).hasFDerivAt
        (y + yStar)).comp y ((hasFDerivAt_id y).add_const yStar)
    have hfd : HasFDerivAt (fun y' ↦ func' x y')
        (innerSL ℝ ((1 / Lxy) • gradY func (x + xStar) (y + yStar))) y := by
      convert htr.const_mul (1 / Lxy) using 1; ext v; simp
    exact gradY_eq_of_hasGradientAt (hasGradientAt_iff_hasFDerivAt_innerSL.2 hfd)
  have h0 : WithLp.toLp 2 ((0 : E), (0 : F)) ∈ saddlePointSet func' := by
    rw [mem_saddlePointSet_iff_grad_eq_zero h', hgx', hgy']
    have ⟨hx0, hy0⟩ := (mem_saddlePointSet_iff_grad_eq_zero h xStar yStar).1 hp_mem
    simp [hx0, hy0]
  have hsqrt : Real.sqrt (μF / Lxy * (L / Lxy - μF / Lxy)) =
      Real.sqrt (μF * (L - μF)) / Lxy := by
    rw [show μF / Lxy * (L / Lxy - μF / Lxy) = μF * (L - μF) / Lxy ^ 2 by ring,
      Real.sqrt_div (mul_nonneg hμF.le (sub_nonneg.2 hμFL.le)), Real.sqrt_sq hLxy.le]
  have ht' : Lxy * t ∈ Ioo 0 (2 * (μF / Lxy) /
      (L / Lxy * (μF / Lxy) + 2 * Real.sqrt (μF / Lxy * (L / Lxy - μF / Lxy)) + 1)) := by
    refine ⟨mul_pos hLxy ht.1, ?_⟩
    rw [hsqrt]
    have hD : L * μF + 2 * Lxy * Real.sqrt (μF * (L - μF)) + Lxy ^ 2 ≠ 0 := by
      have h1 : 0 < L * μF := mul_pos (hμF.trans hμFL) hμF
      have h2 : 0 ≤ 2 * Lxy * Real.sqrt (μF * (L - μF)) := by positivity
      linarith [sq_nonneg Lxy]
    rw [show 2 * (μF / Lxy) /
        (L / Lxy * (μF / Lxy) + 2 * (Real.sqrt (μF * (L - μF)) / Lxy) + 1) =
        Lxy * (2 * μF / (L * μF + 2 * Lxy * Real.sqrt (μF * (L - μF)) + Lxy ^ 2)) by
      field_simp [hLxy.ne', hD]]
    exact mul_lt_mul_of_pos_left ht.2 hLxy
  have hd1 : Metric.infDist z₁ (saddlePointSet func) ^ 2 =
      ‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2 := by
    rw [← norm_sub_metricProj_saddlePointSet h hne z₁, prodLp_norm_sub_sq' z₁ p]
  have hqgg1 : μF / Lxy * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2) ≤
      ⟪gradX func' (x₁ - xStar) (y₁ - yStar), x₁ - xStar⟫ -
        ⟪gradY func' (x₁ - xStar) (y₁ - yStar), y₁ - yStar⟫ := by
    have hq := (hasQuadraticGradientGrowth_iff.1 hqgg) x₁ y₁
    dsimp only at hq
    rw [show WithLp.toLp 2 (x₁, y₁) = z₁ from rfl, hd1] at hq
    change μF * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2) ≤
      ⟪gradX func x₁ y₁, x₁ - xStar⟫ - ⟪gradY func x₁ y₁, y₁ - yStar⟫ at hq
    rw [hgx', hgy', sub_add_cancel, sub_add_cancel, real_inner_smul_left, real_inner_smul_left]
    have hmul := mul_le_mul_of_nonneg_left hq (one_div_nonneg.2 hLxy.le)
    have hlhs : μF / Lxy * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2) =
        1 / Lxy * (μF * (‖x₁ - xStar‖ ^ 2 + ‖y₁ - yStar‖ ^ 2)) := by ring
    linarith
  have hcore := gda_one_step_rate_qgg_core h' h0 (div_pos hμF hLxy)
    (div_lt_div_of_pos_right hμFL hLxy) ht' (x₁ - xStar) (y₁ - yStar) hqgg1
  have hrate_eq : gdaRateQGG (L / Lxy) (μF / Lxy) 1 (Lxy * t) = gdaRateQGG L μF Lxy t := by
    rw [gdaRateQGG_def, gdaRateQGG_def, hsqrt]; field_simp [hLxy.ne']
  have hlhs_eq :
      ‖(x₁ - xStar) - (Lxy * t) • gradX func' (x₁ - xStar) (y₁ - yStar)‖ ^ 2 +
        ‖(y₁ - yStar) + (Lxy * t) • gradY func' (x₁ - xStar) (y₁ - yStar)‖ ^ 2 =
      ‖gdaStep func t z₁ - p‖ ^ 2 := by
    rw [hgx', hgy', sub_add_cancel, sub_add_cancel, smul_smul, smul_smul,
      show Lxy * t * (1 / Lxy) = t by field_simp [hLxy.ne'],
      prodLp_norm_sub_sq' (gdaStep func t z₁) p,
      show (WithLp.ofLp (gdaStep func t z₁)).1 - xStar =
        (x₁ - xStar) - t • gradX func x₁ y₁ by simp only [gdaStep_def]; abel,
      show (WithLp.ofLp (gdaStep func t z₁)).2 - yStar =
        (y₁ - yStar) + t • gradY func x₁ y₁ by simp only [gdaStep_def]; abel]
  have hd2 : Metric.infDist (gdaStep func t z₁) (saddlePointSet func) ^ 2 ≤
      ‖gdaStep func t z₁ - p‖ ^ 2 := by
    have hle : Metric.infDist (gdaStep func t z₁) (saddlePointSet func) ≤
        ‖gdaStep func t z₁ - p‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hp_mem
    nlinarith [Metric.infDist_nonneg (x := gdaStep func t z₁) (s := saddlePointSet func)]
  rw [hlhs_eq, hrate_eq, ← hd1] at hcore
  exact hd2.trans hcore

/-- One-step linear convergence rate of gradient descent-ascent under quadratic gradient
growth. -/
theorem gda_one_step_rate_qgg {Lx Ly Lxy μF t : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy 0 0 func)
    (hne : (saddlePointSet func).Nonempty)
    (hqgg : HasQuadraticGradientGrowth μF func) (hμF : 0 < μF)
    (ht : t ∈ Ioo 0 (2 * μF /
      (max Lx Ly * μF + 2 * Lxy * Real.sqrt (μF * (max Lx Ly - μF)) + Lxy ^ 2)))
    (z₁ : WithLp 2 (E × F)) :
    Metric.infDist (gdaStep func t z₁) (saddlePointSet func) ^ 2 ≤
      gdaRateQGG (max Lx Ly) μF Lxy t * Metric.infDist z₁ (saddlePointSet func) ^ 2 := by
  by_cases huniv : saddlePointSet func = univ
  · rw [huniv, Metric.infDist_zero_of_mem (mem_univ _), Metric.infDist_zero_of_mem (mem_univ _)]
    simp
  · have hproper : ∃ x : E, ∃ y : F, WithLp.toLp 2 (x, y) ∉ saddlePointSet func := by
      by_contra hno; push Not at hno
      exact huniv (eq_univ_of_forall fun z ↦ hno (WithLp.ofLp z).1 (WithLp.ofLp z).2)
    set L : ℝ := max Lx Ly
    have hμFL : μF ≤ L := muF_le_max_of_qgg h hne hqgg hproper
    set g : ℝ → ℝ := fun ε ↦
      (L + ε) * μF + 2 * (Lxy + ε) * Real.sqrt (μF * ((L + ε) - μF)) + (Lxy + ε) ^ 2
    have hg0_eq : g 0 = L * μF + 2 * Lxy * Real.sqrt (μF * (L - μF)) + Lxy ^ 2 := by
      simp only [g, add_zero]
    have hg0_pos : 0 < g 0 := by
      rw [hg0_eq]
      have h1 : 0 < L * μF := mul_pos (hμF.trans_le hμFL) hμF
      have h2 : 0 ≤ 2 * Lxy * Real.sqrt (μF * (L - μF)) := by have := h.lxy_nonneg; positivity
      linarith [sq_nonneg Lxy]
    have htg0 : t * g 0 < 2 * μF := by
      have ht2 := ht.2; rw [← hg0_eq] at ht2; linarith [(lt_div_iff₀ hg0_pos).1 ht2]
    have htg_cont : Continuous (fun ε ↦ t * g ε) := by dsimp only [g]; fun_prop
    have hev_t : ∀ᶠ ε in 𝓝 (0 : ℝ), t * g ε < 2 * μF :=
      htg_cont.continuousAt.eventually (Iio_mem_nhds htg0)
    have hrate_cont : Continuous (fun ε ↦ gdaRateQGG (L + ε) μF (Lxy + ε) t *
        Metric.infDist z₁ (saddlePointSet func) ^ 2) :=
      (show Continuous (fun ε ↦ gdaRateQGG (L + ε) μF (Lxy + ε) t) by
        simp only [gdaRateQGG_def]; fun_prop).mul continuous_const
    have htend : Tendsto (fun ε ↦ gdaRateQGG (L + ε) μF (Lxy + ε) t *
        Metric.infDist z₁ (saddlePointSet func) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (gdaRateQGG L μF Lxy t *
          Metric.infDist z₁ (saddlePointSet func) ^ 2)) := by
      simpa only [add_zero] using (hrate_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [hev_t.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hεt hεpos
    have hε0 : 0 < ε := hεpos
    have hLε : IsSmoothConvexConcave (L + ε) (L + ε) (Lxy + ε) 0 0 func :=
      h.mono (by linarith [le_max_left Lx Ly]) (by linarith [le_max_right Lx Ly])
        (by linarith) le_rfl le_rfl le_rfl le_rfl
    have hgε_pos : 0 < g ε := by
      dsimp only [g]
      have h1 : 0 < (L + ε) * μF := mul_pos (by linarith) hμF
      have h2 : 0 ≤ 2 * (Lxy + ε) * Real.sqrt (μF * ((L + ε) - μF)) := by
        have := h.lxy_nonneg; positivity
      linarith [sq_nonneg (Lxy + ε)]
    exact gda_one_step_rate_qgg_strict hLε hne hqgg hμF (by linarith) (by linarith [h.lxy_nonneg])
      ⟨ht.1, (lt_div_iff₀ hgε_pos).2 (by linarith)⟩ z₁

/-- `k`-iteration linear convergence bound for gradient descent-ascent under quadratic
gradient growth. -/
theorem gda_iter_rate_qgg {Lx Ly Lxy μF t : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy 0 0 func)
    (hne : (saddlePointSet func).Nonempty)
    (hqgg : HasQuadraticGradientGrowth μF func) (hμF : 0 < μF)
    (ht : t ∈ Ioo 0 (2 * μF /
      (max Lx Ly * μF + 2 * Lxy * Real.sqrt (μF * (max Lx Ly - μF)) + Lxy ^ 2)))
    (k : ℕ) (z₁ : WithLp 2 (E × F)) :
    Metric.infDist (gdaIter func t k z₁) (saddlePointSet func) ^ 2 ≤
      gdaRateQGG (max Lx Ly) μF Lxy t ^ k * Metric.infDist z₁ (saddlePointSet func) ^ 2 := by
  by_cases huniv : saddlePointSet func = univ
  · rw [huniv, Metric.infDist_zero_of_mem (mem_univ _), Metric.infDist_zero_of_mem (mem_univ _)]
    simp
  · have hproper : ∃ x : E, ∃ y : F, WithLp.toLp 2 (x, y) ∉ saddlePointSet func := by
      by_contra hno; push Not at hno
      exact huniv (eq_univ_of_forall fun z ↦ hno (WithLp.ofLp z).1 (WithLp.ofLp z).2)
    have hα0 : 0 ≤ gdaRateQGG (max Lx Ly) μF Lxy t :=
      (gdaRateQGG_mem_Ico hμF (muF_le_max_of_qgg h hne hqgg hproper) h.lxy_nonneg ht).1
    induction k with
    | zero => simp
    | succ k ih =>
      rw [gdaIter_succ, pow_succ' (gdaRateQGG (max Lx Ly) μF Lxy t) k, mul_assoc]
      exact (gda_one_step_rate_qgg h hne hqgg hμF ht _).trans
        (mul_le_mul_of_nonneg_left ih hα0)

end MainThm33

end Theorem33

/-! ### Converse: linear convergence implies quadratic gradient growth -/

section Theorem34

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- If one step of gradient descent-ascent with step length `t > 0` contracts squared distance
to `S⋆` by a factor `α ∈ [0, 1)` for every starting point, then `func` satisfies quadratic
gradient growth with constant `(1 - α) / (2 t)`. -/
theorem hasQuadraticGradientGrowth_of_linear_convergence {Lx Ly Lxy t α : ℝ}
    {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy 0 0 func)
    (hne : (saddlePointSet func).Nonempty)
    (ht : 0 < t) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hlin : ∀ z : WithLp 2 (E × F),
      Metric.infDist (gdaStep func t z) (saddlePointSet func) ^ 2 ≤
        α * Metric.infDist z (saddlePointSet func) ^ 2) :
    HasQuadraticGradientGrowth ((1 - α) / (2 * t)) func := by
  have hcl := isClosed_saddlePointSet h
  have hcv := convex_saddlePointSet h
  rw [hasQuadraticGradientGrowth_iff]
  intro x y
  set z₁ : WithLp 2 (E × F) := WithLp.toLp 2 (x, y)
  set z₂ : WithLp 2 (E × F) := gdaStep func t z₁
  set p₁ : WithLp 2 (E × F) := Optimization.metricProj (saddlePointSet func) z₁
  set p₂ : WithLp 2 (E × F) := Optimization.metricProj (saddlePointSet func) z₂
  have hd₁ : ‖z₁ - p₁‖ = Metric.infDist z₁ (saddlePointSet func) :=
    norm_sub_metricProj_saddlePointSet h hne z₁
  have hd₂ : ‖z₂ - p₂‖ = Metric.infDist z₂ (saddlePointSet func) :=
    norm_sub_metricProj_saddlePointSet h hne z₂
  have hnorm_le : ‖z₂ - p₂‖ ≤ Real.sqrt α * ‖z₁ - p₁‖ := by
    have hsq := hlin z₁
    rw [← hd₁, ← hd₂] at hsq
    have hsq' : ‖z₂ - p₂‖ ^ 2 ≤ (Real.sqrt α * ‖z₁ - p₁‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hα0]; exact hsq
    nlinarith [norm_nonneg (z₂ - p₂), mul_nonneg (Real.sqrt_nonneg α) (norm_nonneg (z₁ - p₁))]
  have hproj : ⟪z₁ - p₁, p₂ - p₁⟫ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hne hcl hcv z₁
      (Optimization.metricProj_mem hne hcl hcv z₂)
  have hstep : z₂ = z₁ - t • saddleOperator func z₁ := by
    apply WithLp.ofLp_injective; apply Prod.ext
    · simp [z₂, gdaStep_def, saddleOperator_def]
    · simp [z₂, gdaStep_def, saddleOperator_def, sub_neg_eq_add]
  have hexpand : ⟪z₁ - p₁, z₂ - p₂⟫ =
      ‖z₁ - p₁‖ ^ 2 - t * ⟪saddleOperator func z₁, z₁ - p₁⟫ - ⟪z₁ - p₁, p₂ - p₁⟫ := by
    rw [show z₂ - p₂ = (z₁ - p₁) - t • saddleOperator func z₁ - (p₂ - p₁) by rw [hstep]; abel,
      inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_smul_right, real_inner_comm (z₁ - p₁)]
  have hcs : ⟪z₁ - p₁, z₂ - p₂⟫ ≤ Real.sqrt α * ‖z₁ - p₁‖ ^ 2 :=
    (real_inner_le_norm _ _).trans <| by
      nlinarith [mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg (z₁ - p₁))]
  have hsqrt_le : Real.sqrt α ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hα1.le
  have hhalf : (1 - α) / 2 ≤ 1 - Real.sqrt α := by
    have hfac : 1 - α = (1 - Real.sqrt α) * (1 + Real.sqrt α) := by nlinarith [Real.sq_sqrt hα0]
    nlinarith [Real.sqrt_nonneg α]
  have hmain : (1 - α) / 2 * ‖z₁ - p₁‖ ^ 2 ≤ t * ⟪saddleOperator func z₁, z₁ - p₁⟫ :=
    (mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)).trans (by linarith)
  have hdiv : (1 - α) / (2 * t) * ‖z₁ - p₁‖ ^ 2 ≤ ⟪saddleOperator func z₁, z₁ - p₁⟫ := by
    rw [show (1 - α) / (2 * t) * ‖z₁ - p₁‖ ^ 2 = ((1 - α) / 2 * ‖z₁ - p₁‖ ^ 2) / t by ring]
    exact (div_le_iff₀ ht).2 (by linarith)
  have hinner : ⟪saddleOperator func z₁, z₁ - p₁⟫ =
      ⟪gradX func x y, x - (WithLp.ofLp p₁).1⟫ -
        ⟪gradY func x y, y - (WithLp.ofLp p₁).2⟫ := by
    rw [WithLp.prod_inner_apply]
    simp only [saddleOperator_def, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
      inner_neg_left, z₁]
    ring
  dsimp only; rw [← hd₁, ← hinner]; exact hdiv

/-- Existential form of the converse: linear convergence of gradient descent-ascent implies
that `func` satisfies quadratic gradient growth for some `μF > 0`. -/
theorem exists_qgg_of_linear_convergence {Lx Ly Lxy t α : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy 0 0 func)
    (hne : (saddlePointSet func).Nonempty)
    (ht : 0 < t) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hlin : ∀ z : WithLp 2 (E × F),
      Metric.infDist (gdaStep func t z) (saddlePointSet func) ^ 2 ≤
        α * Metric.infDist z (saddlePointSet func) ^ 2) :
    ∃ μF : ℝ, 0 < μF ∧ HasQuadraticGradientGrowth μF func :=
  ⟨(1 - α) / (2 * t), div_pos (sub_pos.2 hα1) (by positivity),
    hasQuadraticGradientGrowth_of_linear_convergence h hne ht hα0 hα1 hlin⟩

/-- Multi-iteration form of the converse (Theorem 3.4): if `k`-step GDA iterates converge
linearly with rate `α ∈ [0, 1)` from any initial point, then `func` satisfies quadratic gradient
growth for some `μF > 0`. -/
theorem exists_qgg_of_iter_linear_convergence {Lx Ly Lxy t α : ℝ} {func : E → F → ℝ}
    (h : IsSmoothConvexConcave Lx Ly Lxy 0 0 func)
    (hne : (saddlePointSet func).Nonempty)
    (ht : 0 < t) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hlin : ∀ (k : ℕ) (z : WithLp 2 (E × F)),
      Metric.infDist (gdaIter func t k z) (saddlePointSet func) ^ 2 ≤
        α ^ k * Metric.infDist z (saddlePointSet func) ^ 2) :
    ∃ μF : ℝ, 0 < μF ∧ HasQuadraticGradientGrowth μF func :=
  exists_qgg_of_linear_convergence h hne ht hα0 hα1 fun z ↦ by
    simpa [gdaIter_def] using hlin 1 z

end Theorem34

/-- Joint non-vacuity witness for Section 3 (`gda_one_step_rate_qgg`,
`exists_qgg_of_linear_convergence`): the coupled non-strongly-convex function `qggExample`
belongs to `ℱ(2, 4, 2, 0, 0)`, has quadratic gradient growth with `μF = 1`, nonempty `S⋆`, and an
admissible step size `t ∈ (0, T_max)` yielding global one-step contraction with factor
`gdaRateQGG 4 1 2 t ∈ [0, 1)`. -/
theorem qgg_section3_nonvacuity_witness :
    let t : ℝ := 1 / 12
    IsSmoothConvexConcave 2 4 2 0 0 qggExample ∧
    (saddlePointSet qggExample).Nonempty ∧
    HasQuadraticGradientGrowth 1 qggExample ∧
    t ∈ Ioo 0 (2 * 1 / (max (2 : ℝ) 4 * 1 +
      2 * 2 * Real.sqrt (1 * (max (2 : ℝ) 4 - 1)) + 2 ^ 2)) ∧
    gdaRateQGG (max 2 4) 1 2 t ∈ Ico 0 1 ∧
    (∀ z : WithLp 2 (ℝ × ℝ),
      Metric.infDist (gdaStep qggExample t z) (saddlePointSet qggExample) ^ 2 ≤
        gdaRateQGG (max 2 4) 1 2 t * Metric.infDist z (saddlePointSet qggExample) ^ 2) := by
  intro t
  have hsm := qggExample_isSmoothConvexConcave
  have hne : (saddlePointSet qggExample).Nonempty :=
    ⟨WithLp.toLp 2 (0, 0), by rw [qggExample_saddlePointSet]; simp⟩
  have hqgg := qggExample_hasQuadraticGradientGrowth
  have hT : t ∈ Ioo 0 (2 * 1 / (max (2 : ℝ) 4 * 1 +
      2 * 2 * Real.sqrt (1 * (max (2 : ℝ) 4 - 1)) + 2 ^ 2)) := by
    refine ⟨by norm_num, ?_⟩
    rw [show max (2 : ℝ) 4 = 4 by norm_num]
    have hsqrt : Real.sqrt (1 * (4 - 1)) ≤ 2 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
    rw [lt_div_iff₀ (by positivity [Real.sqrt_nonneg (1 * (4 - 1))])]
    dsimp only [t]
    calc (1 / 12 : ℝ) * (4 * 1 + 2 * 2 * Real.sqrt (1 * (4 - 1)) + 2 ^ 2)
        ≤ (1 / 12 : ℝ) * (4 * 1 + 2 * 2 * 2 + 2 ^ 2) := by
          gcongr
      _ = 4 / 3 := by norm_num
      _ < 2 * 1 := by norm_num
  have hrate : gdaRateQGG (max 2 4) 1 2 t ∈ Ico 0 1 := by
    refine gdaRateQGG_mem_Ico (by norm_num) ?_ (by norm_num) hT
    norm_num
  refine ⟨hsm, hne, hqgg, hT, hrate, fun z ↦ gda_one_step_rate_qgg hsm hne hqgg (by norm_num) hT z⟩

end Papers.arxiv_2209_01272
