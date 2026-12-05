module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiheng Wei, Linlin Zhao, Kai Cao, Jinde
   Cao, "Some useful inequalities for nabla tempered fractional calculus", arXiv:2212.04104,
   https://arxiv.org/abs/2212.04104. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04104.ComparisonPrinciples
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Basic.Real.Sign

/-!
# Tempered Nabla Fractional Difference Inequalities

This module formalizes the tempered nabla fractional difference inequalities (`Theorem 3.6`--
`Theorem 3.9`, `Theorem 3.11`, and `Corollary 1`--`Corollary 3` in Section 3 of
`arXiv:2212.04104v1`), together with chain-rule and subgradient scaling equivalences, verified
counterexamples, and sharp repaired statements for `Theorem 3.6`--`Theorem 3.9`, `Corollary 1`,
and `Corollary 3`.

## Main declarations

* `Papers.arxiv_2212_04104.IsSubgradientAt`,
  `Papers.arxiv_2212_04104.IsSupergradientAt`,
  `Papers.arxiv_2212_04104.isSubgradientAt_of_hasGradientAt_convexOn`,
  `Papers.arxiv_2212_04104.isSupergradientAt_of_hasGradientAt_concaveOn`,
  `Papers.arxiv_2212_04104.hasGradientAt_inv_mul_comp_smul_iff`,
  `Papers.arxiv_2212_04104.isSubgradientAt_inv_mul_comp_smul_iff`,
  `Papers.arxiv_2212_04104.isSubgradientAt_inv_mul_comp_smul_of_neg_iff`:
  convex subgradient / concave supergradient support predicates, gradient bridges, and chain-rule /
  subgradient scaling equivalences for `u ↦ c⁻¹ * W (c • u)` on real inner product spaces.
* `Papers.arxiv_2212_04104.temperedCaputoNabla_subgradient_le`,
  `Papers.arxiv_2212_04104.temperedRLNabla_subgradient_le`,
  `Papers.arxiv_2212_04104.temperedGLNabla_subgradient_le`:
  sharp repaired nonsmooth convex inequalities (`Theorem 3.7`) for `w > 0`.
* `Papers.arxiv_2212_04104.temperedCaputoNabla_convex_gradient_le`,
  `Papers.arxiv_2212_04104.temperedRLNabla_convex_gradient_le`,
  `Papers.arxiv_2212_04104.temperedGLNabla_convex_gradient_le`:
  sharp repaired differentiable convex inequalities (`Theorem 3.6`) for
  `w > 0`.
* `Papers.arxiv_2212_04104.temperedCaputoNabla_convex_prod_gradient_le`,
  `Papers.arxiv_2212_04104.temperedRLNabla_convex_prod_gradient_le`,
  `Papers.arxiv_2212_04104.temperedGLNabla_convex_prod_gradient_le`:
  sharp repaired bivariate product-space inequalities (`Corollary 1`) for
  `w > 0`.
* `Papers.arxiv_2212_04104.temperedCaputoNabla_abs_le`,
  `Papers.arxiv_2212_04104.temperedRLNabla_abs_le`,
  `Papers.arxiv_2212_04104.temperedGLNabla_abs_le`:
  absolute-value sign inequalities (`Corollary 2`), valid for both
  `w > 0` and `w < 0`.
* `Papers.arxiv_2212_04104.temperedCaputoNabla_concave_gradient_ge`,
  `Papers.arxiv_2212_04104.temperedRLNabla_concave_gradient_ge`,
  `Papers.arxiv_2212_04104.temperedGLNabla_concave_gradient_ge`:
  sharp repaired differentiable concave inequalities (`Theorem 3.8`) for
  `w > 0`.
* `Papers.arxiv_2212_04104.not_temperedDiff_convex_of_neg_weight`,
  `Papers.arxiv_2212_04104.not_temperedDiff_concave_of_neg_weight`:
  negative-weight counterexamples (`w = -1`, `W(z) = z²`, `-z²`) showing why
  `Theorem 3.6`--`Theorem 3.8` and `Corollary 1` reverse under `w < 0`.
* `Papers.arxiv_2212_04104.temperedCaputoNabla_antitone_inner_le`,
  `Papers.arxiv_2212_04104.temperedRLNabla_antitone_inner_le`,
  `Papers.arxiv_2212_04104.temperedGLNabla_antitone_inner_le`,
  `Papers.arxiv_2212_04104.temperedCaputoNabla_monotone_inner_ge`,
  `Papers.arxiv_2212_04104.temperedRLNabla_monotone_inner_ge`,
  `Papers.arxiv_2212_04104.temperedGLNabla_monotone_inner_ge`,
  `Papers.arxiv_2212_04104.not_temperedCaputoNabla_antitone_inner_le_on_succ_only`:
  monotone-weight inner-product inequalities (`Theorem 3.9`), their
  monotone-increasing reversals, and the Caputo basepoint counterexample.
* `Papers.arxiv_2212_04104.temperedCaputoNabla_sync_le`,
  `Papers.arxiv_2212_04104.temperedRLNabla_sync_le`,
  `Papers.arxiv_2212_04104.temperedGLNabla_sync_le`,
  `Papers.arxiv_2212_04104.temperedCaputoNabla_async_ge`,
  `Papers.arxiv_2212_04104.temperedRLNabla_async_ge`,
  `Papers.arxiv_2212_04104.temperedGLNabla_async_ge`:
  fractional Chebyshev difference inequalities (`Theorem 3.11`) and their
  asynchronous reversals.
* `Papers.arxiv_2212_04104.temperedCaputoNabla_sync_le_of_nonneg`,
  `Papers.arxiv_2212_04104.temperedRLNabla_sync_le_of_nonneg`,
  `Papers.arxiv_2212_04104.temperedGLNabla_sync_le_of_nonneg`,
  `Papers.arxiv_2212_04104.not_temperedCaputoNabla_sync_le_without_inner_nonneg`:
  sharp repaired `Corollary 3` adding `0 ≤ ⟪u k, v k⟫_ℝ`, plus a
  counterexample proving that `IsSynchronousOn` alone does not imply `0 ≤ ⟪u k, v k⟫_ℝ`.

## Source correspondence

* `tran-l-template.tex` (`arXiv:2212.04104v1`):
  - `\label{Theorem3.23}` (`Theorem 3.6`), `\label{Eq3.133}`--`\label{Eq3.141}`:
    `hasGradientAt_inv_mul_comp_smul_iff`, `temperedCaputoNabla_convex_gradient_le`,
    `temperedRLNabla_convex_gradient_le`, `temperedGLNabla_convex_gradient_le`.
  - `\label{Corollary3.2}` (`Corollary 1`), `\label{Eq3.142}`--`\label{Eq3.144}`:
    `temperedCaputoNabla_convex_prod_gradient_le`, `temperedRLNabla_convex_prod_gradient_le`,
    `temperedGLNabla_convex_prod_gradient_le`.
  - `\label{Theorem3.24}` (`Theorem 3.7`), `\label{Eq3.145}`--`\label{Eq3.147}`:
    `isSubgradientAt_inv_mul_comp_smul_iff`, `isSubgradientAt_inv_mul_comp_smul_of_neg_iff`,
    `temperedCaputoNabla_subgradient_le`, `temperedRLNabla_subgradient_le`,
    `temperedGLNabla_subgradient_le`.
  - `\label{Corollary3.3}` (`Corollary 2`), `\label{Eq3.148}`--`\label{Eq3.150}`:
    `temperedCaputoNabla_abs_le`, `temperedRLNabla_abs_le`, `temperedGLNabla_abs_le`.
  - `\label{Theorem3.25}` (`Theorem 3.8`), `\label{Eq3.151}`--`\label{Eq3.153}`:
    `temperedCaputoNabla_concave_gradient_ge`, `temperedRLNabla_concave_gradient_ge`,
    `temperedGLNabla_concave_gradient_ge`.
  - `\label{Theorem3.26}` (`Theorem 3.9`), `\label{Eq3.154}`--`\label{Eq3.157}`:
    `temperedCaputoNabla_antitone_inner_le`, `temperedRLNabla_antitone_inner_le`,
    `temperedGLNabla_antitone_inner_le`, `temperedCaputoNabla_monotone_inner_ge`,
    `temperedRLNabla_monotone_inner_ge`, `temperedGLNabla_monotone_inner_ge`.
  - `\label{Theorem3.27}` (`Theorem 3.11`), `\label{Eq3.158}`--`\label{Eq3.161}`:
    `temperedCaputoNabla_sync_le`, `temperedRLNabla_sync_le`, `temperedGLNabla_sync_le`,
    `temperedCaputoNabla_async_ge`, `temperedRLNabla_async_ge`, `temperedGLNabla_async_ge`.
  - `\label{Corollary3.4}` (`Corollary 3`), `\label{Eq3.162}`--`\label{Eq3.164}`:
    `temperedCaputoNabla_sync_le_of_nonneg`, `temperedRLNabla_sync_le_of_nonneg`,
    `temperedGLNabla_sync_le_of_nonneg`.

## Formalization Notes

* `\label{Theorem3.23}` (`Theorem 3.6`), `\label{Corollary3.2}` (`Corollary 1`),
  `\label{Theorem3.24}` (`Theorem 3.7`), `\label{Theorem3.25}` (`Theorem 3.8`):
  when `w < 0` on `discreteRay a`, dividing by `w k < 0` reverses the inequality in
  `V(x k) = (w k)⁻¹ W(w k • x k)`. Also `\label{Corollary3.2}` prints `∂W/∂û` twice.
  See `isSubgradientAt_inv_mul_comp_smul_of_neg_iff`, `not_temperedDiff_convex_of_neg_weight`,
  and `not_temperedDiff_concave_of_neg_weight`.
* `\label{Theorem3.26}` (`Theorem 3.9`): the statement assumes `φ` decreasing and `x` nonnegative
  on `ℕ_{a+1}`, which suffices for the Riemann--Liouville and Grünwald--Letnikov inequalities
  `\label{Eq3.155}`--`\label{Eq3.156}`, whereas the Caputo proof step `\label{Eq3.157}` evaluates
  `-f(a) g(a)` at `j = a` and requires `φ` antitone and `x` nonnegative on `ℕ_a`.
  See `not_temperedCaputoNabla_antitone_inner_le_on_succ_only`.
* `\label{Corollary3.4}` (`Corollary 3`): synchrony (`IsSynchronousOn`) does not imply
  `0 ≤ ⟪u k, v k⟫_ℝ`, so `\label{Eq3.162}`--`\label{Eq3.164}` require `0 ≤ ⟪u k, v k⟫_ℝ`.
  See `not_temperedCaputoNabla_sync_le_without_inner_nonneg`.
-/

public section

open Finset

namespace Papers.arxiv_2212_04104

section MasterKernelInequality

/-! ### Master Order-`(0, 1)` Caputo / Riemann--Liouville / GL Kernel Nonpositivity -/

private lemma caputo_shifted_nonpos {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (h : ℝ → ℝ) (c : ℝ)
    (hh_sub : ∀ j ∈ DiscreteFractional.discreteRay a, j ≤ k → 0 ≤ h j - c)
    (hhk : h k = c) :
    caputoNabla a α h k ≤ 0 := by
  have hc : caputoNabla a α (fun j ↦ h j - c) k ≤ 0 :=
    caputoNabla_nonpos_of_nonneg_of_eq_zero h0 h1 hk (sub_eq_zero.mpr hhk) hh_sub
  have hconst : caputoNabla a α (fun _ : ℝ ↦ c) k = 0 := by
    rw [caputoNabla_of_lt_one h0.le h1,
      show nablaDiff 1 (fun _ : ℝ ↦ c) = fun _ ↦ (0 : ℝ) from funext (nablaDiff_const le_rfl c),
      glNabla_zero_fun]
  have heq : caputoNabla a α (fun j ↦ h j - c) k = caputoNabla a α h k := by
    rw [caputoNabla_sub (E := ℝ), hconst, sub_zero]
  linarith

private lemma gl_shifted_nonpos {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (h : ℝ → ℝ) (c : ℝ)
    (hh_sub : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ h j - c)
    (hhk : h k = c) (hc : c ≤ 0) :
    glNabla a α h k ≤ 0 := by
  refine glNabla_nonpos_of_sub_nonneg_of_nonpos h0 h1 hk (hhk ▸ hc) fun j hj hjle ↦ ?_
  rw [hhk]
  exact hh_sub j hj hjle

private lemma rl_shifted_nonpos {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (h : ℝ → ℝ) (c : ℝ)
    (hh_sub : ∀ j ∈ DiscreteFractional.discreteRay a, j ≤ k → 0 ≤ h j - c)
    (hhk : h k = c) (hc : c ≤ 0) :
    rlNabla a α h k ≤ 0 := by
  rw [rlNabla_eq_glNabla (n := 1) le_rfl (by norm_num; exact h0) (by simpa using h1) hk]
  exact gl_shifted_nonpos h0 h1 hk h c
    (fun j hj hjle ↦ hh_sub j (DiscreteFractional.discreteRay_add_one_subset a hj) hjle) hhk hc

private lemma inner_eq_sum_comp {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a α k : ℝ) (w : ℝ → ℝ) (v : ℝ → E) (c : E) :
    inner ℝ c (temperedCaputoNabla a α w v k) =
      temperedCaputoNabla a α w (fun j ↦ inner ℝ c (v j)) k ∧
    inner ℝ c (temperedRLNabla a α w v k) =
      temperedRLNabla a α w (fun j ↦ inner ℝ c (v j)) k ∧
    inner ℝ c (temperedGLNabla a α w v k) =
      temperedGLNabla a α w (fun j ↦ inner ℝ c (v j)) k := by
  let L : E →ₗ[ℝ] ℝ := (innerSL ℝ c).toLinearMap
  exact ⟨map_temperedCaputoNabla L a α w v k, map_temperedRLNabla L a α w v k,
    map_temperedGLNabla L a α w v k⟩

private lemma tempered_congr_from_ray_pos {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    (f : ℝ → ℝ) :
    caputoNabla a α (fun j ↦ w j * ((w j)⁻¹ * f j)) k = caputoNabla a α f k ∧
      rlNabla a α (fun j ↦ w j * ((w j)⁻¹ * f j)) k = rlNabla a α f k ∧
      glNabla a α (fun j ↦ w j * ((w j)⁻¹ * f j)) k = glNabla a α f k := by
  have hfl : Nat.floor α = 0 := (Nat.floor_eq_iff h0.le).mpr ⟨by simpa using h0.le,
    by simpa using h1⟩
  refine ⟨?_, ?_, ?_⟩
  · refine caputoNabla_congr hk fun j hj _ ↦ ?_
    rw [hfl, zero_add, Nat.cast_one, add_sub_cancel_right] at hj
    rw [mul_inv_cancel_left₀ (hwpos j hj).ne']
  · refine rlNabla_congr hk fun j hj _ ↦ ?_
    rw [mul_inv_cancel_left₀ (hwpos j (DiscreteFractional.discreteRay_add_one_subset a hj)).ne']
  · refine glNabla_congr hk fun j hj _ ↦ ?_
    rw [mul_inv_cancel_left₀ (hwpos j (DiscreteFractional.discreteRay_add_one_subset a hj)).ne']

end MasterKernelInequality

/-! ### Convex Subgradients, Concave Supergradients, and Gradient Bridges -/

section Subgradients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `ζ : E` is a convex subgradient of `W : E → ℝ` at `z : E` if
`⟪ζ, y - z⟫_ℝ ≤ W y - W z` for all `y : E`. -/
def IsSubgradientAt (W : E → ℝ) (z ζ : E) : Prop :=
  ∀ y : E, inner ℝ ζ (y - z) ≤ W y - W z

/-- `ζ : E` is a concave supergradient of `W : E → ℝ` at `z : E` if
`W y - W z ≤ ⟪ζ, y - z⟫_ℝ` for all `y : E`. -/
def IsSupergradientAt (W : E → ℝ) (z ζ : E) : Prop :=
  ∀ y : E, W y - W z ≤ inner ℝ ζ (y - z)

theorem isSubgradientAt_def (W : E → ℝ) (z ζ : E) :
    IsSubgradientAt W z ζ = (∀ y : E, inner ℝ ζ (y - z) ≤ W y - W z) := by rfl

theorem isSupergradientAt_def (W : E → ℝ) (z ζ : E) :
    IsSupergradientAt W z ζ = (∀ y : E, W y - W z ≤ inner ℝ ζ (y - z)) := by rfl

@[simp, grind =]
theorem isSubgradientAt_iff (W : E → ℝ) (z ζ : E) :
    IsSubgradientAt W z ζ ↔ ∀ y : E, inner ℝ ζ (y - z) ≤ W y - W z := by rfl

@[simp, grind =]
theorem isSupergradientAt_iff (W : E → ℝ) (z ζ : E) :
    IsSupergradientAt W z ζ ↔ ∀ y : E, W y - W z ≤ inner ℝ ζ (y - z) := by rfl

theorem isSupergradientAt_iff_isSubgradientAt_neg (W : E → ℝ) (z ζ : E) :
    IsSupergradientAt W z ζ ↔ IsSubgradientAt (fun u ↦ -W u) z (-ζ) := by
  simp only [isSupergradientAt_iff, isSubgradientAt_iff, inner_neg_left]
  constructor <;> intro h y <;> linarith [h y]

private lemma hasGradientAt_neg [CompleteSpace E] {W : E → ℝ} {z ζ : E}
    (hgrad : HasGradientAt W ζ z) :
    HasGradientAt (fun u ↦ -W u) (-ζ) z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact hgrad.hasFDerivAt.neg

/-- Every convex function `W : E → ℝ` with gradient `ζ` at `z` has `ζ` as a global convex
subgradient at `z`: `⟪ζ, y - z⟫_ℝ ≤ W y - W z` for all `y : E`. -/
theorem isSubgradientAt_of_hasGradientAt_convexOn [CompleteSpace E] {W : E → ℝ} {z ζ : E}
    (hcvx : ConvexOn ℝ Set.univ W) (hgrad : HasGradientAt W ζ z) :
    IsSubgradientAt W z ζ := by
  intro y
  let γ : ℝ → E := fun t ↦ z + t • (y - z)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - z) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (y - z)).const_add z
  have hcomp : HasDerivAt (W ∘ γ) (inner ℝ ζ (y - z)) (0 : ℝ) := by
    have hz0 : γ 0 = z := by simp [γ]
    have hfd : HasFDerivAt W ((innerSL ℝ ζ : E →L[ℝ] ℝ)) (γ 0) := by
      rw [hz0]
      exact hgrad.hasFDerivAt
    have hd0 : HasDerivAt γ (y - z) (0 : ℝ) := hγ_deriv 0
    simpa [Function.comp_def, innerSL_apply_apply] using hfd.comp_hasDerivAt (0 : ℝ) hd0
  have hcvx_line : ConvexOn ℝ Set.univ (W ∘ γ) := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have hγ_conv : γ (a * s + b * t) = a • γ s + b • γ t := by
      dsimp [γ]
      have h1 : (a + b) • z = z := by rw [hab, one_smul]
      calc z + (a * s + b * t) • (y - z)
          = (a + b) • z + ((a * s) • (y - z) + (b * t) • (y - z)) := by
            rw [h1, add_smul]
        _ = (a • z + a • (s • (y - z))) + (b • z + b • (t • (y - z))) := by
            rw [add_smul, smul_smul, smul_smul]; abel
        _ = a • (z + s • (y - z)) + b • (z + t • (y - z)) := by
            rw [smul_add, smul_add]
    change W (γ (a * s + b * t)) ≤ a * W (γ s) + b * W (γ t)
    rw [hγ_conv]
    exact hcvx.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hslope := hcvx_line.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one hcomp
  rw [slope_def_field, sub_zero, div_one] at hslope
  simpa [γ, Function.comp_def] using hslope

/-- Every concave function `W : E → ℝ` with gradient `ζ` at `z` has `ζ` as a global concave
supergradient at `z`: `W y - W z ≤ ⟪ζ, y - z⟫_ℝ` for all `y : E`. -/
theorem isSupergradientAt_of_hasGradientAt_concaveOn [CompleteSpace E] {W : E → ℝ} {z ζ : E}
    (hcav : ConcaveOn ℝ Set.univ W) (hgrad : HasGradientAt W ζ z) :
    IsSupergradientAt W z ζ := by
  rw [isSupergradientAt_iff_isSubgradientAt_neg]
  exact isSubgradientAt_of_hasGradientAt_convexOn hcav.neg (hasGradientAt_neg hgrad)

private lemma hasGradientAt_inv_mul_comp_smul_of_hasGradientAt [CompleteSpace E] {c : ℝ}
    (hc : c ≠ 0) {W : E → ℝ} {x ζ : E} (h : HasGradientAt W ζ (c • x)) :
    HasGradientAt (fun u ↦ c⁻¹ * W (c • u)) ζ x := by
  rw [hasGradientAt_iff_hasFDerivAt] at h ⊢
  have hsmul : HasFDerivAt (fun u : E ↦ c • u) (c • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul c
  have hcomp : HasFDerivAt (fun u : E ↦ c⁻¹ * W (c • u))
      (c⁻¹ • ((innerSL ℝ ζ).comp (c • ContinuousLinearMap.id ℝ E))) x :=
    (h.comp x hsmul).const_smul c⁻¹
  have hlin : c⁻¹ • ((innerSL ℝ ζ).comp (c • ContinuousLinearMap.id ℝ E)) = innerSL ℝ ζ := by
    ext v
    simp [inv_mul_cancel_left₀ hc]
  rwa [hlin] at hcomp

/-- Chain-rule equivalence for rescaled potentials `u ↦ c⁻¹ * W (c • u)` with `c ≠ 0`:
`ζ` is the gradient of `u ↦ c⁻¹ * W (c • u)` at `x` if and only if `ζ` is the gradient of `W` at
`c • x`. -/
theorem hasGradientAt_inv_mul_comp_smul_iff [CompleteSpace E] {c : ℝ} (hc : c ≠ 0)
    {W : E → ℝ} {x ζ : E} :
    HasGradientAt (fun u ↦ c⁻¹ * W (c • u)) ζ x ↔ HasGradientAt W ζ (c • x) := by
  refine ⟨fun h ↦ ?_, hasGradientAt_inv_mul_comp_smul_of_hasGradientAt hc⟩
  have h' : HasGradientAt (fun u ↦ c⁻¹ * W (c • u)) ζ (c⁻¹ • (c • x)) := by
    rwa [inv_smul_smul₀ hc]
  have hback := hasGradientAt_inv_mul_comp_smul_of_hasGradientAt (inv_ne_zero hc) h'
  have hfun : (fun u : E ↦ (c⁻¹)⁻¹ * (c⁻¹ * W (c • (c⁻¹ • u)))) = W := by
    ext u
    rw [inv_inv, smul_inv_smul₀ hc, mul_inv_cancel_left₀ hc]
  rwa [hfun] at hback

/-- Positive-scaling equivalence for convex subgradients (`c > 0`): `ζ` is a convex subgradient of
`u ↦ c⁻¹ * W (c • u)` at `x` if and only if `ζ` is a convex subgradient of `W` at `c • x`. -/
theorem isSubgradientAt_inv_mul_comp_smul_iff {c : ℝ} (hc : 0 < c) {W : E → ℝ} {x ζ : E} :
    IsSubgradientAt (fun u ↦ c⁻¹ * W (c • u)) x ζ ↔ IsSubgradientAt W (c • x) ζ := by
  simp only [isSubgradientAt_iff]
  constructor
  · intro h y
    have hy := h (c⁻¹ • y)
    have hsub : c⁻¹ • y - x = c⁻¹ • (y - c • x) := by
      rw [smul_sub, inv_smul_smul₀ hc.ne']
    rw [hsub, inner_smul_right, smul_inv_smul₀ hc.ne', ← mul_sub] at hy
    have hmul := mul_le_mul_of_nonneg_left hy hc.le
    rwa [mul_inv_cancel_left₀ hc.ne', mul_inv_cancel_left₀ hc.ne'] at hmul
  · intro h u
    have hu := h (c • u)
    rw [← smul_sub, inner_smul_right] at hu
    have hmul := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hc.le)
    rwa [inv_mul_cancel_left₀ hc.ne', mul_sub] at hmul

/-- Negative-scaling reversal for subgradients (`c < 0`): `ζ` is a convex subgradient of
`u ↦ c⁻¹ * W (c • u)` at `x` if and only if `ζ` is a concave supergradient of `W` at `c • x`.
In particular, `ζ` belongs simultaneously to the convex subdifferentials of `W` at `c • x` and of
`u ↦ c⁻¹ * W (c • u)` at `x` if and only if `W` coincides globally with its affine support
`y ↦ W (c • x) + ⟪ζ, y - c • x⟫_ℝ`. -/
theorem isSubgradientAt_inv_mul_comp_smul_of_neg_iff {c : ℝ} (hc : c < 0)
    {W : E → ℝ} {x ζ : E} :
    IsSubgradientAt (fun u ↦ c⁻¹ * W (c • u)) x ζ ↔ IsSupergradientAt W (c • x) ζ := by
  simp only [isSubgradientAt_iff, isSupergradientAt_iff]
  constructor
  · intro h y
    have hy := h (c⁻¹ • y)
    have hsub : c⁻¹ • y - x = c⁻¹ • (y - c • x) := by
      rw [smul_sub, inv_smul_smul₀ hc.ne]
    rw [hsub, inner_smul_right, smul_inv_smul₀ hc.ne, ← mul_sub] at hy
    have hmul := mul_le_mul_of_nonpos_left hy hc.le
    rwa [mul_inv_cancel_left₀ hc.ne, mul_inv_cancel_left₀ hc.ne] at hmul
  · intro h u
    have hu := h (c • u)
    rw [← smul_sub, inner_smul_right] at hu
    have hmul := mul_le_mul_of_nonpos_left hu (inv_lt_zero.mpr hc).le
    rwa [inv_mul_cancel_left₀ hc.ne, mul_sub] at hmul

end Subgradients

/-! ### Convex Subgradient, Differentiable Convex, Product-Space, Abs, and Concave Inequalities -/

section ConvexAndConcaveInequalities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma tempered_subgradient_triple {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {W : E → ℝ} {x : ℝ → E} {ζ : E}
    (hζ : IsSubgradientAt W (w k • x k) ζ) :
    temperedCaputoNabla a α w (fun j ↦ (w j)⁻¹ * W (w j • x j)) k ≤
        inner ℝ ζ (temperedCaputoNabla a α w x k) ∧
      (W 0 = 0 →
        temperedRLNabla a α w (fun j ↦ (w j)⁻¹ * W (w j • x j)) k ≤
          inner ℝ ζ (temperedRLNabla a α w x k) ∧
        temperedGLNabla a α w (fun j ↦ (w j)⁻¹ * W (w j • x j)) k ≤
          inner ℝ ζ (temperedGLNabla a α w x k)) := by
  have hwk_pos : 0 < w k := hwpos k (DiscreteFractional.discreteRay_add_one_subset a hk)
  have hinv : 0 ≤ (w k)⁻¹ := inv_nonneg.mpr hwk_pos.le
  let h : ℝ → ℝ := fun j ↦ W (w j • x j) - inner ℝ ζ (w j • x j)
  let c : ℝ := W (w k • x k) - inner ℝ ζ (w k • x k)
  have hh_sub : ∀ j ∈ DiscreteFractional.discreteRay a, j ≤ k → 0 ≤ h j - c := by
    intro j _ _
    have hsub := hζ (w j • x j)
    rw [inner_sub_right] at hsub
    dsimp [h, c]
    linarith
  have hinner := inner_eq_sum_comp a α k w x ζ
  have hinner_fun : (fun j ↦ w j • inner ℝ ζ (x j)) = fun j ↦ inner ℝ ζ (w j • x j) := by
    ext j; rw [smul_eq_mul, inner_smul_right]
  have hc_congr := tempered_congr_from_ray_pos h0 h1 hk hwpos (fun j ↦ W (w j • x j))
  refine ⟨?_, fun hW0 ↦ ⟨?_, ?_⟩⟩
  · have hnonpos := caputo_shifted_nonpos h0 h1 hk h c hh_sub rfl
    have hcap_diff : caputoNabla a α h k =
        caputoNabla a α (fun j ↦ W (w j • x j)) k -
          caputoNabla a α (fun j ↦ inner ℝ ζ (w j • x j)) k :=
      caputoNabla_sub (E := ℝ) a α (fun j ↦ W (w j • x j)) (fun j ↦ inner ℝ ζ (w j • x j)) k
    have hinner1 : inner ℝ ζ (temperedCaputoNabla a α w x k) =
        (w k)⁻¹ * caputoNabla a α (fun j ↦ inner ℝ ζ (w j • x j)) k := by
      rw [hinner.1, temperedCaputoNabla_def, smul_eq_mul, hinner_fun]
    rw [hinner1, temperedCaputoNabla_def, smul_eq_mul,
      show (fun j ↦ w j • ((w j)⁻¹ * W (w j • x j))) =
        fun j ↦ w j * ((w j)⁻¹ * W (w j • x j)) from rfl,
      hc_congr.1]
    exact mul_le_mul_of_nonneg_left (by linarith [hnonpos, hcap_diff]) hinv
  · have hc0 : c ≤ 0 := by
      have h0' := hζ 0
      rw [zero_sub, inner_neg_right, hW0, zero_sub] at h0'
      dsimp [c]; linarith
    have hnonpos := rl_shifted_nonpos h0 h1 hk h c hh_sub rfl hc0
    have hrl_diff : rlNabla a α h k =
        rlNabla a α (fun j ↦ W (w j • x j)) k -
          rlNabla a α (fun j ↦ inner ℝ ζ (w j • x j)) k :=
      rlNabla_sub (E := ℝ) a α (fun j ↦ W (w j • x j)) (fun j ↦ inner ℝ ζ (w j • x j)) k
    have hinner2 : inner ℝ ζ (temperedRLNabla a α w x k) =
        (w k)⁻¹ * rlNabla a α (fun j ↦ inner ℝ ζ (w j • x j)) k := by
      rw [hinner.2.1, temperedRLNabla_def, smul_eq_mul, hinner_fun]
    rw [hinner2, temperedRLNabla_def, smul_eq_mul,
      show (fun j ↦ w j • ((w j)⁻¹ * W (w j • x j))) =
        fun j ↦ w j * ((w j)⁻¹ * W (w j • x j)) from rfl,
      hc_congr.2.1]
    exact mul_le_mul_of_nonneg_left (by linarith [hnonpos, hrl_diff]) hinv
  · have hc0 : c ≤ 0 := by
      have h0' := hζ 0
      rw [zero_sub, inner_neg_right, hW0, zero_sub] at h0'
      dsimp [c]; linarith
    have hnonpos := gl_shifted_nonpos h0 h1 hk h c
      (fun j hj hjle ↦ hh_sub j (DiscreteFractional.discreteRay_add_one_subset a hj) hjle) rfl hc0
    have hgl_diff : glNabla a α h k =
        glNabla a α (fun j ↦ W (w j • x j)) k -
          glNabla a α (fun j ↦ inner ℝ ζ (w j • x j)) k :=
      glNabla_sub (E := ℝ) a α (fun j ↦ W (w j • x j)) (fun j ↦ inner ℝ ζ (w j • x j)) k
    have hinner3 : inner ℝ ζ (temperedGLNabla a α w x k) =
        (w k)⁻¹ * glNabla a α (fun j ↦ inner ℝ ζ (w j • x j)) k := by
      rw [hinner.2.2, temperedGLNabla_def, smul_eq_mul, hinner_fun]
    rw [hinner3, temperedGLNabla_def, smul_eq_mul,
      show (fun j ↦ w j • ((w j)⁻¹ * W (w j • x j))) =
        fun j ↦ w j * ((w j)⁻¹ * W (w j • x j)) from rfl,
      hc_congr.2.2]
    exact mul_le_mul_of_nonneg_left (by linarith [hnonpos, hgl_diff]) hinv

/-- **Nonsmooth convex Caputo inequality (`w > 0`)**: for `0 < α < 1`, `w > 0` on `discreteRay a`,
and any convex subgradient `ζ` of `W` at `w k • x k`,
`${}_{a}^{\mathrm{C}}\nabla_k^{\alpha, w} V_k(x(k)) ≤`
`⟪ζ, {}_{a}^{\mathrm{C}}\nabla_k^{\alpha, w} x(k)⟫_ℝ`
where `V_j(x j) = (w j)⁻¹ W(w j • x j)`. -/
theorem temperedCaputoNabla_subgradient_le {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {W : E → ℝ} {x : ℝ → E} {ζ : E}
    (hζ : IsSubgradientAt W (w k • x k) ζ) :
    temperedCaputoNabla a α w (fun j ↦ (w j)⁻¹ * W (w j • x j)) k ≤
      inner ℝ ζ (temperedCaputoNabla a α w x k) :=
  (tempered_subgradient_triple h0 h1 hk hwpos hζ).1

/-- **Nonsmooth convex Riemann--Liouville inequality (`w > 0`)**: for `0 < α < 1`, `w > 0` on
`discreteRay a`, `W 0 = 0`, and any convex subgradient `ζ` of `W` at `w k • x k`,
`${}_{a}^{\mathrm{R}}\nabla_k^{\alpha, w} ((w ·)⁻¹ W(w · • x ·))(k) ≤`
`⟪ζ, {}_{a}^{\mathrm{R}}\nabla_k^{\alpha, w} x(k)⟫_ℝ`. -/
theorem temperedRLNabla_subgradient_le {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {W : E → ℝ} (hW0 : W 0 = 0) {x : ℝ → E} {ζ : E}
    (hζ : IsSubgradientAt W (w k • x k) ζ) :
    temperedRLNabla a α w (fun j ↦ (w j)⁻¹ * W (w j • x j)) k ≤
      inner ℝ ζ (temperedRLNabla a α w x k) :=
  ((tempered_subgradient_triple h0 h1 hk hwpos hζ).2 hW0).1

/-- **Nonsmooth convex Grünwald--Letnikov inequality (`w > 0`)**: for `0 < α < 1`, `w > 0` on
`discreteRay a`, `W 0 = 0`, and any convex subgradient `ζ` of `W` at `w k • x k`,
`${}_{a}^{\mathrm{G}}\nabla_k^{\alpha, w} ((w ·)⁻¹ W(w · • x ·))(k) ≤`
`⟪ζ, {}_{a}^{\mathrm{G}}\nabla_k^{\alpha, w} x(k)⟫_ℝ`. -/
theorem temperedGLNabla_subgradient_le {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {W : E → ℝ} (hW0 : W 0 = 0) {x : ℝ → E} {ζ : E}
    (hζ : IsSubgradientAt W (w k • x k) ζ) :
    temperedGLNabla a α w (fun j ↦ (w j)⁻¹ * W (w j • x j)) k ≤
      inner ℝ ζ (temperedGLNabla a α w x k) :=
  ((tempered_subgradient_triple h0 h1 hk hwpos hζ).2 hW0).2

/-- **Differentiable convex Caputo inequality (`w > 0`)**: for `0 < α < 1`, `w > 0` on
`discreteRay a`, and convex `W : E → ℝ` with gradient `ζ` at `w k • x k`,
`${}_{a}^{\mathrm{C}}\nabla_k^{\alpha, w} V_k(x(k)) ≤`
`⟪ζ, {}_{a}^{\mathrm{C}}\nabla_k^{\alpha, w} x(k)⟫_ℝ`
(without requiring `W 0 = 0`). -/
theorem temperedCaputoNabla_convex_gradient_le [CompleteSpace E] {a α k : ℝ} {w : ℝ → ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {W : E → ℝ} (hcvx : ConvexOn ℝ Set.univ W) {x : ℝ → E} {ζ : E}
    (hgrad : HasGradientAt W ζ (w k • x k)) :
    temperedCaputoNabla a α w (fun j ↦ (w j)⁻¹ * W (w j • x j)) k ≤
      inner ℝ ζ (temperedCaputoNabla a α w x k) :=
  temperedCaputoNabla_subgradient_le h0 h1 hk hwpos
    (isSubgradientAt_of_hasGradientAt_convexOn hcvx hgrad)

/-- **Differentiable convex Riemann--Liouville inequality (`w > 0`)**: for `0 < α < 1`, `w > 0` on
`discreteRay a`, and convex `W : E → ℝ` with `W 0 = 0` and gradient `ζ` at `w k • x k`. -/
theorem temperedRLNabla_convex_gradient_le [CompleteSpace E] {a α k : ℝ} {w : ℝ → ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {W : E → ℝ} (hcvx : ConvexOn ℝ Set.univ W) (hW0 : W 0 = 0) {x : ℝ → E} {ζ : E}
    (hgrad : HasGradientAt W ζ (w k • x k)) :
    temperedRLNabla a α w (fun j ↦ (w j)⁻¹ * W (w j • x j)) k ≤
      inner ℝ ζ (temperedRLNabla a α w x k) :=
  temperedRLNabla_subgradient_le h0 h1 hk hwpos hW0
    (isSubgradientAt_of_hasGradientAt_convexOn hcvx hgrad)

/-- **Differentiable convex Grünwald--Letnikov inequality (`w > 0`)**: for `0 < α < 1`, `w > 0` on
`discreteRay a`, and convex `W : E → ℝ` with `W 0 = 0` and gradient `ζ` at `w k • x k`. -/
theorem temperedGLNabla_convex_gradient_le [CompleteSpace E] {a α k : ℝ} {w : ℝ → ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {W : E → ℝ} (hcvx : ConvexOn ℝ Set.univ W) (hW0 : W 0 = 0) {x : ℝ → E} {ζ : E}
    (hgrad : HasGradientAt W ζ (w k • x k)) :
    temperedGLNabla a α w (fun j ↦ (w j)⁻¹ * W (w j • x j)) k ≤
      inner ℝ ζ (temperedGLNabla a α w x k) :=
  temperedGLNabla_subgradient_le h0 h1 hk hwpos hW0
    (isSubgradientAt_of_hasGradientAt_convexOn hcvx hgrad)

private lemma inner_prod_split {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (a α k : ℝ) (w : ℝ → ℝ) (u : ℝ → E₁) (v : ℝ → E₂) (ζ₁ : E₁) (ζ₂ : E₂) :
    let x : ℝ → WithLp 2 (E₁ × E₂) := fun j ↦ WithLp.toLp 2 (u j, v j)
    inner ℝ (WithLp.toLp 2 (ζ₁, ζ₂)) (temperedCaputoNabla a α w x k) =
        inner ℝ ζ₁ (temperedCaputoNabla a α w u k) +
          inner ℝ ζ₂ (temperedCaputoNabla a α w v k) ∧
      inner ℝ (WithLp.toLp 2 (ζ₁, ζ₂)) (temperedRLNabla a α w x k) =
        inner ℝ ζ₁ (temperedRLNabla a α w u k) +
          inner ℝ ζ₂ (temperedRLNabla a α w v k) ∧
      inner ℝ (WithLp.toLp 2 (ζ₁, ζ₂)) (temperedGLNabla a α w x k) =
        inner ℝ ζ₁ (temperedGLNabla a α w u k) +
          inner ℝ ζ₂ (temperedGLNabla a α w v k) := by
  intro x
  let L₁ : WithLp 2 (E₁ × E₂) →ₗ[ℝ] E₁ :=
    { toFun := fun p ↦ p.ofLp.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L₂ : WithLp 2 (E₁ × E₂) →ₗ[ℝ] E₂ :=
    { toFun := fun p ↦ p.ofLp.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hc1 := map_temperedCaputoNabla L₁ a α w x k
  have hc2 := map_temperedCaputoNabla L₂ a α w x k
  have hr1 := map_temperedRLNabla L₁ a α w x k
  have hr2 := map_temperedRLNabla L₂ a α w x k
  have hg1 := map_temperedGLNabla L₁ a α w x k
  have hg2 := map_temperedGLNabla L₂ a α w x k
  have h1_eq : (fun j ↦ L₁ (x j)) = u := rfl
  have h2_eq : (fun j ↦ L₂ (x j)) = v := rfl
  rw [h1_eq] at hc1 hr1 hg1
  rw [h2_eq] at hc2 hr2 hg2
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [WithLp.prod_inner_apply]
      first | rw [← hc1, ← hc2] | rw [← hr1, ← hr2] | rw [← hg1, ← hg2]
      rfl

/-- **Bivariate convex Caputo inequality (`w > 0`)**: on `WithLp 2 (E₁ × E₂)`, for `0 < α < 1`,
`w > 0` on `discreteRay a`, and convex `W` with partial gradients `ζ₁, ζ₂` at
`(w k • u k, w k • v k)`. -/
theorem temperedCaputoNabla_convex_prod_gradient_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {W : WithLp 2 (E₁ × E₂) → ℝ} (hcvx : ConvexOn ℝ Set.univ W)
    {u : ℝ → E₁} {v : ℝ → E₂} {ζ₁ : E₁} {ζ₂ : E₂}
    (hgrad : HasGradientAt W (WithLp.toLp 2 (ζ₁, ζ₂)) (WithLp.toLp 2 (w k • u k, w k • v k))) :
    temperedCaputoNabla a α w
        (fun j ↦ (w j)⁻¹ * W (WithLp.toLp 2 (w j • u j, w j • v j))) k ≤
      inner ℝ ζ₁ (temperedCaputoNabla a α w u k) +
        inner ℝ ζ₂ (temperedCaputoNabla a α w v k) := by
  let x : ℝ → WithLp 2 (E₁ × E₂) := fun j ↦ WithLp.toLp 2 (u j, v j)
  have hgrad' : HasGradientAt W (WithLp.toLp 2 (ζ₁, ζ₂)) (w k • x k) := by
    change HasGradientAt W (WithLp.toLp 2 (ζ₁, ζ₂)) (w k • WithLp.toLp 2 (u k, v k))
    rwa [show w k • WithLp.toLp 2 (u k, v k) = WithLp.toLp 2 (w k • u k, w k • v k) from rfl]
  have hmain := temperedCaputoNabla_convex_gradient_le h0 h1 hk hwpos hcvx (x := x) hgrad'
  rw [(inner_prod_split a α k w u v ζ₁ ζ₂).1] at hmain
  exact hmain

/-- **Bivariate convex Riemann--Liouville inequality (`w > 0`)**: on `WithLp 2 (E₁ × E₂)`, for
`0 < α < 1`, `w > 0` on `discreteRay a`, and convex `W` with `W 0 = 0` and partial gradients
`ζ₁, ζ₂` at `(w k • u k, w k • v k)`. -/
theorem temperedRLNabla_convex_prod_gradient_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {W : WithLp 2 (E₁ × E₂) → ℝ} (hcvx : ConvexOn ℝ Set.univ W) (hW0 : W 0 = 0)
    {u : ℝ → E₁} {v : ℝ → E₂} {ζ₁ : E₁} {ζ₂ : E₂}
    (hgrad : HasGradientAt W (WithLp.toLp 2 (ζ₁, ζ₂)) (WithLp.toLp 2 (w k • u k, w k • v k))) :
    temperedRLNabla a α w
        (fun j ↦ (w j)⁻¹ * W (WithLp.toLp 2 (w j • u j, w j • v j))) k ≤
      inner ℝ ζ₁ (temperedRLNabla a α w u k) +
        inner ℝ ζ₂ (temperedRLNabla a α w v k) := by
  let x : ℝ → WithLp 2 (E₁ × E₂) := fun j ↦ WithLp.toLp 2 (u j, v j)
  have hgrad' : HasGradientAt W (WithLp.toLp 2 (ζ₁, ζ₂)) (w k • x k) := by
    change HasGradientAt W (WithLp.toLp 2 (ζ₁, ζ₂)) (w k • WithLp.toLp 2 (u k, v k))
    rwa [show w k • WithLp.toLp 2 (u k, v k) = WithLp.toLp 2 (w k • u k, w k • v k) from rfl]
  have hmain := temperedRLNabla_convex_gradient_le h0 h1 hk hwpos hcvx hW0 (x := x) hgrad'
  rw [(inner_prod_split a α k w u v ζ₁ ζ₂).2.1] at hmain
  exact hmain

/-- **Bivariate convex Grünwald--Letnikov inequality (`w > 0`)**: on `WithLp 2 (E₁ × E₂)`, for
`0 < α < 1`, `w > 0` on `discreteRay a`, and convex `W` with `W 0 = 0` and partial gradients
`ζ₁, ζ₂` at `(w k • u k, w k • v k)`. -/
theorem temperedGLNabla_convex_prod_gradient_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {W : WithLp 2 (E₁ × E₂) → ℝ} (hcvx : ConvexOn ℝ Set.univ W) (hW0 : W 0 = 0)
    {u : ℝ → E₁} {v : ℝ → E₂} {ζ₁ : E₁} {ζ₂ : E₂}
    (hgrad : HasGradientAt W (WithLp.toLp 2 (ζ₁, ζ₂)) (WithLp.toLp 2 (w k • u k, w k • v k))) :
    temperedGLNabla a α w
        (fun j ↦ (w j)⁻¹ * W (WithLp.toLp 2 (w j • u j, w j • v j))) k ≤
      inner ℝ ζ₁ (temperedGLNabla a α w u k) +
        inner ℝ ζ₂ (temperedGLNabla a α w v k) := by
  let x : ℝ → WithLp 2 (E₁ × E₂) := fun j ↦ WithLp.toLp 2 (u j, v j)
  have hgrad' : HasGradientAt W (WithLp.toLp 2 (ζ₁, ζ₂)) (w k • x k) := by
    change HasGradientAt W (WithLp.toLp 2 (ζ₁, ζ₂)) (w k • WithLp.toLp 2 (u k, v k))
    rwa [show w k • WithLp.toLp 2 (u k, v k) = WithLp.toLp 2 (w k • u k, w k • v k) from rfl]
  have hmain := temperedGLNabla_convex_gradient_le h0 h1 hk hwpos hcvx hW0 (x := x) hgrad'
  rw [(inner_prod_split a α k w u v ζ₁ ζ₂).2.2] at hmain
  exact hmain

private lemma abs_subgradient_pos {z : ℝ} :
    IsSubgradientAt (abs : ℝ → ℝ) z (Real.sign z) := by
  intro y
  rw [RCLike.inner_apply, RCLike.conj_to_real]
  rw [mul_comm]
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [Real.sign_of_neg hz, abs_of_neg hz, neg_one_mul, neg_sub]
    linarith [neg_le_abs y]
  · simp [Real.sign_zero]
  · rw [Real.sign_of_pos hz, abs_of_pos hz, one_mul]
    linarith [le_abs_self y]

private lemma tempered_abs_triple_pos {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j) (x : ℝ → ℝ) :
    temperedCaputoNabla a α w (fun j ↦ |x j|) k ≤
        Real.sign (x k) * temperedCaputoNabla a α w x k ∧
      temperedRLNabla a α w (fun j ↦ |x j|) k ≤
        Real.sign (x k) * temperedRLNabla a α w x k ∧
      temperedGLNabla a α w (fun j ↦ |x j|) k ≤
        Real.sign (x k) * temperedGLNabla a α w x k := by
  have hmem_k : k ∈ DiscreteFractional.discreteRay a :=
    DiscreteFractional.discreteRay_add_one_subset a hk
  have hwk : 0 < w k := hwpos k hmem_k
  have ht := tempered_subgradient_triple h0 h1 hk hwpos (W := abs) (x := x)
    (ζ := Real.sign (w k * x k)) abs_subgradient_pos
  have hsign : Real.sign (w k * x k) = Real.sign (x k) := by
    rcases lt_trichotomy (x k) 0 with hxk | hxk | hxk
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hwk hxk), Real.sign_of_neg hxk]
    · rw [hxk, mul_zero, Real.sign_zero]
    · rw [Real.sign_of_pos (mul_pos hwk hxk), Real.sign_of_pos hxk]
  have hfl : Nat.floor α = 0 := (Nat.floor_eq_iff h0.le).mpr ⟨by simpa using h0.le,
    by simpa using h1⟩
  have hc1 : temperedCaputoNabla a α w (fun j ↦ (w j)⁻¹ * |w j • x j|) k =
      temperedCaputoNabla a α w (fun j ↦ |x j|) k := by
    refine temperedCaputoNabla_congr hk (fun _ _ _ ↦ rfl) fun j hj _ ↦ ?_
    rw [hfl, zero_add, Nat.cast_one, add_sub_cancel_right] at hj
    have hwj := hwpos j hj
    rw [smul_eq_mul, abs_mul, abs_of_pos hwj, inv_mul_cancel_left₀ hwj.ne']
  have hc2 : temperedRLNabla a α w (fun j ↦ (w j)⁻¹ * |w j • x j|) k =
      temperedRLNabla a α w (fun j ↦ |x j|) k := by
    refine temperedRLNabla_congr hk (fun _ _ _ ↦ rfl) fun j hj _ ↦ ?_
    have hwj := hwpos j (DiscreteFractional.discreteRay_add_one_subset a hj)
    rw [smul_eq_mul, abs_mul, abs_of_pos hwj, inv_mul_cancel_left₀ hwj.ne']
  have hc3 : temperedGLNabla a α w (fun j ↦ (w j)⁻¹ * |w j • x j|) k =
      temperedGLNabla a α w (fun j ↦ |x j|) k := by
    refine temperedGLNabla_congr hk (fun _ _ _ ↦ rfl) fun j hj _ ↦ ?_
    have hwj := hwpos j (DiscreteFractional.discreteRay_add_one_subset a hj)
    rw [smul_eq_mul, abs_mul, abs_of_pos hwj, inv_mul_cancel_left₀ hwj.ne']
  obtain ⟨hcap, hrlgl⟩ := ht
  obtain ⟨hrl, hgl⟩ := hrlgl abs_zero
  rw [hc1, hsign] at hcap
  rw [hc2, hsign] at hrl
  rw [hc3, hsign] at hgl
  simp only [RCLike.inner_apply, RCLike.conj_to_real,
    mul_comm (temperedCaputoNabla _ _ _ _ _),
    mul_comm (temperedRLNabla _ _ _ _ _), mul_comm (temperedGLNabla _ _ _ _ _)] at hcap hrl hgl
  exact ⟨hcap, hrl, hgl⟩

/-- **Absolute-value sign Caputo inequality**: for `0 < α < 1` and any same-sign nonvanishing
weight `w` (`w > 0` or `w < 0`) on `discreteRay a`,
`temperedCaputoNabla a α w (fun j ↦ |x j|) k ≤ Real.sign (x k) * temperedCaputoNabla a α w x k`. -/
theorem temperedCaputoNabla_abs_le {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j) (x : ℝ → ℝ) :
    temperedCaputoNabla a α w (fun j ↦ |x j|) k ≤
      Real.sign (x k) * temperedCaputoNabla a α w x k := by
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp | hn
  · exact (tempered_abs_triple_pos h0 h1 hk hp x).1
  · have h := (tempered_abs_triple_pos h0 h1 hk (w := fun j ↦ -w j)
      (fun j hj ↦ neg_pos.mpr (hn j hj)) x).1
    have h1' := temperedCaputoNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w
      (fun j ↦ |x j|) k
    have h2' := temperedCaputoNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w x k
    simp only [neg_one_mul] at h1' h2'
    rw [← h1', ← h2'] at h
    exact h

/-- **Absolute-value sign Riemann--Liouville inequality**: for `0 < α < 1` and any same-sign
nonvanishing weight `w` (`w > 0` or `w < 0`) on `discreteRay a`,
`temperedRLNabla a α w (fun j ↦ |x j|) k ≤ Real.sign (x k) * temperedRLNabla a α w x k`. -/
theorem temperedRLNabla_abs_le {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j) (x : ℝ → ℝ) :
    temperedRLNabla a α w (fun j ↦ |x j|) k ≤
      Real.sign (x k) * temperedRLNabla a α w x k := by
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp | hn
  · exact (tempered_abs_triple_pos h0 h1 hk hp x).2.1
  · have h := (tempered_abs_triple_pos h0 h1 hk (w := fun j ↦ -w j)
      (fun j hj ↦ neg_pos.mpr (hn j hj)) x).2.1
    have h1' := temperedRLNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w
      (fun j ↦ |x j|) k
    have h2' := temperedRLNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w x k
    simp only [neg_one_mul] at h1' h2'
    rw [← h1', ← h2'] at h
    exact h

/-- **Absolute-value sign Grünwald--Letnikov inequality**: for `0 < α < 1` and any same-sign
nonvanishing weight `w` (`w > 0` or `w < 0`) on `discreteRay a`,
`temperedGLNabla a α w (fun j ↦ |x j|) k ≤ Real.sign (x k) * temperedGLNabla a α w x k`. -/
theorem temperedGLNabla_abs_le {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j) (x : ℝ → ℝ) :
    temperedGLNabla a α w (fun j ↦ |x j|) k ≤
      Real.sign (x k) * temperedGLNabla a α w x k := by
  rw [← temperedRLNabla_eq_temperedGLNabla (n := 1) le_rfl (by norm_num; exact h0)
      (by simpa using h1) hk,
    ← temperedRLNabla_eq_temperedGLNabla (n := 1) le_rfl (by norm_num; exact h0)
      (by simpa using h1) hk]
  exact temperedRLNabla_abs_le h0 h1 hk hwne hwpos x

/-- **Differentiable concave Caputo inequality (`w > 0`)**: for `0 < α < 1`, `w > 0` on
`discreteRay a`, and concave `W : E → ℝ` with gradient `ζ` at `w k • x k`,
`⟪ζ, {}_{a}^{\mathrm{C}}\nabla_k^{\alpha, w} x(k)⟫_ℝ ≤`
`${}_{a}^{\mathrm{C}}\nabla_k^{\alpha, w} V_k(x(k))`. -/
theorem temperedCaputoNabla_concave_gradient_ge [CompleteSpace E] {a α k : ℝ} {w : ℝ → ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {W : E → ℝ} (hcav : ConcaveOn ℝ Set.univ W) {x : ℝ → E} {ζ : E}
    (hgrad : HasGradientAt W ζ (w k • x k)) :
    inner ℝ ζ (temperedCaputoNabla a α w x k) ≤
      temperedCaputoNabla a α w (fun j ↦ (w j)⁻¹ * W (w j • x j)) k := by
  have h := temperedCaputoNabla_convex_gradient_le h0 h1 hk hwpos hcav.neg (x := x)
    (hasGradientAt_neg (E := E) hgrad)
  have hneg_w : (fun j ↦ (w j)⁻¹ * ((-W) (w j • x j))) =
      fun j ↦ -((w j)⁻¹ * W (w j • x j)) := by
    ext j; simp [Pi.neg_apply]
  rw [hneg_w, temperedCaputoNabla_neg (E := ℝ), inner_neg_left] at h
  linarith

/-- **Differentiable concave Riemann--Liouville inequality (`w > 0`)**: for `0 < α < 1`, `w > 0`
on `discreteRay a`, and concave `W : E → ℝ` with `W 0 = 0` and gradient `ζ` at `w k • x k`. -/
theorem temperedRLNabla_concave_gradient_ge [CompleteSpace E] {a α k : ℝ} {w : ℝ → ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {W : E → ℝ} (hcav : ConcaveOn ℝ Set.univ W) (hW0 : W 0 = 0) {x : ℝ → E} {ζ : E}
    (hgrad : HasGradientAt W ζ (w k • x k)) :
    inner ℝ ζ (temperedRLNabla a α w x k) ≤
      temperedRLNabla a α w (fun j ↦ (w j)⁻¹ * W (w j • x j)) k := by
  have h := temperedRLNabla_convex_gradient_le h0 h1 hk hwpos hcav.neg (by simp [hW0]) (x := x)
    (hasGradientAt_neg (E := E) hgrad)
  have hneg_w : (fun j ↦ (w j)⁻¹ * ((-W) (w j • x j))) =
      fun j ↦ -((w j)⁻¹ * W (w j • x j)) := by
    ext j; simp [Pi.neg_apply]
  rw [hneg_w, temperedRLNabla_neg (E := ℝ), inner_neg_left] at h
  linarith

/-- **Differentiable concave Grünwald--Letnikov inequality (`w > 0`)**: for `0 < α < 1`, `w > 0`
on `discreteRay a`, and concave `W : E → ℝ` with `W 0 = 0` and gradient `ζ` at `w k • x k`. -/
theorem temperedGLNabla_concave_gradient_ge [CompleteSpace E] {a α k : ℝ} {w : ℝ → ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {W : E → ℝ} (hcav : ConcaveOn ℝ Set.univ W) (hW0 : W 0 = 0) {x : ℝ → E} {ζ : E}
    (hgrad : HasGradientAt W ζ (w k • x k)) :
    inner ℝ ζ (temperedGLNabla a α w x k) ≤
      temperedGLNabla a α w (fun j ↦ (w j)⁻¹ * W (w j • x j)) k := by
  have h := temperedGLNabla_convex_gradient_le h0 h1 hk hwpos hcav.neg (by simp [hW0]) (x := x)
    (hasGradientAt_neg (E := E) hgrad)
  have hneg_w : (fun j ↦ (w j)⁻¹ * ((-W) (w j • x j))) =
      fun j ↦ -((w j)⁻¹ * W (w j • x j)) := by
    ext j; simp [Pi.neg_apply]
  rw [hneg_w, temperedGLNabla_neg (E := ℝ), inner_neg_left] at h
  linarith

/-! ### Negative-Weight Counterexamples -/

/-- Counterexample showing that the differentiable convex tempered difference inequalities reverse
for negative weights `w < 0`: take `a = 0`, `k = 1`, `α = 1 / 2`, `w j = -1`, `W z = z ^ 2`,
`x 0 = 0`, and `x 1 = 1`. Here `W` is differentiable convex with `W 0 = 0`, `V(u) = -u^2`, and
`dW/dz(-u) = -2 u = dV/du(u)` everywhere, yet at `k = 1` every tempered difference evaluates to
`-1 > -2 = ζ * 1`. -/
theorem not_temperedDiff_convex_of_neg_weight :
    let a : ℝ := 0
    let α : ℝ := 1 / 2
    let k : ℝ := 1
    let w : ℝ → ℝ := fun _ ↦ -1
    let W : ℝ → ℝ := fun z ↦ z ^ 2
    let x : ℝ → ℝ := fun j ↦ if j ≤ 0 then 0 else 1
    let V : ℝ → ℝ := fun j ↦ (w j)⁻¹ * W (w j * x j)
    let ζ : ℝ := -2
    ConvexOn ℝ Set.univ W ∧ W 0 = 0 ∧
      HasGradientAt W ζ (w k * x k) ∧
      HasGradientAt (fun u ↦ (w k)⁻¹ * W (w k * u)) ζ (x k) ∧
      (∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0) ∧
      (∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j) ∧
      inner ℝ ζ (temperedCaputoNabla a α w x k) < temperedCaputoNabla a α w V k ∧
      inner ℝ ζ (temperedRLNabla a α w x k) < temperedRLNabla a α w V k ∧
      inner ℝ ζ (temperedGLNabla a α w x k) < temperedGLNabla a α w V k := by
  intro a α k w W x V ζ
  have hgradW : HasGradientAt W ζ (w k * x k) := by
    have hderiv : HasDerivAt W (-2) (-1) := by
      have hid := (hasDerivAt_id (-1 : ℝ)).pow 2
      exact (hid.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by norm_num)
    have hwkx : w k * x k = -1 := by norm_num [w, k, x]
    rw [hwkx]
    simpa [ζ] using hderiv.hasGradientAt
  have hk_eq : k = a + 1 := by norm_num [a, k]
  have hcap_V : temperedCaputoNabla a α w V k = -1 := by
    rw [hk_eq, temperedCaputoNabla_at_succ (E := ℝ) (by norm_num [α]) (by norm_num [α])
      (by norm_num [w])]; norm_num [a, w, V, W, x]
  have hcap_x : temperedCaputoNabla a α w x k = 1 := by
    rw [hk_eq, temperedCaputoNabla_at_succ (E := ℝ) (by norm_num [α]) (by norm_num [α])
      (by norm_num [w])]; norm_num [a, w, x]
  have hrl_V : temperedRLNabla a α w V k = -1 := by
    rw [hk_eq, temperedRLNabla_at_succ (E := ℝ) (by norm_num [α]) (by norm_num [α])
      (by norm_num [w])]; norm_num [a, w, V, W, x]
  have hrl_x : temperedRLNabla a α w x k = 1 := by
    rw [hk_eq, temperedRLNabla_at_succ (E := ℝ) (by norm_num [α]) (by norm_num [α])
      (by norm_num [w])]; norm_num [a, w, x]
  have hgl_V : temperedGLNabla a α w V k = -1 := by
    rw [hk_eq, temperedGLNabla_at_succ (E := ℝ) (by norm_num [w])]; norm_num [a, w, V, W, x]
  have hgl_x : temperedGLNabla a α w x k = 1 := by
    rw [hk_eq, temperedGLNabla_at_succ (E := ℝ) (by norm_num [w])]; norm_num [a, w, x]
  refine ⟨(by norm_num : Even 2).convexOn_pow, by norm_num, hgradW,
    (hasGradientAt_inv_mul_comp_smul_iff (E := ℝ) (c := w k) (by norm_num [w])).mpr hgradW,
    fun _ _ ↦ by norm_num [w], fun _ _ ↦ by norm_num [w], ?_, ?_, ?_⟩
  · rw [hcap_V, hcap_x]; norm_num [inner, ζ]
  · rw [hrl_V, hrl_x]; norm_num [inner, ζ]
  · rw [hgl_V, hgl_x]; norm_num [inner, ζ]

/-- Counterexample showing that the differentiable concave tempered difference inequalities reverse
for negative weights `w < 0`: take `a = 0`, `k = 1`, `α = 1 / 2`, `w j = -1`, `W z = -(z ^ 2)`
(concave), and `x j = if j ≤ 0 then 0 else 1`. -/
theorem not_temperedDiff_concave_of_neg_weight :
    let a : ℝ := 0
    let α : ℝ := 1 / 2
    let k : ℝ := 1
    let w : ℝ → ℝ := fun _ ↦ -1
    let W : ℝ → ℝ := fun z ↦ -(z ^ 2)
    let x : ℝ → ℝ := fun j ↦ if j ≤ 0 then 0 else 1
    let V : ℝ → ℝ := fun j ↦ (w j)⁻¹ * W (w j * x j)
    let ζ : ℝ := 2
    ConcaveOn ℝ Set.univ W ∧ W 0 = 0 ∧
      HasGradientAt W ζ (w k * x k) ∧
      HasGradientAt (fun u ↦ (w k)⁻¹ * W (w k * u)) ζ (x k) ∧
      (∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0) ∧
      (∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j) ∧
      temperedCaputoNabla a α w V k < inner ℝ ζ (temperedCaputoNabla a α w x k) ∧
      temperedRLNabla a α w V k < inner ℝ ζ (temperedRLNabla a α w x k) ∧
      temperedGLNabla a α w V k < inner ℝ ζ (temperedGLNabla a α w x k) := by
  intro a α k w W x V ζ
  have hgradW : HasGradientAt W ζ (w k * x k) := by
    have hderiv : HasDerivAt W 2 (-1) := by
      have hid := ((hasDerivAt_id (-1 : ℝ)).pow 2).neg
      exact (hid.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by norm_num)
    have hwkx : w k * x k = -1 := by norm_num [w, k, x]
    rw [hwkx]
    simpa [ζ] using hderiv.hasGradientAt
  have hk_eq : k = a + 1 := by norm_num [a, k]
  have hcap_V : temperedCaputoNabla a α w V k = 1 := by
    rw [hk_eq, temperedCaputoNabla_at_succ (E := ℝ) (by norm_num [α]) (by norm_num [α])
      (by norm_num [w])]; norm_num [a, w, V, W, x]
  have hcap_x : temperedCaputoNabla a α w x k = 1 := by
    rw [hk_eq, temperedCaputoNabla_at_succ (E := ℝ) (by norm_num [α]) (by norm_num [α])
      (by norm_num [w])]; norm_num [a, w, x]
  have hrl_V : temperedRLNabla a α w V k = 1 := by
    rw [hk_eq, temperedRLNabla_at_succ (E := ℝ) (by norm_num [α]) (by norm_num [α])
      (by norm_num [w])]; norm_num [a, w, V, W, x]
  have hrl_x : temperedRLNabla a α w x k = 1 := by
    rw [hk_eq, temperedRLNabla_at_succ (E := ℝ) (by norm_num [α]) (by norm_num [α])
      (by norm_num [w])]; norm_num [a, w, x]
  have hgl_V : temperedGLNabla a α w V k = 1 := by
    rw [hk_eq, temperedGLNabla_at_succ (E := ℝ) (by norm_num [w])]; norm_num [a, w, V, W, x]
  have hgl_x : temperedGLNabla a α w x k = 1 := by
    rw [hk_eq, temperedGLNabla_at_succ (E := ℝ) (by norm_num [w])]; norm_num [a, w, x]
  refine ⟨((by norm_num : Even 2).convexOn_pow).neg, by norm_num, hgradW,
    (hasGradientAt_inv_mul_comp_smul_iff (E := ℝ) (c := w k) (by norm_num [w])).mpr hgradW,
    fun _ _ ↦ by norm_num [w], fun _ _ ↦ by norm_num [w], ?_, ?_, ?_⟩
  · rw [hcap_V, hcap_x]; norm_num [inner, ζ]
  · rw [hrl_V, hrl_x]; norm_num [inner, ζ]
  · rw [hgl_V, hgl_x]; norm_num [inner, ζ]

end ConvexAndConcaveInequalities

/-! ### Monotone-Weight and Chebyshev Difference Inequalities -/

section MonotoneAndChebyshevDifference

private lemma caputo_antitone_inner_pos {n : ℕ} {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {φ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ i : Fin n, AntitoneOn (fun j ↦ φ j i) (DiscreteFractional.discreteRay a ∩ Set.Iic k))
    (hx : ∀ j ∈ DiscreteFractional.discreteRay a, j ≤ k → ∀ i : Fin n, 0 ≤ x j i) :
    temperedCaputoNabla a α w (fun j ↦ inner ℝ (φ j) (x j)) k ≤
      inner ℝ (φ k) (temperedCaputoNabla a α w x k) := by
  have hmem_k : k ∈ DiscreteFractional.discreteRay a :=
    DiscreteFractional.discreteRay_add_one_subset a hk
  let h : ℝ → ℝ := fun j ↦ w j * inner ℝ (φ j - φ k) (x j)
  have hh_nn : ∀ j ∈ DiscreteFractional.discreteRay a, j ≤ k → 0 ≤ h j := fun j hj hjle ↦ by
    have hinner_nn : 0 ≤ inner ℝ (φ j - φ k) (x j) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hφi : 0 ≤ φ j i - φ k i := sub_nonneg.mpr (hφ i ⟨hj, hjle⟩ ⟨hmem_k, le_rfl⟩ hjle)
      exact mul_nonneg (hx j hj hjle i) (by simpa using hφi)
    exact mul_nonneg (hwpos j hj).le hinner_nn
  have hcap := caputo_shifted_nonpos h0 h1 hk h 0 (fun j hj hjle ↦ by simpa using hh_nn j hj hjle)
    (by dsimp [h]; simp)
  have hfun_h : h = fun j ↦ w j * inner ℝ (φ j) (x j) - w j * inner ℝ (φ k) (x j) := by
    ext j; dsimp [h]; rw [inner_sub_left, mul_sub]
  rw [hfun_h, caputoNabla_sub (E := ℝ)] at hcap
  have hm := mul_le_mul_of_nonneg_left (sub_nonpos.mp hcap) (inv_nonneg.mpr (hwpos k hmem_k).le)
  rw [(inner_eq_sum_comp a α k w x (φ k)).1, temperedCaputoNabla_def, temperedCaputoNabla_def,
    smul_eq_mul, smul_eq_mul]
  exact hm

private lemma gl_antitone_inner_pos {n : ℕ} {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {φ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ i : Fin n,
      AntitoneOn (fun j ↦ φ j i) (DiscreteFractional.discreteRay (a + 1) ∩ Set.Iic k))
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → ∀ i : Fin n, 0 ≤ x j i) :
    temperedGLNabla a α w (fun j ↦ inner ℝ (φ j) (x j)) k ≤
      inner ℝ (φ k) (temperedGLNabla a α w x k) := by
  have hmem_k : k ∈ DiscreteFractional.discreteRay a :=
    DiscreteFractional.discreteRay_add_one_subset a hk
  let h : ℝ → ℝ := fun j ↦ w j * inner ℝ (φ j - φ k) (x j)
  have hh_nn : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ h j :=
    fun j hj hjle ↦ by
      have hinner_nn : 0 ≤ inner ℝ (φ j - φ k) (x j) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have hφi : 0 ≤ φ j i - φ k i := sub_nonneg.mpr (hφ i ⟨hj, hjle⟩ ⟨hk, le_rfl⟩ hjle)
        exact mul_nonneg (hx j hj hjle i) (by simpa using hφi)
      exact mul_nonneg (hwpos j (DiscreteFractional.discreteRay_add_one_subset a hj)).le hinner_nn
  have hgl := gl_shifted_nonpos h0 h1 hk h 0 (fun j hj hjle ↦ by simpa using hh_nn j hj hjle)
    (by dsimp [h]; simp) le_rfl
  have hfun_h : h = fun j ↦ w j * inner ℝ (φ j) (x j) - w j * inner ℝ (φ k) (x j) := by
    ext j; dsimp [h]; rw [inner_sub_left, mul_sub]
  rw [hfun_h, glNabla_sub (E := ℝ)] at hgl
  have hm := mul_le_mul_of_nonneg_left (sub_nonpos.mp hgl) (inv_nonneg.mpr (hwpos k hmem_k).le)
  rw [(inner_eq_sum_comp a α k w x (φ k)).2.2, temperedGLNabla_def, temperedGLNabla_def,
    smul_eq_mul, smul_eq_mul]
  exact hm

/-- **Antitone-factor Caputo inner-product inequality**: if `φ` is componentwise antitone and `x`
is componentwise nonnegative on `discreteRay a ∩ (-∞, k]`, then for `0 < α < 1` and same-sign
nonvanishing `w` on `discreteRay a`,
`${}_{a}^{\mathrm{C}}\nabla_k^{\alpha, w} ⟪φ k, x k⟫_ℝ ≤`
`⟪φ k, {}_{a}^{\mathrm{C}}\nabla_k^{\alpha, w} x k⟫_ℝ`. -/
theorem temperedCaputoNabla_antitone_inner_le {n : ℕ} {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {φ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ i : Fin n, AntitoneOn (fun j ↦ φ j i) (DiscreteFractional.discreteRay a ∩ Set.Iic k))
    (hx : ∀ j ∈ DiscreteFractional.discreteRay a, j ≤ k → ∀ i : Fin n, 0 ≤ x j i) :
    temperedCaputoNabla a α w (fun j ↦ inner ℝ (φ j) (x j)) k ≤
      inner ℝ (φ k) (temperedCaputoNabla a α w x k) := by
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp | hn
  · exact caputo_antitone_inner_pos h0 h1 hk hp hφ hx
  · have h := caputo_antitone_inner_pos h0 h1 hk (w := fun j ↦ -w j)
      (fun j hj ↦ neg_pos.mpr (hn j hj)) hφ hx
    have h1' := temperedCaputoNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w
      (fun j ↦ inner ℝ (φ j) (x j)) k
    have h2' := temperedCaputoNabla_const_mul_weight (E := EuclideanSpace ℝ (Fin n)) a α (c := -1)
      (by norm_num) w x k
    simp only [neg_one_mul] at h1' h2'
    rwa [← h1', ← h2'] at h

/-- **Antitone-factor Grünwald--Letnikov inner-product inequality**: if `φ` is componentwise
antitone and `x` is componentwise nonnegative on `discreteRay (a + 1) ∩ (-∞, k]`, then for
`0 < α < 1` and same-sign nonvanishing `w` on `discreteRay a`,
`${}_{a}^{\mathrm{G}}\nabla_k^{\alpha, w} ⟪φ k, x k⟫_ℝ ≤`
`⟪φ k, {}_{a}^{\mathrm{G}}\nabla_k^{\alpha, w} x k⟫_ℝ`. -/
theorem temperedGLNabla_antitone_inner_le {n : ℕ} {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {φ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ i : Fin n,
      AntitoneOn (fun j ↦ φ j i) (DiscreteFractional.discreteRay (a + 1) ∩ Set.Iic k))
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → ∀ i : Fin n, 0 ≤ x j i) :
    temperedGLNabla a α w (fun j ↦ inner ℝ (φ j) (x j)) k ≤
      inner ℝ (φ k) (temperedGLNabla a α w x k) := by
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp | hn
  · exact gl_antitone_inner_pos h0 h1 hk hp hφ hx
  · have h := gl_antitone_inner_pos h0 h1 hk (w := fun j ↦ -w j)
      (fun j hj ↦ neg_pos.mpr (hn j hj)) hφ hx
    have h1' := temperedGLNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w
      (fun j ↦ inner ℝ (φ j) (x j)) k
    have h2' := temperedGLNabla_const_mul_weight (E := EuclideanSpace ℝ (Fin n)) a α (c := -1)
      (by norm_num) w x k
    simp only [neg_one_mul] at h1' h2'
    rwa [← h1', ← h2'] at h

/-- **Antitone-factor Riemann--Liouville inner-product inequality**: if `φ` is componentwise
antitone and `x` is componentwise nonnegative on `discreteRay (a + 1) ∩ (-∞, k]`, then for
`0 < α < 1` and same-sign nonvanishing `w` on `discreteRay a`,
`${}_{a}^{\mathrm{R}}\nabla_k^{\alpha, w} ⟪φ k, x k⟫_ℝ ≤`
`⟪φ k, {}_{a}^{\mathrm{R}}\nabla_k^{\alpha, w} x k⟫_ℝ`. -/
theorem temperedRLNabla_antitone_inner_le {n : ℕ} {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {φ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ i : Fin n,
      AntitoneOn (fun j ↦ φ j i) (DiscreteFractional.discreteRay (a + 1) ∩ Set.Iic k))
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → ∀ i : Fin n, 0 ≤ x j i) :
    temperedRLNabla a α w (fun j ↦ inner ℝ (φ j) (x j)) k ≤
      inner ℝ (φ k) (temperedRLNabla a α w x k) := by
  rw [temperedRLNabla_eq_temperedGLNabla (n := 1) le_rfl (by norm_num; exact h0)
      (by simpa using h1) hk,
    temperedRLNabla_eq_temperedGLNabla (n := 1) le_rfl (by norm_num; exact h0)
      (by simpa using h1) hk]
  exact temperedGLNabla_antitone_inner_le h0 h1 hk hwne hwpos hφ hx

/-- **Monotone-factor Caputo inner-product inequality**: when `φ` is componentwise monotone
increasing and `x` is componentwise nonnegative on `discreteRay a ∩ (-∞, k]`, the Caputo
inner-product inequality reverses. -/
theorem temperedCaputoNabla_monotone_inner_ge {n : ℕ} {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {φ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ i : Fin n, MonotoneOn (fun j ↦ φ j i) (DiscreteFractional.discreteRay a ∩ Set.Iic k))
    (hx : ∀ j ∈ DiscreteFractional.discreteRay a, j ≤ k → ∀ i : Fin n, 0 ≤ x j i) :
    inner ℝ (φ k) (temperedCaputoNabla a α w x k) ≤
      temperedCaputoNabla a α w (fun j ↦ inner ℝ (φ j) (x j)) k := by
  have h := temperedCaputoNabla_antitone_inner_le h0 h1 hk hwne hwpos (φ := fun j ↦ -φ j)
    (fun i ↦ (hφ i).neg) hx
  have hneg : (fun j ↦ inner ℝ (-φ j) (x j)) = fun j ↦ -inner ℝ (φ j) (x j) := by
    ext j; exact inner_neg_left _ _
  rw [hneg, temperedCaputoNabla_neg (E := ℝ), inner_neg_left] at h
  linarith

/-- **Monotone-factor Riemann--Liouville inner-product inequality**: when `φ` is componentwise
monotone increasing and `x` is componentwise nonnegative on `discreteRay (a + 1) ∩ (-∞, k]`, the
Riemann--Liouville inner-product inequality reverses. -/
theorem temperedRLNabla_monotone_inner_ge {n : ℕ} {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {φ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ i : Fin n,
      MonotoneOn (fun j ↦ φ j i) (DiscreteFractional.discreteRay (a + 1) ∩ Set.Iic k))
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → ∀ i : Fin n, 0 ≤ x j i) :
    inner ℝ (φ k) (temperedRLNabla a α w x k) ≤
      temperedRLNabla a α w (fun j ↦ inner ℝ (φ j) (x j)) k := by
  have h := temperedRLNabla_antitone_inner_le h0 h1 hk hwne hwpos (φ := fun j ↦ -φ j)
    (fun i ↦ (hφ i).neg) hx
  have hneg : (fun j ↦ inner ℝ (-φ j) (x j)) = fun j ↦ -inner ℝ (φ j) (x j) := by
    ext j; exact inner_neg_left _ _
  rw [hneg, temperedRLNabla_neg (E := ℝ), inner_neg_left] at h
  linarith

/-- **Monotone-factor Grünwald--Letnikov inner-product inequality**: when `φ` is componentwise
monotone increasing and `x` is componentwise nonnegative on `discreteRay (a + 1) ∩ (-∞, k]`, the
Grünwald--Letnikov inner-product inequality reverses. -/
theorem temperedGLNabla_monotone_inner_ge {n : ℕ} {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {φ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ i : Fin n,
      MonotoneOn (fun j ↦ φ j i) (DiscreteFractional.discreteRay (a + 1) ∩ Set.Iic k))
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → ∀ i : Fin n, 0 ≤ x j i) :
    inner ℝ (φ k) (temperedGLNabla a α w x k) ≤
      temperedGLNabla a α w (fun j ↦ inner ℝ (φ j) (x j)) k := by
  have h := temperedGLNabla_antitone_inner_le h0 h1 hk hwne hwpos (φ := fun j ↦ -φ j)
    (fun i ↦ (hφ i).neg) hx
  have hneg : (fun j ↦ inner ℝ (-φ j) (x j)) = fun j ↦ -inner ℝ (φ j) (x j) := by
    ext j; exact inner_neg_left _ _
  rw [hneg, temperedGLNabla_neg (E := ℝ), inner_neg_left] at h
  linarith

/-- Counterexample showing that the Caputo antitone-factor inequality fails if `φ` is only assumed
componentwise antitone on `discreteRay (a + 1) ∩ (-∞, k]` rather than `discreteRay a ∩ (-∞, k]`:
take `n = 1`, `a = 0`, `α = 1 / 2`, `k = 1`, `w ≡ 1`, `φ j = 0` for `j ≤ 0` and `φ j = 1` for
`0 < j`, and `x ≡ 1`. Then `φ` is constant (hence antitone) on `discreteRay 1` and `x ≥ 0`
everywhere on `discreteRay 0`, yet at `k = 1` the Caputo difference of `⟪φ j, x j⟫_ℝ` equals `1`
whereas `⟪φ 1, {}_{0}^{\mathrm{C}}\nabla_1^{1/2, w} x 1⟫_ℝ = 0`. -/
theorem not_temperedCaputoNabla_antitone_inner_le_on_succ_only :
    let a : ℝ := 0
    let α : ℝ := 1 / 2
    let k : ℝ := 1
    let w : ℝ → ℝ := fun _ ↦ 1
    let φ : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ WithLp.toLp 2 (fun _ ↦ if j ≤ 0 then (0 : ℝ) else 1)
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    0 < α ∧ α < 1 ∧ k ∈ DiscreteFractional.discreteRay (a + 1) ∧
      (∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0) ∧
      (∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j) ∧
      (∀ i : Fin 1,
        AntitoneOn (fun j ↦ φ j i) (DiscreteFractional.discreteRay (a + 1) ∩ Set.Iic k)) ∧
      (∀ j ∈ DiscreteFractional.discreteRay a, j ≤ k → ∀ i : Fin 1, 0 ≤ x j i) ∧
      inner ℝ (φ k) (temperedCaputoNabla a α w x k) <
        temperedCaputoNabla a α w (fun j ↦ inner ℝ (φ j) (x j)) k := by
  intro a α k w φ x
  refine ⟨by norm_num [α], by norm_num [α], ⟨0, by norm_num [a, k]⟩,
    fun _ _ ↦ by norm_num [w], fun _ _ ↦ by norm_num [w], ?_, fun _ _ _ _ ↦ zero_le_one, ?_⟩
  · intro i j₁ hj₁ j₂ hj₂ _
    have h1 : ¬ j₁ ≤ 0 := by
      have := DiscreteFractional.le_of_mem_discreteRay hj₁.1; linarith [show a = 0 from rfl]
    have h2 : ¬ j₂ ≤ 0 := by
      have := DiscreteFractional.le_of_mem_discreteRay hj₂.1; linarith [show a = 0 from rfl]
    simp [φ, h1, h2]
  · have hk_eq : k = a + 1 := by norm_num [a, k]
    have hcap_x : temperedCaputoNabla a α w x k = 0 := by
      rw [hk_eq, temperedCaputoNabla_at_succ (a := a) (α := α) (w := w)
        (by norm_num [α]) (by norm_num [α]) (by norm_num [w])]
      simp [w, x]
    have hcap_in : temperedCaputoNabla a α w (fun j ↦ inner ℝ (φ j) (x j)) k = 1 := by
      rw [hk_eq, temperedCaputoNabla_at_succ (E := ℝ) (a := a) (α := α) (w := w)
        (by norm_num [α]) (by norm_num [α]) (by norm_num [w])]
      simp [a, w, φ, x, PiLp.inner_apply]
    rw [hcap_x, inner_zero_right, hcap_in]
    exact zero_lt_one

private lemma sync_triple_pos {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j)
    {u v : ℝ → E} (hsync : IsSynchronousOn (DiscreteFractional.discreteRay a) u v) :
    temperedCaputoNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k +
        inner ℝ (u k) (v k) * temperedCaputoNabla a α w (fun _ ↦ (1 : ℝ)) k ≤
      inner ℝ (u k) (temperedCaputoNabla a α w v k) +
        inner ℝ (v k) (temperedCaputoNabla a α w u k) ∧
    temperedRLNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k +
        inner ℝ (u k) (v k) * temperedRLNabla a α w (fun _ ↦ (1 : ℝ)) k ≤
      inner ℝ (u k) (temperedRLNabla a α w v k) +
        inner ℝ (v k) (temperedRLNabla a α w u k) ∧
    temperedGLNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k +
        inner ℝ (u k) (v k) * temperedGLNabla a α w (fun _ ↦ (1 : ℝ)) k ≤
      inner ℝ (u k) (temperedGLNabla a α w v k) +
        inner ℝ (v k) (temperedGLNabla a α w u k) := by
  have hmem_k : k ∈ DiscreteFractional.discreteRay a :=
    DiscreteFractional.discreteRay_add_one_subset a hk
  have hwk : 0 < w k := hwpos k hmem_k
  have hinv : 0 ≤ (w k)⁻¹ := inv_nonneg.mpr hwk.le
  let g : ℝ → ℝ := fun j ↦ w j * inner ℝ (u j - u k) (v j - v k)
  have hg_nn : ∀ j ∈ DiscreteFractional.discreteRay a, j ≤ k → 0 ≤ g j := fun j hj _ ↦
    mul_nonneg (hwpos j hj).le ((isSynchronousOn_iff.mp hsync) j hj k hmem_k)
  have hgk : g k = 0 := by dsimp [g]; simp
  have hcap := caputo_shifted_nonpos h0 h1 hk g 0 (fun j hj hjle ↦ by simpa using hg_nn j hj hjle)
    hgk
  have hrl := rl_shifted_nonpos h0 h1 hk g 0 (fun j hj hjle ↦ by simpa using hg_nn j hj hjle)
    hgk le_rfl
  have hgl := gl_shifted_nonpos h0 h1 hk g 0
    (fun j hj hjle ↦ by
      simpa using hg_nn j (DiscreteFractional.discreteRay_add_one_subset a hj) hjle)
    hgk le_rfl
  have hfun_g : g = fun j ↦ (w j * inner ℝ (u j) (v j) +
      inner ℝ (u k) (v k) * (w j * (1 : ℝ))) -
      (w j * inner ℝ (u k) (v j) + w j * inner ℝ (v k) (u j)) := by
    ext j
    dsimp [g]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (v k) (u j)]
    ring
  have h_u := inner_eq_sum_comp a α k w v (u k)
  have h_v := inner_eq_sum_comp a α k w u (v k)
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun_g, caputoNabla_sub (E := ℝ), caputoNabla_add (E := ℝ), caputoNabla_add (E := ℝ),
      show (fun j ↦ inner ℝ (u k) (v k) * (w j * (1 : ℝ))) =
        fun j ↦ inner ℝ (u k) (v k) • (w j * (1 : ℝ)) from funext fun _ ↦ rfl,
      caputoNabla_smul (E := ℝ)] at hcap
    have hm := mul_le_mul_of_nonneg_left (sub_nonpos.mp hcap) hinv
    rw [h_u.1, h_v.1]
    simp only [temperedCaputoNabla_def, smul_eq_mul, mul_add] at hm ⊢
    linarith
  · rw [hfun_g, rlNabla_sub (E := ℝ), rlNabla_add (E := ℝ), rlNabla_add (E := ℝ),
      show (fun j ↦ inner ℝ (u k) (v k) * (w j * (1 : ℝ))) =
        fun j ↦ inner ℝ (u k) (v k) • (w j * (1 : ℝ)) from funext fun _ ↦ rfl,
      rlNabla_smul (E := ℝ)] at hrl
    have hm := mul_le_mul_of_nonneg_left (sub_nonpos.mp hrl) hinv
    rw [h_u.2.1, h_v.2.1]
    simp only [temperedRLNabla_def, smul_eq_mul, mul_add] at hm ⊢
    linarith
  · rw [hfun_g, glNabla_sub (E := ℝ), glNabla_add (E := ℝ), glNabla_add (E := ℝ),
      show (fun j ↦ inner ℝ (u k) (v k) * (w j * (1 : ℝ))) =
        fun j ↦ inner ℝ (u k) (v k) • (w j * (1 : ℝ)) from funext fun _ ↦ rfl,
      glNabla_smul (E := ℝ)] at hgl
    have hm := mul_le_mul_of_nonneg_left (sub_nonpos.mp hgl) hinv
    rw [h_u.2.2, h_v.2.2]
    simp only [temperedGLNabla_def, smul_eq_mul, mul_add] at hm ⊢
    linarith

/-- **Tempered Caputo Chebyshev difference inequality**: for `0 < α < 1`, synchronous
`u, v : ℝ → E` on `discreteRay a`, and same-sign nonvanishing weight `w` on `discreteRay a`. -/
theorem temperedCaputoNabla_sync_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {u v : ℝ → E} (hsync : IsSynchronousOn (DiscreteFractional.discreteRay a) u v) :
    temperedCaputoNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k +
        inner ℝ (u k) (v k) * temperedCaputoNabla a α w (fun _ ↦ (1 : ℝ)) k ≤
      inner ℝ (u k) (temperedCaputoNabla a α w v k) +
        inner ℝ (v k) (temperedCaputoNabla a α w u k) := by
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp | hn
  · exact (sync_triple_pos h0 h1 hk hp hsync).1
  · have h := (sync_triple_pos h0 h1 hk (w := fun j ↦ -w j)
      (fun j hj ↦ neg_pos.mpr (hn j hj)) hsync).1
    have h1' := temperedCaputoNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w
      (fun j ↦ inner ℝ (u j) (v j)) k
    have h2' := temperedCaputoNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w
      (fun _ ↦ (1 : ℝ)) k
    have h3' := temperedCaputoNabla_const_mul_weight (E := E) a α (c := -1) (by norm_num) w v k
    have h4' := temperedCaputoNabla_const_mul_weight (E := E) a α (c := -1) (by norm_num) w u k
    simp only [neg_one_mul] at h1' h2' h3' h4'
    rw [← h1', ← h2', ← h3', ← h4'] at h
    exact h

/-- **Tempered Riemann--Liouville Chebyshev difference inequality**: for `0 < α < 1`, synchronous
`u, v : ℝ → E` on `discreteRay a`, and same-sign nonvanishing `w` on `discreteRay a`. -/
theorem temperedRLNabla_sync_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {u v : ℝ → E} (hsync : IsSynchronousOn (DiscreteFractional.discreteRay a) u v) :
    temperedRLNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k +
        inner ℝ (u k) (v k) * temperedRLNabla a α w (fun _ ↦ (1 : ℝ)) k ≤
      inner ℝ (u k) (temperedRLNabla a α w v k) +
        inner ℝ (v k) (temperedRLNabla a α w u k) := by
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp | hn
  · exact (sync_triple_pos h0 h1 hk hp hsync).2.1
  · have h := (sync_triple_pos h0 h1 hk (w := fun j ↦ -w j)
      (fun j hj ↦ neg_pos.mpr (hn j hj)) hsync).2.1
    have h1' := temperedRLNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w
      (fun j ↦ inner ℝ (u j) (v j)) k
    have h2' := temperedRLNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w
      (fun _ ↦ (1 : ℝ)) k
    have h3' := temperedRLNabla_const_mul_weight (E := E) a α (c := -1) (by norm_num) w v k
    have h4' := temperedRLNabla_const_mul_weight (E := E) a α (c := -1) (by norm_num) w u k
    simp only [neg_one_mul] at h1' h2' h3' h4'
    rw [← h1', ← h2', ← h3', ← h4'] at h
    exact h

/-- **Tempered Grünwald--Letnikov Chebyshev difference inequality**: for `0 < α < 1`, synchronous
`u, v : ℝ → E` on `discreteRay a`, and same-sign nonvanishing `w` on `discreteRay a`. -/
theorem temperedGLNabla_sync_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {u v : ℝ → E} (hsync : IsSynchronousOn (DiscreteFractional.discreteRay a) u v) :
    temperedGLNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k +
        inner ℝ (u k) (v k) * temperedGLNabla a α w (fun _ ↦ (1 : ℝ)) k ≤
      inner ℝ (u k) (temperedGLNabla a α w v k) +
        inner ℝ (v k) (temperedGLNabla a α w u k) := by
  rcases sameSignOn_discreteRay_iff.mp ⟨hwne, hwpos⟩ with hp | hn
  · exact (sync_triple_pos h0 h1 hk hp hsync).2.2
  · have h := (sync_triple_pos h0 h1 hk (w := fun j ↦ -w j)
      (fun j hj ↦ neg_pos.mpr (hn j hj)) hsync).2.2
    have h1' := temperedGLNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w
      (fun j ↦ inner ℝ (u j) (v j)) k
    have h2' := temperedGLNabla_const_mul_weight (E := ℝ) a α (c := -1) (by norm_num) w
      (fun _ ↦ (1 : ℝ)) k
    have h3' := temperedGLNabla_const_mul_weight (E := E) a α (c := -1) (by norm_num) w v k
    have h4' := temperedGLNabla_const_mul_weight (E := E) a α (c := -1) (by norm_num) w u k
    simp only [neg_one_mul] at h1' h2' h3' h4'
    rw [← h1', ← h2', ← h3', ← h4'] at h
    exact h

/-- **Asynchronous Caputo Chebyshev difference inequality**: when `u, v : ℝ → E` are asynchronous
on `discreteRay a`, the Caputo Chebyshev difference inequality reverses. -/
theorem temperedCaputoNabla_async_ge {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {u v : ℝ → E} (hasync : IsAsynchronousOn (DiscreteFractional.discreteRay a) u v) :
    inner ℝ (u k) (temperedCaputoNabla a α w v k) +
        inner ℝ (v k) (temperedCaputoNabla a α w u k) ≤
      temperedCaputoNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k +
        inner ℝ (u k) (v k) * temperedCaputoNabla a α w (fun _ ↦ (1 : ℝ)) k := by
  have h := temperedCaputoNabla_sync_le h0 h1 hk hwne hwpos (u := u) (v := fun j ↦ -v j)
    (isAsynchronousOn_iff_isSynchronousOn_neg.mp hasync)
  have h1' : (fun j ↦ inner ℝ (u j) (-v j)) = fun j ↦ -inner ℝ (u j) (v j) := by
    ext j; exact inner_neg_right _ _
  rw [h1', temperedCaputoNabla_neg (E := ℝ), temperedCaputoNabla_neg (E := E), inner_neg_right,
    inner_neg_right, inner_neg_left] at h
  linarith

/-- **Asynchronous Riemann--Liouville Chebyshev difference inequality**: when `u, v : ℝ → E` are
asynchronous on `discreteRay a`, the Riemann--Liouville Chebyshev difference inequality reverses. -/
theorem temperedRLNabla_async_ge {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {u v : ℝ → E} (hasync : IsAsynchronousOn (DiscreteFractional.discreteRay a) u v) :
    inner ℝ (u k) (temperedRLNabla a α w v k) +
        inner ℝ (v k) (temperedRLNabla a α w u k) ≤
      temperedRLNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k +
        inner ℝ (u k) (v k) * temperedRLNabla a α w (fun _ ↦ (1 : ℝ)) k := by
  have h := temperedRLNabla_sync_le h0 h1 hk hwne hwpos (u := u) (v := fun j ↦ -v j)
    (isAsynchronousOn_iff_isSynchronousOn_neg.mp hasync)
  have h1' : (fun j ↦ inner ℝ (u j) (-v j)) = fun j ↦ -inner ℝ (u j) (v j) := by
    ext j; exact inner_neg_right _ _
  rw [h1', temperedRLNabla_neg (E := ℝ), temperedRLNabla_neg (E := E), inner_neg_right,
    inner_neg_right, inner_neg_left] at h
  linarith

/-- **Asynchronous Grünwald--Letnikov Chebyshev difference inequality**: when `u, v : ℝ → E` are
asynchronous on `discreteRay a`, the Grünwald--Letnikov Chebyshev difference inequality reverses. -/
theorem temperedGLNabla_async_ge {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    {u v : ℝ → E} (hasync : IsAsynchronousOn (DiscreteFractional.discreteRay a) u v) :
    inner ℝ (u k) (temperedGLNabla a α w v k) +
        inner ℝ (v k) (temperedGLNabla a α w u k) ≤
      temperedGLNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k +
        inner ℝ (u k) (v k) * temperedGLNabla a α w (fun _ ↦ (1 : ℝ)) k := by
  have h := temperedGLNabla_sync_le h0 h1 hk hwne hwpos (u := u) (v := fun j ↦ -v j)
    (isAsynchronousOn_iff_isSynchronousOn_neg.mp hasync)
  have h1' : (fun j ↦ inner ℝ (u j) (-v j)) = fun j ↦ -inner ℝ (u j) (v j) := by
    ext j; exact inner_neg_right _ _
  rw [h1', temperedGLNabla_neg (E := ℝ), temperedGLNabla_neg (E := E), inner_neg_right,
    inner_neg_right, inner_neg_left] at h
  linarith

/-- **Unshifted Caputo Chebyshev product difference inequality**: for synchronous `u, v : ℝ → E`
on `discreteRay a` satisfying `0 ≤ temperedCaputoNabla a α w 1 k` and `0 ≤ ⟪u k, v k⟫_ℝ`,
`${}_{a}^{\mathrm{C}}\nabla_k^{\alpha, w} ⟪u k, v k⟫_ℝ ≤`
`⟪u k, {}_{a}^{\mathrm{C}}\nabla_k^{\alpha, w} v k⟫_ℝ +`
`⟪v k, {}_{a}^{\mathrm{C}}\nabla_k^{\alpha, w} u k⟫_ℝ`. -/
theorem temperedCaputoNabla_sync_le_of_nonneg {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    (hw1 : 0 ≤ temperedCaputoNabla a α w (fun _ ↦ (1 : ℝ)) k)
    {u v : ℝ → E} (hsync : IsSynchronousOn (DiscreteFractional.discreteRay a) u v)
    (huv : 0 ≤ inner ℝ (u k) (v k)) :
    temperedCaputoNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k ≤
      inner ℝ (u k) (temperedCaputoNabla a α w v k) +
        inner ℝ (v k) (temperedCaputoNabla a α w u k) := by
  have h := temperedCaputoNabla_sync_le h0 h1 hk hwne hwpos hsync
  nlinarith

/-- **Unshifted Riemann--Liouville Chebyshev product difference inequality**: for synchronous
`u, v : ℝ → E` on `discreteRay a` satisfying `0 ≤ temperedCaputoNabla a α w 1 k` and
`0 ≤ ⟪u k, v k⟫_ℝ`. -/
theorem temperedRLNabla_sync_le_of_nonneg {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    (hw1 : 0 ≤ temperedCaputoNabla a α w (fun _ ↦ (1 : ℝ)) k)
    {u v : ℝ → E} (hsync : IsSynchronousOn (DiscreteFractional.discreteRay a) u v)
    (huv : 0 ≤ inner ℝ (u k) (v k)) :
    temperedRLNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k ≤
      inner ℝ (u k) (temperedRLNabla a α w v k) +
        inner ℝ (v k) (temperedRLNabla a α w u k) := by
  have h := temperedRLNabla_sync_le h0 h1 hk hwne hwpos hsync
  have hcmp := temperedCaputoNabla_le_temperedRLNabla_sub_one_le_temperedRLNabla h0 h1 hk hwne hwpos
    (x := fun _ ↦ (1 : ℝ)) (by norm_num)
  have hrl1 : 0 ≤ temperedRLNabla a α w (fun _ ↦ (1 : ℝ)) k := hw1.trans (hcmp.1.trans hcmp.2)
  nlinarith

/-- **Unshifted Grünwald--Letnikov Chebyshev product difference inequality**: for synchronous
`u, v : ℝ → E` on `discreteRay a` satisfying `0 ≤ temperedCaputoNabla a α w 1 k` and
`0 ≤ ⟪u k, v k⟫_ℝ`. -/
theorem temperedGLNabla_sync_le_of_nonneg {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hwne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j)
    (hw1 : 0 ≤ temperedCaputoNabla a α w (fun _ ↦ (1 : ℝ)) k)
    {u v : ℝ → E} (hsync : IsSynchronousOn (DiscreteFractional.discreteRay a) u v)
    (huv : 0 ≤ inner ℝ (u k) (v k)) :
    temperedGLNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k ≤
      inner ℝ (u k) (temperedGLNabla a α w v k) +
        inner ℝ (v k) (temperedGLNabla a α w u k) := by
  have h := temperedGLNabla_sync_le h0 h1 hk hwne hwpos hsync
  have hcmp := temperedCaputoNabla_le_temperedRLNabla_sub_one_le_temperedRLNabla h0 h1 hk hwne hwpos
    (x := fun _ ↦ (1 : ℝ)) (by norm_num)
  have hgl1 : 0 ≤ temperedGLNabla a α w (fun _ ↦ (1 : ℝ)) k := by
    have hrl_eq := temperedRLNabla_eq_temperedGLNabla (E := ℝ) (n := 1) le_rfl
      (by norm_num; exact h0) (by simpa using h1) hk w (fun _ ↦ (1 : ℝ))
    linarith [hw1, hcmp.1, hcmp.2, hrl_eq]
  nlinarith

/-- Counterexample showing that the unshifted synchronous product difference inequalities fail
without `0 ≤ ⟪u k, v k⟫_ℝ`: take `a = 0`, `α = 1 / 2`, `k = 1`, `w j = 2 ^ j` (positive and
increasing, so `temperedCaputoNabla 0 (1/2) w 1 1 = 1 / 2 > 0`), and constant `u ≡ 1, v ≡ -1`
(which are synchronous since `(1 - 1) * (-1 - (-1)) = 0 ≥ 0`, yet `⟪u k, v k⟫_ℝ = -1 < 0`),
strictly reversing the Caputo, Riemann--Liouville, and Grünwald--Letnikov inequalities at `k = 1`.
-/
theorem not_temperedCaputoNabla_sync_le_without_inner_nonneg :
    let a : ℝ := 0
    let α : ℝ := 1 / 2
    let k : ℝ := 1
    let w : ℝ → ℝ := fun j ↦ (2 : ℝ) ^ j
    let u : ℝ → ℝ := fun _ ↦ 1
    let v : ℝ → ℝ := fun _ ↦ -1
    (∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0) ∧
      (∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j) ∧
      0 ≤ temperedCaputoNabla a α w (fun _ ↦ (1 : ℝ)) k ∧
      IsSynchronousOn (DiscreteFractional.discreteRay a) u v ∧
      inner ℝ (u k) (temperedCaputoNabla a α w v k) +
          inner ℝ (v k) (temperedCaputoNabla a α w u k) <
        temperedCaputoNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k ∧
      inner ℝ (u k) (temperedRLNabla a α w v k) +
          inner ℝ (v k) (temperedRLNabla a α w u k) <
        temperedRLNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k ∧
      inner ℝ (u k) (temperedGLNabla a α w v k) +
          inner ℝ (v k) (temperedGLNabla a α w u k) <
        temperedGLNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k := by
  intro a α k w u v
  have hne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0 := fun j _ ↦
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) j).ne'
  have hpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w j := fun j _ ↦
    div_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) j)
  have hsync : IsSynchronousOn (DiscreteFractional.discreteRay a) u v := by
    rw [isSynchronousOn_iff]; intro _ _ _ _; simp [u, v]
  have hk_eq : k = a + 1 := by norm_num [a, k]
  have hw1 : w (a + 1) ≠ 0 := hne (a + 1) ⟨1, by ring⟩
  have hcap1 : temperedCaputoNabla a α w (fun _ ↦ (1 : ℝ)) k = 1 / 2 := by
    rw [hk_eq, temperedCaputoNabla_at_succ (E := ℝ) (by norm_num) (by norm_num) hw1]
    norm_num [a, w]
  have hcapu : temperedCaputoNabla a α w u k = 1 / 2 := hcap1
  have hcapv : temperedCaputoNabla a α w v k = -(1 / 2) := by
    change temperedCaputoNabla a α w (fun j ↦ -u j) k = _; rw [temperedCaputoNabla_neg, hcap1]
  have heq_uv : (fun j ↦ inner ℝ (u j) (v j)) = fun j ↦ -u j := by ext j; simp [u, v, inner]
  have hcapuv : temperedCaputoNabla a α w (fun j ↦ inner ℝ (u j) (v j)) k = -(1 / 2) := by
    rw [heq_uv, temperedCaputoNabla_neg, hcap1]
  refine ⟨hne, hpos, by rw [hcap1]; norm_num, hsync, ?_, ?_, ?_⟩
  · rw [hcapu, hcapv, hcapuv]; norm_num [inner, u, v]
  · rw [hk_eq]
    repeat rw [temperedRLNabla_at_succ (E := ℝ) (by norm_num) (by norm_num) hw1]
    norm_num [inner, u, v]
  · rw [hk_eq]
    repeat rw [temperedGLNabla_at_succ (E := ℝ) hw1]
    norm_num [inner, u, v]

end MonotoneAndChebyshevDifference

end Papers.arxiv_2212_04104
