/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geanina Maria Lachescu, Ionel Roventa, "The
   Hardy-Littlewood-Polya inequality of majorization in the context of w-m-star-convex
   functions", arXiv:2207.08058, https://arxiv.org/abs/2207.08058. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.ConeMonotonicity
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2207_08058.StarConvexity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv

/-!
# Ordered Banach Space Majorization and Section 2–3 Examples

This module formalizes the second half of Section 2 (lines 308–409) and all of Section 3
(lines 410–495) of Lăchescu–Rovența (`arXiv:2207.08058v1`):

1. **Ordered Banach spaces, Amann's criterion, and the $\gamma$/$\Upsilon$ example**:
   - Operator cone ordering (`ContinuousLinearMap.isPositiveLinearMap_iff_monotone`) and Amann's
     criterion (`lemAmann_orderedBanach`, `rem2_amann_intrinsicInterior`).
   - Mocanu's cubic $\gamma(x) = -2x^3 + 5x^2 + 6x$ (`gammaPoly`) on $(-\infty, 1]$: convexity on
     $(-\infty, 5/6]$, concavity on $[5/6, 1]$, and exact $(27/28)$-star-convexity on $(-\infty, 1]$
     (`mStarConvexOn_gammaPoly`).
   - Perspective $\Upsilon(x, y) = -2x^3/y^2 + 5x^2/y + 6x$ (`upsilonFun`), its Gâteaux derivative
     formula, and disproofs of the three claims in lines 375–408: $(-\infty, 1] \times [1, \infty)$
     is not $(27/28)$-star-closed, $\Upsilon$ fails $(27/28)$-star-convexity even at interior
     combinations remaining in $(-\infty, 1] \times [1, \infty)$, and $d\Upsilon$ is not isotone on
     $(-\infty, 1] \times [1, \infty)$ (though $\Upsilon$ is convex on $\{6x - 5y \le 0, y > 0\}$).
2. **Discrete Borel probability measures and $m$-majorization on ordered normed spaces**:
   - Canonical discrete probability measure $\sum_k \lambda_k \delta_{x_k}$ (`discreteProbMeasure`)
     built from `MeasureTheory.Measure.dirac`, probability-measure instance, and Bochner integral
     identity `∫ z, Φ z ∂(discreteProbMeasure w x) = ∑ k, w k • Φ (x k)`.
   - Weak/strong left-decreasing majorization (`WeakMLeftMaj`, `MLeftMaj`, ) and
     weak/strong right-increasing majorization (`WeakMRightMaj`, `MRightMaj`, ).
   - Endpoint chain $m y_{N-1} \le x_{N-1} \le x_0 \le m y_0$ (`MLeftMaj.endpoint_bounds`),
     the non-antitone $N = 3$ witness (`exists_mLeftMaj_not_antitone_right`), and augmentation of
     weak majorization to $(N + 1)$-point strong majorization (`WeakMLeftMaj.exists_augment`,
     `WeakMRightMaj.exists_augment`).

## Main declarations

* `Papers.arxiv_2207_08058.gammaPoly`,
  `Papers.arxiv_2207_08058.mStarConvexOn_gammaPoly`,
  `Papers.arxiv_2207_08058.upsilonFun`,
  `Papers.arxiv_2207_08058.not_mStarConvexOn_upsilonFun`,
  `Papers.arxiv_2207_08058.not_isotone_gateauxDeriv_upsilonFun`: $\gamma$ and $\Upsilon$ analysis.
* `Papers.arxiv_2207_08058.IsProbWeight`,
  `Papers.arxiv_2207_08058.discreteProbMeasure`,
  `Papers.arxiv_2207_08058.integral_discreteProbMeasure`: discrete Borel probability measures.
* `Papers.arxiv_2207_08058.WeakMLeftMaj`,
  `Papers.arxiv_2207_08058.MLeftMaj`,
  `Papers.arxiv_2207_08058.WeakMRightMaj`,
  `Papers.arxiv_2207_08058.MRightMaj`: $mL^\downarrow$ and $mR^\uparrow$ majorization relations.
* `Papers.arxiv_2207_08058.MLeftMaj.endpoint_bounds`,
  `Papers.arxiv_2207_08058.exists_mLeftMaj_not_antitone_right`,
  `Papers.arxiv_2207_08058.WeakMLeftMaj.exists_augment`,
  `Papers.arxiv_2207_08058.WeakMRightMaj.exists_augment`: Section 3 properties and augmentation.

## Source correspondence

Read against `main.tex` (`arXiv:2207.08058v1`):

* Lines 326–360: `isPositiveLinearMap_iff_monotone`,
  `lemAmann_orderedBanach`, `rem2_amann_intrinsicInterior`.
* Lines 362–409 ($\gamma$ and $\Upsilon$): `gammaPoly`, `convexOn_gammaPoly_Iic`,
  `concaveOn_gammaPoly_Icc`, `mStarConvexOn_gammaPoly`, `upsilonFun`,
  `hasGateauxDerivAt_upsilonFun`, `not_mStarClosed_upsilonDomain`,
  `not_mStarConvexOn_upsilonFun`, `not_isotone_gateauxDeriv_upsilonFun`,
  `convexOn_upsilonFun_sublevel`.
*  and lines 451–469: `IsProbWeight`, `discreteProbMeasure`,
  `isProbabilityMeasure_discreteProbMeasure`, `integral_discreteProbMeasure`,
  `WeakMLeftMaj`, `MLeftMaj`, `MLeftMaj.endpoint_bounds`,
  `exists_mLeftMaj_not_antitone_right`.
*  and lines 492–495: `WeakMRightMaj`, `MRightMaj`,
  `WeakMLeftMaj.exists_augment`, `WeakMLeftMaj.exists_augment_le_all`,
  `WeakMRightMaj.exists_augment`, `WeakMRightMaj.exists_augment_ge_all`.

## Formalization Notes

* In Section 2 (lines 375–408), $\Upsilon(x, y) = -2x^3/y^2 + 5x^2/y + 6x$ on
  $(-\infty, 1] \times [1, \infty)$ is neither $(27/28)$-star-closed on that domain nor
  $(27/28)$-star-convex even at pairs whose $(27/28)$-star combination stays in
  $(-\infty, 1] \times [1, \infty)$ (`not_mStarConvexOn_upsilonFun`), and $d\Upsilon$ is not
  isotone on $(-\infty, 1] \times [1, \infty)$ because its vertical derivative
  $\partial_y \Upsilon(x, y) = \frac{x^2}{y^3}(4x - 5y)$ decreases in $x \in [0, 1]$ (and the
  off-diagonal Hessian entry $\frac{2x}{y^3}(6x - 5y)$ is positive when $x < 0$; see
  `not_isotone_gateauxDeriv_upsilonFun` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2207_08058

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal

/-! ### Ordered Normed Spaces and Amann's Criterion -/

section OrderedBanachAmann

variable {E F : Type*}

/-- An additive homomorphism between ordered additive groups is isotone (`Monotone`) if and only if
it maps nonnegative elements into nonnegative elements (`IsPositiveLinearMap`). -/
theorem isPositiveLinearMap_iff_monotone {L : Type*} [FunLike L E F]
    [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
    [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F]
    [AddMonoidHomClass L E F] (T : L) :
    IsPositiveLinearMap T ↔ Monotone T := by
  refine ⟨IsPositiveLinearMap.monotone, fun hmono x hx ↦ ?_⟩
  simpa [map_zero] using hmono hx

/-- Amann's monotonicity criterion specialized to ordered normed spaces with closed positive cone:
a continuous convex map `Φ : E → F` on a convex set `C` with `(interior C).Nonempty` that is
Gâteaux differentiable on `interior C` is isotone on `C` if and only if `gateauxDeriv ℝ Φ a` is a
positive linear operator for all `a ∈ interior C`. -/
theorem lemAmann_orderedBanach
    [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [OrderClosedTopology F]
    {C : Set E} {Φ : E → F}
    (hΦ : ConvexOn ℝ C Φ) (hcont : ContinuousOn Φ C) (hne : (interior C).Nonempty)
    (hdiff : ∀ a ∈ interior C, GateauxDifferentiableAt ℝ Φ a) :
    MonotoneOn Φ C ↔ ∀ a ∈ interior C, IsPositiveLinearMap (gateauxDeriv ℝ Φ a) :=
  hΦ.isPositiveLinearMap_gateauxDeriv_iff_monotoneOn hcont hne hdiff

/-- Finite-dimensional relative-interior (`intrinsicInterior`) version of Amann's criterion: on a
nonempty convex subset `C` of a finite-dimensional ordered normed space `E`, `Φ` is isotone on `C`
if and only if `gateauxDeriv ℝ Φ a v ≥ 0` for all `a ∈ intrinsicInterior ℝ C` and all nonnegative
`v ∈ (affineSpan ℝ C).direction`. -/
theorem rem2_amann_intrinsicInterior
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [OrderClosedTopology F]
    {C : Set E} {Φ : E → F}
    (hΦ : ConvexOn ℝ C Φ) (hcont : ContinuousOn Φ C) (hne : C.Nonempty)
    (hdiff : ∀ a ∈ intrinsicInterior ℝ C, GateauxDifferentiableAt ℝ Φ a) :
    MonotoneOn Φ C ↔ ∀ a ∈ intrinsicInterior ℝ C,
      ∀ v ∈ (affineSpan ℝ C).direction, 0 ≤ v → 0 ≤ gateauxDeriv ℝ Φ a v :=
  hΦ.gateauxDeriv_nonneg_intrinsicInterior_iff_monotoneOn hcont hne hdiff

end OrderedBanachAmann

/-! ### Mocanu's Cubic $\gamma$ and the Perspective Map $\Upsilon$ -/

section GammaAndUpsilon

/-- Mocanu's cubic polynomial `γ(x) = -2x^3 + 5x^2 + 6x` on `(-∞, 1]`. -/
def gammaPoly (x : ℝ) : ℝ := -2 * x ^ 3 + 5 * x ^ 2 + 6 * x

@[simp]
theorem gammaPoly_apply (x : ℝ) : gammaPoly x = -2 * x ^ 3 + 5 * x ^ 2 + 6 * x := by
  rfl

private lemma hasDerivAt_gammaPoly (x : ℝ) :
    HasDerivAt gammaPoly (-6 * x ^ 2 + 10 * x + 6) x := by
  unfold gammaPoly
  have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t ^ 3) (-2 * (3 * x ^ 2)) x :=
    (hasDerivAt_pow 3 x).const_mul (-2)
  have h2 : HasDerivAt (fun t : ℝ ↦ 5 * t ^ 2) (5 * (2 * x ^ 1)) x :=
    (hasDerivAt_pow 2 x).const_mul 5
  have h3 : HasDerivAt (fun t : ℝ ↦ 6 * t) (6 * 1) x :=
    (hasDerivAt_id x).const_mul 6
  convert (h1.add h2).add h3 using 1
  ring

/-- `gammaPoly` is convex on `(-∞, 5/6]` (`γ''(x) = -12x + 10 ≥ 0`). -/
theorem convexOn_gammaPoly_Iic : ConvexOn ℝ (Set.Iic (5 / 6 : ℝ)) gammaPoly := by
  have hderiv_eq : deriv gammaPoly = fun t : ℝ ↦ -6 * t ^ 2 + 10 * t + 6 :=
    funext fun t ↦ (hasDerivAt_gammaPoly t).deriv
  have hd2_at : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -6 * t ^ 2 + 10 * t + 6) (-12 * x + 10) x :=
    fun x ↦ by
      have ha : HasDerivAt (fun t : ℝ ↦ -6 * t ^ 2) (-6 * (2 * x ^ 1)) x :=
        (hasDerivAt_pow 2 x).const_mul (-6)
      have hb : HasDerivAt (fun t : ℝ ↦ 10 * t) (10 * 1) x :=
        (hasDerivAt_id x).const_mul 10
      convert (ha.add hb).add (hasDerivAt_const x (6 : ℝ)) using 1
      ring
  refine convexOn_of_deriv2_nonneg (convex_Iic _) ?_ ?_ ?_ ?_
  · exact (((continuous_pow 3).const_mul (-2)).add
      ((continuous_pow 2).const_mul 5) |>.add (continuous_id.const_mul 6)).continuousOn
  · intro x _
    exact (hasDerivAt_gammaPoly x).differentiableAt.differentiableWithinAt
  · intro x _
    rw [hderiv_eq]
    exact (hd2_at x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Iic] at hx
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hderiv_eq,
      (hd2_at x).deriv]
    linarith [hx.le]

/-- `gammaPoly` is concave on `[5/6, 1]` (`γ''(x) = -12x + 10 ≤ 0`). -/
theorem concaveOn_gammaPoly_Icc : ConcaveOn ℝ (Set.Icc (5 / 6 : ℝ) 1) gammaPoly := by
  rw [← neg_convexOn_iff]
  have hderiv_eq : deriv (-gammaPoly) = fun t : ℝ ↦ 6 * t ^ 2 - 10 * t - 6 := by
    ext t
    have h := (hasDerivAt_gammaPoly t).neg.deriv
    exact h.trans (by ring)
  have hd2_at : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 6 * t ^ 2 - 10 * t - 6) (12 * x - 10) x :=
    fun x ↦ by
      have ha : HasDerivAt (fun t : ℝ ↦ 6 * t ^ 2) (6 * (2 * x ^ 1)) x :=
        (hasDerivAt_pow 2 x).const_mul 6
      have hb : HasDerivAt (fun t : ℝ ↦ 10 * t) (10 * 1) x :=
        (hasDerivAt_id x).const_mul 10
      convert (ha.sub hb).sub (hasDerivAt_const x (6 : ℝ)) using 1
      ring
  refine convexOn_of_deriv2_nonneg (convex_Icc _ _) ?_ ?_ ?_ ?_
  · exact ((((continuous_pow 3).const_mul (-2)).add
      ((continuous_pow 2).const_mul 5) |>.add (continuous_id.const_mul 6)).neg).continuousOn
  · intro x _
    exact (hasDerivAt_gammaPoly x).neg.differentiableAt.differentiableWithinAt
  · intro x _
    rw [hderiv_eq]
    exact (hd2_at x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hderiv_eq,
      (hd2_at x).deriv]
    linarith [hx.1]

/-- `gammaPoly` is `(27 / 28)`-star-convex on `(-∞, 1]`. -/
theorem mStarConvexOn_gammaPoly :
    MStarConvexOn (Set.Iic (1 : ℝ)) (27 / 28 : ℝ) gammaPoly := by
  rw [mStarConvexOn_iff]
  refine ⟨MStarClosed.of_convex_zero_mem (convex_Iic 1) (by norm_num) (by norm_num) (by norm_num),
    fun x hx y hy t ht0 ht1 ↦ ?_⟩
  set u : ℝ := 1 - x
  set v : ℝ := 1 - y
  have hu : 0 ≤ u := sub_nonneg.mpr hx
  have hv : 0 ≤ v := sub_nonneg.mpr hy
  set c0 : ℝ := (135 * (v - 1) ^ 2 * (11 * v + 3)) / 10976
  set c1 : ℝ :=
    (((46 * (u - 1) - 3 * (v - 1)) ^ 2 + 773 * (v - 1) ^ 2) / 46 +
      u * ((1568 * (u - 1) - 1153 * (v - 1)) ^ 2 + 41023 * (v - 1) ^ 2) / 1568 +
      v * ((2306 * (u - 1) - 2624 * (v - 1)) ^ 2 + 87968 * (v - 1) ^ 2) / 2306) / 784
  set c2 : ℝ :=
    ((u - 1) ^ 2 * (4 * u + 1) + 27 * (u - v) ^ 2 * (4 * u + 2 * v - 1)) / 28
  have hdecomp :
      (1 - t) * gammaPoly x + (t * (27 / 28)) * gammaPoly y -
        gammaPoly ((1 - t) * x + (t * (27 / 28)) * y) =
      t ^ 3 * c0 + t ^ 2 * (1 - t) * c1 + t * (1 - t) ^ 2 * c2 := by
    have hx_eq : x = 1 - u := by linarith
    have hy_eq : y = 1 - v := by linarith
    rw [hx_eq, hy_eq]
    simp only [gammaPoly, c0, c1, c2]
    ring
  have hc0 : 0 ≤ c0 := by unfold c0; positivity
  have hc1 : 0 ≤ c1 := by unfold c1; positivity
  have hc2 : 0 ≤ c2 := by
    by_cases hu4 : 1 / 4 ≤ u
    · have h4u : 0 ≤ 4 * u + 2 * v - 1 := by linarith
      have h4u1 : 0 ≤ 4 * u + 1 := by linarith
      unfold c2
      exact div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h4u1)
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h4u)) (by norm_num)
    · push Not at hu4
      by_cases h12 : 12 * u ≤ 6 * v + 1
      · have hc2_alt :
            28 * c2 = 5 * u * ((u - 23 / 88) ^ 2 * 44 + 175 / 176) +
              (3 * u + 3 * v - 1) ^ 2 * (6 * v + 1 - 12 * u) := by
          unfold c2; ring
        have hsub : 0 ≤ 6 * v + 1 - 12 * u := by linarith
        have hpos_alt : 0 ≤ 28 * c2 := by
          rw [hc2_alt]
          positivity
        linarith
      · push Not at h12
        set q1 : ℝ := 4 * u
        set r1 : ℝ := 1 - 4 * u
        set q2 : ℝ := 3 * v
        set r2 : ℝ := 1 - 3 * v
        have hq1 : 0 ≤ q1 := by positivity
        have hr1 : 0 ≤ r1 := by dsimp [r1]; linarith
        have hq2 : 0 ≤ q2 := by positivity
        have hr2 : 0 ≤ r2 := by dsimp [r2]; linarith
        have hc2_box :
            1728 * (28 * c2) =
              2160 * q1 ^ 3 * q2 ^ 3 + 4536 * q1 ^ 3 * q2 ^ 2 * r2 +
              7776 * q1 ^ 3 * q2 * r2 ^ 2 + 1944 * q1 ^ 3 * r2 ^ 3 +
              7776 * q1 ^ 2 * r1 * q2 ^ 3 + 13608 * q1 ^ 2 * r1 * q2 ^ 2 * r2 +
              19440 * q1 ^ 2 * r1 * q2 * r2 ^ 2 + 3240 * q1 ^ 2 * r1 * r2 ^ 3 +
              8640 * q1 * r1 ^ 2 * q2 ^ 3 + 18144 * q1 * r1 ^ 2 * q2 ^ 2 * r2 +
              25920 * q1 * r1 ^ 2 * q2 * r2 ^ 2 + 6048 * q1 * r1 ^ 2 * r2 ^ 3 +
              5184 * r1 ^ 3 * q2 * r2 ^ 2 + 1728 * r1 ^ 3 * r2 ^ 3 := by
          have hu_q : u = q1 / 4 := by dsimp [q1]; ring
          have hv_q : v = q2 / 3 := by dsimp [q2]; ring
          have hr1_q : r1 = 1 - q1 := rfl
          have hr2_q : r2 = 1 - q2 := rfl
          unfold c2
          rw [hr1_q, hr2_q, hu_q, hv_q]
          ring
        have hpos_box : 0 ≤ 1728 * (28 * c2) := by
          rw [hc2_box]
          positivity
        linarith
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
  have hnonneg : 0 ≤ t ^ 3 * c0 + t ^ 2 * (1 - t) * c1 + t * (1 - t) ^ 2 * c2 := by
    have ht0' : 0 ≤ t := ht0.le
    positivity
  simp only [smul_eq_mul]
  linarith

/-- The bivariate function `Υ(x, y) = -2x^3 / y^2 + 5x^2 / y + 6x` associated with `gammaPoly`. -/
noncomputable def upsilonFun (p : ℝ × ℝ) : ℝ :=
  -2 * p.1 ^ 3 / p.2 ^ 2 + 5 * p.1 ^ 2 / p.2 + 6 * p.1

@[simp]
theorem upsilonFun_apply (p : ℝ × ℝ) :
    upsilonFun p = -2 * p.1 ^ 3 / p.2 ^ 2 + 5 * p.1 ^ 2 / p.2 + 6 * p.1 := by
  rfl

/-- For `y > 0`, `upsilonFun (x, y)` coincides with `TauCeti.realPerspective gammaPoly (x, y)`. -/
theorem upsilonFun_eq_realPerspective {p : ℝ × ℝ} (hp : 0 < p.2) :
    upsilonFun p = TauCeti.realPerspective gammaPoly p := by
  rw [TauCeti.realPerspective_of_pos _ hp]
  simp only [upsilonFun, gammaPoly, smul_eq_mul]
  field_simp [hp.ne']

/-- Exact Fréchet (hence Gâteaux) derivative of `upsilonFun` at any `p = (x, y)` with `y ≠ 0`,
matching `((-6x^2 + 10xy + 6y^2)/y^2, x^2(4x - 5y)/y^3)`. -/
theorem hasGateauxDerivAt_upsilonFun {p : ℝ × ℝ} (hy : p.2 ≠ 0) :
    HasGateauxDerivAt upsilonFun
      ((((-6 * p.1 ^ 2 + 10 * p.1 * p.2 + 6 * p.2 ^ 2) / p.2 ^ 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((p.1 ^ 2 * (4 * p.1 - 5 * p.2) / p.2 ^ 3) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hnum1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (-2 : ℝ) * q.1 ^ 3)
      ((-2 * (3 * p.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    ((hasDerivAt_pow 3 p.1).const_mul (-2 : ℝ)).comp_hasFDerivAt p hfst
  have hinv2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.2 ^ 2)⁻¹)
      ((-(2 * p.2 ^ 1) / (p.2 ^ 2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((hasDerivAt_pow 2 p.2).inv (pow_ne_zero 2 hy)).comp_hasFDerivAt p hsnd
  have hterm1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (-2 * q.1 ^ 3) * (q.2 ^ 2)⁻¹)
      ((-2 * p.1 ^ 3) • ((-(2 * p.2 ^ 1) / (p.2 ^ 2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (p.2 ^ 2)⁻¹ • ((-2 * (3 * p.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    hnum1.mul hinv2
  have hnum2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (5 : ℝ) * q.1 ^ 2)
      ((5 * (2 * p.1 ^ 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    ((hasDerivAt_pow 2 p.1).const_mul (5 : ℝ)).comp_hasFDerivAt p hfst
  have hinv1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2⁻¹)
      ((-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasDerivAt_inv hy).comp_hasFDerivAt p hsnd
  have hterm2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (5 * q.1 ^ 2) * q.2⁻¹)
      ((5 * p.1 ^ 2) • ((-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        p.2⁻¹ • ((5 * (2 * p.1 ^ 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    hnum2.mul hinv1
  have hterm3 : HasFDerivAt (fun q : ℝ × ℝ ↦ (6 : ℝ) * q.1)
      ((6 * (1 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    ((hasDerivAt_id p.1).const_mul (6 : ℝ)).comp_hasFDerivAt p hfst
  have hfun : upsilonFun = fun q : ℝ × ℝ ↦
      ((-2 * q.1 ^ 3) * (q.2 ^ 2)⁻¹ + (5 * q.1 ^ 2) * q.2⁻¹) + 6 * q.1 := by
    ext q; simp [upsilonFun, div_eq_mul_inv]
  rw [hfun]
  refine (((hterm1.add hterm2).add hterm3).congr_fderiv ?_).hasGateauxDerivAt
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hy]
  ring

/-- The stated domain `(-∞, 1] × [1, ∞)` of `Υ` is not `(27 / 28)`-star-closed: at `(0, 1)` and
`λ = 1/2`, the second coordinate `(1 - 1/2) * 1 + (1/2) * (27/28) * 1 = 55/56 < 1` leaves
`[1, ∞)`. -/
theorem not_mStarClosed_upsilonDomain :
    ¬ MStarClosed (27 / 28 : ℝ) (Set.Iic (1 : ℝ) ×ˢ Set.Ici (1 : ℝ)) := by
  intro hclosed
  rw [mStarClosed_iff] at hclosed
  have hmem := hclosed (show ((0 : ℝ), (1 : ℝ)) ∈ Set.Iic (1 : ℝ) ×ˢ Set.Ici (1 : ℝ) from
      ⟨by norm_num, by norm_num⟩)
    (show ((0 : ℝ), (1 : ℝ)) ∈ Set.Iic (1 : ℝ) ×ˢ Set.Ici (1 : ℝ) from
      ⟨by norm_num, by norm_num⟩)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  rcases hmem with ⟨_, hy2⟩
  simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, Set.mem_Ici] at hy2
  norm_num at hy2

/-- Even at points in `(-∞, 1] × [1, ∞)` whose `(27 / 28)`-star combination remains inside
`(-∞, 1] × [1, ∞)` (`p₁ = (1, 6/5)`, `p₂ = (1, 21/20)`, `λ = 1/2`), `upsilonFun` violates the
defining `(27 / 28)`-star-convexity inequality; and on `(-∞, 1] × (0, ∞)` it is not
`(27 / 28)`-star-convex either. -/
theorem not_mStarConvexOn_upsilonFun :
    let p₁ : ℝ × ℝ := (1, 6 / 5)
    let p₂ : ℝ × ℝ := (1, 21 / 20)
    let t : ℝ := 1 / 2
    let m : ℝ := 27 / 28
    p₁ ∈ Set.Iic (1 : ℝ) ×ˢ Set.Ici (1 : ℝ) ∧
      p₂ ∈ Set.Iic (1 : ℝ) ×ˢ Set.Ici (1 : ℝ) ∧
      (1 - t) • p₁ + (t * m) • p₂ ∈ Set.Iic (1 : ℝ) ×ˢ Set.Ici (1 : ℝ) ∧
      (1 - t) * upsilonFun p₁ + (t * m) * upsilonFun p₂ <
        upsilonFun ((1 - t) • p₁ + (t * m) • p₂) ∧
      ¬ MStarConvexOn (Set.Iic (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) m upsilonFun := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨?_, ?_⟩, ?_, fun hstar ↦ ?_⟩
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, Set.mem_Iic]; norm_num
  · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, Set.mem_Ici]; norm_num
  · simp only [upsilonFun, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    norm_num
  · rw [mStarConvexOn_iff] at hstar
    have h := hstar.2 (show ((1 : ℝ), (6 / 5 : ℝ)) ∈ Set.Iic (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ) from
        ⟨by norm_num, by norm_num⟩)
      (show ((1 : ℝ), (21 / 20 : ℝ)) ∈ Set.Iic (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ) from
        ⟨by norm_num, by norm_num⟩)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simp only [upsilonFun, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at h
    norm_num at h

/-- Disproof of the isotonicity claim for `dΥ` on `(-∞, 1] × [1, ∞)`: at `p = (0, 1) ≤ (1/2, 1) = q`
and direction `v = (0, 1) ≥ 0`, `dΥ(0, 1)(0, 1) = 0 > -3/4 = dΥ(1/2, 1)(0, 1)`. -/
theorem not_isotone_gateauxDeriv_upsilonFun :
    let p : ℝ × ℝ := (0, 1)
    let q : ℝ × ℝ := (1 / 2, 1)
    let v : ℝ × ℝ := (0, 1)
    p ∈ Set.Iic (1 : ℝ) ×ˢ Set.Ici (1 : ℝ) ∧
      q ∈ Set.Iic (1 : ℝ) ×ˢ Set.Ici (1 : ℝ) ∧
      p ≤ q ∧ 0 ≤ v ∧
      gateauxDeriv ℝ upsilonFun q v < gateauxDeriv ℝ upsilonFun p v := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [(hasGateauxDerivAt_upsilonFun (p := ((1 / 2 : ℝ), (1 : ℝ))) (by norm_num)).gateauxDeriv,
    (hasGateauxDerivAt_upsilonFun (p := ((0 : ℝ), (1 : ℝ))) (by norm_num)).gateauxDeriv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  norm_num

/-- Convexity of `upsilonFun` on the cone `{p : ℝ × ℝ | 0 < p.2 ∧ 6 * p.1 - 5 * p.2 ≤ 0}` where
the base ratio `x / y` lies in the convex region `(-∞, 5/6]` of `gammaPoly`. -/
theorem convexOn_upsilonFun_sublevel :
    ConvexOn ℝ {p : ℝ × ℝ | 0 < p.2 ∧ 6 * p.1 - 5 * p.2 ≤ 0} upsilonFun := by
  have hset : {p : ℝ × ℝ | 0 < p.2 ∧ 6 * p.1 - 5 * p.2 ≤ 0} =
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Set.Iic (5 / 6 : ℝ)} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, smul_eq_mul]
    refine and_congr_right fun hy ↦ ?_
    rw [inv_mul_eq_div, div_le_iff₀ hy]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine (TauCeti.convexOn_realPerspective convexOn_gammaPoly_Iic).congr ?_
  intro p hp
  exact (upsilonFun_eq_realPerspective hp.1).symm

end GammaAndUpsilon

/-! ### Discrete Borel Probability Measures and $m$-Majorization on Ordered Spaces -/

section MajorizationDefs

variable {E : Type*}

/-- Probability weight vector on `Fin N`: all weights lie in `(0, 1]` and sum to `1`. -/
def IsProbWeight {N : ℕ} (w : Fin N → ℝ) : Prop :=
  (∀ k : Fin N, 0 < w k) ∧ ∑ k : Fin N, w k = 1

theorem isProbWeight_def {N : ℕ} (w : Fin N → ℝ) :
    IsProbWeight w = ((∀ k : Fin N, 0 < w k) ∧ ∑ k : Fin N, w k = 1) := by
  rfl

@[simp]
theorem isProbWeight_iff {N : ℕ} (w : Fin N → ℝ) :
    IsProbWeight w ↔ (∀ k : Fin N, 0 < w k) ∧ ∑ k : Fin N, w k = 1 :=
  Iff.rfl

/-- Every probability weight on `Fin N` satisfies `w k ≤ 1` for all `k`. -/
theorem IsProbWeight.le_one {N : ℕ} {w : Fin N → ℝ} (hw : IsProbWeight w) (k : Fin N) :
    w k ≤ 1 := by
  rw [← hw.2]
  exact single_le_sum (fun i _ ↦ (hw.1 i).le) (Finset.mem_univ k)

/-- Every inhabited probability weight implies `0 < N`. -/
theorem IsProbWeight.pos_card {N : ℕ} {w : Fin N → ℝ} (hw : IsProbWeight w) : 0 < N := by
  by_contra hN
  obtain rfl : N = 0 := Nat.eq_zero_of_not_pos hN
  have hsum := hw.2
  simp at hsum

/-- Canonical discrete Borel measure `∑ k, ENNReal.ofReal (w k) • Measure.dirac (x k)` on `E`. -/
noncomputable def discreteProbMeasure [MeasurableSpace E] {N : ℕ}
    (w : Fin N → ℝ) (x : Fin N → E) : Measure E :=
  ∑ k : Fin N, ENNReal.ofReal (w k) • Measure.dirac (x k)

theorem discreteProbMeasure_def [MeasurableSpace E] {N : ℕ}
    (w : Fin N → ℝ) (x : Fin N → E) :
    discreteProbMeasure w x = ∑ k : Fin N, ENNReal.ofReal (w k) • Measure.dirac (x k) := by
  rfl

/-- When `IsProbWeight w`, `discreteProbMeasure w x` is a genuine `IsProbabilityMeasure`. -/
theorem isProbabilityMeasure_discreteProbMeasure [MeasurableSpace E] {N : ℕ}
    {w : Fin N → ℝ} (hw : IsProbWeight w) (x : Fin N → E) :
    IsProbabilityMeasure (discreteProbMeasure w x) := by
  rw [isProbabilityMeasure_iff, discreteProbMeasure_def]
  have hsum_apply : ∀ (s : Finset (Fin N)) (f : Fin N → Measure E),
      (∑ k ∈ s, f k) Set.univ = ∑ k ∈ s, f k Set.univ := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ (hw.1 k).le), hw.2, ENNReal.ofReal_one]

/-- Every function `Φ : E → G` into a normed space is Bochner integrable against
`discreteProbMeasure w x` when singletons in `E` are measurable (e.g. any Borel space). -/
theorem integrable_discreteProbMeasure [MeasurableSpace E] [MeasurableSingletonClass E]
    {G : Type*} [NormedAddCommGroup G] {N : ℕ} (w : Fin N → ℝ) (x : Fin N → E) (Φ : E → G) :
    Integrable Φ (discreteProbMeasure w x) := by
  rw [discreteProbMeasure_def, integrable_finsetSum_measure]
  intro k _
  by_cases hwk : ENNReal.ofReal (w k) = 0
  · simp [hwk]
  · rw [integrable_smul_measure hwk ENNReal.ofReal_ne_top]
    exact integrable_dirac (by simp)

/-- Bochner integral against `discreteProbMeasure w x` equals the finite weighted sum
`∑ k, w k • Φ (x k)` whenever `w ≥ 0` and `G` is a Banach space. -/
theorem integral_discreteProbMeasure [MeasurableSpace E] [MeasurableSingletonClass E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {N : ℕ}
    {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 ≤ w k) (x : Fin N → E) (Φ : E → G) :
    ∫ z, Φ z ∂(discreteProbMeasure w x) = ∑ k : Fin N, w k • Φ (x k) := by
  rw [discreteProbMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw k)]
  · intro k _
    by_cases hwk : ENNReal.ofReal (w k) = 0
    · simp [hwk]
    · rw [integrable_smul_measure hwk ENNReal.ofReal_ne_top]
      exact integrable_dirac (by simp)

/-- Weak $mL^\downarrow$-majorization (`\prec_{wmL^\downarrow}`): `w` is a probability weight,
`x` is decreasing (`Antitone x`), and every prefix weighted sum satisfies
`∑ k ≤ n, w k • x k ≤ ∑ k ≤ n, (w k * m) • y k`. -/
def WeakMLeftMaj [AddCommMonoid E] [Preorder E] [SMul ℝ E]
    {N : ℕ} (m : ℝ) (w : Fin N → ℝ) (x y : Fin N → E) : Prop :=
  IsProbWeight w ∧ Antitone x ∧
    ∀ n : Fin N, ∑ k ∈ Finset.Iic n, w k • x k ≤ ∑ k ∈ Finset.Iic n, (w k * m) • y k

theorem weakMLeftMaj_def [AddCommMonoid E] [Preorder E] [SMul ℝ E]
    {N : ℕ} (m : ℝ) (w : Fin N → ℝ) (x y : Fin N → E) :
    WeakMLeftMaj m w x y =
      (IsProbWeight w ∧ Antitone x ∧
        ∀ n : Fin N, ∑ k ∈ Finset.Iic n, w k • x k ≤ ∑ k ∈ Finset.Iic n, (w k * m) • y k) := by
  rfl

@[simp]
theorem weakMLeftMaj_iff [AddCommMonoid E] [Preorder E] [SMul ℝ E]
    {N : ℕ} (m : ℝ) (w : Fin N → ℝ) (x y : Fin N → E) :
    WeakMLeftMaj m w x y ↔
      IsProbWeight w ∧ Antitone x ∧
        ∀ n : Fin N, ∑ k ∈ Finset.Iic n, w k • x k ≤ ∑ k ∈ Finset.Iic n, (w k * m) • y k :=
  Iff.rfl

/-- Strong $mL^\downarrow$-majorization (`\prec_{mL^\downarrow}`): `WeakMLeftMaj m w x y` together
with total-sum equality `∑ k, w k • x k = ∑ k, (w k * m) • y k`. -/
def MLeftMaj [AddCommMonoid E] [Preorder E] [SMul ℝ E]
    {N : ℕ} (m : ℝ) (w : Fin N → ℝ) (x y : Fin N → E) : Prop :=
  WeakMLeftMaj m w x y ∧ ∑ k : Fin N, w k • x k = ∑ k : Fin N, (w k * m) • y k

theorem mLeftMaj_def [AddCommMonoid E] [Preorder E] [SMul ℝ E]
    {N : ℕ} (m : ℝ) (w : Fin N → ℝ) (x y : Fin N → E) :
    MLeftMaj m w x y =
      (WeakMLeftMaj m w x y ∧ ∑ k : Fin N, w k • x k = ∑ k : Fin N, (w k * m) • y k) := by
  rfl

@[simp]
theorem mLeftMaj_iff [AddCommMonoid E] [Preorder E] [SMul ℝ E]
    {N : ℕ} (m : ℝ) (w : Fin N → ℝ) (x y : Fin N → E) :
    MLeftMaj m w x y ↔
      WeakMLeftMaj m w x y ∧ ∑ k : Fin N, w k • x k = ∑ k : Fin N, (w k * m) • y k :=
  Iff.rfl

/-- Weak $mR^\uparrow$-majorization (`\prec_{wmR^\uparrow}`): `w` is a probability weight,
`y` is increasing (`Monotone y`), and `∑ k ≤ n, w k • x k ≤ ∑ k ≤ n, (w k * m) • y k` for all
`n : Fin N`. -/
def WeakMRightMaj [AddCommMonoid E] [Preorder E] [SMul ℝ E]
    {N : ℕ} (m : ℝ) (w : Fin N → ℝ) (x y : Fin N → E) : Prop :=
  IsProbWeight w ∧ Monotone y ∧
    ∀ n : Fin N, ∑ k ∈ Finset.Iic n, w k • x k ≤ ∑ k ∈ Finset.Iic n, (w k * m) • y k

@[simp]
theorem weakMRightMaj_iff [AddCommMonoid E] [Preorder E] [SMul ℝ E]
    {N : ℕ} (m : ℝ) (w : Fin N → ℝ) (x y : Fin N → E) :
    WeakMRightMaj m w x y ↔
      IsProbWeight w ∧ Monotone y ∧
        ∀ n : Fin N, ∑ k ∈ Finset.Iic n, w k • x k ≤ ∑ k ∈ Finset.Iic n, (w k * m) • y k :=
  Iff.rfl

/-- Strong $mR^\uparrow$-majorization (`\prec_{mR^\uparrow}`): `WeakMRightMaj m w x y` together
with total-sum equality `∑ k, w k • x k = ∑ k, (w k * m) • y k`. -/
def MRightMaj [AddCommMonoid E] [Preorder E] [SMul ℝ E]
    {N : ℕ} (m : ℝ) (w : Fin N → ℝ) (x y : Fin N → E) : Prop :=
  WeakMRightMaj m w x y ∧ ∑ k : Fin N, w k • x k = ∑ k : Fin N, (w k * m) • y k

@[simp]
theorem mRightMaj_iff [AddCommMonoid E] [Preorder E] [SMul ℝ E]
    {N : ℕ} (m : ℝ) (w : Fin N → ℝ) (x y : Fin N → E) :
    MRightMaj m w x y ↔
      WeakMRightMaj m w x y ∧ ∑ k : Fin N, w k • x k = ∑ k : Fin N, (w k * m) • y k :=
  Iff.rfl

/-! ### Endpoint Inequalities, Non-Antitone Witness, and Augmentation -/

/-- Under `MLeftMaj m w x y` on `Fin (N + 1)`, the endpoints satisfy
`m • y (Fin.last N) ≤ x (Fin.last N) ≤ x 0 ≤ m • y 0`. -/
theorem MLeftMaj.endpoint_bounds [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] {N : ℕ} {m : ℝ} {w : Fin (N + 1) → ℝ}
    {x y : Fin (N + 1) → E} (hmaj : MLeftMaj m w x y) :
    m • y (Fin.last N) ≤ x (Fin.last N) ∧
      x (Fin.last N) ≤ x 0 ∧
      x 0 ≤ m • y 0 := by
  rcases hmaj with ⟨⟨hw, hanti, hpref⟩, htot⟩
  refine ⟨?_, hanti (Fin.zero_le _), ?_⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [hlast]
      have h0 : w 0 • x 0 = (w 0 * m) • y 0 := by simpa using htot
      have hw0 : 0 < w 0 := hw.1 0
      have hmul := congrArg ((w 0)⁻¹ • ·) h0
      simp only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hw0.ne', one_mul, one_smul] at hmul
      exact hmul.symm.le
    · let prev : Fin (N + 1) := ⟨N - 1, by omega⟩
      have hIic_prev : Finset.Iic prev = Finset.univ.erase (Fin.last N) := by
        ext k
        simp only [Finset.mem_Iic, Finset.mem_erase, Finset.mem_univ, and_true, Fin.le_def,
          ne_eq, Fin.ext_iff, Fin.val_last, prev]
        omega
      have hsum_split : ∀ f : Fin (N + 1) → E,
          ∑ k : Fin (N + 1), f k = (∑ k ∈ Finset.Iic prev, f k) + f (Fin.last N) := fun f ↦ by
        rw [hIic_prev]
        exact (Finset.sum_erase_add Finset.univ f (Finset.mem_univ (Fin.last N))).symm
      have hp := hpref prev
      have hlast_ge : (w (Fin.last N) * m) • y (Fin.last N) ≤
          w (Fin.last N) • x (Fin.last N) := by
        have h1 := htot
        rw [hsum_split (fun k ↦ w k • x k), hsum_split (fun k ↦ (w k * m) • y k)] at h1
        have hsub : (∑ k ∈ Finset.Iic prev, w k • x k) + (w (Fin.last N) * m) • y (Fin.last N) ≤
            (∑ k ∈ Finset.Iic prev, (w k * m) • y k) + (w (Fin.last N) * m) • y (Fin.last N) :=
          add_le_add_left hp _
        rw [← h1] at hsub
        exact le_of_add_le_add_left hsub
      have hw_last : 0 < w (Fin.last N) := hw.1 (Fin.last N)
      have hmul := smul_le_smul_of_nonneg_left hlast_ge (inv_nonneg.mpr hw_last.le)
      simpa [smul_smul, ← mul_assoc, inv_mul_cancel₀ hw_last.ne', one_mul, one_smul] using hmul
  · have h0 := hpref 0
    have hIic0 : Finset.Iic (0 : Fin (N + 1)) = {0} := by
      ext k; simp
    rw [hIic0, sum_singleton, sum_singleton] at h0
    have hw0 : 0 < w 0 := hw.1 0
    have hmul := smul_le_smul_of_nonneg_left h0 (inv_nonneg.mpr hw0.le)
    simpa [smul_smul, ← mul_assoc, inv_mul_cancel₀ hw0.ne', one_mul, one_smul] using hmul

/-- Non-antitone right-support witness (`N = 3`, `m = 1`, `λ = (1/3, 1/3, 1/3)`): for any
`x, z : E` with `0 < z`, setting `x_k = x` and `y = ![x, x + z, x - z]` satisfies
`MLeftMaj 1 w xVec yVec` while `yVec` is not `Antitone` (`y 0 = x < x + z = y 1`). -/
theorem exists_mLeftMaj_not_antitone_right [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    (x z : E) (hz : 0 < z) :
    let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let xVec : Fin 3 → E := fun _ ↦ x
    let yVec : Fin 3 → E := ![x, x + z, x - z]
    MLeftMaj 1 w xVec yVec ∧ ¬ Antitone yVec := by
  dsimp only
  have htot :
      ∑ k : Fin 3, (1 / 3 : ℝ) • x = ∑ k : Fin 3, ((1 / 3 : ℝ) * 1) • ![x, x + z, x - z] k := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have h2 : ![x, x + z, x - z] (2 : Fin 3) = x - z := rfl
    rw [h2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, smul_add, smul_sub]
    abel
  refine ⟨⟨⟨⟨fun _ ↦ by norm_num, ?_⟩, fun _ _ _ ↦ le_rfl, ?_⟩, htot⟩, ?_⟩
  · rw [Fin.sum_univ_three]; norm_num
  · intro n
    fin_cases n
    · have hIic : Finset.Iic (0 : Fin 3) = {0} := by decide
      change ∑ k ∈ Finset.Iic (0 : Fin 3), _ ≤ ∑ k ∈ Finset.Iic (0 : Fin 3), _
      rw [hIic]; simp
    · have hIic : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
      change ∑ k ∈ Finset.Iic (1 : Fin 3), _ ≤ ∑ k ∈ Finset.Iic (1 : Fin 3), _
      rw [hIic]
      simp only [sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))), sum_singleton,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, smul_add]
      have hnn : (0 : E) ≤ (1 / 3 : ℝ) • z := smul_nonneg (by norm_num) hz.le
      have hrew : (1 / 3 : ℝ) • x + ((1 / 3 : ℝ) • x + (1 / 3 : ℝ) • z) =
          ((1 / 3 : ℝ) • x + (1 / 3 : ℝ) • x) + (1 / 3 : ℝ) • z := by abel
      rw [hrew]
      exact le_add_of_nonneg_right hnn
    · have hIic : Finset.Iic (2 : Fin 3) = Finset.univ := by decide
      change ∑ k ∈ Finset.Iic (2 : Fin 3), _ ≤ ∑ k ∈ Finset.Iic (2 : Fin 3), _
      rw [hIic]
      exact htot.le
  · intro hanti
    have h01 : ![x, x + z, x - z] (1 : Fin 3) ≤ ![x, x + z, x - z] (0 : Fin 3) :=
      hanti (by decide : (0 : Fin 3) ≤ 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    have hz_le : z ≤ 0 := by
      have h := add_le_add_right h01 (-x)
      simpa [add_comm, add_assoc] using h
    exact not_lt_of_ge hz_le hz

private lemma finset_Iic_castSucc_eq {N : ℕ} (n₀ : Fin N) :
    Finset.Iic n₀.castSucc = (Finset.Iic n₀).map Fin.castSuccEmb := by
  ext i
  simp only [Finset.mem_Iic, Finset.mem_map, Fin.castSuccEmb_apply]
  refine ⟨?_, ?_⟩
  · refine Fin.lastCases ?_ (fun k hk ↦ ⟨k, Fin.castSucc_le_castSucc_iff.mp hk, rfl⟩) i
    intro hlast
    exfalso
    exact (Fin.castSucc_lt_last n₀).not_ge hlast
  · rintro ⟨k, hk, rfl⟩
    exact Fin.castSucc_le_castSucc_iff.mpr hk

private lemma isProbWeight_snoc_half {N : ℕ} {w : Fin N → ℝ} (hw : IsProbWeight w) :
    IsProbWeight (Fin.snoc (fun k ↦ (1 / 2) * w k) (1 / 2)) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · refine Fin.lastCases (by simp) (fun k ↦ ?_) i
    simp only [Fin.snoc_castSucc]
    exact mul_pos (by norm_num) (hw.1 k)
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ← mul_sum, hw.2]
    norm_num

private lemma snoc_prefix_le_of_tot_eq [AddCommGroup E] [PartialOrder E]
    [Module ℝ E] [PosSMulMono ℝ E] {N : ℕ} {m : ℝ} {w : Fin N → ℝ}
    {x y : Fin N → E} {xNew yNew : E}
    (hpref : ∀ n : Fin N, ∑ k ∈ Finset.Iic n, w k • x k ≤ ∑ k ∈ Finset.Iic n, (w k * m) • y k)
    (htot_eq :
      ∑ i : Fin (N + 1),
          (Fin.snoc (fun k ↦ (1 / 2) * w k) (1 / 2) : Fin (N + 1) → ℝ) i •
            (Fin.snoc x xNew : Fin (N + 1) → E) i =
        ∑ i : Fin (N + 1),
          ((Fin.snoc (fun k ↦ (1 / 2) * w k) (1 / 2) : Fin (N + 1) → ℝ) i * m) •
            (Fin.snoc y yNew : Fin (N + 1) → E) i) :
    ∀ n : Fin (N + 1),
      ∑ k ∈ Finset.Iic n,
          (Fin.snoc (fun j ↦ (1 / 2) * w j) (1 / 2) : Fin (N + 1) → ℝ) k •
            (Fin.snoc x xNew : Fin (N + 1) → E) k ≤
        ∑ k ∈ Finset.Iic n,
          ((Fin.snoc (fun j ↦ (1 / 2) * w j) (1 / 2) : Fin (N + 1) → ℝ) k * m) •
            (Fin.snoc y yNew : Fin (N + 1) → E) k := by
  intro n
  refine Fin.lastCases ?_ (fun n₀ ↦ ?_) n
  · have hIic_top : Finset.Iic (Fin.last N) = Finset.univ := by
      ext i; simp [Fin.le_last]
    rw [hIic_top]
    exact htot_eq.le
  · rw [finset_Iic_castSucc_eq n₀, sum_map, sum_map]
    simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc]
    have h1 : ∑ k ∈ Finset.Iic n₀, ((1 / 2) * w k) • x k =
        (1 / 2 : ℝ) • ∑ k ∈ Finset.Iic n₀, w k • x k := by
      simp [Finset.smul_sum, smul_smul]
    have h2 : ∑ k ∈ Finset.Iic n₀, ((1 / 2) * w k * m) • y k =
        (1 / 2 : ℝ) • ∑ k ∈ Finset.Iic n₀, (w k * m) • y k := by
      simp [Finset.smul_sum, smul_smul, mul_assoc]
    rw [h1, h2]
    exact smul_le_smul_of_nonneg_left (hpref n₀) (by norm_num)

private lemma exists_nonneg_ge_sub_fin [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
    (hgen : IsGeneratingCone E) {N : ℕ} (f : Fin N → E) (a : E) :
    ∃ u : E, 0 ≤ u ∧ ∀ k : Fin N, f k - a ≤ u := by
  have hchoice : ∀ k : Fin N, ∃ y : E, 0 ≤ y ∧ f k - a ≤ y := fun k ↦ by
    obtain ⟨y, z, hy, hz, hdec⟩ := hgen (f k - a)
    exact ⟨y, hy, hdec ▸ sub_le_self y hz⟩
  choose y hy_nn hy_ge using hchoice
  refine ⟨∑ i : Fin N, y i, sum_nonneg fun i _ ↦ hy_nn i, fun k ↦ ?_⟩
  exact (hy_ge k).trans (single_le_sum (fun i _ ↦ hy_nn i) (Finset.mem_univ k))

private lemma snoc_tot_eq [AddCommGroup E] [Module ℝ E] {N : ℕ} {m : ℝ}
    {w : Fin N → ℝ} {x y : Fin N → E} {xNew yNew : E}
    (hbalance : (∑ i : Fin N, w i • x i) + xNew = (∑ i : Fin N, (w i * m) • y i) + m • yNew) :
    ∑ i : Fin (N + 1),
        (Fin.snoc (fun k ↦ (1 / 2) * w k) (1 / 2) : Fin (N + 1) → ℝ) i •
          (Fin.snoc x xNew : Fin (N + 1) → E) i =
      ∑ i : Fin (N + 1),
        ((Fin.snoc (fun k ↦ (1 / 2) * w k) (1 / 2) : Fin (N + 1) → ℝ) i * m) •
          (Fin.snoc y yNew : Fin (N + 1) → E) i := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hL : (∑ i : Fin N, ((1 / 2) * w i) • x i) + (1 / 2 : ℝ) • xNew =
      (1 / 2 : ℝ) • ((∑ i : Fin N, w i • x i) + xNew) := by
    simp [smul_add, Finset.smul_sum, smul_smul]
  have hR : (∑ i : Fin N, ((1 / 2) * w i * m) • y i) + ((1 / 2 : ℝ) * m) • yNew =
      (1 / 2 : ℝ) • ((∑ i : Fin N, (w i * m) • y i) + m • yNew) := by
    simp [smul_add, Finset.smul_sum, smul_smul, mul_assoc]
  rw [hL, hR, hbalance]

private lemma monotone_snoc_of_ge_all [Preorder E] {N : ℕ} {y : Fin N → E} {yNew : E}
    (hmono : Monotone y) (hy : ∀ i : Fin N, y i ≤ yNew) :
    Monotone (Fin.snoc y yNew : Fin (N + 1) → E) := by
  intro i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · intro hij
    obtain rfl : j = Fin.last N := le_antisymm (Fin.le_last j) hij
    exact le_rfl
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · intro _
      simpa using hy i₀
    · intro hij
      simpa using hmono (Fin.castSucc_le_castSucc_iff.mp hij)

private lemma antitone_snoc_of_le_all [Preorder E] {N : ℕ} {x : Fin N → E} {xNew : E}
    (hanti : Antitone x) (hx : ∀ i : Fin N, xNew ≤ x i) :
    Antitone (Fin.snoc x xNew : Fin (N + 1) → E) := by
  intro i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · intro hij
    obtain rfl : j = Fin.last N := le_antisymm (Fin.le_last j) hij
    exact le_rfl
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · intro _
      simpa using hx i₀
    · intro hij
      simpa using hanti (Fin.castSucc_le_castSucc_iff.mp hij)

/-- Augmentation of `WeakMRightMaj` (`\prec_{wmR^\uparrow}`) to strong `MRightMaj`
(`\prec_{mR^\uparrow}`) on `Fin (N + 1)` by setting `yNew = y_{N-1}` and `xNew = D + m • yNew`. -/
theorem WeakMRightMaj.exists_augment [AddCommGroup E] [PartialOrder E]
    [Module ℝ E] [PosSMulMono ℝ E] {N : ℕ} {m : ℝ}
    {w : Fin N → ℝ} {x y : Fin N → E} (hwm : WeakMRightMaj m w x y) :
    ∃ (w' : Fin (N + 1) → ℝ) (x' y' : Fin (N + 1) → E),
      (∀ k : Fin N, w' k.castSucc = (1 / 2) * w k ∧
        x' k.castSucc = x k ∧ y' k.castSucc = y k) ∧
      MRightMaj m w' x' y' := by
  rcases hwm with ⟨hw, hmono_y, hpref⟩
  have hN : 0 < N := hw.pos_card
  let lastIdx : Fin N := ⟨N - 1, by omega⟩
  let D : E := (∑ k : Fin N, (w k * m) • y k) - ∑ k : Fin N, w k • x k
  let yNew : E := y lastIdx
  let xNew : E := D + m • yNew
  have htot_eq := snoc_tot_eq (w := w) (x := x) (y := y) (xNew := xNew) (yNew := yNew) (m := m)
    (by dsimp [xNew, D]; abel)
  refine ⟨_, _, _, fun k ↦ by simp, ⟨⟨isProbWeight_snoc_half hw,
    monotone_snoc_of_ge_all hmono_y fun i ↦ hmono_y (by simp only [Fin.le_def, lastIdx]; omega),
    snoc_prefix_le_of_tot_eq hpref htot_eq⟩, htot_eq⟩⟩

/-- Generating-cone augmentation of `WeakMRightMaj`: when `E` has a generating positive cone and
`0 < m`, the appended `(N + 1)`-st atoms `x', y'` can be chosen so that `MRightMaj m w' x' y'`
holds **and** `x' (Fin.last N)` dominates the entire left support (`∀ k, x k ≤ x' (Fin.last N)`). -/
theorem WeakMRightMaj.exists_augment_ge_all [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] {N : ℕ} {m : ℝ} (hm : 0 < m)
    {w : Fin N → ℝ} {x y : Fin N → E}
    (hwm : WeakMRightMaj m w x y) (hgen : IsGeneratingCone E) :
    ∃ (w' : Fin (N + 1) → ℝ) (x' y' : Fin (N + 1) → E),
      (∀ k : Fin N, w' k.castSucc = (1 / 2) * w k ∧
        x' k.castSucc = x k ∧ y' k.castSucc = y k) ∧
      MRightMaj m w' x' y' ∧
      (∀ k : Fin N, x k ≤ x' (Fin.last N)) := by
  rcases hwm with ⟨hw, hmono_y, hpref⟩
  have hN : 0 < N := hw.pos_card
  let lastIdx : Fin N := ⟨N - 1, by omega⟩
  let D : E := (∑ k : Fin N, (w k * m) • y k) - ∑ k : Fin N, w k • x k
  obtain ⟨u, hu_nn, hu_ge⟩ := exists_nonneg_ge_sub_fin hgen x (D + m • y lastIdx)
  let yNew : E := y lastIdx + m⁻¹ • u
  let xNew : E := D + m • yNew
  have htot_eq := snoc_tot_eq (w := w) (x := x) (y := y) (xNew := xNew) (yNew := yNew) (m := m)
    (by dsimp [xNew, D]; abel)
  have hy_step : 0 ≤ m⁻¹ • u := smul_nonneg (inv_nonneg.mpr hm.le) hu_nn
  refine ⟨_, _, _, fun k ↦ by simp, ⟨⟨isProbWeight_snoc_half hw,
    monotone_snoc_of_ge_all hmono_y fun i ↦
      (hmono_y (by simp only [Fin.le_def, lastIdx]; omega)).trans (le_add_of_nonneg_right hy_step),
    snoc_prefix_le_of_tot_eq hpref htot_eq⟩, htot_eq⟩, fun k ↦ ?_⟩
  simp only [Fin.snoc_last, xNew, yNew, smul_add, smul_smul, mul_inv_cancel₀ hm.ne',
    one_smul, ← add_assoc]
  exact sub_le_iff_le_add'.mp (hu_ge k)

/-- Augmentation of `WeakMLeftMaj` (`\prec_{wmL^\downarrow}`) to strong `MLeftMaj`
(`\prec_{mL^\downarrow}`) on `Fin (N + 1)` when `m > 0`, by setting `xNew = x_{N-1}` and
`yNew = m⁻¹ • (x_{N-1} - D)`. -/
theorem WeakMLeftMaj.exists_augment [AddCommGroup E] [PartialOrder E]
    [Module ℝ E] [PosSMulMono ℝ E] {N : ℕ} {m : ℝ} (hm : 0 < m)
    {w : Fin N → ℝ} {x y : Fin N → E} (hwm : WeakMLeftMaj m w x y) :
    ∃ (w' : Fin (N + 1) → ℝ) (x' y' : Fin (N + 1) → E),
      (∀ k : Fin N, w' k.castSucc = (1 / 2) * w k ∧
        x' k.castSucc = x k ∧ y' k.castSucc = y k) ∧
      MLeftMaj m w' x' y' := by
  rcases hwm with ⟨hw, hanti_x, hpref⟩
  have hN : 0 < N := hw.pos_card
  let lastIdx : Fin N := ⟨N - 1, by omega⟩
  let D : E := (∑ k : Fin N, (w k * m) • y k) - ∑ k : Fin N, w k • x k
  let xNew : E := x lastIdx
  let yNew : E := m⁻¹ • (xNew - D)
  have hmy : m • yNew = xNew - D := by simp [yNew, smul_smul, mul_inv_cancel₀ hm.ne']
  have htot_eq := snoc_tot_eq (w := w) (x := x) (y := y) (xNew := xNew) (yNew := yNew) (m := m)
    (by rw [hmy]; dsimp [D]; abel)
  refine ⟨_, _, _, fun k ↦ by simp, ⟨⟨isProbWeight_snoc_half hw,
    antitone_snoc_of_le_all hanti_x fun i ↦ hanti_x (by simp only [Fin.le_def, lastIdx]; omega),
    snoc_prefix_le_of_tot_eq hpref htot_eq⟩, htot_eq⟩⟩

/-- Generating-cone augmentation of `WeakMLeftMaj`: when `E` has a generating positive cone and
`0 < m`, the appended `(N + 1)`-st atoms `x', y'` can be chosen so that `MLeftMaj m w' x' y'`
holds **and** `y' (Fin.last N)` lies below the entire right support
(`∀ k, y' (Fin.last N) ≤ y k`). -/
theorem WeakMLeftMaj.exists_augment_le_all [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] {N : ℕ} {m : ℝ} (hm : 0 < m)
    {w : Fin N → ℝ} {x y : Fin N → E}
    (hwm : WeakMLeftMaj m w x y) (hgen : IsGeneratingCone E) :
    ∃ (w' : Fin (N + 1) → ℝ) (x' y' : Fin (N + 1) → E),
      (∀ k : Fin N, w' k.castSucc = (1 / 2) * w k ∧
        x' k.castSucc = x k ∧ y' k.castSucc = y k) ∧
      MLeftMaj m w' x' y' ∧
      (∀ k : Fin N, y' (Fin.last N) ≤ y k) := by
  rcases hwm with ⟨hw, hanti_x, hpref⟩
  have hN : 0 < N := hw.pos_card
  let lastIdx : Fin N := ⟨N - 1, by omega⟩
  let D : E := (∑ k : Fin N, (w k * m) • y k) - ∑ k : Fin N, w k • x k
  obtain ⟨u, hu_nn, hu_ge⟩ :=
    exists_nonneg_ge_sub_fin hgen (fun k ↦ -y k) (-(m⁻¹ • (x lastIdx - D)))
  let xNew : E := x lastIdx - m • u
  let yNew : E := m⁻¹ • (xNew - D)
  have hmy : m • yNew = xNew - D := by simp [yNew, smul_smul, mul_inv_cancel₀ hm.ne']
  have htot_eq := snoc_tot_eq (w := w) (x := x) (y := y) (xNew := xNew) (yNew := yNew) (m := m)
    (by rw [hmy]; dsimp [D]; abel)
  have hx_step : 0 ≤ m • u := smul_nonneg hm.le hu_nn
  refine ⟨_, _, _, fun k ↦ by simp, ⟨⟨isProbWeight_snoc_half hw,
    antitone_snoc_of_le_all hanti_x fun i ↦
      (sub_le_self _ hx_step).trans (hanti_x (by simp only [Fin.le_def, lastIdx]; omega)),
    snoc_prefix_le_of_tot_eq hpref htot_eq⟩, htot_eq⟩, fun k ↦ ?_⟩
  have hyNew_eq : yNew = m⁻¹ • (x lastIdx - D) - u := by
    simp only [yNew, xNew]
    have hrew : x lastIdx - m • u - D = (x lastIdx - D) - m • u := by abel
    rw [hrew, smul_sub, smul_smul, inv_mul_cancel₀ hm.ne', one_smul]
  simp only [Fin.snoc_last, hyNew_eq]
  have hk := hu_ge k
  rw [sub_neg_eq_add] at hk
  have hadd := add_le_add_right hk (y k - u)
  have hL_eq : y k - u + (-y k + m⁻¹ • (x lastIdx - D)) = m⁻¹ • (x lastIdx - D) - u := by abel
  have hR_eq : y k - u + u = y k := by abel
  rwa [hL_eq, hR_eq] at hadd

end MajorizationDefs

end Papers.arxiv_2207_08058
