/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Chau, Ben Weinkove, "Instantaneous
   convexity breaking for the quasi-static droplet model", arXiv:2210.12281 (v1),
   https://arxiv.org/abs/2210.12281. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Equilateral Triangle Torsion Solution and 1D Concavity Growth Lemma

Formalizes the triangle geometry, explicit torsion solution, and 1D midpoint-convexity lemma
from Chau and Weinkove, *Instantaneous convexity breaking for the quasi-static droplet model*
(`arXiv:2210.12281v1`, `main.tex`, Section 3, lines 213–240):

1. **Literal vs. repaired triangle**: shows that the literal inequality printed in
   the source (`√3 |x| > y - a √3`) defines an unbounded, nonconvex region on which the torsion
   polynomial takes negative values, while the intended equilateral triangle
   `equilateralTriangle a = {p | 0 < p 1 ∧ √3 |p 0| < a √3 - p 1}` is open, bounded, convex, and
   nonempty for `0 < a`.
2. **Explicit triangle torsion solution**: verifies smoothness, constant Laplacian
   `-Δ v = 4 a c √3`, interior positivity, boundary vanishing, unit integral `∫_D v = 1`, and
   bottom-edge normal derivative `v_y(x, 0) = 3 c (a² - x²)`.
3. **1D concavity growth lemma**: for `F` analytic on `(0, ∞)` with `F' > 0` and
   `lim_{r → 0⁺} F''(r) / F'(r) ≥ γ > 0`, constructs `a > 0` and `0 < x₀ < x₁ < a` exhibiting
   strict midpoint convexity of `x ↦ F (3 c (a² - x²))`.

## Main declarations

* `Papers.arxiv_2210_12281.literalTriangleSet`,
  `Papers.arxiv_2210_12281.equilateralTriangle`,
  `Papers.arxiv_2210_12281.not_bdd_literalTriangleSet`,
  `Papers.arxiv_2210_12281.not_convex_literalTriangleSet`,
  `Papers.arxiv_2210_12281.exists_triangleTorsionPoly_neg_literalTriangleSet`.
* `Papers.arxiv_2210_12281.triangleTorsionCoeff`,
  `Papers.arxiv_2210_12281.triangleTorsionPoly`,
  `Papers.arxiv_2210_12281.contDiff_triangleTorsionPoly`,
  `Papers.arxiv_2210_12281.neg_laplacian_triangleTorsionPoly`,
  `Papers.arxiv_2210_12281.triangleTorsionPoly_pos_of_mem`,
  `Papers.arxiv_2210_12281.triangleTorsionPoly_eq_zero_of_mem_frontier`,
  `Papers.arxiv_2210_12281.integral_triangleTorsionPoly`,
  `Papers.arxiv_2210_12281.gradient_triangleTorsionPoly_bottom`,
  `Papers.arxiv_2210_12281.norm_gradient_triangleTorsionPoly_bottom`.
* `Papers.arxiv_2210_12281.exists_triangle_strict_midpoint_convexity`.
* `Papers.arxiv_2210_12281.smoothHinge`, `Papers.arxiv_2210_12281.contDiff_smoothHinge`,
  `Papers.arxiv_2210_12281.deriv_smoothHinge`,
  `Papers.arxiv_2210_12281.convexOn_smoothHinge`,
  `Papers.arxiv_2210_12281.monotone_smoothHinge`,
  `Papers.arxiv_2210_12281.smoothHinge_eq_zero_iff`,
  `Papers.arxiv_2210_12281.strictMonoOn_smoothHinge`,
  `Papers.arxiv_2210_12281.smoothHinge_one_pos`.

## Source correspondence

* `main.tex`, Section 3 (Lemma 3.1, lines 213–240).

## Formalization notes

* `main.tex` line 215 prints `√3 |x| > y - a √3` for the
  equilateral triangle, which reverses the inequality and flips the sign of `a √3 - y`.
  `Papers.arxiv_2210_12281.not_bdd_literalTriangleSet`,
  `Papers.arxiv_2210_12281.not_convex_literalTriangleSet`, and
  `Papers.arxiv_2210_12281.exists_triangleTorsionPoly_neg_literalTriangleSet` witness the literal
  inequality, while `Papers.arxiv_2210_12281.equilateralTriangle` formalizes the intended
  triangle `0 < y ∧ √3 |x| < a √3 - y`. See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12281

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian RealInnerProductSpace

/-! ### Part 1 & 2: Literal vs. Repaired Equilateral Triangle and Torsion Polynomial -/

section TriangleAndTorsion

/-- The literal planar set written in `main.tex` line 215:
`0 < p 1` and `√3 |p 0| > p 1 - a √3`. -/
def literalTriangleSet (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 1 ∧ Real.sqrt 3 * |p 0| > p 1 - a * Real.sqrt 3}

/-- Definitional unfolding of `literalTriangleSet`. -/
theorem literalTriangleSet_def (a : ℝ) :
    literalTriangleSet a = {p | 0 < p 1 ∧ Real.sqrt 3 * |p 0| > p 1 - a * Real.sqrt 3} := by
  rw [literalTriangleSet]

/-- Membership characterization for `literalTriangleSet`. -/
@[simp, grind =]
theorem mem_literalTriangleSet_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ literalTriangleSet a ↔ 0 < p 1 ∧ p 1 - a * Real.sqrt 3 < Real.sqrt 3 * |p 0| := by
  rw [literalTriangleSet_def]; rfl

/-- The open equilateral triangle of side length `2a` with vertices `(-a, 0)`, `(a, 0)`, and
`(0, a √3)`. -/
def equilateralTriangle (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 1 ∧ Real.sqrt 3 * |p 0| < a * Real.sqrt 3 - p 1}

/-- Definitional unfolding of `equilateralTriangle`. -/
theorem equilateralTriangle_def (a : ℝ) :
    equilateralTriangle a = {p | 0 < p 1 ∧ Real.sqrt 3 * |p 0| < a * Real.sqrt 3 - p 1} := by
  rw [equilateralTriangle]

/-- Membership characterization for `equilateralTriangle`. -/
@[simp, grind =]
theorem mem_equilateralTriangle_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ equilateralTriangle a ↔ 0 < p 1 ∧ Real.sqrt 3 * |p 0| < a * Real.sqrt 3 - p 1 := by
  rw [equilateralTriangle_def]; rfl

/-- The normalizing coefficient `5 / (3 a^5)` for the equilateral triangle torsion solution. -/
def triangleTorsionCoeff (a : ℝ) : ℝ :=
  5 / (3 * a ^ 5)

/-- Definitional unfolding of `triangleTorsionCoeff`. -/
theorem triangleTorsionCoeff_def (a : ℝ) : triangleTorsionCoeff a = 5 / (3 * a ^ 5) := by
  rw [triangleTorsionCoeff]

/-- Positivity of `triangleTorsionCoeff a` when `0 < a`. -/
theorem triangleTorsionCoeff_pos {a : ℝ} (ha : 0 < a) : 0 < triangleTorsionCoeff a := by
  rw [triangleTorsionCoeff_def]
  positivity

/-- The explicit torsion polynomial `c y ((y - a √3)^2 - 3 x^2)` on `ℝ²`. -/
def triangleTorsionPoly (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  triangleTorsionCoeff a * p 1 * ((p 1 - a * Real.sqrt 3) ^ 2 - 3 * p 0 ^ 2)

/-- Definitional unfolding of `triangleTorsionPoly`. -/
theorem triangleTorsionPoly_def (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    triangleTorsionPoly a p =
      triangleTorsionCoeff a * p 1 * ((p 1 - a * Real.sqrt 3) ^ 2 - 3 * p 0 ^ 2) := by
  rw [triangleTorsionPoly]

/-- Evaluation formula for `triangleTorsionPoly` at `WithLp.toLp 2 ![x, y]`. -/
@[simp, grind =]
theorem triangleTorsionPoly_apply (a x y : ℝ) :
    triangleTorsionPoly a (WithLp.toLp 2 ![x, y]) =
      triangleTorsionCoeff a * y * ((y - a * Real.sqrt 3) ^ 2 - 3 * x ^ 2) := by
  rw [triangleTorsionPoly_def]
  simp

private lemma coord_proj_continuous (i : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma coord_proj_contDiff (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
  have h : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) = L := rfl
  rw [h]
  exact L.contDiff

/-- The literal set written in line 215 of `main.tex` is unbounded for every `a > 0`. -/
theorem not_bdd_literalTriangleSet {a : ℝ} (ha : 0 < a) :
    ¬ Bornology.IsBounded (literalTriangleSet a) := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  let x : ℝ := max R 0 + 1
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 1]
  have hp_mem : p ∈ literalTriangleSet a := by
    refine mem_literalTriangleSet_iff.mpr ⟨by simp [p], ?_⟩
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hx1 : 1 ≤ |x| := by
      have : 1 ≤ x := by linarith [le_max_right R 0]
      rw [abs_of_pos (by linarith)]
      exact this
    have hsqrt3 : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hmul : 1 < Real.sqrt 3 * |x| := by nlinarith
    have ha3 : 0 < a * Real.sqrt 3 := by positivity
    linarith
  have hnorm : ‖p‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hp_mem
  have hx_le : |x| ≤ ‖p‖ := by
    simpa [p, Real.norm_eq_abs] using PiLp.norm_apply_le p (0 : Fin 2)
  have hx_eq : |x| = x := abs_of_pos (by linarith [le_max_right R 0])
  linarith [le_max_left R 0]

/-- The literal set written in line 215 of `main.tex` is not convex for any `a > 0`. -/
theorem not_convex_literalTriangleSet {a : ℝ} (ha : 0 < a) :
    ¬ Convex ℝ (literalTriangleSet a) := by
  intro hconv
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(2 * a), a * Real.sqrt 3]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * a, a * Real.sqrt 3]
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  have hp₁ : p₁ ∈ literalTriangleSet a := by
    refine mem_literalTriangleSet_iff.mpr ⟨?_, ?_⟩
    · simp only [p₁, Matrix.cons_val_one, Matrix.cons_val_fin_one]; positivity
    · simp only [p₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * a)]
      nlinarith
  have hp₂ : p₂ ∈ literalTriangleSet a := by
    refine mem_literalTriangleSet_iff.mpr ⟨?_, ?_⟩
    · simp only [p₂, Matrix.cons_val_one, Matrix.cons_val_fin_one]; positivity
    · simp only [p₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        abs_of_pos (by positivity : 0 < 2 * a)]
      nlinarith
  have hmid : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) ∈ literalTriangleSet a :=
    hconv hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
  have hmem := mem_literalTriangleSet_iff.mp hmid
  have h0 : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) 0 = 0 := by
    simp [p₁, p₂, PiLp.add_apply, PiLp.smul_apply]
  have h1 : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) 1 = a * Real.sqrt 3 := by
    simp [p₁, p₂, PiLp.add_apply, PiLp.smul_apply]; ring
  rw [h0, h1] at hmem
  simp at hmem

/-- The torsion polynomial `triangleTorsionPoly a` takes negative values on
`literalTriangleSet a` for every `a > 0`. -/
theorem exists_triangleTorsionPoly_neg_literalTriangleSet {a : ℝ} (ha : 0 < a) :
    ∃ p ∈ literalTriangleSet a, triangleTorsionPoly a p < 0 := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * a, a * Real.sqrt 3]
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  refine ⟨p, mem_literalTriangleSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [p, Matrix.cons_val_one, Matrix.cons_val_fin_one]; positivity
  · simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      abs_of_pos (by positivity : 0 < 2 * a)]
    nlinarith
  · simp only [p, triangleTorsionPoly_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_sub]
    have hc : 0 < triangleTorsionCoeff a := triangleTorsionCoeff_pos ha
    have ha2 : 0 < (2 * a) ^ 2 := by positivity
    nlinarith [mul_pos hc (mul_pos (mul_pos ha hsqrt3) ha2)]

/-- `equilateralTriangle a` is open in `ℝ²`. -/
theorem isOpen_equilateralTriangle (a : ℝ) : IsOpen (equilateralTriangle a) := by
  have heq : equilateralTriangle a =
      {p | 0 < p 1} ∩ {p | Real.sqrt 3 * |p 0| < a * Real.sqrt 3 - p 1} := by
    ext p; simp [mem_equilateralTriangle_iff]
  rw [heq]
  refine (isOpen_lt continuous_const (coord_proj_continuous 1)).inter ?_
  exact isOpen_lt (continuous_const.mul (coord_proj_continuous 0).abs)
    (continuous_const.sub (coord_proj_continuous 1))

/-- `equilateralTriangle a` is bounded in `ℝ²`. -/
theorem isBounded_equilateralTriangle (a : ℝ) : Bornology.IsBounded (equilateralTriangle a) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max a 0 * 2, fun p hp ↦ ?_⟩
  obtain ⟨hp1, hp2⟩ := mem_equilateralTriangle_iff.mp hp
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  have ha_pos : 0 < a := by
    have : 0 < a * Real.sqrt 3 := by nlinarith [abs_nonneg (p 0)]
    exact (mul_pos_iff_of_pos_right hsqrt3).mp this
  have h_abs0 : |p 0| < a := by
    have hmul : Real.sqrt 3 * |p 0| < Real.sqrt 3 * a := by linarith
    exact lt_of_mul_lt_mul_left hmul hsqrt3.le
  have h_p1_lt : p 1 < a * Real.sqrt 3 := by nlinarith [abs_nonneg (p 0)]
  have h_norm_sq : ‖p‖ ^ 2 < (2 * a) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hsq0 : p 0 ^ 2 < a ^ 2 := by
      have : |p 0| ^ 2 < a ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (p 0)]) h_abs0
      simpa [sq_abs] using this
    have hsq1 : p 1 ^ 2 < 3 * a ^ 2 := by
      have : p 1 ^ 2 < (a * Real.sqrt 3) ^ 2 := by nlinarith
      simpa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_comm] using this
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  rw [mem_closedBall, dist_zero_right]
  have hle : ‖p‖ ≤ 2 * a := by nlinarith [norm_nonneg p]
  exact hle.trans (by linarith [le_max_left a 0])

/-- `equilateralTriangle a` is convex. -/
theorem convex_equilateralTriangle (a : ℝ) : Convex ℝ (equilateralTriangle a) := by
  intro p hp q hq u v hu hv huv
  obtain ⟨hp1, hp2⟩ := mem_equilateralTriangle_iff.mp hp
  obtain ⟨hq1, hq2⟩ := mem_equilateralTriangle_iff.mp hq
  refine mem_equilateralTriangle_iff.mpr ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases hu.eq_or_lt with rfl | hu'
    · have : v = 1 := by linarith
      subst this; simpa using hq1
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' hp1) (mul_nonneg hv hq1.le)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have htri : |u * p 0 + v * q 0| ≤ u * |p 0| + v * |q 0| := by
      calc |u * p 0 + v * q 0| ≤ |u * p 0| + |v * q 0| := abs_add_le _ _
        _ = u * |p 0| + v * |q 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    have hsqrt3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have h1 : Real.sqrt 3 * |u * p 0 + v * q 0| ≤
        u * (Real.sqrt 3 * |p 0|) + v * (Real.sqrt 3 * |q 0|) := by
      calc Real.sqrt 3 * |u * p 0 + v * q 0|
          ≤ Real.sqrt 3 * (u * |p 0| + v * |q 0|) := mul_le_mul_of_nonneg_left htri hsqrt3
        _ = u * (Real.sqrt 3 * |p 0|) + v * (Real.sqrt 3 * |q 0|) := by ring
    have h2 : u * (Real.sqrt 3 * |p 0|) + v * (Real.sqrt 3 * |q 0|) <
        u * (a * Real.sqrt 3 - p 1) + v * (a * Real.sqrt 3 - q 1) := by
      rcases hu.eq_or_lt with rfl | hu'
      · have hv1 : v = 1 := by linarith
        subst hv1; simpa using hq2
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp2 hu')
          (mul_le_mul_of_nonneg_left hq2.le hv)
    have h3 : u * (a * Real.sqrt 3 - p 1) + v * (a * Real.sqrt 3 - q 1) =
        a * Real.sqrt 3 - (u * p 1 + v * q 1) := by
      calc u * (a * Real.sqrt 3 - p 1) + v * (a * Real.sqrt 3 - q 1)
          = (u + v) * (a * Real.sqrt 3) - (u * p 1 + v * q 1) := by ring
        _ = a * Real.sqrt 3 - (u * p 1 + v * q 1) := by rw [huv, one_mul]
    linarith

/-- For `0 < a`, `equilateralTriangle a` is nonempty (contains `(0, a √3 / 2)`). -/
theorem nonempty_equilateralTriangle {a : ℝ} (ha : 0 < a) : (equilateralTriangle a).Nonempty := by
  refine ⟨WithLp.toLp 2 ![0, a * Real.sqrt 3 / 2], mem_equilateralTriangle_iff.mpr ⟨?_, ?_⟩⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    positivity
  · simp only [Matrix.cons_val_zero, abs_zero, mul_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hpos : 0 < a * Real.sqrt 3 := by positivity
    linarith

/-- Every point on `frontier (equilateralTriangle a)` satisfies the closed triangle inequalities,
with equality on at least one of the three edges. -/
theorem frontier_equilateralTriangle_subset {a : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (equilateralTriangle a)) :
    0 ≤ p 1 ∧ Real.sqrt 3 * |p 0| ≤ a * Real.sqrt 3 - p 1 ∧
      (p 1 = 0 ∨ Real.sqrt 3 * |p 0| = a * Real.sqrt 3 - p 1) := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | 0 ≤ q 1 ∧ Real.sqrt 3 * |q 0| ≤ a * Real.sqrt 3 - q 1}
  have hC_closed : IsClosed C :=
    (isClosed_le continuous_const (coord_proj_continuous 1)).inter
      (isClosed_le (continuous_const.mul (coord_proj_continuous 0).abs)
        (continuous_const.sub (coord_proj_continuous 1)))
  have hsub : equilateralTriangle a ⊆ C := fun _ hq ↦ by
    obtain ⟨h1, h2⟩ := mem_equilateralTriangle_iff.mp hq
    exact ⟨h1.le, h2.le⟩
  have hpC : p ∈ C := closure_minimal hsub hC_closed hp.1
  have hp_not : p ∉ equilateralTriangle a := by
    rw [← (isOpen_equilateralTriangle a).interior_eq]
    exact hp.2
  rw [mem_equilateralTriangle_iff] at hp_not
  refine ⟨hpC.1, hpC.2, ?_⟩
  by_cases h1 : p 1 = 0
  · exact Or.inl h1
  · right
    have hp1_pos : 0 < p 1 := lt_of_le_of_ne hpC.1 (Ne.symm h1)
    have hnot : ¬ Real.sqrt 3 * |p 0| < a * Real.sqrt 3 - p 1 := fun hlt ↦ hp_not ⟨hp1_pos, hlt⟩
    exact le_antisymm hpC.2 (not_lt.mp hnot)

/-- Every point `(x, 0)` with `|x| ≤ a` lies on `frontier (equilateralTriangle a)` for `0 < a`. -/
theorem mem_frontier_equilateralTriangle_bottom {a x : ℝ} (ha : 0 < a) (hx : |x| ≤ a) :
    WithLp.toLp 2 ![x, 0] ∈ frontier (equilateralTriangle a) := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, a * Real.sqrt 3 / 2]
  have hp_not : p ∉ interior (equilateralTriangle a) := by
    rw [(isOpen_equilateralTriangle a).interior_eq, mem_equilateralTriangle_iff]
    simp [p]
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, hp_not⟩
  let δ : ℝ := min (1 / 2) (ε / (2 * (‖c - p‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let q : EuclideanSpace ℝ (Fin 2) := (1 - δ) • p + δ • c
  have hsqrt3 : 0 < Real.sqrt 3 := by positivity
  refine ⟨q, mem_equilateralTriangle_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [q, p, c, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, zero_add]
    positivity
  · have hq0 : q 0 = (1 - δ) * x := by
      simp [q, p, c, PiLp.add_apply, PiLp.smul_apply]
    have hq1 : q 1 = δ * (a * Real.sqrt 3 / 2) := by
      simp [q, p, c, PiLp.add_apply, PiLp.smul_apply]
    rw [hq0, hq1, abs_mul, abs_of_pos (by linarith)]
    have h1 : Real.sqrt 3 * ((1 - δ) * |x|) ≤ Real.sqrt 3 * ((1 - δ) * a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by linarith)) hsqrt3.le
    have h2 : Real.sqrt 3 * ((1 - δ) * a) = a * Real.sqrt 3 - δ * (a * Real.sqrt 3) := by ring
    have h3 : 0 < δ * (a * Real.sqrt 3) := by positivity
    linarith
  · have hqp : p - q = δ • (p - c) := by
      calc p - ((1 - δ) • p + δ • c) = (1 : ℝ) • p - (1 - δ) • p - δ • c := by
            rw [one_smul, sub_add_eq_sub_sub]
        _ = (1 - (1 - δ)) • p - δ • c := by rw [← sub_smul]
        _ = δ • p - δ • c := by norm_num
        _ = δ • (p - c) := by rw [smul_sub]
    have hnorm_pc : ‖p - c‖ = ‖c - p‖ := norm_sub_rev p c
    rw [dist_eq_norm, show WithLp.toLp 2 ![x, 0] - q = p - q from rfl, hqp, norm_smul,
      Real.norm_of_nonneg hδ_pos.le, hnorm_pc]
    have hδ_le : δ ≤ ε / (2 * (‖c - p‖ + 1)) := min_le_right _ _
    calc δ * ‖c - p‖ ≤ ε / (2 * (‖c - p‖ + 1)) * ‖c - p‖ :=
          mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _)
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (c - p)]

/-- `triangleTorsionPoly a` is infinitely smooth on `ℝ²`. -/
theorem contDiff_triangleTorsionPoly (a : ℝ) : ContDiff ℝ ∞ (triangleTorsionPoly a) := by
  have hfun : triangleTorsionPoly a = fun p : EuclideanSpace ℝ (Fin 2) ↦
      triangleTorsionCoeff a * p 1 * ((p 1 - a * Real.sqrt 3) ^ 2 - 3 * p 0 ^ 2) :=
    funext (triangleTorsionPoly_def a)
  rw [hfun]
  have hp0 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := coord_proj_contDiff 0
  have hp1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := coord_proj_contDiff 1
  exact ((contDiff_const.mul hp1).mul
    (((hp1.sub contDiff_const).pow 2).sub (contDiff_const.mul (hp0.pow 2))))

private lemma hasFDerivAt_triangleTorsionPoly (a : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (triangleTorsionPoly a)
      ((-6 * triangleTorsionCoeff a * q 0 * q 1) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (triangleTorsionCoeff a * (3 * (q 1) ^ 2 - 4 * a * Real.sqrt 3 * q 1 +
          3 * a ^ 2 - 3 * (q 0) ^ 2)) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q := by
  let c : ℝ := triangleTorsionCoeff a
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hf_eq : triangleTorsionPoly a =
      fun y ↦ c * L₁ y * ((L₁ y - a * Real.sqrt 3) ^ 2 - 3 * (L₀ y) ^ 2) := by
    funext y; exact triangleTorsionPoly_def a y
  rw [hf_eq]
  have h0 := L₀.hasFDerivAt (x := q)
  have h1 := L₁.hasFDerivAt (x := q)
  have h2 : HasFDerivAt (fun y ↦ (L₁ y - a * Real.sqrt 3) ^ 2 - 3 * (L₀ y) ^ 2)
      ((2 * (L₁ q - a * Real.sqrt 3)) • L₁ - (6 * L₀ q) • L₀) q := by
    have ha_sub : HasFDerivAt (fun y ↦ (L₁ y - a * Real.sqrt 3) ^ 2)
        ((2 * (L₁ q - a * Real.sqrt 3)) • L₁) q := by
      refine ((h1.sub_const (a * Real.sqrt 3)).pow 2).congr_fderiv ?_
      ext v; simp [smul_eq_mul]
    have hb_sq : HasFDerivAt (fun y ↦ 3 * (L₀ y) ^ 2) ((6 * L₀ q) • L₀) q := by
      refine ((h0.pow 2).const_mul (3 : ℝ)).congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring
    exact ha_sub.sub hb_sq
  refine ((h1.const_mul c).mul h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, L₀, L₁, PiLp.proj_apply]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc c * q 1 * (2 * (q 1 - a * Real.sqrt 3) * v 1 - 6 * q 0 * v 0) +
        ((q 1 - a * Real.sqrt 3) ^ 2 - 3 * q 0 ^ 2) * (c * v 1)
      = -6 * c * q 0 * q 1 * v 0 +
          c * (3 * q 1 ^ 2 - 4 * a * Real.sqrt 3 * q 1 + a ^ 2 * Real.sqrt 3 ^ 2 -
            3 * q 0 ^ 2) * v 1 := by ring
    _ = -6 * c * q 0 * q 1 * v 0 +
          c * (3 * q 1 ^ 2 - 4 * a * Real.sqrt 3 * q 1 + 3 * a ^ 2 -
            3 * q 0 ^ 2) * v 1 := by rw [hsq3]; ring

/-- Constant torsion PDE: `-Δ (triangleTorsionPoly a) p = 4 a (5 / (3 a^5)) √3` everywhere. -/
theorem neg_laplacian_triangleTorsionPoly (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    -Δ (triangleTorsionPoly a) p = 4 * a * triangleTorsionCoeff a * Real.sqrt 3 := by
  let c : ℝ := triangleTorsionCoeff a
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hfd : ∀ q, fderiv ℝ (triangleTorsionPoly a) q =
      (-6 * c * L₀ q * L₁ q) • L₀ +
        (c * (3 * (L₁ q) ^ 2 - 4 * a * Real.sqrt 3 * L₁ q +
          3 * a ^ 2 - 3 * (L₀ q) ^ 2)) • L₁ := fun q ↦
    (hasFDerivAt_triangleTorsionPoly a q).fderiv
  have hd₀ : fderiv ℝ (fun q ↦ fderiv ℝ (triangleTorsionPoly a) q e₀) p e₀ = -6 * c * p 1 := by
    have hfun : (fun q ↦ fderiv ℝ (triangleTorsionPoly a) q e₀) =
        fun q ↦ -6 * c * L₀ q * L₁ q := by
      funext q; rw [hfd q]; simp [e₀, L₀, L₁]
    rw [hfun]
    have hd : HasFDerivAt (fun q ↦ -6 * c * L₀ q * L₁ q)
        ((-6 * c * L₁ p) • L₀ + (-6 * c * L₀ p) • L₁) p := by
      refine (((L₀.hasFDerivAt (x := p)).const_mul (-6 * c)).mul
        (L₁.hasFDerivAt (x := p))).congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring
    rw [hd.fderiv]
    simp [e₀, L₀, L₁]
  have hd₁ : fderiv ℝ (fun q ↦ fderiv ℝ (triangleTorsionPoly a) q e₁) p e₁ =
      c * (6 * p 1 - 4 * a * Real.sqrt 3) := by
    have hfun : (fun q ↦ fderiv ℝ (triangleTorsionPoly a) q e₁) =
        fun q ↦ c * (3 * (L₁ q) ^ 2 - 4 * a * Real.sqrt 3 * L₁ q +
          3 * a ^ 2 - 3 * (L₀ q) ^ 2) := by
      funext q; rw [hfd q]; simp [e₁, L₀, L₁]
    rw [hfun]
    have h0 := L₀.hasFDerivAt (x := p)
    have h1 := L₁.hasFDerivAt (x := p)
    have hd : HasFDerivAt
        (fun q ↦ c * (3 * (L₁ q) ^ 2 - 4 * a * Real.sqrt 3 * L₁ q +
          3 * a ^ 2 - 3 * (L₀ q) ^ 2))
        ((c * (6 * L₁ p - 4 * a * Real.sqrt 3)) • L₁ - (6 * c * L₀ p) • L₀) p := by
      have hall :=
        ((((h1.pow 2).const_mul (3 : ℝ)).sub (h1.const_mul (4 * a * Real.sqrt 3))).add_const
          (3 * a ^ 2) |>.sub ((h0.pow 2).const_mul (3 : ℝ))).const_mul c
      refine hall.congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring
    rw [hd.fderiv]
    simp [e₁, L₀, L₁]
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (triangleTorsionPoly a)) p :=
    ((contDiff_triangleTorsionPoly a).contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero
  have hlap :=
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdiff2
  rw [Fin.sum_univ_two] at hlap
  have hb0 : EuclideanSpace.basisFun (Fin 2) ℝ 0 = e₀ := by ext i; simp [e₀]
  have hb1 : EuclideanSpace.basisFun (Fin 2) ℝ 1 = e₁ := by ext i; simp [e₁]
  rw [hb0, hb1, hd₀, hd₁] at hlap
  rw [hlap]
  dsimp only [c]
  ring

/-- `triangleTorsionPoly a` is strictly positive on `equilateralTriangle a` when `0 < a`. -/
theorem triangleTorsionPoly_pos_of_mem {a : ℝ} (ha : 0 < a) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ equilateralTriangle a) : 0 < triangleTorsionPoly a p := by
  obtain ⟨hp1, hp2⟩ := mem_equilateralTriangle_iff.mp hp
  have hc : 0 < triangleTorsionCoeff a := triangleTorsionCoeff_pos ha
  have hsq : (Real.sqrt 3 * |p 0|) ^ 2 < (a * Real.sqrt 3 - p 1) ^ 2 :=
    sq_lt_sq' (by linarith [show 0 ≤ Real.sqrt 3 * |p 0| by positivity]) hp2
  have hfac : 3 * p 0 ^ 2 < (p 1 - a * Real.sqrt 3) ^ 2 := by
    calc 3 * p 0 ^ 2 = (Real.sqrt 3 * |p 0|) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
      _ < (a * Real.sqrt 3 - p 1) ^ 2 := hsq
      _ = (p 1 - a * Real.sqrt 3) ^ 2 := by ring
  rw [triangleTorsionPoly_def]
  exact mul_pos (mul_pos hc hp1) (sub_pos.mpr hfac)

/-- `triangleTorsionPoly a` vanishes on `frontier (equilateralTriangle a)`. -/
theorem triangleTorsionPoly_eq_zero_of_mem_frontier {a : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier (equilateralTriangle a)) :
    triangleTorsionPoly a p = 0 := by
  obtain ⟨-, -, h0 | h1⟩ := frontier_equilateralTriangle_subset hp
  · simp [triangleTorsionPoly_def, h0]
  · rw [triangleTorsionPoly_def]
    have hsq : (p 1 - a * Real.sqrt 3) ^ 2 - 3 * p 0 ^ 2 = 0 := by
      have := congrArg (· ^ 2) h1
      rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs] at this
      linarith
    simp [hsq]

/-- Volume integral normalization `∫ p in equilateralTriangle a, triangleTorsionPoly a p = 1`
for `0 < a`. -/
theorem integral_triangleTorsionPoly {a : ℝ} (ha : 0 < a) :
    ∫ p in equilateralTriangle a, triangleTorsionPoly a p = 1 := by
  let e₂ : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he₂ : MeasurePreserving e₂ volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have he₂_symm : MeasurePreserving e₂.symm volume volume := he₂.symm
  let c : ℝ := triangleTorsionCoeff a
  let H : ℝ := a * Real.sqrt 3
  let T : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ Real.sqrt 3 * |z.1| < H - z.2}
  let g : ℝ × ℝ → ℝ := fun z ↦ c * z.2 * ((z.2 - H) ^ 2 - 3 * z.1 ^ 2)
  have he₂_symm_apply : ∀ z : ℝ × ℝ,
      e₂.symm z = WithLp.toLp 2 ![z.1, z.2] := fun z ↦ by
    ext i
    fin_cases i <;> simp [e₂]
  have hpre : e₂.symm ⁻¹' equilateralTriangle a = T := by
    ext z
    rw [Set.mem_preimage, he₂_symm_apply, mem_equilateralTriangle_iff]
    simp [T, H]
  have hT_open : IsOpen T :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_const.mul continuous_fst.abs) (continuous_const.sub continuous_snd))
  have hpull : ∫ p in equilateralTriangle a, triangleTorsionPoly a p = ∫ z in T, g z := by
    rw [← he₂_symm.setIntegral_preimage_emb e₂.symm.measurableEmbedding
      (triangleTorsionPoly a) (equilateralTriangle a), hpre]
    refine setIntegral_congr_fun hT_open.measurableSet fun z _ ↦ ?_
    rw [he₂_symm_apply, triangleTorsionPoly_apply]
  have hT_sub : T ⊆ Icc (-a) a ×ˢ Icc 0 H := by
    intro ⟨x, y⟩ ⟨hy, hxy⟩
    have hsqrt3 : 0 < Real.sqrt 3 := by positivity
    have hyH : y ≤ H := by nlinarith [abs_nonneg x]
    have hx_abs : |x| ≤ a := by
      have hmul : Real.sqrt 3 * |x| ≤ Real.sqrt 3 * a := by linarith [H]
      exact le_of_mul_le_mul_left hmul hsqrt3
    exact ⟨abs_le.mp hx_abs, ⟨hy.le, hyH⟩⟩
  have hg_cont : Continuous g := by fun_prop
  have hg_int : Integrable (T.indicator g) :=
    ((hg_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hT_sub).integrable_indicator
      hT_open.measurableSet
  have hfub : ∫ z in T, g z = ∫ y, ∫ x, T.indicator g (x, y) := by
    rw [← integral_indicator hT_open.measurableSet, Measure.volume_eq_prod,
      integral_prod_symm _ hg_int]
  have hinner : ∀ y : ℝ, ∫ x, T.indicator g (x, y) =
      (Ioo 0 H).indicator (fun y ↦ 4 * c * y * ((H - y) / Real.sqrt 3) ^ 3) y := by
    intro y
    by_cases hy : y ∈ Ioo 0 H
    · rw [Set.indicator_of_mem hy]
      let L : ℝ := (H - y) / Real.sqrt 3
      have hsqrt3 : 0 < Real.sqrt 3 := by positivity
      have hL_pos : 0 < L := div_pos (sub_pos.mpr hy.2) hsqrt3
      have hL_mul : L * Real.sqrt 3 = H - y := div_mul_cancel₀ _ hsqrt3.ne'
      have hslice : (fun x ↦ T.indicator g (x, y)) =
          (Ioo (-L) L).indicator (fun x ↦ g (x, y)) := by
        ext x
        have hmem : (x, y) ∈ T ↔ x ∈ Ioo (-L) L := by
          simp only [T, Set.mem_ofPred_eq, Set.mem_Ioo, hy.1, true_and]
          rw [← abs_lt]
          constructor <;> intro h
          · rw [← lt_div_iff₀' hsqrt3] at h; exact h
          · exact (lt_div_iff₀' hsqrt3).mp h
        by_cases hx : x ∈ Ioo (-L) L
        · simp [hmem.mpr hx, hx]
        · simp [mt hmem.mp hx, hx]
      rw [hslice, integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
      have hfun : (fun x ↦ g (x, y)) =
          fun x ↦ 3 * c * y * L ^ 2 - (3 * c * y) * x ^ 2 := by
        funext x
        have hyH : (y - H) ^ 2 = 3 * L ^ 2 := by
          have h1 : y - H = -(Real.sqrt 3 * L) := by rw [mul_comm, hL_mul]; ring
          rw [h1, neg_sq, mul_pow, Real.sq_sqrt (by norm_num)]
        simp only [g]
        rw [hyH]
        ring
      have h_i1 : IntervalIntegrable (fun _ : ℝ ↦ 3 * c * y * L ^ 2) volume (-L) L :=
        intervalIntegrable_const
      have h_i2 : IntervalIntegrable (fun x : ℝ ↦ (3 * c * y) * x ^ 2) volume (-L) L :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      rw [hfun, intervalIntegral.integral_sub h_i1 h_i2]
      rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
      simp only [smul_eq_mul]
      dsimp only [L]
      ring
    · rw [Set.indicator_of_notMem hy]
      have hzero : ∀ x, T.indicator g (x, y) = 0 := fun x ↦ by
        refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
        have h1 : 0 < y := hmem.1
        have h2 : Real.sqrt 3 * |x| < H - y := hmem.2
        have hnonneg : 0 ≤ Real.sqrt 3 * |x| := by positivity
        exact hy ⟨h1, by linarith⟩
      simp [hzero]
  have hH_pos : 0 < H := by positivity
  rw [hpull, hfub]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hH_pos.le]
  have hsub_int : (∫ y in (0 : ℝ)..H, 4 * c * y * ((H - y) / Real.sqrt 3) ^ 3) =
      ∫ t in (0 : ℝ)..H, (4 * c / (Real.sqrt 3 ^ 3)) * (H * t ^ 3 - t ^ 4) := by
    have h1 : (∫ y in (0 : ℝ)..H, 4 * c * y * ((H - y) / Real.sqrt 3) ^ 3) =
        ∫ y in (0 : ℝ)..H, 4 * c * (H - (H - y)) * ((H - y) / Real.sqrt 3) ^ 3 := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      ring
    rw [h1, intervalIntegral.integral_comp_sub_left
      (fun t ↦ 4 * c * (H - t) * (t / Real.sqrt 3) ^ 3) H, sub_self, sub_zero]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have h_int1 : IntervalIntegrable (fun t : ℝ ↦ H * t ^ 3) volume 0 H :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
  have h_int2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 4) volume 0 H :=
    (continuous_pow 4).intervalIntegrable _ _
  rw [hsub_int, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h_int1 h_int2,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5_3 : Real.sqrt 3 ^ 5 = Real.sqrt 3 ^ 3 * 3 := by
    calc Real.sqrt 3 ^ 5 = Real.sqrt 3 ^ 3 * Real.sqrt 3 ^ 2 := by ring
      _ = Real.sqrt 3 ^ 3 * 3 := by rw [hsq3]
  have hc_def : c = 5 / (3 * a ^ 5) := triangleTorsionCoeff_def a
  dsimp only [H]
  norm_num
  have h4_3 : Real.sqrt 3 ^ 4 = Real.sqrt 3 ^ 2 * Real.sqrt 3 ^ 2 := by ring
  rw [mul_pow, mul_pow, h4_3, h5_3, hsq3, hc_def]
  field_simp [ha.ne', hsqrt3]
  rw [hsq3]
  norm_num

/-- Gradient of `triangleTorsionPoly a` along the bottom edge `(x, 0)`. -/
theorem gradient_triangleTorsionPoly_bottom (a x : ℝ) :
    gradient (triangleTorsionPoly a) (WithLp.toLp 2 ![x, 0]) =
      WithLp.toLp 2 ![0, 3 * triangleTorsionCoeff a * (a ^ 2 - x ^ 2)] := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
  let g : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![0, 3 * triangleTorsionCoeff a * (a ^ 2 - x ^ 2)]
  have hf : HasFDerivAt (triangleTorsionPoly a)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g) p := by
    have h0 := hasFDerivAt_triangleTorsionPoly a p
    refine h0.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      g, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.proj_apply]
    ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient

/-- Gradient norm of `triangleTorsionPoly a` along the bottom edge for `0 < a` and `|x| ≤ a`. -/
theorem norm_gradient_triangleTorsionPoly_bottom {a x : ℝ} (ha : 0 < a) (hx : |x| ≤ a) :
    ‖gradient (triangleTorsionPoly a) (WithLp.toLp 2 ![x, 0])‖ =
      3 * triangleTorsionCoeff a * (a ^ 2 - x ^ 2) := by
  rw [gradient_triangleTorsionPoly_bottom]
  have hc : 0 ≤ triangleTorsionCoeff a := (triangleTorsionCoeff_pos ha).le
  have hsq : x ^ 2 ≤ a ^ 2 := by
    have : |x| ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [abs_nonneg x]) hx
    simpa [sq_abs] using this
  have hnonneg : 0 ≤ 3 * triangleTorsionCoeff a * (a ^ 2 - x ^ 2) := by nlinarith
  have hnorm_sq : ‖WithLp.toLp 2 ![0, 3 * triangleTorsionCoeff a * (a ^ 2 - x ^ 2)]‖ ^ 2 =
      (3 * triangleTorsionCoeff a * (a ^ 2 - x ^ 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, zero_add]
    rw [sq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 3 * triangleTorsionCoeff a * (a ^ 2 - x ^ 2)])]

end TriangleAndTorsion

/-! ### Part 3: 1D Concavity Growth Lemma -/

section ConcavityGrowth

private lemma strict_midpoint_convexity_of_deriv2_pos {V : ℝ → ℝ} {x₀ x₁ : ℝ}
    (hx₀₁ : x₀ < x₁) (hcont : ContinuousOn V (Icc x₀ x₁))
    (hderiv : ∀ x ∈ Ioo x₀ x₁, HasDerivAt V (deriv V x) x)
    (hstrict : StrictMonoOn (deriv V) (Ioo x₀ x₁)) :
    V ((x₀ + x₁) / 2) < (V x₀ + V x₁) / 2 := by
  let m : ℝ := (x₀ + x₁) / 2
  have hx₀m : x₀ < m := by dsimp only [m]; linarith
  have hmx₁ : m < x₁ := by dsimp only [m]; linarith
  have hcont1 : ContinuousOn V (Icc x₀ m) := hcont.mono (Icc_subset_Icc_right hmx₁.le)
  have hcont2 : ContinuousOn V (Icc m x₁) := hcont.mono (Icc_subset_Icc_left hx₀m.le)
  have hd1 : ∀ x ∈ Ioo x₀ m, HasDerivAt V (deriv V x) x :=
    fun x hx ↦ hderiv x ⟨hx.1, hx.2.trans hmx₁⟩
  have hd2 : ∀ x ∈ Ioo m x₁, HasDerivAt V (deriv V x) x :=
    fun x hx ↦ hderiv x ⟨hx₀m.trans hx.1, hx.2⟩
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope V (deriv V) hx₀m hcont1 hd1
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope V (deriv V) hmx₁ hcont2 hd2
  have hξ₁_Ioo : ξ₁ ∈ Ioo x₀ x₁ := ⟨hξ₁_mem.1, hξ₁_mem.2.trans hmx₁⟩
  have hξ₂_Ioo : ξ₂ ∈ Ioo x₀ x₁ := ⟨hx₀m.trans hξ₂_mem.1, hξ₂_mem.2⟩
  have hξ₁₂ : ξ₁ < ξ₂ := hξ₁_mem.2.trans hξ₂_mem.1
  have hslope_lt : (V m - V x₀) / (m - x₀) < (V x₁ - V m) / (x₁ - m) := by
    rw [← hξ₁_eq, ← hξ₂_eq]
    exact hstrict hξ₁_Ioo hξ₂_Ioo hξ₁₂
  have hm_half : m - x₀ = x₁ - m := by dsimp only [m]; ring
  have hm_pos : 0 < m - x₀ := sub_pos.mpr hx₀m
  rw [← hm_half, div_lt_div_iff_of_pos_right hm_pos] at hslope_lt
  change V m < (V x₀ + V x₁) / 2
  linarith

/-- For `F` real analytic on `(0, ∞)` with `F' > 0` and `lim_{r → 0⁺} F''(r) / F'(r) ≥ γ > 0`,
there exist `a > 0` and `0 < x₀ < x₁ < a` such that `x ↦ F (3 * triangleTorsionCoeff a *
(a ^ 2 - x ^ 2))` satisfies strict midpoint convexity on `[x₀, x₁]`. -/
theorem exists_triangle_strict_midpoint_convexity {γ : ℝ} (hγ : 0 < γ) {F : ℝ → ℝ}
    (hFa : AnalyticOnNhd ℝ F (Set.Ioi 0)) (hFp : ∀ r > 0, 0 < deriv F r)
    (hlim : ∃ L : EReal, (γ : EReal) ≤ L ∧
      Filter.Tendsto (fun r ↦ ((deriv (deriv F) r / deriv F r : ℝ) : EReal)) (𝓝[>] 0) (𝓝 L)) :
    ∃ a x₀ x₁ : ℝ, 0 < a ∧ 0 < x₀ ∧ x₀ < x₁ ∧ x₁ < a ∧
      F (3 * triangleTorsionCoeff a * (a ^ 2 - ((x₀ + x₁) / 2) ^ 2)) <
        (F (3 * triangleTorsionCoeff a * (a ^ 2 - x₀ ^ 2)) +
          F (3 * triangleTorsionCoeff a * (a ^ 2 - x₁ ^ 2))) / 2 := by
  obtain ⟨L, hγL, htend⟩ := hlim
  have hhalf_lt : ((γ / 2 : ℝ) : EReal) < L :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hγL
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, γ / 2 < deriv (deriv F) r / deriv F r := by
    have hmem : (fun r ↦ ((deriv (deriv F) r / deriv F r : ℝ) : EReal)) ⁻¹'
        Set.Ioi ((γ / 2 : ℝ) : EReal) ∈ 𝓝[>] (0 : ℝ) := htend (Ioi_mem_nhds hhalf_lt)
    filter_upwards [hmem] with r hr
    exact EReal.coe_lt_coe_iff.mp hr
  obtain ⟨δ, hδ, hδ_prop⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hev
  let a : ℝ := min 1 γ
  have ha : 0 < a := lt_min zero_lt_one hγ
  have ha1 : a ≤ 1 := min_le_left 1 γ
  have haγ : a ≤ γ := min_le_right 1 γ
  let c : ℝ := triangleTorsionCoeff a
  have hc : 0 < c := triangleTorsionCoeff_pos ha
  let ε : ℝ := min (a / 4) (δ / (12 * c * a))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  let x₀ : ℝ := a - ε
  let x₁ : ℝ := a - ε / 2
  have hx₀_gt : a / 2 < x₀ := by linarith [min_le_left (a / 4) (δ / (12 * c * a))]
  have hx₀_pos : 0 < x₀ := by linarith
  have hx₀₁ : x₀ < x₁ := by dsimp only [x₀, x₁]; linarith
  have hx₁_lt : x₁ < a := by dsimp only [x₁]; linarith
  let q : ℝ → ℝ := fun x ↦ 3 * c * (a ^ 2 - x ^ 2)
  let V : ℝ → ℝ := fun x ↦ F (q x)
  have hq_mem : ∀ x ∈ Ioo (a / 2) a, q x ∈ Ioi (0 : ℝ) := fun x hx ↦ by
    have hsq : x ^ 2 < a ^ 2 := sq_lt_sq' (by linarith [hx.1]) hx.2
    exact mul_pos (by positivity) (sub_pos.mpr hsq)
  have hq_Ioo : ∀ x ∈ Icc x₀ x₁, q x ∈ Ioo 0 δ := fun x hx ↦ by
    have hx_sub : x ∈ Ioo (a / 2) a := ⟨hx₀_gt.trans_le hx.1, hx.2.trans_lt hx₁_lt⟩
    refine ⟨hq_mem x hx_sub, ?_⟩
    have hax : a - x ≤ δ / (12 * c * a) := by
      have : a - x ≤ ε := by dsimp only [x₀] at hx; linarith [hx.1]
      exact this.trans (min_le_right _ _)
    have hax2 : a + x < 2 * a := by linarith [hx_sub.2]
    have hax_nonneg : 0 ≤ a + x := by linarith [hx_sub.1]
    have hq_eq : q x = 3 * c * (a - x) * (a + x) := by dsimp only [q]; ring
    have hbound : 3 * c * (a - x) * (a + x) ≤ 3 * c * (δ / (12 * c * a)) * (2 * a) := by
      gcongr
    have hsimp : 3 * c * (δ / (12 * c * a)) * (2 * a) = δ / 2 := by
      field_simp [hc.ne', ha.ne']; ring
    linarith
  have hF_cd : ∀ r ∈ Ioi (0 : ℝ), ContDiffAt ℝ 2 F r := fun r hr ↦
    (hFa r hr).contDiffAt.of_le le_top
  have hq_deriv : ∀ x : ℝ, HasDerivAt q (-6 * c * x) x := fun x ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ 3 * c * a ^ 2 - 3 * c * y ^ 2) (0 - 3 * c * (2 * x)) x :=
      (hasDerivAt_const x _).sub (((hasDerivAt_pow 2 x).const_mul (3 * c)).congr_deriv (by ring))
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv (by ring)
    dsimp only [q]; ring
  have hV_deriv : ∀ x ∈ Ioo (a / 2) a, HasDerivAt V (deriv F (q x) * (-6 * c * x)) x :=
    fun x hx ↦ ((hF_cd (q x) (hq_mem x hx)).differentiableAt (by decide)).hasDerivAt.comp x
      (hq_deriv x)
  have hV_deriv2_pos : ∀ x ∈ Icc x₀ x₁, 0 < deriv (deriv V) x := fun x hx ↦ by
    have hx_sub : x ∈ Ioo (a / 2) a := ⟨hx₀_gt.trans_le hx.1, hx.2.trans_lt hx₁_lt⟩
    have hF1 : DifferentiableAt ℝ (deriv F) (q x) :=
      ((hF_cd (q x) (hq_mem x hx_sub)).derivWithin (m := 1) (by decide)).differentiableAt
        one_ne_zero
    let g : ℝ → ℝ := fun y ↦ -6 * c * y * deriv F (q y)
    have hg_eq : deriv V =ᶠ[𝓝 x] g := by
      filter_upwards [isOpen_Ioo.mem_nhds hx_sub] with y hy
      rw [(hV_deriv y hy).deriv]; dsimp only [g]; ring
    have hg_deriv : HasDerivAt g
        (36 * c ^ 2 * x ^ 2 * deriv (deriv F) (q x) - 6 * c * deriv F (q x)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ -6 * c * y) (-6 * c) x := by
        simpa using (hasDerivAt_id x).const_mul (-6 * c)
      have h2 : HasDerivAt (fun y ↦ deriv F (q y)) (deriv (deriv F) (q x) * (-6 * c * x)) x :=
        hF1.hasDerivAt.comp x (hq_deriv x)
      exact (h1.mul h2).congr_deriv (by ring)
    rw [(hg_deriv.congr_of_eventuallyEq hg_eq).deriv]
    have hFp_pos : 0 < deriv F (q x) := hFp (q x) (hq_Ioo x hx).1
    have hF2_gt : γ / 2 * deriv F (q x) < deriv (deriv F) (q x) :=
      (lt_div_iff₀ hFp_pos).mp (hδ_prop (hq_Ioo x hx))
    have hx2_gt : (a / 2) ^ 2 < x ^ 2 := by nlinarith [hx_sub.1]
    have ha3_le : a ^ 3 ≤ γ := by
      calc a ^ 3 = a ^ 2 * a := by ring
        _ ≤ 1 ^ 2 * γ := by gcongr
        _ = γ := by ring
    have hcoeff_gt : 1 < 6 * c * x ^ 2 * (γ / 2) := by
      have hlow : 5 * γ / (4 * a ^ 3) < 6 * c * x ^ 2 * (γ / 2) := by
        have heq : 5 * γ / (4 * a ^ 3) = 6 * c * (a / 2) ^ 2 * (γ / 2) := by
          dsimp only [c]; rw [triangleTorsionCoeff_def]; field_simp [ha.ne']; ring
        rw [heq]; gcongr
      have h1_lt : 1 < 5 * γ / (4 * a ^ 3) := by rw [one_lt_div (by positivity)]; linarith
      linarith
    have h36 : 6 * c * deriv F (q x) < 36 * c ^ 2 * x ^ 2 * (γ / 2 * deriv F (q x)) := by
      have heq : 36 * c ^ 2 * x ^ 2 * (γ / 2 * deriv F (q x)) =
          (6 * c * deriv F (q x)) * (6 * c * x ^ 2 * (γ / 2)) := by ring
      rw [heq]; exact lt_mul_of_one_lt_right (by positivity) hcoeff_gt
    have h36' : 36 * c ^ 2 * x ^ 2 * (γ / 2 * deriv F (q x)) ≤
        36 * c ^ 2 * x ^ 2 * deriv (deriv F) (q x) := by gcongr
    linarith
  have hV_deriv_strictMono : StrictMonoOn (deriv V) (Ioo x₀ x₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo x₀ x₁) ?_ fun x hx ↦ ?_
    · refine ContinuousOn.congr (f := fun y ↦ -6 * c * y * deriv F (q y)) ?_ fun y hy ↦ ?_
      · intro y hy
        have hy_sub : y ∈ Ioo (a / 2) a := ⟨hx₀_gt.trans hy.1, hy.2.trans hx₁_lt⟩
        have hF1 : DifferentiableAt ℝ (deriv F) (q y) :=
          ((hF_cd (q y) (hq_mem y hy_sub)).derivWithin (m := 1) (by decide)).differentiableAt
            one_ne_zero
        exact ((continuousAt_id.const_mul (-6 * c)).mul
          (hF1.continuousAt.comp (hq_deriv y).continuousAt)).continuousWithinAt
      · have hy_sub : y ∈ Ioo (a / 2) a := ⟨hx₀_gt.trans hy.1, hy.2.trans hx₁_lt⟩
        rw [(hV_deriv y hy_sub).deriv]; ring
    · rw [interior_Ioo] at hx
      exact hV_deriv2_pos x (Ioo_subset_Icc_self hx)
  refine ⟨a, x₀, x₁, ha, hx₀_pos, hx₀₁, hx₁_lt, ?_⟩
  exact strict_midpoint_convexity_of_deriv2_pos hx₀₁
    (fun y hy ↦ (hV_deriv y ⟨hx₀_gt.trans_le hy.1,
      hy.2.trans_lt hx₁_lt⟩).continuousAt.continuousWithinAt)
    (fun y hy ↦ by
      have hy_sub : y ∈ Ioo (a / 2) a := ⟨hx₀_gt.trans hy.1, hy.2.trans hx₁_lt⟩
      rw [(hV_deriv y hy_sub).deriv]; exact hV_deriv y hy_sub)
    hV_deriv_strictMono

end ConcavityGrowth

/-! ### Smooth Convex Hinge -/

section SmoothHinge

/-- Smooth convex hinge `∫ s in 0..t, Real.smoothTransition s`, vanishing for `t ≤ 0` and
strictly convex/monotone for `t > 0`. -/
def smoothHinge (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition s

/-- Definitional unfolding of `smoothHinge`. -/
theorem smoothHinge_def (t : ℝ) :
    smoothHinge t = ∫ s in (0 : ℝ)..t, Real.smoothTransition s := by
  rw [smoothHinge]

/-- `smoothHinge` has derivative `Real.smoothTransition t` everywhere. -/
theorem hasDerivAt_smoothHinge (t : ℝ) : HasDerivAt smoothHinge (Real.smoothTransition t) t := by
  have heq : smoothHinge = fun u ↦ ∫ s in (0 : ℝ)..u, Real.smoothTransition s :=
    funext smoothHinge_def
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right
    (Real.smoothTransition.continuous.intervalIntegrable 0 t)
    (Real.smoothTransition.continuous.stronglyMeasurableAtFilter _ _)
    Real.smoothTransition.continuous.continuousAt

/-- Derivative of `smoothHinge`. -/
@[simp, grind =]
theorem deriv_smoothHinge (t : ℝ) : deriv smoothHinge t = Real.smoothTransition t :=
  (hasDerivAt_smoothHinge t).deriv

/-- `smoothHinge` is infinitely smooth on `ℝ`. -/
theorem contDiff_smoothHinge : ContDiff ℝ ∞ smoothHinge := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothHinge t).differentiableAt, ?_⟩
  rw [show deriv smoothHinge = Real.smoothTransition from funext deriv_smoothHinge]
  exact Real.smoothTransition.contDiff

/-- `smoothHinge` is monotone on `ℝ`. -/
theorem monotone_smoothHinge : Monotone smoothHinge :=
  monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_smoothHinge t).differentiableAt) fun t ↦ by
    rw [deriv_smoothHinge]; exact Real.smoothTransition.nonneg t

/-- `smoothHinge` is convex on `ℝ`. -/
theorem convexOn_smoothHinge : ConvexOn ℝ Set.univ smoothHinge :=
  Monotone.convexOn_univ_of_deriv (fun t ↦ (hasDerivAt_smoothHinge t).differentiableAt)
    (by rw [show deriv smoothHinge = Real.smoothTransition from funext deriv_smoothHinge]
        exact Real.smoothTransition.monotone)

/-- `smoothHinge` vanishes on `(-∞, 0]`. -/
theorem smoothHinge_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothHinge t = 0 := by
  rw [smoothHinge_def, intervalIntegral.integral_symm, neg_eq_zero]
  have hzero : ∀ s ∈ Set.uIcc t 0, Real.smoothTransition s = 0 := fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs
    exact Real.smoothTransition.zero_of_nonpos hs.2
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

/-- `smoothHinge` is everywhere nonnegative. -/
theorem smoothHinge_nonneg (t : ℝ) : 0 ≤ smoothHinge t := by
  rcases le_total t 0 with h | h
  · rw [smoothHinge_eq_zero_of_nonpos h]
  · rw [← smoothHinge_eq_zero_of_nonpos le_rfl]
    exact monotone_smoothHinge h

/-- `smoothHinge` is strictly positive on `(0, +∞)`. -/
theorem smoothHinge_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < smoothHinge t := by
  rw [smoothHinge_def]
  exact intervalIntegral.integral_pos ht Real.smoothTransition.continuous.continuousOn
    (fun s _ ↦ Real.smoothTransition.nonneg s)
    ⟨t / 2, ⟨by linarith, by linarith⟩, Real.smoothTransition.pos_of_pos (half_pos ht)⟩

/-- `smoothHinge t = 0 ↔ t ≤ 0`. -/
@[simp, grind =]
theorem smoothHinge_eq_zero_iff (t : ℝ) : smoothHinge t = 0 ↔ t ≤ 0 :=
  ⟨fun h ↦ not_lt.mp fun hpos ↦ (smoothHinge_pos_of_pos hpos).ne' h, smoothHinge_eq_zero_of_nonpos⟩

/-- `smoothHinge` is strictly monotone on `[0, +∞)`. -/
theorem strictMonoOn_smoothHinge : StrictMonoOn smoothHinge (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [smoothHinge_def, smoothHinge_def, ← sub_pos]
  have hsub : (∫ s in (0 : ℝ)..y, Real.smoothTransition s) -
      (∫ s in (0 : ℝ)..x, Real.smoothTransition s) =
      ∫ s in x..y, Real.smoothTransition s :=
    intervalIntegral.integral_interval_sub_left
      (Real.smoothTransition.continuous.intervalIntegrable 0 y)
      (Real.smoothTransition.continuous.intervalIntegrable 0 x)
  rw [hsub]
  have hmid : 0 < (x + y) / 2 := by
    have : (0 : ℝ) ≤ x := hx
    linarith
  exact intervalIntegral.integral_pos hxy Real.smoothTransition.continuous.continuousOn
    (fun s _ ↦ Real.smoothTransition.nonneg s)
    ⟨(x + y) / 2, ⟨by linarith, by linarith⟩, Real.smoothTransition.pos_of_pos hmid⟩

/-- `smoothHinge 1 > 0`. -/
theorem smoothHinge_one_pos : 0 < smoothHinge 1 :=
  smoothHinge_pos_of_pos zero_lt_one

end SmoothHinge

end Papers.arxiv_2210_12281

end
