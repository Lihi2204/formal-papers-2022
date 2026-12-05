module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Lavollée, Konrad Swanepoel, "A Tight
   Bound for the Number of Edges of Matchstick Graphs", arXiv:2209.09800,
   https://arxiv.org/abs/2209.09800, DOI: https://doi.org/10.1007/s00454-023-00530-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Isoperimetric
public import PaperLib.Geometry.Polygon.Regular.Basic
public import Papers.arxiv_2209_09800.Defs

import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Polygonal and Hexagon-Constrained Isoperimetric Inequalities

Complete formalization of Lemma 1 and Lemma 2
from Jérémy Lavollée and Konrad Swanepoel, *A Tight Bound for the Number of Edges of Matchstick
Graphs* (`arXiv:2209.09800`, `main.tex`), proved under standard
Lean axioms:

* **Strict planar polygonal isoperimetric inequality (`four_mul_pi_mul_area_lt_perimeter_sq`)**:
  for every nonempty simple planar polygon $P$ of perimeter $b$ and Jordan enclosed Lebesgue area
  $A$, $4\pi A < b^2$.
* **Hexagon-side parallelism and unconstrained perimeter (`IsParallelToHexagonSide`,
  `nonHexagonPerimeter`)**: predicates and total length $b_*(P)$ of the edges of $P$ not parallel
  to any side of a fixed regular hexagon $H$.
* **$120^\circ$ cosine-rule triangle inequality (`add_le_two_div_sqrt_three_mul_of_cos_angle`)**:
  when $c \ge 0$ satisfies $c^2 = a^2 + b^2 + ab$, $a + b \le \frac{2}{\sqrt{3}}\, c$.
* **Hexagon-constrained isoperimetric inequality (`eight_sqrt_three_mul_area_le`)**:
  for every nonempty simple planar polygon $P$, every regular hexagon $H$, and every bound
  $b_* \ge b_*(P)$,
  \[
    8\sqrt{3}\, A \le \Bigl(b + \Bigl(\frac{2}{\sqrt{3}} - 1\Bigr) b_*\Bigr)^2,
  \]
  together with concrete non-vacuity evaluation on `Polygon.unitSquarePolygon` against the
  standard regular hexagon `Polygon.regular 6 0 1 0` where $b = 4$, $b_* = 2$, and $A = 1$.

## Main declarations

* `Papers.arxiv_2209_09800.four_mul_pi_mul_area_lt_perimeter_sq`
* `Papers.arxiv_2209_09800.IsParallelToHexagonSide`,
  `Papers.arxiv_2209_09800.isParallelToHexagonSide_def`,
  `Papers.arxiv_2209_09800.isParallelToHexagonSide_iff`
* `Papers.arxiv_2209_09800.nonHexagonPerimeter`,
  `Papers.arxiv_2209_09800.nonHexagonPerimeter_def`,
  `Papers.arxiv_2209_09800.nonHexagonPerimeter_nonneg`,
  `Papers.arxiv_2209_09800.nonHexagonPerimeter_le_perimeter`
* `Papers.arxiv_2209_09800.add_le_two_div_sqrt_three_mul_of_cos_angle`
* `Papers.arxiv_2209_09800.eight_sqrt_three_mul_area_le`
* `Papers.arxiv_2209_09800.nonHexagonPerimeter_regular_six_unitSquarePolygon`,
  `Papers.arxiv_2209_09800.eight_sqrt_three_mul_area_le_unitSquarePolygon`

## Source correspondence

Citing `main.tex` (`arXiv:2209.09800`):
* Lemma `\label{isoperimetric0}` (`main.tex:69-71`): `four_mul_pi_mul_area_lt_perimeter_sq`.
* Lemma `\label{isoperimetric}` & Section 4 (`main.tex:77-80, 532-649`):
  `IsParallelToHexagonSide`, `nonHexagonPerimeter`,
  `add_le_two_div_sqrt_three_mul_of_cos_angle` (`main.tex:623-630`),
  `eight_sqrt_three_mul_area_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09800

open EuclideanGeometry MeasureTheory Set
open scoped RealInnerProductSpace

/-! ### 1. Strict Polygonal Isoperimetric Inequality and Hexagon-Constrained Perimeter -/

/-- Strict planar polygonal isoperimetric inequality: every nonempty simple planar polygon `P` of
perimeter `b = P.perimeter` and Jordan enclosed Lebesgue area `A = volume.real P.enclosedRegion`
satisfies `4 * π * A < b ^ 2`. -/
theorem four_mul_pi_mul_area_lt_perimeter_sq {n : ℕ} [NeZero n]
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hP : P.IsSimple ℝ) :
    4 * Real.pi * volume.real P.enclosedRegion < P.perimeter ^ 2 := by
  exact hP.four_mul_pi_mul_measureReal_enclosedRegion_lt_perimeter_sq

/-- A planar vector `v` is parallel to a side of the `6`-gon `H` if `v = c • H.edgeVec j` for some
edge index `j : Fin 6` and scalar `c : ℝ`. -/
def IsParallelToHexagonSide (H : Polygon (EuclideanSpace ℝ (Fin 2)) 6)
    (v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ j : Fin 6, ∃ c : ℝ, v = c • H.edgeVec j

/-- Definitional expansion of `IsParallelToHexagonSide`. -/
theorem isParallelToHexagonSide_def (H : Polygon (EuclideanSpace ℝ (Fin 2)) 6)
    (v : EuclideanSpace ℝ (Fin 2)) :
    IsParallelToHexagonSide H v = (∃ j : Fin 6, ∃ c : ℝ, v = c • H.edgeVec j) := by rfl

@[simp, grind =]
theorem isParallelToHexagonSide_iff {H : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    {v : EuclideanSpace ℝ (Fin 2)} :
    IsParallelToHexagonSide H v ↔ ∃ j : Fin 6, ∃ c : ℝ, v = c • H.edgeVec j := by rfl

/-- Total length `b_*(P)` of the edges of `P` whose direction vector `P.edgeVec i` is not parallel
to any side of `H`. -/
noncomputable def nonHexagonPerimeter (H : Polygon (EuclideanSpace ℝ (Fin 2)) 6)
    {n : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 2)) n) : ℝ :=
  let _ := Classical.propDecidable
  ∑ i : Fin n, if IsParallelToHexagonSide H (P.edgeVec i) then 0 else P.edgeLength i

/-- Definitional expansion of `nonHexagonPerimeter`. -/
theorem nonHexagonPerimeter_def (H : Polygon (EuclideanSpace ℝ (Fin 2)) 6)
    {n : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    nonHexagonPerimeter H P =
      let _ := Classical.propDecidable
      ∑ i : Fin n, if IsParallelToHexagonSide H (P.edgeVec i) then 0 else P.edgeLength i := by
  rfl

/-- The unconstrained perimeter `nonHexagonPerimeter H P` is always nonnegative. -/
theorem nonHexagonPerimeter_nonneg (H : Polygon (EuclideanSpace ℝ (Fin 2)) 6)
    {n : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    0 ≤ nonHexagonPerimeter H P := by
  classical
  rw [nonHexagonPerimeter_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact P.edgeLength_nonneg i

/-- The unconstrained perimeter `nonHexagonPerimeter H P` never exceeds `P.perimeter`. -/
theorem nonHexagonPerimeter_le_perimeter (H : Polygon (EuclideanSpace ℝ (Fin 2)) 6)
    {n : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    nonHexagonPerimeter H P ≤ P.perimeter := by
  classical
  rw [nonHexagonPerimeter_def, P.perimeter_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs
  · exact P.edgeLength_nonneg i
  · exact le_rfl

/-- **$120^\circ$ cosine-rule triangle bound**: if `0 ≤ c` and `c ^ 2 = a ^ 2 + b ^ 2 + a * b`
(matching `c ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * cos 120°`), then `a + b ≤ (2 / √3) * c`. -/
theorem add_le_two_div_sqrt_three_mul_of_cos_angle {a b c : ℝ}
    (hc : 0 ≤ c) (hcos : c ^ 2 = a ^ 2 + b ^ 2 + a * b) :
    a + b ≤ (2 / Real.sqrt 3) * c := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : (Real.sqrt 3 * (a + b)) ^ 2 ≤ (2 * c) ^ 2 := by
    calc
      (Real.sqrt 3 * (a + b)) ^ 2 = 3 * (a + b) ^ 2 := by rw [mul_pow, hs3_sq]
      _ ≤ 3 * (a + b) ^ 2 + (a - b) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = 4 * (a ^ 2 + b ^ 2 + a * b) := by ring
      _ = (2 * c) ^ 2 := by rw [← hcos]; ring
  have hmul : Real.sqrt 3 * (a + b) ≤ 2 * c :=
    (abs_le_of_sq_le_sq' hsq (by positivity)).2
  rw [div_mul_eq_mul_div, le_div_iff₀ hs3_pos]
  linarith

/-! ### 2. Standard Hexagon Normals, Edge Projections, and Circumscribed Hexagon Geometry -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin6_cases (k : Fin 6) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k <;> simp

private noncomputable def stdHex : Polygon (EuclideanSpace ℝ (Fin 2)) 6 :=
  Polygon.regular 6 0 1 0

private noncomputable def stdHexNormal : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[Real.sqrt 3 / 2, -1 / 2]
  | 1 => !₂[Real.sqrt 3 / 2, 1 / 2]
  | 2 => !₂[0, 1]
  | 3 => !₂[-Real.sqrt 3 / 2, 1 / 2]
  | 4 => !₂[-Real.sqrt 3 / 2, -1 / 2]
  | 5 => !₂[0, -1]

private lemma inner_vec2 (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪(!₂[a, b] : EuclideanSpace ℝ (Fin 2)), v⟫ = a * v 0 + b * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma inner_stdHexNormal (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪stdHexNormal 0, v⟫ = Real.sqrt 3 / 2 * v 0 - 1 / 2 * v 1 ∧
      ⟪stdHexNormal 1, v⟫ = Real.sqrt 3 / 2 * v 0 + 1 / 2 * v 1 ∧
      ⟪stdHexNormal 2, v⟫ = v 1 ∧
      ⟪stdHexNormal 3, v⟫ = -(Real.sqrt 3 / 2) * v 0 + 1 / 2 * v 1 ∧
      ⟪stdHexNormal 4, v⟫ = -(Real.sqrt 3 / 2) * v 0 - 1 / 2 * v 1 ∧
      ⟪stdHexNormal 5, v⟫ = -v 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp [stdHexNormal]; rw [inner_vec2]) <;> ring

private lemma stdHexNormal_opp (k : Fin 6) : stdHexNormal (k + 3) = -stdHexNormal k := by
  fin_cases k <;>
    · ext j
      fin_cases j <;> simp [stdHexNormal] <;> ring

private lemma stdHexNormal_adj (k : Fin 6) :
    stdHexNormal (k - 1) + stdHexNormal (k + 1) = stdHexNormal k := by
  rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show ((0 : Fin 6) - 1) = 5 by decide, show ((0 : Fin 6) + 1) = 1 by decide]
    ext j; fin_cases j
    · simp [stdHexNormal]
    · simp [stdHexNormal]; ring
  · rw [show ((1 : Fin 6) - 1) = 0 by decide, show ((1 : Fin 6) + 1) = 2 by decide]
    ext j; fin_cases j
    · simp [stdHexNormal]
    · simp [stdHexNormal]; ring
  · rw [show ((2 : Fin 6) - 1) = 1 by decide, show ((2 : Fin 6) + 1) = 3 by decide]
    ext j; fin_cases j <;> · simp [stdHexNormal]; ring
  · rw [show ((3 : Fin 6) - 1) = 2 by decide, show ((3 : Fin 6) + 1) = 4 by decide]
    ext j; fin_cases j
    · simp [stdHexNormal]
    · simp [stdHexNormal]; ring
  · rw [show ((4 : Fin 6) - 1) = 3 by decide, show ((4 : Fin 6) + 1) = 5 by decide]
    ext j; fin_cases j
    · simp [stdHexNormal]
    · simp [stdHexNormal]; ring
  · rw [show ((5 : Fin 6) - 1) = 4 by decide, show ((5 : Fin 6) + 1) = 0 by decide]
    ext j; fin_cases j
    · simp [stdHexNormal]; ring
    · simp [stdHexNormal]

private lemma stdHex_apply_explicit :
    stdHex 0 = !₂[1, 0] ∧
      stdHex 1 = !₂[1 / 2, Real.sqrt 3 / 2] ∧
      stdHex 2 = !₂[-1 / 2, Real.sqrt 3 / 2] ∧
      stdHex 3 = !₂[-1, 0] ∧
      stdHex 4 = !₂[-1 / 2, -Real.sqrt 3 / 2] ∧
      stdHex 5 = !₂[1 / 2, -Real.sqrt 3 / 2] := by
  have h1 : (0 : ℝ) + 2 * Real.pi * ((1 : Fin 6) : ℕ) / (6 : ℕ) = Real.pi / 3 := by
    norm_num; ring
  have h2 : (0 : ℝ) + 2 * Real.pi * ((2 : Fin 6) : ℕ) / (6 : ℕ) = Real.pi - Real.pi / 3 := by
    norm_num; ring
  have h3 : (0 : ℝ) + 2 * Real.pi * ((3 : Fin 6) : ℕ) / (6 : ℕ) = Real.pi := by
    norm_num; ring
  have h4 : (0 : ℝ) + 2 * Real.pi * ((4 : Fin 6) : ℕ) / (6 : ℕ) = Real.pi / 3 + Real.pi := by
    norm_num; ring
  have h5 : (0 : ℝ) + 2 * Real.pi * ((5 : Fin 6) : ℕ) / (6 : ℕ) =
      2 * Real.pi - Real.pi / 3 := by
    norm_num; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; fin_cases j <;> simp [stdHex]
  · ext j; fin_cases j <;>
      · dsimp [stdHex]; rw [Polygon.regular_apply, h1]; simp
  · ext j; fin_cases j
    · dsimp [stdHex]; rw [Polygon.regular_apply, h2]; simp; ring
    · dsimp [stdHex]; rw [Polygon.regular_apply, h2]; simp
  · ext j; fin_cases j <;>
      · dsimp [stdHex]; rw [Polygon.regular_apply, h3]; simp
  · ext j; fin_cases j <;>
      · dsimp [stdHex]; rw [Polygon.regular_apply, h4]; simp; ring
  · ext j; fin_cases j
    · dsimp [stdHex]; rw [Polygon.regular_apply, h5]; simp
    · dsimp [stdHex]; rw [Polygon.regular_apply, h5]; simp; ring

private lemma stdHex_edgeVec_explicit :
    stdHex.edgeVec 0 = !₂[-1 / 2, Real.sqrt 3 / 2] ∧
      stdHex.edgeVec 1 = !₂[-1, 0] ∧
      stdHex.edgeVec 2 = !₂[-1 / 2, -Real.sqrt 3 / 2] ∧
      stdHex.edgeVec 3 = !₂[1 / 2, -Real.sqrt 3 / 2] ∧
      stdHex.edgeVec 4 = !₂[1, 0] ∧
      stdHex.edgeVec 5 = !₂[1 / 2, Real.sqrt 3 / 2] := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := stdHex_apply_explicit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Polygon.edgeVec_def, show finRotate 6 0 = 1 by decide, h0, h1]
    ext i; fin_cases i <;> simp; ring
  · rw [Polygon.edgeVec_def, show finRotate 6 1 = 2 by decide, h1, h2]
    ext i; fin_cases i <;> simp; ring
  · rw [Polygon.edgeVec_def, show finRotate 6 2 = 3 by decide, h2, h3]
    ext i; fin_cases i <;> simp <;> ring
  · rw [Polygon.edgeVec_def, show finRotate 6 3 = 4 by decide, h3, h4]
    ext i; fin_cases i <;> simp; ring
  · rw [Polygon.edgeVec_def, show finRotate 6 4 = 5 by decide, h4, h5]
    ext i; fin_cases i <;> simp; ring
  · rw [Polygon.edgeVec_def, show finRotate 6 5 = 0 by decide, h5, h0]
    ext i; fin_cases i <;> simp <;> ring

private lemma inner_stdHexNormal_eq_zero_of_isParallel {v : EuclideanSpace ℝ (Fin 2)}
    (hv : IsParallelToHexagonSide stdHex v) :
    ⟪stdHexNormal 0, v⟫ = 0 ∨ ⟪stdHexNormal 1, v⟫ = 0 ∨ ⟪stdHexNormal 2, v⟫ = 0 := by
  obtain ⟨he0, he1, he2, he3, he4, he5⟩ := stdHex_edgeVec_explicit
  obtain ⟨j, c, rfl⟩ := hv
  rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · right; left; rw [he0, real_inner_smul_right, (inner_stdHexNormal _).2.1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · right; right; rw [he1, real_inner_smul_right, (inner_stdHexNormal _).2.2.1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  · left; rw [he2, real_inner_smul_right, (inner_stdHexNormal _).1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · right; left; rw [he3, real_inner_smul_right, (inner_stdHexNormal _).2.1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · right; right; rw [he4, real_inner_smul_right, (inner_stdHexNormal _).2.2.1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  · left; rw [he5, real_inner_smul_right, (inner_stdHexNormal _).1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma sum_abs_inner_stdHexNormal_le_two_mul_norm (v : EuclideanSpace ℝ (Fin 2)) :
    |⟪stdHexNormal 0, v⟫| + |⟪stdHexNormal 1, v⟫| + |⟪stdHexNormal 2, v⟫| ≤ 2 * ‖v‖ := by
  have hsign (x : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |x| = s * x := by
    rcases le_or_gt 0 x with hx | hx
    · exact ⟨1, Or.inl rfl, by simp [abs_of_nonneg hx]⟩
    · exact ⟨-1, Or.inr rfl, by simp [abs_of_neg hx]⟩
  obtain ⟨s₀, hs₀, h0⟩ := hsign ⟪stdHexNormal 0, v⟫
  obtain ⟨s₁, hs₁, h1⟩ := hsign ⟪stdHexNormal 1, v⟫
  obtain ⟨s₂, hs₂, h2⟩ := hsign ⟪stdHexNormal 2, v⟫
  let w : EuclideanSpace ℝ (Fin 2) :=
    s₀ • stdHexNormal 0 + s₁ • stdHexNormal 1 + s₂ • stdHexNormal 2
  have hsum : |⟪stdHexNormal 0, v⟫| + |⟪stdHexNormal 1, v⟫| + |⟪stdHexNormal 2, v⟫| = ⟪w, v⟫ := by
    rw [h0, h1, h2]
    simp [w, inner_add_left, real_inner_smul_left]
  have hw_sq : ‖w‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hw0 : w 0 = s₀ * (Real.sqrt 3 / 2) + s₁ * (Real.sqrt 3 / 2) := by
      simp [w, stdHexNormal]
    have hw1 : w 1 = s₀ * (-1 / 2) + s₁ * (1 / 2) + s₂ := by
      simp [w, stdHexNormal]
    simp only [Real.norm_eq_abs, sq_abs, hw0, hw1]
    rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
      nlinarith [hs3]
  have hw_le : ‖w‖ ≤ 2 := by nlinarith [norm_nonneg w]
  calc
    |⟪stdHexNormal 0, v⟫| + |⟪stdHexNormal 1, v⟫| + |⟪stdHexNormal 2, v⟫| = ⟪w, v⟫ := hsum
    _ ≤ ‖w‖ * ‖v‖ := real_inner_le_norm w v
    _ ≤ 2 * ‖v‖ := mul_le_mul_of_nonneg_right hw_le (norm_nonneg v)

private lemma sum_abs_inner_stdHexNormal_le_sqrt_three_of_isParallel
    {v : EuclideanSpace ℝ (Fin 2)} (hv : IsParallelToHexagonSide stdHex v) :
    |⟪stdHexNormal 0, v⟫| + |⟪stdHexNormal 1, v⟫| + |⟪stdHexNormal 2, v⟫| ≤
      Real.sqrt 3 * ‖v‖ := by
  have hs3_pos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  obtain ⟨h0_eq, h1_eq, h2_eq, -, -, -⟩ := inner_stdHexNormal v
  rcases inner_stdHexNormal_eq_zero_of_isParallel hv with h0 | h1 | h2
  · have hv1 : v 1 = Real.sqrt 3 * v 0 := by linarith [h0, h0_eq]
    have hnorm : ‖v‖ = 2 * |v 0| := by
      have hsq : ‖v‖ ^ 2 = (2 * |v 0|) ^ 2 := by
        rw [hnorm_sq, hv1, mul_pow, mul_pow, sq_abs]
        nlinarith [hs3_sq]
      nlinarith [norm_nonneg v, abs_nonneg (v 0)]
    rw [h0, abs_zero, zero_add, h1_eq, h2_eq, hv1, hnorm,
      show Real.sqrt 3 / 2 * v 0 + 1 / 2 * (Real.sqrt 3 * v 0) = Real.sqrt 3 * v 0 by ring,
      abs_mul, abs_of_nonneg hs3_pos]
    linarith
  · have hv1 : v 1 = -(Real.sqrt 3 * v 0) := by linarith [h1, h1_eq]
    have hnorm : ‖v‖ = 2 * |v 0| := by
      have hsq : ‖v‖ ^ 2 = (2 * |v 0|) ^ 2 := by
        rw [hnorm_sq, hv1, neg_sq, mul_pow, mul_pow, sq_abs]
        nlinarith [hs3_sq]
      nlinarith [norm_nonneg v, abs_nonneg (v 0)]
    rw [h1, abs_zero, add_zero, h0_eq, h2_eq, hv1, hnorm,
      show Real.sqrt 3 / 2 * v 0 - 1 / 2 * -(Real.sqrt 3 * v 0) = Real.sqrt 3 * v 0 by ring,
      abs_neg, abs_mul, abs_of_nonneg hs3_pos]
    linarith
  · have hv1 : v 1 = 0 := by linarith [h2, h2_eq]
    have hnorm : ‖v‖ = |v 0| := by
      have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by rw [hnorm_sq, hv1, sq_abs]; ring
      nlinarith [norm_nonneg v, abs_nonneg (v 0)]
    rw [h2, abs_zero, add_zero, h0_eq, h1_eq, hv1, hnorm]
    simp only [mul_zero, sub_zero, add_zero, abs_mul, abs_div, abs_of_nonneg hs3_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

/-! ### 3. Circumscribed Hexagon Vertices, Four-Triangle Fan Cover, and Lebesgue Area -/

private noncomputable def hexCorner (M : Fin 6 → ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[(M 0 + M 1) / Real.sqrt 3, M 1 - M 0]
  | 1 => !₂[(2 * M 1 - M 2) / Real.sqrt 3, M 2]
  | 2 => !₂[(M 2 - 2 * M 3) / Real.sqrt 3, M 2]
  | 3 => !₂[-(M 3 + M 4) / Real.sqrt 3, M 3 - M 4]
  | 4 => !₂[(M 5 - 2 * M 4) / Real.sqrt 3, -M 5]
  | 5 => !₂[(2 * M 0 - M 5) / Real.sqrt 3, -M 5]

private lemma exists_segment_weights_of_le {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    ∃ w₀ w₁ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ w₀ + w₁ = 1 ∧ w₀ * a + w₁ * b = t := by
  rcases eq_or_lt_of_le (hat.trans htb) with rfl | hlt
  · refine ⟨1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
    linarith
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    refine ⟨(b - t) / (b - a), (t - a) / (b - a),
      div_nonneg (sub_nonneg.mpr htb) hpos.le,
      div_nonneg (sub_nonneg.mpr hat) hpos.le, ?_, ?_⟩
    · field_simp [hpos.ne']; ring
    · field_simp [hpos.ne']; ring

private lemma mem_convexHull_triple_of_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p₀ p₁ p₂ q x : E} {s w₀ w₁ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw : w₀ + w₁ = 1)
    (hq : q = w₀ • p₁ + w₁ • p₂) (hx : x = (1 - s) • p₀ + s • q) :
    x ∈ convexHull ℝ ({p₀, p₁, p₂} : Set E) := by
  have hp₀ : p₀ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set E) := subset_convexHull ℝ _ (by simp)
  have hp₁ : p₁ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set E) := subset_convexHull ℝ _ (by simp)
  have hp₂ : p₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set E) := subset_convexHull ℝ _ (by simp)
  have hq_mem : q ∈ convexHull ℝ ({p₀, p₁, p₂} : Set E) := by
    rw [hq]
    exact (convex_convexHull ℝ _) hp₁ hp₂ hw₀ hw₁ hw
  rw [hx]
  exact (convex_convexHull ℝ _) hp₀ hq_mem (sub_nonneg.mpr hs1) hs0 (by ring)

private lemma inner_stdHexNormal_hexCorner_zero (M : Fin 6 → ℝ) :
    ⟪stdHexNormal 0, hexCorner M 0⟫ = M 0 ∧
      ⟪stdHexNormal 1, hexCorner M 0⟫ = M 1 ∧
      ⟪stdHexNormal 2, hexCorner M 0⟫ = M 1 - M 0 ∧
      ⟪stdHexNormal 3, hexCorner M 0⟫ = -M 0 ∧
      ⟪stdHexNormal 4, hexCorner M 0⟫ = -M 1 ∧
      ⟪stdHexNormal 5, hexCorner M 0⟫ = M 0 - M 1 := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := inner_stdHexNormal (hexCorner M 0)
  have hc0 : hexCorner M 0 0 = (M 0 + M 1) / Real.sqrt 3 := by simp [hexCorner]
  have hc1 : hexCorner M 0 1 = M 1 - M 0 := by simp [hexCorner]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, hc0, hc1]; field_simp [hs3]; ring
  · rw [h1, hc0, hc1]; field_simp [hs3]; ring
  · rw [h2, hc1]
  · rw [h3, hc0, hc1]; field_simp [hs3]; ring
  · rw [h4, hc0, hc1]; field_simp [hs3]; ring
  · rw [h5, hc1]; ring

private lemma mem_hex_face2 (M : Fin 6 → ℝ) (q : EuclideanSpace ℝ (Fin 2))
    (hq_eq : ⟪stdHexNormal 2, q⟫ = M 2)
    (hq1_le : ⟪stdHexNormal 1, q⟫ ≤ M 1) (hq3_le : ⟪stdHexNormal 3, q⟫ ≤ M 3) :
    ∃ w₀ w₁ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ w₀ + w₁ = 1 ∧
      q = w₀ • hexCorner M 2 + w₁ • hexCorner M 1 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨-, hq_n1, hq_n2, hq_n3, -, -⟩ := inner_stdHexNormal q
  have hq1 : q 1 = M 2 := by linarith
  have hq0_upper : q 0 ≤ (2 * M 1 - M 2) / Real.sqrt 3 := by
    rw [le_div_iff₀ hs3_pos]; linarith
  have hq0_lower : (M 2 - 2 * M 3) / Real.sqrt 3 ≤ q 0 := by
    rw [div_le_iff₀ hs3_pos]; linarith
  obtain ⟨w₀, w₁, hw₀, hw₁, hw, hx⟩ := exists_segment_weights_of_le hq0_lower hq0_upper
  refine ⟨w₀, w₁, hw₀, hw₁, hw, ?_⟩
  ext i; rcases fin2_cases i with rfl | rfl
  · simp [hexCorner, ← hx]
  · simp [hexCorner, hq1]; linear_combination M 2 * hw.symm

private lemma mem_hex_face3 (M : Fin 6 → ℝ) (q : EuclideanSpace ℝ (Fin 2))
    (hq_eq : ⟪stdHexNormal 3, q⟫ = M 3)
    (hq2_le : ⟪stdHexNormal 2, q⟫ ≤ M 2) (hq4_le : ⟪stdHexNormal 4, q⟫ ≤ M 4) :
    ∃ w₀ w₁ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ w₀ + w₁ = 1 ∧
      q = w₀ • hexCorner M 3 + w₁ • hexCorner M 2 := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  obtain ⟨-, -, hq_n2, hq_n3, hq_n4, -⟩ := inner_stdHexNormal q
  have hq_line : -(Real.sqrt 3 / 2) * q 0 + 1 / 2 * q 1 = M 3 := by linarith
  have hq0_eq : q 0 = (q 1 - 2 * M 3) / Real.sqrt 3 := by
    rw [eq_div_iff hs3]; linarith
  have hq1_upper : q 1 ≤ M 2 := by linarith
  have hq1_lower : M 3 - M 4 ≤ q 1 := by linarith
  obtain ⟨w₀, w₁, hw₀, hw₁, hw, hy⟩ := exists_segment_weights_of_le hq1_lower hq1_upper
  refine ⟨w₀, w₁, hw₀, hw₁, hw, ?_⟩
  ext i; rcases fin2_cases i with rfl | rfl
  · have hc3 : hexCorner M 3 0 = -(M 3 + M 4) / Real.sqrt 3 := by simp [hexCorner]
    have hc2 : hexCorner M 2 0 = (M 2 - 2 * M 3) / Real.sqrt 3 := by simp [hexCorner]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc3, hc2, hq0_eq, ← hy]
    field_simp [hs3]
    linear_combination (-2 * M 3) * hw.symm
  · simp [hexCorner, ← hy]

private lemma mem_hex_face4 (M : Fin 6 → ℝ) (q : EuclideanSpace ℝ (Fin 2))
    (hq_eq : ⟪stdHexNormal 4, q⟫ = M 4)
    (hq3_le : ⟪stdHexNormal 3, q⟫ ≤ M 3) (hq5_le : ⟪stdHexNormal 5, q⟫ ≤ M 5) :
    ∃ w₀ w₁ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ w₀ + w₁ = 1 ∧
      q = w₀ • hexCorner M 4 + w₁ • hexCorner M 3 := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  obtain ⟨-, -, -, hq_n3, hq_n4, hq_n5⟩ := inner_stdHexNormal q
  have hq_line : -(Real.sqrt 3 / 2) * q 0 - 1 / 2 * q 1 = M 4 := by linarith
  have hq0_eq : q 0 = (-q 1 - 2 * M 4) / Real.sqrt 3 := by
    rw [eq_div_iff hs3]; linarith
  have hq1_upper : q 1 ≤ M 3 - M 4 := by linarith
  have hq1_lower : -M 5 ≤ q 1 := by linarith
  obtain ⟨w₀, w₁, hw₀, hw₁, hw, hy⟩ := exists_segment_weights_of_le hq1_lower hq1_upper
  refine ⟨w₀, w₁, hw₀, hw₁, hw, ?_⟩
  ext i; rcases fin2_cases i with rfl | rfl
  · have hc4 : hexCorner M 4 0 = (M 5 - 2 * M 4) / Real.sqrt 3 := by simp [hexCorner]
    have hc3 : hexCorner M 3 0 = -(M 3 + M 4) / Real.sqrt 3 := by simp [hexCorner]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc4, hc3, hq0_eq, ← hy]
    field_simp [hs3]
    linear_combination (-2 * M 4) * hw.symm
  · simp [hexCorner, ← hy]

private lemma mem_hex_face5 (M : Fin 6 → ℝ) (q : EuclideanSpace ℝ (Fin 2))
    (hq_eq : ⟪stdHexNormal 5, q⟫ = M 5)
    (hq4_le : ⟪stdHexNormal 4, q⟫ ≤ M 4) (hq0_le : ⟪stdHexNormal 0, q⟫ ≤ M 0) :
    ∃ w₀ w₁ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ w₀ + w₁ = 1 ∧
      q = w₀ • hexCorner M 4 + w₁ • hexCorner M 5 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hq_n0, -, -, -, hq_n4, hq_n5⟩ := inner_stdHexNormal q
  have hq1 : q 1 = -M 5 := by linarith
  have hq0_lower : (M 5 - 2 * M 4) / Real.sqrt 3 ≤ q 0 := by
    rw [div_le_iff₀ hs3_pos]; linarith
  have hq0_upper : q 0 ≤ (2 * M 0 - M 5) / Real.sqrt 3 := by
    rw [le_div_iff₀ hs3_pos]; linarith
  obtain ⟨w₀, w₁, hw₀, hw₁, hw, hx⟩ := exists_segment_weights_of_le hq0_lower hq0_upper
  refine ⟨w₀, w₁, hw₀, hw₁, hw, ?_⟩
  ext i; rcases fin2_cases i with rfl | rfl
  · simp [hexCorner, ← hx]
  · simp [hexCorner, hq1]; linear_combination (-M 5) * hw.symm

private lemma circumscribed_hexagon_subset_union_triangles (M : Fin 6 → ℝ)
    (hM0 : M 0 ≤ M 5 + M 1) (hM1 : M 1 ≤ M 0 + M 2)
    (hMo0 : 0 ≤ M 0 + M 3) (hMo1 : 0 ≤ M 1 + M 4) :
    {y : EuclideanSpace ℝ (Fin 2) | ∀ k : Fin 6, ⟪stdHexNormal k, y⟫ ≤ M k} ⊆
      ⋃ k ∈ ({1, 2, 3, 4} : Finset (Fin 6)),
        convexHull ℝ ({hexCorner M 0, hexCorner M k, hexCorner M (k + 1)} : Set _) := by
  intro p hp
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
  obtain ⟨hr0_0, hr0_1, hr0_2, hr0_3, hr0_4, hr0_5⟩ := inner_stdHexNormal_hexCorner_zero M
  by_cases hp0 : p = hexCorner M 0
  · rw [hp0]
    refine mem_biUnion (Finset.mem_insert_self 1 _) ?_
    exact subset_convexHull ℝ _ (by simp)
  let d : EuclideanSpace ℝ (Fin 2) := p - hexCorner M 0
  obtain ⟨hd_0, hd_1, -, -, -, -⟩ := inner_stdHexNormal d
  have hd0 : ⟪stdHexNormal 0, d⟫ ≤ 0 := by
    rw [inner_sub_right, hr0_0]; linarith [hp 0]
  have hd1 : ⟪stdHexNormal 1, d⟫ ≤ 0 := by
    rw [inner_sub_right, hr0_1]; linarith [hp 1]
  have hd_pos34 : 0 < ⟪stdHexNormal 3, d⟫ ∨ 0 < ⟪stdHexNormal 4, d⟫ := by
    rw [show (3 : Fin 6) = 0 + 3 by decide, stdHexNormal_opp 0, inner_neg_left,
      show (4 : Fin 6) = 1 + 3 by decide, stdHexNormal_opp 1, inner_neg_left]
    by_contra! hboth
    have hz0 : Real.sqrt 3 / 2 * d 0 - 1 / 2 * d 1 = 0 := by linarith [hd_0]
    have hz1 : Real.sqrt 3 / 2 * d 0 + 1 / 2 * d 1 = 0 := by linarith [hd_1]
    have hd_y : d 1 = 0 := by linarith
    have hd_x : d 0 = 0 := by
      have hmul : Real.sqrt 3 * d 0 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hs3
    apply hp0
    have hd_zero : d = 0 := by ext i; rcases fin2_cases i with rfl | rfl <;> simpa
    exact sub_eq_zero.mp hd_zero
  let F : Finset (Fin 6) :=
    ({2, 3, 4, 5} : Finset (Fin 6)).filter fun j ↦ 0 < ⟪stdHexNormal j, d⟫
  have hF_ne : F.Nonempty := by
    rcases hd_pos34 with h3 | h4
    · exact ⟨3, Finset.mem_filter.mpr ⟨by decide, h3⟩⟩
    · exact ⟨4, Finset.mem_filter.mpr ⟨by decide, h4⟩⟩
  let ratio : Fin 6 → ℝ := fun j ↦ (M j - ⟪stdHexNormal j, hexCorner M 0⟫) / ⟪stdHexNormal j, d⟫
  obtain ⟨jstar, hjstar_mem, hjstar_min⟩ := F.exists_min_image ratio hF_ne
  obtain ⟨hjstar_set, hjstar_pos⟩ := Finset.mem_filter.mp hjstar_mem
  set tstar : ℝ := ratio jstar
  have htstar_ge_one : 1 ≤ tstar := by
    dsimp [tstar, ratio]
    rw [one_le_div hjstar_pos]
    have hpj := hp jstar
    have hexp : ⟪stdHexNormal jstar, p⟫ =
        ⟪stdHexNormal jstar, hexCorner M 0⟫ + ⟪stdHexNormal jstar, d⟫ := by
      simp [d, inner_sub_right]
    linarith
  have htstar_pos : 0 < tstar := zero_lt_one.trans_le htstar_ge_one
  let q : EuclideanSpace ℝ (Fin 2) := hexCorner M 0 + tstar • d
  have hp_seg : p = (1 - 1 / tstar) • hexCorner M 0 + (1 / tstar) • q := by
    ext i
    simp only [q, d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [htstar_pos.ne']
    ring
  have hq_hex : ∀ j : Fin 6, ⟪stdHexNormal j, q⟫ ≤ M j := by
    intro j
    have hqj : ⟪stdHexNormal j, q⟫ =
        ⟪stdHexNormal j, hexCorner M 0⟫ + tstar * ⟪stdHexNormal j, d⟫ := by
      simp [q, inner_add_right, real_inner_smul_right]
    rw [hqj]
    have hr0_le : ⟪stdHexNormal j, hexCorner M 0⟫ ≤ M j := by
      rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
      · linarith [hr0_0]
      · linarith [hr0_1]
      · linarith [hr0_2, hM1]
      · linarith [hr0_3, hMo0]
      · linarith [hr0_4, hMo1]
      · linarith [hr0_5, hM0]
    rcases le_or_gt ⟪stdHexNormal j, d⟫ 0 with hjd | hjd
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos htstar_pos.le hjd]
    · have hj_in : j ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := by
        rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
        · exfalso; linarith [hd0]
        · exfalso; linarith [hd1]
        · decide
        · decide
        · decide
        · decide
      have hle := hjstar_min j (Finset.mem_filter.mpr ⟨hj_in, hjd⟩)
      have hmul := (le_div_iff₀ hjd).mp hle
      linarith
  have hq_eq : ⟪stdHexNormal jstar, q⟫ = M jstar := by
    simp only [q, inner_add_right, real_inner_smul_right, tstar, ratio]
    rw [div_mul_cancel₀ _ hjstar_pos.ne']
    ring
  have hs0 : 0 ≤ 1 / tstar := by positivity
  have hs1 : 1 / tstar ≤ 1 := div_le_one_of_le₀ htstar_ge_one htstar_pos.le
  rcases fin6_cases jstar with rfl | rfl | rfl | rfl | rfl | rfl <;>
    try (exfalso; revert hjstar_set; decide)
  · obtain ⟨w₀, w₁, hw₀, hw₁, hw, hq_comb⟩ := mem_hex_face2 M q hq_eq (hq_hex 1) (hq_hex 3)
    refine mem_biUnion (by decide : (1 : Fin 6) ∈ ({1, 2, 3, 4} : Finset (Fin 6))) ?_
    have hmem := mem_convexHull_triple_of_weights hs0 hs1 hw₀ hw₁ hw hq_comb hp_seg
    rwa [show ({hexCorner M 0, hexCorner M 2, hexCorner M 1} : Set _) =
      {hexCorner M 0, hexCorner M 1, hexCorner M (1 + 1)} by
      ext z; simp [show (1 + 1 : Fin 6) = 2 by decide]; tauto] at hmem
  · obtain ⟨w₀, w₁, hw₀, hw₁, hw, hq_comb⟩ := mem_hex_face3 M q hq_eq (hq_hex 2) (hq_hex 4)
    refine mem_biUnion (by decide : (2 : Fin 6) ∈ ({1, 2, 3, 4} : Finset (Fin 6))) ?_
    have hmem := mem_convexHull_triple_of_weights hs0 hs1 hw₀ hw₁ hw hq_comb hp_seg
    rwa [show ({hexCorner M 0, hexCorner M 3, hexCorner M 2} : Set _) =
      {hexCorner M 0, hexCorner M 2, hexCorner M (2 + 1)} by
      ext z; simp [show (2 + 1 : Fin 6) = 3 by decide]; tauto] at hmem
  · obtain ⟨w₀, w₁, hw₀, hw₁, hw, hq_comb⟩ := mem_hex_face4 M q hq_eq (hq_hex 3) (hq_hex 5)
    refine mem_biUnion (by decide : (3 : Fin 6) ∈ ({1, 2, 3, 4} : Finset (Fin 6))) ?_
    have hmem := mem_convexHull_triple_of_weights hs0 hs1 hw₀ hw₁ hw hq_comb hp_seg
    rwa [show ({hexCorner M 0, hexCorner M 4, hexCorner M 3} : Set _) =
      {hexCorner M 0, hexCorner M 3, hexCorner M (3 + 1)} by
      ext z; simp [show (3 + 1 : Fin 6) = 4 by decide]; tauto] at hmem
  · obtain ⟨w₀, w₁, hw₀, hw₁, hw, hq_comb⟩ := mem_hex_face5 M q hq_eq (hq_hex 4) (hq_hex 0)
    refine mem_biUnion (by decide : (4 : Fin 6) ∈ ({1, 2, 3, 4} : Finset (Fin 6))) ?_
    exact mem_convexHull_triple_of_weights hs0 hs1 hw₀ hw₁ hw hq_comb hp_seg

private lemma measureReal_convexHull_triple_eq (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    volume.real (convexHull ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2)))) =
      2⁻¹ * |stdPlaneOrientation.areaForm (p₁ - p₀) (p₂ - p₀)| := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hind : AffineIndependent ℝ (![0, e₀, e₁] : Fin 3 → EuclideanSpace ℝ (Fin 2)) := by
    rw [← Orientation.areaForm_ne_zero_iff_affineIndependent stdPlaneOrientation]
    simp [e₀, e₁, stdPlaneOrientation_areaForm_apply]
  let t₀ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![0, e₀, e₁], hind⟩
  have hT₀_set : range t₀.points = ({0, e₀, e₁} : Set _) := by
    ext x
    simp only [t₀, mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hT₀_area : volume.real (convexHull ℝ ({0, e₀, e₁} : Set _)) = 2⁻¹ := by
    rw [← hT₀_set, t₀.measureReal_convexHull_eq_abs_signedArea,
      Polygon.signedArea_three stdPlaneOrientation]
    simp [t₀, e₀, e₁, stdPlaneOrientation_areaForm_apply]
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ x 0 • (p₁ - p₀) + x 1 • (p₂ - p₀)
      map_add' := fun x y ↦ by ext i; simp; ring
      map_smul' := fun c x ↦ by ext i; simp; ring }
  let φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) p₀ +ᵥ L.toAffineMap
  have hφ_img : φ '' ({0, e₀, e₁} : Set _) = ({p₀, p₁, p₂} : Set _) := by
    ext y
    simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩
      · left; simp [φ, L]
      · right; left; simp [φ, L, e₀]
      · right; right; simp [φ, L, e₁]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, by simp [φ, L]⟩
      · exact ⟨e₀, Or.inr (Or.inl rfl), by simp [φ, L, e₀]⟩
      · exact ⟨e₁, Or.inr (Or.inr rfl), by simp [φ, L, e₁]⟩
  have hconv_img : convexHull ℝ ({p₀, p₁, p₂} : Set _) =
      (fun x ↦ p₀ + L x) '' convexHull ℝ ({0, e₀, e₁} : Set _) := by
    rw [← hφ_img, ← AffineMap.image_convexHull φ]
    have hφ_eq : ∀ x, φ x = p₀ + L x := fun x ↦ by
      change AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) p₀ x +ᵥ L.toAffineMap x = p₀ + L x
      rw [AffineMap.const_apply, LinearMap.coe_toAffineMap, vadd_eq_add, add_comm]
    ext y
    simp only [mem_image, hφ_eq]
  have hdet : LinearMap.det L = stdPlaneOrientation.areaForm (p₁ - p₀) (p₂ - p₀) := by
    have hcomp := stdPlaneOrientation.areaForm_comp_linearMap L e₀ e₁
    have he₀ : L e₀ = p₁ - p₀ := by simp [L, e₀]
    have he₁ : L e₁ = p₂ - p₀ := by simp [L, e₁]
    have hstd : stdPlaneOrientation.areaForm e₀ e₁ = 1 := by
      simp [e₀, e₁, stdPlaneOrientation_areaForm_apply]
    rw [he₀, he₁, hstd, mul_one] at hcomp
    exact hcomp.symm
  have htrans : volume ((fun x ↦ p₀ + L x) '' convexHull ℝ ({0, e₀, e₁} : Set _)) =
      volume (L '' convexHull ℝ ({0, e₀, e₁} : Set _)) := by
    have hpre : (fun h ↦ p₀ + h) ⁻¹'
        ((fun x ↦ p₀ + L x) '' convexHull ℝ ({0, e₀, e₁} : Set _)) =
        L '' convexHull ℝ ({0, e₀, e₁} : Set _) := by
      ext h
      simp only [mem_preimage, mem_image, add_right_inj]
    rw [← hpre]
    exact (measure_preimage_add volume p₀ _).symm
  rw [hconv_img, measureReal_def, htrans,
    Measure.addHaar_image_linearMap volume L, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def, hT₀_area, hdet, mul_comm]

private lemma eight_sqrt_three_mul_area_le_stdHex {n : ℕ} [NeZero n]
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {b_star : ℝ} (hb_star : nonHexagonPerimeter stdHex Q ≤ b_star) :
    8 * Real.sqrt 3 * volume.real Q.enclosedRegion ≤
      (Q.perimeter + (2 / Real.sqrt 3 - 1) * b_star) ^ 2 := by
  classical
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let M : Fin 6 → ℝ := fun k ↦
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ⟪stdHexNormal k, Q i⟫)
  have hM_le (k : Fin 6) (i : Fin n) : ⟪stdHexNormal k, Q i⟫ ≤ M k :=
    Finset.le_sup' (fun j : Fin n ↦ ⟪stdHexNormal k, Q j⟫) (Finset.mem_univ i)
  have hM_adj (k : Fin 6) : M k ≤ M (k - 1) + M (k + 1) := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [← stdHexNormal_adj k, inner_add_left]
    exact add_le_add (hM_le (k - 1) i) (hM_le (k + 1) i)
  have hM_opp (k : Fin 6) : 0 ≤ M k + M (k + 3) := by
    have h0 := add_le_add (hM_le k 0) (hM_le (k + 3) 0)
    rw [stdHexNormal_opp k, inner_neg_left] at h0
    linarith
  have hM0 : M 0 ≤ M 5 + M 1 := by
    simpa [show (0 - 1 : Fin 6) = 5 by decide, show (0 + 1 : Fin 6) = 1 by decide] using hM_adj 0
  have hM1 : M 1 ≤ M 0 + M 2 := by
    simpa [show (1 - 1 : Fin 6) = 0 by decide, show (1 + 1 : Fin 6) = 2 by decide] using hM_adj 1
  have hM2 : M 2 ≤ M 1 + M 3 := by
    simpa [show (2 - 1 : Fin 6) = 1 by decide, show (2 + 1 : Fin 6) = 3 by decide] using hM_adj 2
  have hM3 : M 3 ≤ M 2 + M 4 := by
    simpa [show (3 - 1 : Fin 6) = 2 by decide, show (3 + 1 : Fin 6) = 4 by decide] using hM_adj 3
  have hM4 : M 4 ≤ M 3 + M 5 := by
    simpa [show (4 - 1 : Fin 6) = 3 by decide, show (4 + 1 : Fin 6) = 5 by decide] using hM_adj 4
  have hM5 : M 5 ≤ M 4 + M 0 := by
    simpa [show (5 - 1 : Fin 6) = 4 by decide, show (5 + 1 : Fin 6) = 0 by decide] using hM_adj 5
  have hMo0 : 0 ≤ M 0 + M 3 := by
    simpa [show (0 + 3 : Fin 6) = 3 by decide] using hM_opp 0
  have hMo1 : 0 ≤ M 1 + M 4 := by
    simpa [show (1 + 3 : Fin 6) = 4 by decide] using hM_opp 1
  have hMo2 : 0 ≤ M 2 + M 5 := by
    simpa [show (2 + 3 : Fin 6) = 5 by decide] using hM_opp 2
  -- Step 1: Perimeter bound `(2 / √3) * ∑ k, M k ≤ Q.perimeter + (2 / √3 - 1) * b_star`
  have hproj_var (k : Fin 6) :
      2 * (M k + M (k + 3)) ≤ ∑ i : Fin n, |⟪stdHexNormal k, Q.edgeVec i⟫| := by
    obtain ⟨imax, -, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin n ↦ ⟪stdHexNormal k, Q i⟫)
    obtain ⟨imin, -, himin⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin n ↦ ⟪stdHexNormal (k + 3), Q i⟫)
    let p1D : Polygon ℝ n := ⟨fun i ↦ ⟪stdHexNormal k, Q i⟫⟩
    have h2 := p1D.two_mul_dist_le_perimeter imax imin
    have hmax_eq : ⟪stdHexNormal k, Q imax⟫ = M k := himax.symm
    have hmin_eq : -⟪stdHexNormal k, Q imin⟫ = M (k + 3) := by
      have h : ⟪stdHexNormal (k + 3), Q imin⟫ = M (k + 3) := himin.symm
      rwa [stdHexNormal_opp k, inner_neg_left] at h
    have hdist : M k + M (k + 3) ≤ dist (p1D imax) (p1D imin) := by
      change M k + M (k + 3) ≤ |⟪stdHexNormal k, Q imax⟫ - ⟪stdHexNormal k, Q imin⟫|
      have hdiff : ⟪stdHexNormal k, Q imax⟫ - ⟪stdHexNormal k, Q imin⟫ = M k + M (k + 3) := by
        linarith
      rw [hdiff]
      exact le_abs_self _
    have hperim1D : p1D.perimeter = ∑ i : Fin n, |⟪stdHexNormal k, Q.edgeVec i⟫| := by
      rw [p1D.perimeter_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polygon.edgeLength_def, Real.dist_eq, Polygon.edgeVec_def, vsub_eq_sub, inner_sub_right,
        abs_sub_comm]
    linarith
  have hsum_M : 2 * ∑ k : Fin 6, M k ≤
      Real.sqrt 3 * Q.perimeter + (2 - Real.sqrt 3) * nonHexagonPerimeter stdHex Q := by
    have h6 : ∑ k : Fin 6, M k = (M 0 + M 3) + (M 1 + M 4) + (M 2 + M 5) := by
      simp [Fin.sum_univ_six]; ring
    have h03 : 2 * (M 0 + M 3) ≤ ∑ i : Fin n, |⟪stdHexNormal 0, Q.edgeVec i⟫| := by
      simpa [show (0 + 3 : Fin 6) = 3 by decide] using hproj_var 0
    have h14 : 2 * (M 1 + M 4) ≤ ∑ i : Fin n, |⟪stdHexNormal 1, Q.edgeVec i⟫| := by
      simpa [show (1 + 3 : Fin 6) = 4 by decide] using hproj_var 1
    have h25 : 2 * (M 2 + M 5) ≤ ∑ i : Fin n, |⟪stdHexNormal 2, Q.edgeVec i⟫| := by
      simpa [show (2 + 3 : Fin 6) = 5 by decide] using hproj_var 2
    have hsum3 : 2 * ∑ k : Fin 6, M k ≤
        ∑ i : Fin n, (|⟪stdHexNormal 0, Q.edgeVec i⟫| +
          |⟪stdHexNormal 1, Q.edgeVec i⟫| + |⟪stdHexNormal 2, Q.edgeVec i⟫|) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      linarith
    refine hsum3.trans ?_
    rw [Q.perimeter_def, nonHexagonPerimeter_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Q.edgeLength_eq_norm_edgeVec]
    split_ifs with hpar
    · rw [mul_zero, add_zero]
      exact sum_abs_inner_stdHexNormal_le_sqrt_three_of_isParallel hpar
    · calc
        |⟪stdHexNormal 0, Q.edgeVec i⟫| + |⟪stdHexNormal 1, Q.edgeVec i⟫| +
            |⟪stdHexNormal 2, Q.edgeVec i⟫| ≤ 2 * ‖Q.edgeVec i‖ :=
          sum_abs_inner_stdHexNormal_le_two_mul_norm _
        _ = Real.sqrt 3 * ‖Q.edgeVec i‖ + (2 - Real.sqrt 3) * ‖Q.edgeVec i‖ := by ring
  have hs3_lt_two : Real.sqrt 3 ≤ 2 := by nlinarith [hs3_sq]
  have hperim_hex : (2 / Real.sqrt 3) * ∑ k : Fin 6, M k ≤
      Q.perimeter + (2 / Real.sqrt 3 - 1) * b_star := by
    have hdiv : (2 / Real.sqrt 3) * ∑ k : Fin 6, M k ≤
        Q.perimeter + (2 / Real.sqrt 3 - 1) * nonHexagonPerimeter stdHex Q := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hs3_pos]
      have hmul : (Q.perimeter + (2 / Real.sqrt 3 - 1) * nonHexagonPerimeter stdHex Q) *
          Real.sqrt 3 =
          Real.sqrt 3 * Q.perimeter + (2 - Real.sqrt 3) * nonHexagonPerimeter stdHex Q := by
        field_simp [hs3]
      linarith
    have hcoeff : 0 ≤ 2 / Real.sqrt 3 - 1 := by
      rw [sub_nonneg, one_le_div hs3_pos]
      exact hs3_lt_two
    exact hdiv.trans (add_le_add_right (mul_le_mul_of_nonneg_left hb_star hcoeff) _)
  -- Step 2: Enclosed region lies in the circumscribed hexagon Hex
  let Hex : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | ∀ k : Fin 6, ⟪stdHexNormal k, y⟫ ≤ M k}
  have hHex_conv : Convex ℝ Hex := by
    have hEq : Hex = ⋂ k : Fin 6, {y | ⟪stdHexNormal k, y⟫ ≤ M k} := by ext y; simp [Hex]
    rw [hEq]
    exact convex_iInter fun k ↦ convex_halfSpace_le (innerSL ℝ (stdHexNormal k)).isLinear (M k)
  have hHex_closed : IsClosed Hex := by
    have hEq : Hex = ⋂ k : Fin 6, {y | ⟪stdHexNormal k, y⟫ ≤ M k} := by ext y; simp [Hex]
    rw [hEq]
    exact isClosed_iInter fun k ↦ isClosed_le (by fun_prop) continuous_const
  have henc_sub : Q.enclosedRegion ⊆ Hex := by
    have hv_sub : Q.vertexSet ⊆ Hex := by
      rintro _ ⟨i, rfl⟩ k
      exact hM_le k i
    have hbdry_sub : Q.boundary ℝ ⊆ Hex :=
      (Q.boundary_subset_hull (R := ℝ)).trans
        (by rw [Q.hull_def (R := ℝ)]; exact convexHull_min hv_sub hHex_conv)
    let HexC : Set ℂ := planeToComplexL2 '' Hex
    have hHexC_conv : Convex ℝ HexC := hHex_conv.linear_image planeToComplexL2.toLinearMap
    have hHexC_closed : IsClosed HexC :=
      planeToComplexL2.toHomeomorph.isClosed_image.mpr hHex_closed
    have hbdryC_sub : (Q.map planeToComplexL2).boundary ℝ ⊆ HexC := by
      rw [← Q.image_planeToComplexL2_boundary]
      exact image_mono hbdry_sub
    have hbdryC_ne : ((Q.map planeToComplexL2).boundary ℝ).Nonempty :=
      ⟨(Q.map planeToComplexL2) 0, (Q.map planeToComplexL2).apply_mem_boundary (R := ℝ) (i := 0)⟩
    have hfill : TauCeti.filledHull ((Q.map planeToComplexL2).boundary ℝ) ⊆ HexC :=
      (TauCeti.filledHull_subset_closedConvexHull hbdryC_ne).trans
        (closedConvexHull_min hbdryC_sub hHexC_conv hHexC_closed)
    rw [Q.enclosedRegion_eq_preimage_filledHull]
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hfill hx
    rwa [planeToComplexL2.injective hyx] at hy
  -- Step 3: Bound `volume.real Q.enclosedRegion` by the 4-triangle fan of `hexCorner M`
  let T : Fin 6 → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ convexHull ℝ ({hexCorner M 0, hexCorner M k, hexCorner M (k + 1)} : Set _)
  have hT_fin (k : Fin 6) : volume (T k) ≠ ⊤ := by
    have hfin_set : ({hexCorner M 0, hexCorner M k, hexCorner M (k + 1)} : Set _).Finite := by
      simp
    exact (hfin_set.isCompact_convexHull ℝ).isBounded.measure_lt_top.ne
  have hvol_le : volume.real Q.enclosedRegion ≤
      ∑ k ∈ ({1, 2, 3, 4} : Finset (Fin 6)), volume.real (T k) := by
    have hsub := henc_sub.trans (circumscribed_hexagon_subset_union_triangles M hM0 hM1 hMo0 hMo1)
    have hm1 : volume Q.enclosedRegion ≤
        ∑ k ∈ ({1, 2, 3, 4} : Finset (Fin 6)), volume (T k) :=
      (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    have hsum_ne_top : (∑ k ∈ ({1, 2, 3, 4} : Finset (Fin 6)), volume (T k)) ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun k _ ↦ (hT_fin k).lt_top).ne
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun k _ ↦ hT_fin k)]
    exact ENNReal.toReal_mono hsum_ne_top hm1
  -- Step 4: Evaluate each triangle's signed area and confirm nonnegativity
  have hT1 : volume.real (T 1) =
      (M 0 + M 2 - M 1) * (M 1 + M 3 - M 2) / Real.sqrt 3 := by
    rw [measureReal_convexHull_triple_eq, show (1 + 1 : Fin 6) = 2 by decide]
    have hdet : stdPlaneOrientation.areaForm (hexCorner M 1 - hexCorner M 0)
        (hexCorner M 2 - hexCorner M 0) =
        2 * (M 0 + M 2 - M 1) * (M 1 + M 3 - M 2) / Real.sqrt 3 := by
      simp [hexCorner, stdPlaneOrientation_areaForm_apply]
      field_simp [hs3]; ring
    have hnn : 0 ≤ 2 * (M 0 + M 2 - M 1) * (M 1 + M 3 - M 2) / Real.sqrt 3 :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith [hM1]))
        (by linarith [hM2])) hs3_pos.le
    rw [hdet, abs_of_nonneg hnn]; ring
  have hT2 : volume.real (T 2) =
      (M 2 + M 4 - M 3) * (M 0 + M 3) / Real.sqrt 3 := by
    rw [measureReal_convexHull_triple_eq, show (2 + 1 : Fin 6) = 3 by decide]
    have hdet : stdPlaneOrientation.areaForm (hexCorner M 2 - hexCorner M 0)
        (hexCorner M 3 - hexCorner M 0) =
        2 * (M 2 + M 4 - M 3) * (M 0 + M 3) / Real.sqrt 3 := by
      simp [hexCorner, stdPlaneOrientation_areaForm_apply]
      field_simp [hs3]; ring
    have hnn : 0 ≤ 2 * (M 2 + M 4 - M 3) * (M 0 + M 3) / Real.sqrt 3 :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith [hM3])) hMo0) hs3_pos.le
    rw [hdet, abs_of_nonneg hnn]; ring
  have hT3 : volume.real (T 3) =
      (M 3 + M 5 - M 4) * (M 1 + M 4) / Real.sqrt 3 := by
    rw [measureReal_convexHull_triple_eq, show (3 + 1 : Fin 6) = 4 by decide]
    have hdet : stdPlaneOrientation.areaForm (hexCorner M 3 - hexCorner M 0)
        (hexCorner M 4 - hexCorner M 0) =
        2 * (M 3 + M 5 - M 4) * (M 1 + M 4) / Real.sqrt 3 := by
      simp [hexCorner, stdPlaneOrientation_areaForm_apply]
      field_simp [hs3]; ring
    have hnn : 0 ≤ 2 * (M 3 + M 5 - M 4) * (M 1 + M 4) / Real.sqrt 3 :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith [hM4])) hMo1) hs3_pos.le
    rw [hdet, abs_of_nonneg hnn]; ring
  have hT4 : volume.real (T 4) =
      (M 5 + M 1 - M 0) * (M 4 + M 0 - M 5) / Real.sqrt 3 := by
    rw [measureReal_convexHull_triple_eq, show (4 + 1 : Fin 6) = 5 by decide]
    have hdet : stdPlaneOrientation.areaForm (hexCorner M 4 - hexCorner M 0)
        (hexCorner M 5 - hexCorner M 0) =
        2 * (M 5 + M 1 - M 0) * (M 4 + M 0 - M 5) / Real.sqrt 3 := by
      simp [hexCorner, stdPlaneOrientation_areaForm_apply]
      field_simp [hs3]; ring
    have hnn : 0 ≤ 2 * (M 5 + M 1 - M 0) * (M 4 + M 0 - M 5) / Real.sqrt 3 :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith [hM0]))
        (by linarith [hM5])) hs3_pos.le
    rw [hdet, abs_of_nonneg hnn]; ring
  -- Step 5: Sum-of-squares hexagonal L'Huilier inequality
  have hsum4 : ∑ k ∈ ({1, 2, 3, 4} : Finset (Fin 6)), volume.real (T k) =
      volume.real (T 1) + volume.real (T 2) + volume.real (T 3) + volume.real (T 4) := by
    have hset : ({1, 2, 3, 4} : Finset (Fin 6)) =
        insert 1 (insert 2 (insert 3 {4})) := rfl
    rw [hset]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    ring
  have hsos : 8 * Real.sqrt 3 *
      (volume.real (T 1) + volume.real (T 2) + volume.real (T 3) + volume.real (T 4)) ≤
      ((2 / Real.sqrt 3) * ∑ k : Fin 6, M k) ^ 2 := by
    rw [hT1, hT2, hT3, hT4, Fin.sum_univ_six, mul_pow, div_pow, hs3_sq]
    have hlhs : 8 * Real.sqrt 3 *
        ((M 0 + M 2 - M 1) * (M 1 + M 3 - M 2) / Real.sqrt 3 +
          (M 2 + M 4 - M 3) * (M 0 + M 3) / Real.sqrt 3 +
          (M 3 + M 5 - M 4) * (M 1 + M 4) / Real.sqrt 3 +
          (M 5 + M 1 - M 0) * (M 4 + M 0 - M 5) / Real.sqrt 3) =
        8 * ((M 0 + M 2 - M 1) * (M 1 + M 3 - M 2) +
          (M 2 + M 4 - M 3) * (M 0 + M 3) +
          (M 3 + M 5 - M 4) * (M 1 + M 4) +
          (M 5 + M 1 - M 0) * (M 4 + M 0 - M 5)) := by
      field_simp [hs3]
    rw [hlhs]
    have hdiff_nn : 0 ≤ 4 * (M 0 - M 1 + M 2 - M 3 + M 4 - M 5) ^ 2 +
        (4 / 3) * (2 * M 0 - M 1 - M 2 + 2 * M 3 - M 4 - M 5) ^ 2 +
        4 * (M 1 - M 2 + M 4 - M 5) ^ 2 := by positivity
    have hid : 2 ^ 2 / 3 * (M 0 + M 1 + M 2 + M 3 + M 4 + M 5) ^ 2 -
        8 * ((M 0 + M 2 - M 1) * (M 1 + M 3 - M 2) +
          (M 2 + M 4 - M 3) * (M 0 + M 3) +
          (M 3 + M 5 - M 4) * (M 1 + M 4) +
          (M 5 + M 1 - M 0) * (M 4 + M 0 - M 5)) =
        4 * (M 0 - M 1 + M 2 - M 3 + M 4 - M 5) ^ 2 +
          (4 / 3) * (2 * M 0 - M 1 - M 2 + 2 * M 3 - M 4 - M 5) ^ 2 +
          4 * (M 1 - M 2 + M 4 - M 5) ^ 2 := by ring
    linarith
  have hM_sum_nn : 0 ≤ (2 / Real.sqrt 3) * ∑ k : Fin 6, M k := by
    refine mul_nonneg (by positivity) ?_
    rw [Fin.sum_univ_six]
    linarith [hMo0, hMo1, hMo2]
  calc
    8 * Real.sqrt 3 * volume.real Q.enclosedRegion ≤
        8 * Real.sqrt 3 * ∑ k ∈ ({1, 2, 3, 4} : Finset (Fin 6)), volume.real (T k) :=
      mul_le_mul_of_nonneg_left hvol_le (by positivity)
    _ ≤ ((2 / Real.sqrt 3) * ∑ k : Fin 6, M k) ^ 2 := by rwa [hsum4]
    _ ≤ (Q.perimeter + (2 / Real.sqrt 3 - 1) * b_star) ^ 2 :=
      pow_le_pow_left₀ hM_sum_nn hperim_hex 2

/-! ### 4. Planar Rotation Reduction for Arbitrary Regular Hexagons and Main Theorem -/

private noncomputable def planeRotEquiv (α : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[Real.cos α * x 0 - Real.sin α * x 1, Real.sin α * x 0 + Real.cos α * x 1]
  map_add' x y := by ext i; rcases fin2_cases i with rfl | rfl <;> (simp; ring)
  map_smul' c x := by ext i; rcases fin2_cases i with rfl | rfl <;> (simp; ring)
  invFun x := !₂[Real.cos α * x 0 + Real.sin α * x 1, -Real.sin α * x 0 + Real.cos α * x 1]
  left_inv x := by
    ext i; rcases fin2_cases i with rfl | rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination x 0 * Real.cos_sq_add_sin_sq α
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination x 1 * Real.cos_sq_add_sin_sq α
  right_inv x := by
    ext i; rcases fin2_cases i with rfl | rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination x 0 * Real.cos_sq_add_sin_sq α
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination x 1 * Real.cos_sq_add_sin_sq α
  norm_map' x := by
    let y : EuclideanSpace ℝ (Fin 2) :=
      !₂[Real.cos α * x 0 - Real.sin α * x 1, Real.sin α * x 0 + Real.cos α * x 1]
    change ‖y‖ = ‖x‖
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [y, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq α
    nlinarith [norm_nonneg y, norm_nonneg x]

private lemma nonHexagonPerimeter_reverse (H : Polygon (EuclideanSpace ℝ (Fin 2)) 6)
    {n : ℕ} (P : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    nonHexagonPerimeter H.reverse P = nonHexagonPerimeter H P := by
  classical
  rw [nonHexagonPerimeter_def, nonHexagonPerimeter_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : IsParallelToHexagonSide H.reverse (P.edgeVec i) ↔
      IsParallelToHexagonSide H (P.edgeVec i) := by
    simp only [isParallelToHexagonSide_iff]
    constructor
    · rintro ⟨j, c, hc⟩
      rw [H.edgeVec_reverse j, smul_neg, ← neg_smul] at hc
      exact ⟨-finRotate 6 j, -c, hc⟩
    · rintro ⟨k, c, hc⟩
      let j : Fin 6 := (finRotate 6).symm (-k)
      have hj : -finRotate 6 j = k := by simp [j]
      refine ⟨j, -c, ?_⟩
      rw [H.edgeVec_reverse j, hj, neg_smul, smul_neg, neg_neg]
      exact hc
  exact ite_cond_congr (propext hiff)

private lemma planeRotEquiv_neg_regular_edgeVec (c : EuclideanSpace ℝ (Fin 2))
    (r θ₀ : ℝ) (j : Fin 6) :
    planeRotEquiv (-θ₀) ((Polygon.regular 6 c r θ₀).edgeVec j) = r • stdHex.edgeVec j := by
  have hvert (k : Fin 6) :
      planeRotEquiv (-θ₀) (Polygon.regular 6 c r θ₀ k - c) = r • stdHex k := by
    ext i
    let α : ℝ := 2 * Real.pi * (k : ℕ) / (6 : ℕ)
    have hreg0 : (Polygon.regular 6 c r θ₀ k - c) 0 = r * Real.cos (θ₀ + α) := by
      simp [Polygon.regular_apply, α]
    have hreg1 : (Polygon.regular 6 c r θ₀ k - c) 1 = r * Real.sin (θ₀ + α) := by
      simp [Polygon.regular_apply, α]
    rcases fin2_cases i with rfl | rfl
    · change Real.cos (-θ₀) * (Polygon.regular 6 c r θ₀ k - c) 0 -
          Real.sin (-θ₀) * (Polygon.regular 6 c r θ₀ k - c) 1 = r * stdHex k 0
      have hstd0 : stdHex k 0 = Real.cos α := by simp [stdHex, Polygon.regular_apply, α]
      rw [hreg0, hreg1, hstd0, Real.cos_neg, Real.sin_neg]
      have hcos := Real.cos_sub (θ₀ + α) θ₀
      rw [add_sub_cancel_left] at hcos
      linear_combination -r * hcos
    · change Real.sin (-θ₀) * (Polygon.regular 6 c r θ₀ k - c) 0 +
          Real.cos (-θ₀) * (Polygon.regular 6 c r θ₀ k - c) 1 = r * stdHex k 1
      have hstd1 : stdHex k 1 = Real.sin α := by simp [stdHex, Polygon.regular_apply, α]
      rw [hreg0, hreg1, hstd1, Real.cos_neg, Real.sin_neg]
      have hsin := Real.sin_sub (θ₀ + α) θ₀
      rw [add_sub_cancel_left] at hsin
      linear_combination -r * hsin
  rw [Polygon.edgeVec_def, vsub_eq_sub,
    show Polygon.regular 6 c r θ₀ (finRotate 6 j) - Polygon.regular 6 c r θ₀ j =
      (Polygon.regular 6 c r θ₀ (finRotate 6 j) - c) - (Polygon.regular 6 c r θ₀ j - c) by abel,
    map_sub, hvert (finRotate 6 j), hvert j, ← smul_sub, Polygon.edgeVec_def, vsub_eq_sub]

/-- **Hexagon-constrained isoperimetric inequality**: let `P` be a nonempty simple planar polygon
with perimeter `b = P.perimeter` and Jordan enclosed Lebesgue area
`A = volume.real P.enclosedRegion`, let `H` be a regular hexagon, and suppose the total length of
the sides of `P` not parallel to any side of `H` is at most `b_star`. Then
`8 * √3 * A ≤ (b + (2 / √3 - 1) * b_star) ^ 2`. -/
theorem eight_sqrt_three_mul_area_le {n : ℕ} [NeZero n]
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hP : P.IsSimple ℝ)
    {H : Polygon (EuclideanSpace ℝ (Fin 2)) 6}
    (hH : H.IsRegular stdPlaneOrientation)
    {b_star : ℝ} (hb_star : nonHexagonPerimeter H P ≤ b_star) :
    8 * Real.sqrt 3 * volume.real P.enclosedRegion ≤
      (P.perimeter + (2 / Real.sqrt 3 - 1) * b_star) ^ 2 := by
  classical
  have hpos_reg : ∀ {H₀ : Polygon (EuclideanSpace ℝ (Fin 2)) 6},
      H₀.IsPosRegular stdPlaneOrientation →
      nonHexagonPerimeter H₀ P ≤ b_star →
      8 * Real.sqrt 3 * volume.real P.enclosedRegion ≤
        (P.perimeter + (2 / Real.sqrt 3 - 1) * b_star) ^ 2 := by
    intro H₀ hH₀ hb₀
    obtain ⟨c, r, θ₀, hr, rfl⟩ := Polygon.isPosRegular_iff_exists_regular.mp hH₀
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have hle_std : nonHexagonPerimeter stdHex P ≤
          nonHexagonPerimeter (Polygon.regular 6 c 0 θ₀) P := by
        rw [nonHexagonPerimeter_def, nonHexagonPerimeter_def]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hpar_std hpar0 hpar0
        · exact le_rfl
        · exact P.edgeLength_nonneg i
        · exfalso
          obtain ⟨j, s, hs⟩ := hpar0
          have he0 : (Polygon.regular 6 c 0 θ₀).edgeVec j = 0 := by
            rw [Polygon.edgeVec_def, vsub_eq_sub]
            ext k; rcases fin2_cases k with rfl | rfl <;> simp [Polygon.regular_apply]
          rw [he0, smul_zero] at hs
          exact hpar_std ⟨0, 0, by simp [hs]⟩
        · exact le_rfl
      exact eight_sqrt_three_mul_area_le_stdHex (hle_std.trans hb₀)
    · let Φ := planeRotEquiv (-θ₀)
      have hQ_simple : (P.map Φ).IsSimple ℝ := by
        simpa [Φ] using hP.map (f := Φ.toAffineIsometryEquiv.toAffineMap) Φ.injective
      have hQ_perim : (P.map Φ).perimeter = P.perimeter := P.perimeter_map_isometry Φ.isometry
      have hQ_area : volume.real (P.map Φ).enclosedRegion = volume.real P.enclosedRegion := by
        rw [hQ_simple.measureReal_enclosedRegion_eq_abs_signedArea,
          hP.measureReal_enclosedRegion_eq_abs_signedArea]
        exact P.abs_signedArea_map_affineIsometryEquiv stdPlaneOrientation Φ.toAffineIsometryEquiv
      have hQ_nonhex : nonHexagonPerimeter stdHex (P.map Φ) ≤
          nonHexagonPerimeter (Polygon.regular 6 c r θ₀) P := by
        rw [nonHexagonPerimeter_def, nonHexagonPerimeter_def]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlen : (P.map Φ).edgeLength i = P.edgeLength i := by
          simp [Polygon.edgeLength_def, Polygon.map_apply, Φ.isometry.dist_eq]
        split_ifs with hparQ hpar hpar
        · exact le_rfl
        · exact P.edgeLength_nonneg i
        · exfalso
          obtain ⟨j, s, hs⟩ := hpar
          have hQe : (P.map Φ).edgeVec i = (s * r) • stdHex.edgeVec j := by
            have hmap : (P.map Φ).edgeVec i = Φ (P.edgeVec i) := by
              simp [Polygon.edgeVec_def, Polygon.map_apply, vsub_eq_sub]
            rw [hmap, hs, map_smul, planeRotEquiv_neg_regular_edgeVec, smul_smul]
          exact hparQ ⟨j, s * r, hQe⟩
        · exact hlen.le
      have hbound := eight_sqrt_three_mul_area_le_stdHex (hQ_nonhex.trans hb₀)
      rwa [hQ_area, hQ_perim] at hbound
  rcases Polygon.isRegular_iff.mp hH with hpos | hrev
  · exact hpos_reg hpos hb_star
  · rw [← nonHexagonPerimeter_reverse H P] at hb_star
    exact hpos_reg hrev hb_star

/-! ### 5. Concrete Non-Vacuity Witnesses on `unitSquarePolygon` -/

/-- Relative to the standard regular hexagon `Polygon.regular 6 0 1 0`, the unit square
`Polygon.unitSquarePolygon` has two horizontal hexagon-parallel sides and two vertical
non-parallel sides, giving `nonHexagonPerimeter = 2`. -/
theorem nonHexagonPerimeter_regular_six_unitSquarePolygon :
    nonHexagonPerimeter (Polygon.regular 6 0 1 0) Polygon.unitSquarePolygon = 2 := by
  classical
  obtain ⟨he0, he1, he2, he3, he4, he5⟩ := stdHex_edgeVec_explicit
  have he_len (i : Fin 4) : Polygon.unitSquarePolygon.edgeLength i = 1 := by
    fin_cases i <;>
      simp [Polygon.edgeLength_def, Polygon.unitSquarePolygon_def, Fin.sum_univ_two,
        EuclideanSpace.dist_eq]
  have hpar0 : IsParallelToHexagonSide (Polygon.regular 6 0 1 0)
      (Polygon.unitSquarePolygon.edgeVec 0) := by
    refine ⟨4, 1, ?_⟩
    rw [one_smul, show Polygon.regular 6 0 1 0 = stdHex from rfl, he4,
      Polygon.edgeVec_def, show finRotate 4 0 = 1 by decide,
      Polygon.unitSquarePolygon_zero, Polygon.unitSquarePolygon_one]
    ext k; rcases fin2_cases k with rfl | rfl <;> simp
  have hpar2 : IsParallelToHexagonSide (Polygon.regular 6 0 1 0)
      (Polygon.unitSquarePolygon.edgeVec 2) := by
    refine ⟨4, -1, ?_⟩
    rw [neg_one_smul, show Polygon.regular 6 0 1 0 = stdHex from rfl, he4,
      Polygon.edgeVec_def, show finRotate 4 2 = 3 by decide,
      Polygon.unitSquarePolygon_two, Polygon.unitSquarePolygon_three]
    ext k; rcases fin2_cases k with rfl | rfl <;> simp
  have hnot_vert (s : ℝ) (hs : s ≠ 0) :
      ¬ IsParallelToHexagonSide (Polygon.regular 6 0 1 0) !₂[0, s] := by
    rintro ⟨j, c, hcj⟩
    rw [show Polygon.regular 6 0 1 0 = stdHex from rfl] at hcj
    have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcj
    have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcj
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hx hy
    have he_x : stdHex.edgeVec j 0 ≠ 0 := by
      rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [he0]; norm_num
      · rw [he1]; norm_num
      · rw [he2]; norm_num
      · rw [he3]; norm_num
      · rw [he4]; norm_num
      · rw [he5]; norm_num
    have hc0 : c = 0 := (mul_eq_zero.mp hx.symm).resolve_right he_x
    rw [hc0, zero_mul] at hy
    exact hs hy
  have hnot1 : ¬ IsParallelToHexagonSide (Polygon.regular 6 0 1 0)
      (Polygon.unitSquarePolygon.edgeVec 1) := by
    have hesq1 : Polygon.unitSquarePolygon.edgeVec 1 = !₂[0, 1] := by
      rw [Polygon.edgeVec_def, show finRotate 4 1 = 2 by decide,
        Polygon.unitSquarePolygon_one, Polygon.unitSquarePolygon_two]
      ext k; rcases fin2_cases k with rfl | rfl <;> simp
    rw [hesq1]
    exact hnot_vert 1 one_ne_zero
  have hnot3 : ¬ IsParallelToHexagonSide (Polygon.regular 6 0 1 0)
      (Polygon.unitSquarePolygon.edgeVec 3) := by
    have hesq3 : Polygon.unitSquarePolygon.edgeVec 3 = !₂[0, -1] := by
      rw [Polygon.edgeVec_def, show finRotate 4 3 = 0 by decide,
        Polygon.unitSquarePolygon_three, Polygon.unitSquarePolygon_zero]
      ext k; rcases fin2_cases k with rfl | rfl <;> simp
    rw [hesq3]
    exact hnot_vert (-1) (by norm_num)
  rw [nonHexagonPerimeter_def, Fin.sum_univ_four]
  simp only [hpar0, hnot1, hpar2, hnot3, ↓reduceIte, he_len]
  norm_num

/-- Non-vacuity witness for `eight_sqrt_three_mul_area_le`: instantiated on the simple unit square
`Polygon.unitSquarePolygon` (`b = 4`, `A = 1`) and the regular hexagon `Polygon.regular 6 0 1 0`
with sharp unconstrained perimeter `b_* = 2`. -/
theorem eight_sqrt_three_mul_area_le_unitSquarePolygon :
    8 * Real.sqrt 3 * volume.real Polygon.unitSquarePolygon.enclosedRegion ≤
      (Polygon.unitSquarePolygon.perimeter + (2 / Real.sqrt 3 - 1) * 2) ^ 2 := by
  exact eight_sqrt_three_mul_area_le
    Polygon.isStrictlyPosConvex_unitSquarePolygon.isSimple
    (Polygon.isRegular_regular 6 0 zero_le_one 0)
    nonHexagonPerimeter_regular_six_unitSquarePolygon.le

end Papers.arxiv_2209_09800
