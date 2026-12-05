module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Gudmundsson, Zijin Huang, Sampson
   Wong, "Approximating the lambda-low-density value", arXiv:2211.07039,
   https://arxiv.org/abs/2211.07039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07039.Defs
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3-Approximation via Sheared Triangular Grid (`arXiv:2211.07039`, Section 2.2)

Formalizes Section 2.2 of Gudmundsson, Huang, and Wong,
*Approximating the $\lambda$-low-density value* (`arXiv:2211.07039`,
`main.tex`).

## Main definitions

- `Papers.arxiv_2211_07039.equilateralTriangle`: an equilateral triangle of given centroid,
  side length, and orientation (upward or downward) as the `convexHull ℝ` of its three vertices.
- `Papers.arxiv_2211_07039.literalThreeBalls`: the literal three ball centers printed at
  `main.tex:284,306`.
- `Papers.arxiv_2211_07039.threeBalls`: the corrected three balls of radius `r` covering
  `T ⊕ B₀`.
- `Papers.arxiv_2211_07039.shearedGridCenter` and `Papers.arxiv_2211_07039.balls3Approx`:
  the `10|s| × 10|s|` sheared triangular grid `G_T` of side length `|s|/9` and its ball family
  `ℬ_s`.
- `Papers.arxiv_2211_07039.alg3ApproxQuadratic`: the `O(n²)` 3-approximation algorithm.

## Main results

- `Papers.arxiv_2211_07039.literal_three_balls_not_cover`: counterexample showing the sign typo
  in the first ball's `y`-coordinate at `main.tex:284,306` leaves points of `T ⊕ B₀` uncovered.
- `Papers.arxiv_2211_07039.lemma_3_approx`: repaired Lemma `lemma:3-approx`
  (`main.tex:298-339`) for both upward- and downward-oriented equilateral triangles in `G_T`.
- `Papers.arxiv_2211_07039.optimalBall_covered_by_three_balls3Approx`: any ball of radius `|s|`
  centered in `Q_s` is covered by three balls in `ℬ_s`.
- `Papers.arxiv_2211_07039.thm_3_approx_correct` and
  `Papers.arxiv_2211_07039.thm_3_approx_time`: Theorem `thm:3-approx` (`main.tex:343-346`).
-/

public section

namespace Papers.arxiv_2211_07039

open Cslib.Algorithms.Lean
open scoped Pointwise NNReal

/-- Orientation sign for an equilateral triangle (`+1` for horizontal bottom side, `-1` for
horizontal top side). -/
def triSign (upward : Bool) : ℝ :=
  if upward then 1 else -1

/-- The three vertices of an equilateral triangle with centroid `center`, side length `side`, and
horizontal base (`upward = true` means bottom edge horizontal; `false` means top edge horizontal).
-/
noncomputable def equilateralVertex (center : Point) (side : ℝ) (upward : Bool) : Fin 3 → Point
  | ⟨0, _⟩ => mkPoint (center 0) (center 1 + triSign upward * side / Real.sqrt 3)
  | ⟨1, _⟩ => mkPoint (center 0 - side / 2)
      (center 1 - triSign upward * side / (2 * Real.sqrt 3))
  | ⟨2, _⟩ => mkPoint (center 0 + side / 2)
      (center 1 - triSign upward * side / (2 * Real.sqrt 3))

/-- The closed equilateral triangle with centroid `center`, side length `side`, and orientation
`upward`, defined as the convex hull of its three vertices. -/
noncomputable def equilateralTriangle (center : Point) (side : ℝ) (upward : Bool) : Set Point :=
  convexHull ℝ {equilateralVertex center side upward 0,
    equilateralVertex center side upward 1,
    equilateralVertex center side upward 2}

private lemma triSign_sq (upward : Bool) : triSign upward ^ 2 = 1 := by
  cases upward <;> simp [triSign]

private lemma sqrt3_pos : 0 < Real.sqrt 3 := by
  positivity

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

lemma equilateralVertex_dist_eq (center : Point) {side : ℝ} (hs : 0 ≤ side) (upward : Bool)
    (i j : Fin 3) (hij : i ≠ j) :
    dist (equilateralVertex center side upward i)
      (equilateralVertex center side upward j) = side := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  have hne3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  have hts : triSign upward ^ 2 = 1 := triSign_sq upward
  have hsq : dist (equilateralVertex center side upward i)
      (equilateralVertex center side upward j) ^ 2 = side ^ 2 := by
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
    all_goals
      rw [dist_sq_eq]
      simp only [equilateralVertex, mkPoint_zero, mkPoint_one]
      field_simp [hne3]
      nlinarith [hsq3, hts]
  nlinarith [dist_nonneg (x := equilateralVertex center side upward i)
    (y := equilateralVertex center side upward j), hs]

lemma center_mem_equilateralTriangle (center : Point) (side : ℝ) (upward : Bool) :
    center ∈ equilateralTriangle center side upward := by
  let v := equilateralVertex center side upward
  have hcomb : center = ((1 / 3 : ℝ) • v 0 + (1 / 3 : ℝ) • v 1) + (1 / 3 : ℝ) • v 2 := by
    apply point_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, equilateralVertex,
        mkPoint_zero]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, equilateralVertex,
        mkPoint_one]
      have hne3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
      field_simp [hne3]
      ring
  have h0 : v 0 ∈ equilateralTriangle center side upward :=
    subset_convexHull ℝ _ (by simp [v])
  have h1 : v 1 ∈ equilateralTriangle center side upward :=
    subset_convexHull ℝ _ (by simp [v])
  have h2 : v 2 ∈ equilateralTriangle center side upward :=
    subset_convexHull ℝ _ (by simp [v])
  have hconv : Convex ℝ (equilateralTriangle center side upward) := convex_convexHull ℝ _
  have hm01 : (1 / 2 : ℝ) • v 0 + (1 / 2 : ℝ) • v 1 ∈ equilateralTriangle center side upward :=
    hconv h0 h1 (by norm_num) (by norm_num) (by norm_num)
  have hm : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • v 0 + (1 / 2 : ℝ) • v 1) + (1 / 3 : ℝ) • v 2 ∈
      equilateralTriangle center side upward :=
    hconv hm01 h2 (by norm_num) (by norm_num) (by norm_num)
  have heq : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • v 0 + (1 / 2 : ℝ) • v 1) + (1 / 3 : ℝ) • v 2 =
      center := by
    rw [hcomb]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  exact heq ▸ hm

lemma equilateralTriangle_subset_closedBall (center : Point) {side : ℝ} (hs : 0 ≤ side)
    (upward : Bool) :
    equilateralTriangle center side upward ⊆ Metric.closedBall center (side / Real.sqrt 3) := by
  apply convexHull_min _ (convex_closedBall center (side / Real.sqrt 3))
  intro p hp
  rw [Metric.mem_closedBall]
  have hr : 0 ≤ side / Real.sqrt 3 := div_nonneg hs sqrt3_pos.le
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  have hne3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  have hts : triSign upward ^ 2 = 1 := triSign_sq upward
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  apply dist_le_of_sq_le hr
  rcases hp with rfl | rfl | rfl
  · simp only [equilateralVertex, mkPoint_zero, mkPoint_one]
    have : (center 0 - center 0) ^ 2 +
        (center 1 + triSign upward * side / Real.sqrt 3 - center 1) ^ 2 =
        (side / Real.sqrt 3) ^ 2 := by
      field_simp [hne3]
      nlinarith [hts]
    linarith
  · simp only [equilateralVertex, mkPoint_zero, mkPoint_one]
    have : (center 0 - side / 2 - center 0) ^ 2 +
        (center 1 - triSign upward * side / (2 * Real.sqrt 3) - center 1) ^ 2 =
        (side / Real.sqrt 3) ^ 2 := by
      field_simp [hne3]
      nlinarith [hsq3, hts]
    linarith
  · simp only [equilateralVertex, mkPoint_zero, mkPoint_one]
    have : (center 0 + side / 2 - center 0) ^ 2 +
        (center 1 - triSign upward * side / (2 * Real.sqrt 3) - center 1) ^ 2 =
        (side / Real.sqrt 3) ^ 2 := by
      field_simp [hne3]
      nlinarith [hsq3, hts]
    linarith

/-- The literal three balls written at `main.tex:284,306` (where ball `0` has a minus sign in its
`y`-coordinate). -/
noncomputable def literalThreeBalls (center : Point) (r : ℝ≥0) : Fin 3 → Ball
  | ⟨0, _⟩ => ⟨mkPoint (center 0 - (Real.sqrt 3 / 4 + 1 / 36) * (r : ℝ))
      (center 1 - (1 / 4 + 1 / (36 * Real.sqrt 3)) * (r : ℝ)), r⟩
  | ⟨1, _⟩ => ⟨mkPoint (center 0)
      (center 1 - (1 / 2 + 1 / (18 * Real.sqrt 3)) * (r : ℝ)), r⟩
  | ⟨2, _⟩ => ⟨mkPoint (center 0 + (Real.sqrt 3 / 4 + 1 / 36) * (r : ℝ))
      (center 1 + (1 / 4 + 1 / (36 * Real.sqrt 3)) * (r : ℝ)), r⟩

/-- Counterexample for `## Formalization Notes` (`main.tex:284,306`): with the literal minus sign
in the `y`-coordinate of the first ball `A`, the union of the three balls fails to cover
`T ⊕ B₀` for every center and every positive radius `r`. -/
theorem literal_three_balls_not_cover (center : Point) {r : ℝ≥0} (hr : 0 < (r : ℝ)) :
    ¬ (equilateralTriangle center ((r : ℝ) / 9) true + Metric.closedBall (0 : Point) (r : ℝ) ⊆
      ⋃ i : Fin 3, (literalThreeBalls center r i).toSet) := by
  intro hsub
  let w : Point := mkPoint (-(3 / 5 : ℝ) * (r : ℝ)) ((4 / 5 : ℝ) * (r : ℝ))
  let p : Point := center + w
  have hw : w ∈ Metric.closedBall (0 : Point) (r : ℝ) := by
    rw [Metric.mem_closedBall]
    apply dist_le_of_sq_le hr.le
    simp only [w, mkPoint_zero, mkPoint_one, PiLp.zero_apply, sub_zero]
    nlinarith
  have hp_mem : p ∈ equilateralTriangle center ((r : ℝ) / 9) true +
      Metric.closedBall (0 : Point) (r : ℝ) :=
    Set.add_mem_add (center_mem_equilateralTriangle center ((r : ℝ) / 9) true) hw
  have hp_cov := hsub hp_mem
  simp only [Set.mem_iUnion, Ball.mem_toSet_iff] at hp_cov
  have hsqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
    have h1 : ((17 / 10 : ℝ)) ^ 2 < Real.sqrt 3 ^ 2 := by
      rw [sqrt3_sq]
      norm_num
    nlinarith [sqrt3_pos]
  have hpos_term : 0 < 1 / (36 * Real.sqrt 3) := by positivity
  have hpos_term2 : 0 < 1 / (18 * Real.sqrt 3) := by positivity
  rcases hp_cov with ⟨i, hi⟩
  have hrad : (literalThreeBalls center r i).radius = r := by fin_cases i <;> rfl
  rw [hrad] at hi
  have hsq : dist p (literalThreeBalls center r i).center ^ 2 ≤ (r : ℝ) ^ 2 := by
    have hnn : 0 ≤ dist p (literalThreeBalls center r i).center := dist_nonneg
    nlinarith
  rw [dist_sq_eq] at hsq
  fin_cases i
  · simp only [literalThreeBalls, p, w, PiLp.add_apply, mkPoint_zero, mkPoint_one] at hsq
    have hy : (center 1 + 4 / 5 * (r : ℝ) -
        (center 1 - (1 / 4 + 1 / (36 * Real.sqrt 3)) * (r : ℝ))) =
        (21 / 20 + 1 / (36 * Real.sqrt 3)) * (r : ℝ) := by ring
    rw [hy] at hsq
    have hge : (21 / 20 : ℝ) * (r : ℝ) < (21 / 20 + 1 / (36 * Real.sqrt 3)) * (r : ℝ) := by
      nlinarith
    nlinarith [sq_nonneg (center 0 + -(3 / 5) * (r : ℝ) -
      (center 0 - (Real.sqrt 3 / 4 + 1 / 36) * (r : ℝ)))]
  · simp only [literalThreeBalls, p, w, PiLp.add_apply, mkPoint_zero, mkPoint_one] at hsq
    have hy : (center 1 + 4 / 5 * (r : ℝ) -
        (center 1 - (1 / 2 + 1 / (18 * Real.sqrt 3)) * (r : ℝ))) =
        (13 / 10 + 1 / (18 * Real.sqrt 3)) * (r : ℝ) := by ring
    rw [hy] at hsq
    have hge : (13 / 10 : ℝ) * (r : ℝ) < (13 / 10 + 1 / (18 * Real.sqrt 3)) * (r : ℝ) := by
      nlinarith
    nlinarith [sq_nonneg (center 0 + -(3 / 5) * (r : ℝ) - center 0)]
  · simp only [literalThreeBalls, p, w, PiLp.add_apply, mkPoint_zero, mkPoint_one] at hsq
    have hx : (center 0 + -(3 / 5) * (r : ℝ) -
        (center 0 + (Real.sqrt 3 / 4 + 1 / 36) * (r : ℝ))) =
        -(3 / 5 + Real.sqrt 3 / 4 + 1 / 36) * (r : ℝ) := by ring
    rw [hx] at hsq
    have hgt : (1 : ℝ) < 3 / 5 + Real.sqrt 3 / 4 + 1 / 36 := by linarith
    have hsq_rw : (-(3 / 5 + Real.sqrt 3 / 4 + 1 / 36) * (r : ℝ)) ^ 2 =
        (3 / 5 + Real.sqrt 3 / 4 + 1 / 36) ^ 2 * (r : ℝ) ^ 2 := by ring
    rw [hsq_rw] at hsq
    have hsq1 : (1 : ℝ) < (3 / 5 + Real.sqrt 3 / 4 + 1 / 36) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (center 1 + 4 / 5 * (r : ℝ) -
      (center 1 + (1 / 4 + 1 / (36 * Real.sqrt 3)) * (r : ℝ))), sq_pos_of_pos hr]

/-- The repaired three balls of radius `r` covering `T ⊕ B₀` (`main.tex:284,306` with the `+` sign
in the `y`-coordinate of the first ball `A`). -/
noncomputable def threeBalls (center : Point) (r : ℝ≥0) : Fin 3 → Ball
  | ⟨0, _⟩ => ⟨mkPoint (center 0 - (Real.sqrt 3 / 4 + 1 / 36) * (r : ℝ))
      (center 1 + (1 / 4 + 1 / (36 * Real.sqrt 3)) * (r : ℝ)), r⟩
  | ⟨1, _⟩ => ⟨mkPoint (center 0)
      (center 1 - (1 / 2 + 1 / (18 * Real.sqrt 3)) * (r : ℝ)), r⟩
  | ⟨2, _⟩ => ⟨mkPoint (center 0 + (Real.sqrt 3 / 4 + 1 / 36) * (r : ℝ))
      (center 1 + (1 / 4 + 1 / (36 * Real.sqrt 3)) * (r : ℝ)), r⟩

lemma threeBalls_radius (center : Point) (r : ℝ≥0) (i : Fin 3) :
    (threeBalls center r i).radius = r := by
  fin_cases i <;> rfl

private lemma three_unit_dirs_dot (dx dy : ℝ) :
    (0 ≤ (-Real.sqrt 3 / 2) * dx + (1 / 2) * dy ∧
      dx ^ 2 + dy ^ 2 ≤ 4 * ((-Real.sqrt 3 / 2) * dx + (1 / 2) * dy) ^ 2) ∨
    (0 ≤ 0 * dx + (-1) * dy ∧
      dx ^ 2 + dy ^ 2 ≤ 4 * (0 * dx + (-1) * dy) ^ 2) ∨
    (0 ≤ (Real.sqrt 3 / 2) * dx + (1 / 2) * dy ∧
      dx ^ 2 + dy ^ 2 ≤ 4 * ((Real.sqrt 3 / 2) * dx + (1 / 2) * dy) ^ 2) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  have hpos3 : 0 < Real.sqrt 3 := sqrt3_pos
  let d0 : ℝ := (-Real.sqrt 3 / 2) * dx + (1 / 2) * dy
  let d1 : ℝ := -dy
  let d2 : ℝ := (Real.sqrt 3 / 2) * dx + (1 / 2) * dy
  have hsum : d0 + d1 + d2 = 0 := by dsimp only [d0, d1, d2]; ring
  by_cases h10 : d0 ≤ d1
  · by_cases h12 : d2 ≤ d1
    · right; left
      refine ⟨by dsimp only [d1] at h10 h12 hsum; linarith, ?_⟩
      have ha : -Real.sqrt 3 * dx ≤ -3 * dy := by dsimp only [d0, d1] at h10; linarith
      have hb : Real.sqrt 3 * dx ≤ -3 * dy := by dsimp only [d2, d1] at h12; linarith
      have hc : (Real.sqrt 3 * dx) ^ 2 ≤ (-3 * dy) ^ 2 := by
        have hd : 0 ≤ -3 * dy := by linarith
        nlinarith
      nlinarith [hsq3]
    · right; right
      refine ⟨by dsimp only [d2] at h10 h12 hsum ⊢; linarith, ?_⟩
      have hdx : 0 ≤ dx := by
        have : 0 ≤ Real.sqrt 3 * dx := by dsimp only [d0, d2] at h10 h12; linarith
        nlinarith [hpos3]
      have hlin : 0 ≤ Real.sqrt 3 * dx + 3 * dy := by dsimp only [d1, d2] at h12; linarith
      have hlin2 : 0 ≤ dx + Real.sqrt 3 * dy := by
        have : Real.sqrt 3 * (dx + Real.sqrt 3 * dy) = Real.sqrt 3 * dx + 3 * dy := by
          nlinarith [hsq3]
        nlinarith [hpos3]
      have hid : 4 * (Real.sqrt 3 / 2 * dx + 1 / 2 * dy) ^ 2 - (dx ^ 2 + dy ^ 2) =
          2 * dx * (dx + Real.sqrt 3 * dy) := by
        nlinarith [hsq3]
      nlinarith [mul_nonneg hdx hlin2]
  · by_cases h02 : d2 ≤ d0
    · left
      refine ⟨by dsimp only [d0] at h10 h02 hsum ⊢; linarith, ?_⟩
      have hdx : 0 ≤ -dx := by
        have : 0 ≤ Real.sqrt 3 * (-dx) := by dsimp only [d0, d2] at h02; linarith
        nlinarith [hpos3]
      have hlin : 0 ≤ Real.sqrt 3 * (-dx) + 3 * dy := by dsimp only [d0, d1] at h10; linarith
      have hlin2 : 0 ≤ (-dx) + Real.sqrt 3 * dy := by
        have : Real.sqrt 3 * ((-dx) + Real.sqrt 3 * dy) = Real.sqrt 3 * (-dx) + 3 * dy := by
          nlinarith [hsq3]
        nlinarith [hpos3]
      have hid : 4 * (-Real.sqrt 3 / 2 * dx + 1 / 2 * dy) ^ 2 - (dx ^ 2 + dy ^ 2) =
          2 * (-dx) * ((-dx) + Real.sqrt 3 * dy) := by
        nlinarith [hsq3]
      nlinarith [mul_nonneg hdx hlin2]
    · right; right
      refine ⟨by dsimp only [d2] at h10 h02 hsum ⊢; linarith, ?_⟩
      have hdx : 0 ≤ dx := by
        have : 0 ≤ Real.sqrt 3 * dx := by dsimp only [d0, d2] at h02; linarith
        nlinarith [hpos3]
      have hlin : 0 ≤ Real.sqrt 3 * dx + 3 * dy := by dsimp only [d0, d1, d2] at h10 h02; linarith
      have hlin2 : 0 ≤ dx + Real.sqrt 3 * dy := by
        have : Real.sqrt 3 * (dx + Real.sqrt 3 * dy) = Real.sqrt 3 * dx + 3 * dy := by
          nlinarith [hsq3]
        nlinarith [hpos3]
      have hid : 4 * (Real.sqrt 3 / 2 * dx + 1 / 2 * dy) ^ 2 - (dx ^ 2 + dy ^ 2) =
          2 * dx * (dx + Real.sqrt 3 * dy) := by
        nlinarith [hsq3]
      nlinarith [mul_nonneg hdx hlin2]

private lemma sq_sub_vec_le {dx dy d r ρ ux uy : ℝ}
    (hd : 0 ≤ d) (hρ_nn : 0 ≤ ρ) (hρ_le : ρ ≤ 2 * d)
    (hρ_sq : ρ ^ 2 = dx ^ 2 + dy ^ 2) (h3d2 : 3 * d ^ 2 ≤ r ^ 2)
    (hun : ux ^ 2 + uy ^ 2 = 1) (hnn : 0 ≤ ux * dx + uy * dy)
    (hsq : dx ^ 2 + dy ^ 2 ≤ 4 * (ux * dx + uy * dy) ^ 2) :
    (dx - d * ux) ^ 2 + (dy - d * uy) ^ 2 ≤ r ^ 2 := by
  have hdot_ge : ρ ≤ 2 * (ux * dx + uy * dy) := by nlinarith
  have hρ_bound : ρ ^ 2 - d * ρ + d ^ 2 ≤ 3 * d ^ 2 := by nlinarith
  have hexp : (dx - d * ux) ^ 2 + (dy - d * uy) ^ 2 =
      (dx ^ 2 + dy ^ 2) + d ^ 2 * (ux ^ 2 + uy ^ 2) - 2 * d * (ux * dx + uy * dy) := by ring
  rw [hexp, hun, mul_one, ← hρ_sq]
  nlinarith

/-- Repaired Lemma `lemma:3-approx` (`main.tex:298-339`): for any equilateral triangle `T` of
side length `r / 9` (in either grid orientation) and ball `B₀` of radius `r` centered at the
origin, the three balls `threeBalls center r` of radius `r` cover `T ⊕ B₀`. -/
theorem lemma_3_approx (center : Point) (r : ℝ≥0) (upward : Bool) :
    equilateralTriangle center ((r : ℝ) / 9) upward + Metric.closedBall (0 : Point) (r : ℝ) ⊆
      ⋃ i : Fin 3, (threeBalls center r i).toSet := by
  intro p hp
  rcases Set.mem_add.mp hp with ⟨t, ht, w, hw, rfl⟩
  have hr : 0 ≤ (r : ℝ) := r.coe_nonneg
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  have hne3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  have hsqrt3_lt : Real.sqrt 3 < 2 := by
    have : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [hsq3]; norm_num
    nlinarith [sqrt3_pos]
  have htB : dist t center ≤ ((r : ℝ) / 9) / Real.sqrt 3 :=
    Metric.mem_closedBall.mp
      (equilateralTriangle_subset_closedBall center (by positivity) upward ht)
  have hwB : dist w 0 ≤ (r : ℝ) := Metric.mem_closedBall.mp hw
  let d : ℝ := (1 / 2 + 1 / (18 * Real.sqrt 3)) * (r : ℝ)
  have hd_nonneg : 0 ≤ d := by positivity
  have hdist_le : dist (t + w) center ≤ 2 * d := by
    have htri : dist (t + w) center ≤ dist (t + w) t + dist t center := dist_triangle _ t _
    have htw : dist (t + w) t = dist w 0 := by
      simp [dist_eq_norm]
    have h2d : (r : ℝ) + ((r : ℝ) / 9) / Real.sqrt 3 = 2 * d := by
      dsimp only [d]
      field_simp [hne3]
      ring
    linarith
  let dx : ℝ := (t + w) 0 - center 0
  let dy : ℝ := (t + w) 1 - center 1
  have hρ_sq : dist (t + w) center ^ 2 = dx ^ 2 + dy ^ 2 := dist_sq_eq (t + w) center
  have h3d2 : 3 * d ^ 2 ≤ (r : ℝ) ^ 2 := by
    have hcoef : 3 * (1 / 2 + 1 / (18 * Real.sqrt 3)) ^ 2 ≤ 1 := by
      have hcalc : 3 * (1 / 2 + 1 / (18 * Real.sqrt 3)) ^ 2 =
          3 / 4 + Real.sqrt 3 / 18 + 1 / 324 := by
        field_simp [hne3]
        nlinarith [hsq3]
      rw [hcalc]
      linarith
    have hmul : 3 * d ^ 2 = (3 * (1 / 2 + 1 / (18 * Real.sqrt 3)) ^ 2) * (r : ℝ) ^ 2 := by
      dsimp only [d]; ring
    rw [hmul]
    nlinarith [sq_nonneg (r : ℝ)]
  rcases three_unit_dirs_dot dx dy with ⟨hdot_nn, hdot_sq⟩ | ⟨hdot_nn, hdot_sq⟩ | ⟨hdot_nn, hdot_sq⟩
  · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    rw [Ball.mem_toSet_iff, threeBalls_radius]
    apply dist_le_of_sq_le hr
    have hcx : (threeBalls center r 0).center 0 = center 0 + d * (-Real.sqrt 3 / 2) := by
      simp only [threeBalls, mkPoint_zero, d]
      field_simp [hne3]
      nlinarith [hsq3]
    have hcy : (threeBalls center r 0).center 1 = center 1 + d * (1 / 2) := by
      simp only [threeBalls, mkPoint_one, d]
      field_simp [hne3]
      ring
    rw [hcx, hcy]
    have hsub0 : (t + w) 0 - (center 0 + d * (-Real.sqrt 3 / 2)) = dx - d * (-Real.sqrt 3 / 2) := by
      dsimp only [dx]; ring
    have hsub1 : (t + w) 1 - (center 1 + d * (1 / 2)) = dy - d * (1 / 2) := by
      dsimp only [dy]; ring
    rw [hsub0, hsub1]
    exact sq_sub_vec_le hd_nonneg dist_nonneg hdist_le hρ_sq h3d2
      (by ring_nf; rw [hsq3]; norm_num) hdot_nn hdot_sq
  · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    rw [Ball.mem_toSet_iff, threeBalls_radius]
    apply dist_le_of_sq_le hr
    have hcx : (threeBalls center r 1).center 0 = center 0 + d * 0 := by
      simp only [threeBalls, mkPoint_zero]; ring
    have hcy : (threeBalls center r 1).center 1 = center 1 + d * (-1) := by
      simp only [threeBalls, mkPoint_one, d]; ring
    rw [hcx, hcy]
    have hsub0 : (t + w) 0 - (center 0 + d * 0) = dx - d * 0 := by dsimp only [dx]; ring
    have hsub1 : (t + w) 1 - (center 1 + d * (-1)) = dy - d * (-1) := by dsimp only [dy]; ring
    rw [hsub0, hsub1]
    exact sq_sub_vec_le hd_nonneg dist_nonneg hdist_le hρ_sq h3d2 (by norm_num) hdot_nn hdot_sq
  · refine Set.mem_iUnion.mpr ⟨2, ?_⟩
    rw [Ball.mem_toSet_iff, threeBalls_radius]
    apply dist_le_of_sq_le hr
    have hcx : (threeBalls center r 2).center 0 = center 0 + d * (Real.sqrt 3 / 2) := by
      simp only [threeBalls, mkPoint_zero, d]
      field_simp [hne3]
      nlinarith [hsq3]
    have hcy : (threeBalls center r 2).center 1 = center 1 + d * (1 / 2) := by
      simp only [threeBalls, mkPoint_one, d]
      field_simp [hne3]
      ring
    rw [hcx, hcy]
    have hsub0 : (t + w) 0 - (center 0 + d * (Real.sqrt 3 / 2)) = dx - d * (Real.sqrt 3 / 2) := by
      dsimp only [dx]; ring
    have hsub1 : (t + w) 1 - (center 1 + d * (1 / 2)) = dy - d * (1 / 2) := by
      dsimp only [dy]; ring
    rw [hsub0, hsub1]
    exact sq_sub_vec_le hd_nonneg dist_nonneg hdist_le hρ_sq h3d2
      (by ring_nf; rw [hsq3]; norm_num) hdot_nn hdot_sq

/-- Centroid of the `(i, j, upward)` equilateral triangle of side length `|s|/9` in the
`10|s| × 10|s|` sheared triangular grid `G_T` centered at the midpoint of `s` (`main.tex:273`). -/
noncomputable def shearedGridCenter (s : Segment) (i j : Fin 90) (upward : Bool) : Point :=
  let ell : ℝ := s.length / 9
  let off : ℝ := if upward then 1 / 3 else 2 / 3
  let u : ℝ := ((i.val : ℝ) - 45 + off) * ell
  let v : ℝ := ((j.val : ℝ) - 45 + off) * ell
  mkPoint (s.midpoint 0 + u + v / 2) (s.midpoint 1 + (Real.sqrt 3 / 2) * v)

/-- The sheared triangular grid `G_T` of `90 × 90 × 2` equilateral triangles of side length `|s|/9`
covering `Q_s` (and hence `P_s`). -/
theorem squareQs_subset_shearedTriangularGrid (s : Segment) :
    squareQs s ⊆ ⋃ (i : Fin 90) (j : Fin 90) (upward : Bool),
      equilateralTriangle (shearedGridCenter s i j upward) (s.length / 9) upward := by
  intro p hp
  have hpQ := (mem_squareQs_iff s p).mp hp
  by_cases hs0 : s.length = 0
  · have hp0 : p 0 = s.midpoint 0 := by
      have := hpQ.1
      rw [hs0, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
      exact this
    have hp1 : p 1 = s.midpoint 1 := by
      have := hpQ.2
      rw [hs0, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
      exact this
    have hpeq : p = shearedGridCenter s ⟨45, by omega⟩ ⟨45, by omega⟩ true := by
      apply point_ext
      · simp [shearedGridCenter, hs0, hp0]
      · simp [shearedGridCenter, hs0, hp1]
    simp only [Set.mem_iUnion]
    refine ⟨⟨45, by omega⟩, ⟨45, by omega⟩, true, ?_⟩
    rw [hpeq]
    exact center_mem_equilateralTriangle _ _ _
  · have hpos : 0 < s.length := lt_of_le_of_ne s.length_nonneg (Ne.symm hs0)
    have hell : 0 < s.length / 9 := by positivity
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
    have hne3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
    have hsqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
      have : ((17 / 10 : ℝ)) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hsq3]; norm_num
      nlinarith [sqrt3_pos]
    let dx : ℝ := p 0 - s.midpoint 0
    let dy : ℝ := p 1 - s.midpoint 1
    have hdx : |dx| ≤ (5 / 2 : ℝ) * s.length := hpQ.1
    have hdy : |dy| ≤ (5 / 2 : ℝ) * s.length := hpQ.2
    let v : ℝ := (2 / Real.sqrt 3) * dy
    let u : ℝ := dx - v / 2
    have hv_abs : |v| ≤ (5 / Real.sqrt 3) * s.length := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.sqrt 3)]
      have hmul := mul_le_mul_of_nonneg_left hdy (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt 3)
      have heq : (2 / Real.sqrt 3) * ((5 / 2 : ℝ) * s.length) = (5 / Real.sqrt 3) * s.length := by
        ring
      linarith
    have hv_lt : |v| < 5 * s.length := by
      have h1 : 5 / Real.sqrt 3 < 5 := by
        rw [div_lt_iff₀ sqrt3_pos]
        linarith
      nlinarith
    have hu_lt : |u| < 5 * s.length := by
      have htri : |u| ≤ |dx| + |v| / 2 := by
        have h1 := abs_sub dx (v / 2)
        have h2 : |v / 2| = |v| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    let U : ℝ := u / (s.length / 9) + 45
    let V : ℝ := v / (s.length / 9) + 45
    have hU_lo : 0 < U := by
      have h1 := (abs_lt.mp hu_lt).1
      have h2 : -45 < u / (s.length / 9) := by
        rw [lt_div_iff₀ hell]
        linarith
      dsimp only [U]; linarith
    have hU_hi : U < 90 := by
      have h1 := (abs_lt.mp hu_lt).2
      have h2 : u / (s.length / 9) < 45 := by
        rw [div_lt_iff₀ hell]
        linarith
      dsimp only [U]; linarith
    have hV_lo : 0 < V := by
      have h1 := (abs_lt.mp hv_lt).1
      have h2 : -45 < v / (s.length / 9) := by
        rw [lt_div_iff₀ hell]
        linarith
      dsimp only [V]; linarith
    have hV_hi : V < 90 := by
      have h1 := (abs_lt.mp hv_lt).2
      have h2 : v / (s.length / 9) < 45 := by
        rw [div_lt_iff₀ hell]
        linarith
      dsimp only [V]; linarith
    let iNat : ℕ := Nat.floor U
    let jNat : ℕ := Nat.floor V
    have hi_le : (iNat : ℝ) ≤ U := Nat.floor_le hU_lo.le
    have hi_lt : U < (iNat : ℝ) + 1 := Nat.lt_floor_add_one U
    have hj_le : (jNat : ℝ) ≤ V := Nat.floor_le hV_lo.le
    have hj_lt : V < (jNat : ℝ) + 1 := Nat.lt_floor_add_one V
    have hi_fin : iNat < 90 := by
      have : (iNat : ℝ) < (90 : ℕ) := by push_cast; linarith
      exact Nat.cast_lt.mp this
    have hj_fin : jNat < 90 := by
      have : (jNat : ℝ) < (90 : ℕ) := by push_cast; linarith
      exact Nat.cast_lt.mp this
    let i : Fin 90 := ⟨iNat, hi_fin⟩
    let j : Fin 90 := ⟨jNat, hj_fin⟩
    let fu : ℝ := U - (iNat : ℝ)
    let fv : ℝ := V - (jNat : ℝ)
    have hfu0 : 0 ≤ fu := by linarith
    have hfu1 : fu < 1 := by linarith
    have hfv0 : 0 ≤ fv := by linarith
    have hfv1 : fv < 1 := by linarith
    have hp_uv0 : p 0 = s.midpoint 0 + u + v / 2 := by dsimp only [dx, u]; ring
    have hp_uv1 : p 1 = s.midpoint 1 + (Real.sqrt 3 / 2) * v := by
      dsimp only [dy, v]
      field_simp [hne3]
      ring
    have hu_eq : u = ((iNat : ℝ) - 45 + fu) * (s.length / 9) := by
      dsimp only [fu, U]
      field_simp [hell.ne']
      ring
    have hv_eq : v = ((jNat : ℝ) - 45 + fv) * (s.length / 9) := by
      dsimp only [fv, V]
      field_simp [hell.ne']
      ring
    simp only [Set.mem_iUnion]
    by_cases htri : fu + fv ≤ 1
    · refine ⟨i, j, true, ?_⟩
      let c := shearedGridCenter s i j true
      let w0 : ℝ := fv
      let w1 : ℝ := 1 - fu - fv
      let w2 : ℝ := fu
      have hv0 : equilateralVertex c (s.length / 9) true 0 ∈
          equilateralTriangle c (s.length / 9) true := subset_convexHull ℝ _ (by simp)
      have hv1 : equilateralVertex c (s.length / 9) true 1 ∈
          equilateralTriangle c (s.length / 9) true := subset_convexHull ℝ _ (by simp)
      have hv2 : equilateralVertex c (s.length / 9) true 2 ∈
          equilateralTriangle c (s.length / 9) true := subset_convexHull ℝ _ (by simp)
      have hconv : Convex ℝ (equilateralTriangle c (s.length / 9) true) := convex_convexHull ℝ _
      have hcomb : w0 • equilateralVertex c (s.length / 9) true 0 +
          w1 • equilateralVertex c (s.length / 9) true 1 +
          w2 • equilateralVertex c (s.length / 9) true 2 = p := by
        apply point_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, equilateralVertex,
            mkPoint_zero, c, shearedGridCenter, i, j, w0, w1, w2]
          rw [hp_uv0, hu_eq, hv_eq]
          simp only [ite_true]
          ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, equilateralVertex,
            mkPoint_one, c, shearedGridCenter, triSign, i, j, w0, w1, w2]
          rw [hp_uv1, hv_eq]
          simp only [ite_true]
          field_simp [hne3]
          ring_nf
          rw [hsq3]
          ring
      rw [← hcomb]
      by_cases h01 : w0 + w1 = 0
      · have hw0 : w0 = 0 := by dsimp only [w0, w1] at h01 ⊢; linarith
        have hw1 : w1 = 0 := by dsimp only [w0, w1] at h01 ⊢; linarith
        have hw2 : w2 = 1 := by dsimp only [w0, w1, w2] at h01 ⊢; linarith
        simpa [hw0, hw1, hw2] using hv2
      · have hpos01 : 0 < w0 + w1 :=
          lt_of_le_of_ne (by dsimp only [w0, w1]; linarith) (Ne.symm h01)
        have h12 : (w0 / (w0 + w1)) • equilateralVertex c (s.length / 9) true 0 +
            (w1 / (w0 + w1)) • equilateralVertex c (s.length / 9) true 1 ∈
            equilateralTriangle c (s.length / 9) true :=
          hconv hv0 hv1 (div_nonneg hfv0 hpos01.le)
            (div_nonneg (by dsimp only [w1]; linarith) hpos01.le)
            (by field_simp [hpos01.ne'])
        have hall : (w0 + w1) • ((w0 / (w0 + w1)) • equilateralVertex c (s.length / 9) true 0 +
            (w1 / (w0 + w1)) • equilateralVertex c (s.length / 9) true 1) +
            w2 • equilateralVertex c (s.length / 9) true 2 ∈
            equilateralTriangle c (s.length / 9) true :=
          hconv h12 hv2 hpos01.le hfu0 (by dsimp only [w0, w1, w2]; ring)
        have heq : (w0 + w1) • ((w0 / (w0 + w1)) • equilateralVertex c (s.length / 9) true 0 +
            (w1 / (w0 + w1)) • equilateralVertex c (s.length / 9) true 1) +
            w2 • equilateralVertex c (s.length / 9) true 2 =
            w0 • equilateralVertex c (s.length / 9) true 0 +
            w1 • equilateralVertex c (s.length / 9) true 1 +
            w2 • equilateralVertex c (s.length / 9) true 2 := by
          ext k
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hpos01.ne']
        exact heq ▸ hall
    · refine ⟨i, j, false, ?_⟩
      let c := shearedGridCenter s i j false
      let w0 : ℝ := 1 - fv
      let w1 : ℝ := 1 - fu
      let w2 : ℝ := fu + fv - 1
      have hv0 : equilateralVertex c (s.length / 9) false 0 ∈
          equilateralTriangle c (s.length / 9) false := subset_convexHull ℝ _ (by simp)
      have hv1 : equilateralVertex c (s.length / 9) false 1 ∈
          equilateralTriangle c (s.length / 9) false := subset_convexHull ℝ _ (by simp)
      have hv2 : equilateralVertex c (s.length / 9) false 2 ∈
          equilateralTriangle c (s.length / 9) false := subset_convexHull ℝ _ (by simp)
      have hconv : Convex ℝ (equilateralTriangle c (s.length / 9) false) := convex_convexHull ℝ _
      have hcomb : w0 • equilateralVertex c (s.length / 9) false 0 +
          w1 • equilateralVertex c (s.length / 9) false 1 +
          w2 • equilateralVertex c (s.length / 9) false 2 = p := by
        apply point_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, equilateralVertex,
            mkPoint_zero, c, shearedGridCenter, i, j, w0, w1, w2]
          rw [hp_uv0, hu_eq, hv_eq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, equilateralVertex,
            mkPoint_one, c, shearedGridCenter, triSign, i, j, w0, w1, w2]
          rw [hp_uv1, hv_eq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          field_simp [hne3]
          ring_nf
          rw [hsq3]
          ring
      rw [← hcomb]
      have hpos01 : 0 < w0 + w1 := by dsimp only [w0, w1]; linarith
      have h12 : (w0 / (w0 + w1)) • equilateralVertex c (s.length / 9) false 0 +
          (w1 / (w0 + w1)) • equilateralVertex c (s.length / 9) false 1 ∈
          equilateralTriangle c (s.length / 9) false :=
        hconv hv0 hv1 (div_nonneg (by dsimp only [w0]; linarith) hpos01.le)
          (div_nonneg (by dsimp only [w1]; linarith) hpos01.le)
          (by field_simp [hpos01.ne'])
      have hall : (w0 + w1) • ((w0 / (w0 + w1)) • equilateralVertex c (s.length / 9) false 0 +
          (w1 / (w0 + w1)) • equilateralVertex c (s.length / 9) false 1) +
          w2 • equilateralVertex c (s.length / 9) false 2 ∈
          equilateralTriangle c (s.length / 9) false :=
        hconv h12 hv2 hpos01.le (by dsimp only [w2]; linarith)
          (by dsimp only [w0, w1, w2]; ring)
      have heq : (w0 + w1) • ((w0 / (w0 + w1)) • equilateralVertex c (s.length / 9) false 0 +
          (w1 / (w0 + w1)) • equilateralVertex c (s.length / 9) false 1) +
          w2 • equilateralVertex c (s.length / 9) false 2 =
          w0 • equilateralVertex c (s.length / 9) false 0 +
          w1 • equilateralVertex c (s.length / 9) false 1 +
          w2 • equilateralVertex c (s.length / 9) false 2 := by
        ext k
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hpos01.ne']
      exact heq ▸ hall

/-- The family `ℬ_s` of candidate balls of radius `|s|` constructed from the sheared triangular
grid `G_T` (`main.tex:284`). -/
noncomputable def balls3Approx (s : Segment) : List Ball :=
  (List.finRange 90).flatMap fun i ↦
    (List.finRange 90).flatMap fun j ↦
      [true, false].flatMap fun up ↦
        (List.finRange 3).map fun k ↦
          threeBalls (shearedGridCenter s i j up) s.nnlength k

lemma balls3Approx_length (s : Segment) : (balls3Approx s).length = 48600 := by
  simp [balls3Approx, List.length_flatMap]

lemma balls3Approx_radius {s : Segment} {B : Ball} (hB : B ∈ balls3Approx s) :
    B.radius = s.nnlength := by
  simp only [balls3Approx, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hB
  rcases hB with ⟨_, _, _, _, k, rfl⟩
  exact threeBalls_radius _ _ k

/-- Any ball `B` of radius `|s|` whose center lies in `Q_s` is covered by three balls in `ℬ_s`. -/
theorem optimalBall_covered_by_three_balls3Approx {s : Segment} {B : Ball}
    (hc : B.center ∈ squareQs s) (hrad : (B.radius : ℝ) = s.length) :
    ∃ f : Fin 3 → Ball, (∀ k, f k ∈ balls3Approx s) ∧ B.toSet ⊆ ⋃ k : Fin 3, (f k).toSet := by
  have hcov := squareQs_subset_shearedTriangularGrid s hc
  simp only [Set.mem_iUnion] at hcov
  rcases hcov with ⟨i, j, up, hT⟩
  refine ⟨threeBalls (shearedGridCenter s i j up) s.nnlength, ?_, ?_⟩
  · intro k
    simp only [balls3Approx, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨i, j, up, by cases up <;> simp, k, rfl⟩
  · have hmink : B.toSet ⊆
        equilateralTriangle (shearedGridCenter s i j up) ((s.nnlength : ℝ) / 9) up +
          Metric.closedBall (0 : Point) (s.nnlength : ℝ) := by
      rw [Ball.toSet_eq_closedBall, hrad, Segment.coe_nnlength]
      exact obs_minkowski_sum (r := s.length) hT
    exact hmink.trans (lemma_3_approx (shearedGridCenter s i j up) s.nnlength up)

/-- The `O(n²)` 3-approximation algorithm obtained by substituting the sheared triangular grid
balls `ℬ_s` into Algorithm 1 (`main.tex:341-346`). -/
noncomputable def alg3ApproxQuadratic (S : List Segment) : TimeM ℕ ℕ :=
  maxOverSegmentsBallsTime S balls3Approx S

/-- Theorem `thm:3-approx` (approximation guarantee, `main.tex:343-346`): `alg3ApproxQuadratic`
computes a 3-approximation of the `λ`-low-density value of any duplicate-free list `S` of
segments. -/
theorem thm_3_approx_correct {S : List Segment} (hnd : S.Nodup) :
    IsApproxLowDensity 3 (segmentListToFinset S) (alg3ApproxQuadratic S).ret := by
  classical
  let Sf := segmentListToFinset S
  rw [isApproxLowDensity_iff]
  constructor
  · by_cases hne : Sf.Nonempty
    · rcases lemma_same_size Sf hne with ⟨Bopt, hopt, s, hs, hinter, hlen, _⟩
      have hopt' := (isOptimalBall_iff Sf (lowDensityValue Sf) Bopt).mp hopt
      have hc : Bopt.center ∈ squareQs s :=
        stadium_subset_squareQs s
          (optimalBall_subset_stadium hinter hlen.symm Bopt.center_mem_toSet)
      rcases optimalBall_covered_by_three_balls3Approx hc hlen.symm with ⟨f, hfmem, hfsub⟩
      have hsub : intersectingSegments Sf Bopt ⊆
          (Finset.univ : Finset (Fin 3)).biUnion (fun k ↦ intersectingSegments Sf (f k)) := by
        intro s' hs'
        rw [mem_intersectingSegments] at hs'
        have hs'i := (Segment.densityIntersects_iff s' Bopt).mp hs'.2
        rcases hs'i.2 with ⟨x, hxs', hxBopt⟩
        have hxU := hfsub hxBopt
        simp only [Set.mem_iUnion] at hxU
        rcases hxU with ⟨k, hxk⟩
        rw [Finset.mem_biUnion]
        refine ⟨k, Finset.mem_univ k, ?_⟩
        rw [mem_intersectingSegments, Segment.densityIntersects_iff]
        refine ⟨hs'.1, ?_, ⟨x, hxs', hxk⟩⟩
        rw [balls3Approx_radius (hfmem k), Segment.coe_nnlength, hlen]
        exact hs'i.1
      have hcard : lowDensityValue Sf ≤
          ∑ k : Fin 3, (intersectingSegments Sf (f k)).card := by
        rw [← hopt'.2]
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hterm : ∀ k : Fin 3,
          (intersectingSegments Sf (f k)).card ≤ (alg3ApproxQuadratic S).ret := by
        intro k
        rw [← countIntersectingTime_ret_nodup hnd (f k)]
        exact maxOverSegmentsBallsTime_ret_ge (mem_segmentListToFinset.mp hs) (hfmem k)
      calc lowDensityValue Sf
          ≤ ∑ k : Fin 3, (intersectingSegments Sf (f k)).card := hcard
        _ ≤ ∑ _k : Fin 3, (alg3ApproxQuadratic S).ret := Finset.sum_le_sum (fun k _ ↦ hterm k)
        _ = 3 * (alg3ApproxQuadratic S).ret := by simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      change lowDensityValue Sf ≤ 3 * (alg3ApproxQuadratic S).ret
      rw [hne, lowDensityValue_empty]
      exact Nat.zero_le _
  · apply maxOverSegmentsBallsTime_ret_le
    intro _ _ B _
    rw [countIntersectingTime_ret_nodup hnd B]
    exact (isLowDensity_lowDensityValue Sf).card_le B

/-- Theorem `thm:3-approx` (running time, `main.tex:343-346`): `alg3ApproxQuadratic` runs in
`O(n²)` time (`≤ 48600 n² + 48601 n`). -/
theorem thm_3_approx_time (S : List Segment) :
    (alg3ApproxQuadratic S).time ≤ 48600 * S.length ^ 2 + 48601 * S.length := by
  have h := maxOverSegmentsBallsTime_time S balls3Approx 48600
    (fun s ↦ (balls3Approx_length s).le) S
  calc (alg3ApproxQuadratic S).time
      ≤ S.length * (48600 * (S.length + 1) + 1) := h
    _ = 48600 * S.length ^ 2 + 48601 * S.length := by ring

end Papers.arxiv_2211_07039
