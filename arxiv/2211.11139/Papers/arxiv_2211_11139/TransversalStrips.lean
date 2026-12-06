module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Bisection of
   Trapezoids in Elamite Mathematics", arXiv:2211.11139 (v1), https://arxiv.org/abs/2211.11139.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2211_11139.BabylonianTrapezoid

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bisection of Trapezoids by Transversal Strips

This module formalizes the strip-partition and party-wall bisection analysis of trapezoids from
Section 4 of Heydari and Muroi (Susa Mathematical Text No. 26, Problem 4), built directly on
`EuclideanTrapezoid`:

- **Equal-width transversal subdivision**: partitioning the horizontal height `h` into `n` equal
  parts of width `h / n` produces `n - 1` interior vertical transversals of lengths `d_1, ...,
  d_{n-1}` with `d_0 = a` and `d_n = b`, satisfying `d_k = (1 - k / n) * a + (k / n) * b` via
  similar right triangles.
- **Transversal strips and partial area sums**: the `n` sub-trapezoids `Λ_1, ..., Λ_n` have areas
  `((d_{j-1} + d_j) * (h / n)) / 2`, partial left sums
  `S_k = ((k * h) / (2 * n)) * ((2 - k / n) * a + (k / n) * b)`, and complementary right sums
  `S'_k = h * (a + b) / 2 - S_k`.
- **Party-wall bisection quadratic, discriminant, and roots**: requiring strip `Λ_{k₀}`
  (`1 < k₀ < n`) to equalize the left area `S_{k₀-1}` and right area `S'_{k₀}` yields the
  quadratic equation
  `2 * (a - b) * k₀² - (4 * n * a - 2 * b + 2 * a) * k₀ + n² * (a + b) + 2 * n * a + a - b = 0`,
  its positive discriminant `Δ = 4 * (2 * n² - 1) * a² + 4 * (2 * n² - 1) * b² + 8 * a * b`, and
  the ratio root formula when `a = r * b` (`r > 1`).
- **Integer party-wall quadratic**: reduction of the rational-ratio bisection condition `a = r * b`
  to the integer quadratic equation `intPartyWallQuad r n k₀ = 0`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_11139

open Finset

namespace EuclideanTrapezoid

/-- Horizontal distance `x_k = k * h / n` of the `k`-th dividing transversal line from the left
vertical base `AD`. -/
@[expose] noncomputable def stripCutPosition (T : EuclideanTrapezoid) (n k : ℕ) : ℝ :=
  (k : ℝ) * T.height / (n : ℝ)

/-- Length `d_k` of the `k`-th dividing vertical transversal at horizontal coordinate
`k * h / n`. -/
@[expose] noncomputable def stripTransversal (T : EuclideanTrapezoid) (n k : ℕ) : ℝ :=
  T.transversalLength (T.stripCutPosition n k)

/-- At `k = 0`, the dividing transversal coincides with the left base `d_0 = a`. -/
@[simp]
theorem stripTransversal_zero (T : EuclideanTrapezoid) (n : ℕ) :
    T.stripTransversal n 0 = T.baseLeft := by
  change T.transversalLength ((0 : ℕ) * T.height / (n : ℝ)) = T.baseLeft
  simp

/-- At `k = n` (`n ≠ 0`), the dividing transversal coincides with the right base `d_n = b`. -/
@[simp]
theorem stripTransversal_self (T : EuclideanTrapezoid) {n : ℕ} (hn : n ≠ 0) :
    T.stripTransversal n n = T.baseRight := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpos : T.stripCutPosition n n = T.height := by
    simp only [stripCutPosition]
    field_simp [hn']
  simp only [stripTransversal, hpos, T.transversalLength_height]

/-- Each dividing transversal length `d_k` for `0 ≤ k ≤ n` is strictly positive. -/
theorem stripTransversal_pos (T : EuclideanTrapezoid) {n k : ℕ} (hkn : k ≤ n) :
    0 < T.stripTransversal n k := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkn
    subst hk0
    simpa using T.baseLeft_pos
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h0 : 0 ≤ T.stripCutPosition n k := by
      simp only [stripCutPosition]
      positivity [T.height_pos]
    have hle : T.stripCutPosition n k ≤ T.height := by
      simp only [stripCutPosition]
      rw [div_le_iff₀ hn_pos]
      have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
      nlinarith [T.height_pos]
    exact T.transversalLength_pos h0 hle

private theorem transversalLength_apply_eq (T : EuclideanTrapezoid) (x : ℝ) :
    T.transversalLength x =
      (1 - x / T.height) * T.baseLeft + (x / T.height) * T.baseRight :=
  rfl

private theorem lowerEdge_apply_eq (T : EuclideanTrapezoid) (x : ℝ) :
    T.lowerEdge x = (1 - x / T.height) * T.yA + (x / T.height) * T.yB :=
  rfl

private theorem upperEdge_apply_eq (T : EuclideanTrapezoid) (x : ℝ) :
    T.upperEdge x =
      (1 - x / T.height) * (T.yA + T.baseLeft) + (x / T.height) * (T.yB + T.baseRight) :=
  rfl

private theorem area_apply_eq (T : EuclideanTrapezoid) :
    T.area = (T.baseLeft + T.baseRight) * T.height / 2 :=
  rfl

/-- Closed-form affine interpolation `d_k = (1 - k / n) * a + (k / n) * b` for the `k`-th dividing
transversal length. -/
theorem stripTransversal_eq (T : EuclideanTrapezoid) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    T.stripTransversal n k =
      (1 - (k : ℝ) / (n : ℝ)) * T.baseLeft + ((k : ℝ) / (n : ℝ)) * T.baseRight := by
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hdiv : T.stripCutPosition n k / T.height = (k : ℝ) / (n : ℝ) := by
    simp only [stripCutPosition]
    field_simp [hh, hn']
  rw [stripTransversal, transversalLength_apply_eq, hdiv]

end EuclideanTrapezoid

/-- Lower similar-triangle proportionality `y₁ = (k / (n - k)) * x₁ ↔ y₁ / h_k = x₁ / h'_k` where
`h_k = k * h / n` and `h'_k = h - k * h / n`. -/
theorem similar_triangles_bottom_offset {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {h : ℝ}
    (hh : 0 < h) (y₁ x₁ : ℝ) :
    y₁ = ((k : ℝ) / ((n : ℝ) - (k : ℝ))) * x₁ ↔
      y₁ / ((k : ℝ) * h / (n : ℝ)) = x₁ / (h - (k : ℝ) * h / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hnk_ne : (n : ℝ) - (k : ℝ) ≠ 0 := ne_of_gt hnk_pos
  have hhk_ne : (k : ℝ) * h / (n : ℝ) ≠ 0 := by positivity
  have hhk'_ne : h - (k : ℝ) * h / (n : ℝ) ≠ 0 := by
    have hdiff : h - (k : ℝ) * h / (n : ℝ) = ((n : ℝ) - (k : ℝ)) * h / (n : ℝ) := by
      field_simp [hn_ne]
    rw [hdiff]
    positivity
  rw [div_eq_div_iff hhk_ne hhk'_ne]
  constructor
  · intro hy
    rw [hy]
    field_simp [hn_ne, hnk_ne]
  · intro hcross
    field_simp [hn_ne] at hcross
    rw [div_mul_eq_mul_div, eq_div_iff hnk_ne]
    exact hcross

/-- Upper similar-triangle proportionality `y₂ = (k / (n - k)) * x₂ ↔ y₂ / h_k = x₂ / h'_k` where
`h_k = k * h / n` and `h'_k = h - k * h / n`. -/
theorem similar_triangles_top_offset {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {h : ℝ}
    (hh : 0 < h) (y₂ x₂ : ℝ) :
    y₂ = ((k : ℝ) / ((n : ℝ) - (k : ℝ))) * x₂ ↔
      y₂ / ((k : ℝ) * h / (n : ℝ)) = x₂ / (h - (k : ℝ) * h / (n : ℝ)) :=
  similar_triangles_bottom_offset hk1 hkn hh y₂ x₂

/-- Algebraic deduction of `d_k = (1 - k / n) * a + (k / n) * b` from the vertical decomposition
`d_k = x₁ + x₂ + b`, `a = y₁ + y₂ + d_k`, and the two similar-triangle ratios. -/
theorem stripTransversal_of_similar_triangles {n k : ℕ} (hkn : k < n)
    {a b d_k x₁ x₂ y₁ y₂ : ℝ}
    (hd : d_k = x₁ + x₂ + b)
    (ha : a = y₁ + y₂ + d_k)
    (hy₁ : y₁ = ((k : ℝ) / ((n : ℝ) - (k : ℝ))) * x₁)
    (hy₂ : y₂ = ((k : ℝ) / ((n : ℝ) - (k : ℝ))) * x₂) :
    d_k = (1 - (k : ℝ) / (n : ℝ)) * a + ((k : ℝ) / (n : ℝ)) * b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hnk_ne : (n : ℝ) - (k : ℝ) ≠ 0 := ne_of_gt hnk_pos
  have ha' : a = d_k + ((k : ℝ) / ((n : ℝ) - (k : ℝ))) * (d_k - b) := by
    rw [ha, hy₁, hy₂, hd]
    ring
  have hclear : a * ((n : ℝ) - (k : ℝ)) =
      d_k * ((n : ℝ) - (k : ℝ)) + (k : ℝ) * (d_k - b) := by
    field_simp [hnk_ne] at ha'
    linarith
  have hnd : (n : ℝ) * d_k = ((n : ℝ) - (k : ℝ)) * a + (k : ℝ) * b := by
    linarith
  field_simp [hn_ne]
  linarith

/-- Geometric realization of the similar-triangle offsets on `EuclideanTrapezoid`: the lower and
upper vertical offsets satisfy the exact similar-triangle ratios. -/
theorem EuclideanTrapezoid.stripTransversal_similar_triangles_geom (T : EuclideanTrapezoid)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    let xk := T.stripCutPosition n k
    let y₁ := T.lowerEdge xk - T.yA
    let y₂ := (T.yA + T.baseLeft) - T.upperEdge xk
    let x₁ := T.yB - T.lowerEdge xk
    let x₂ := T.upperEdge xk - (T.yB + T.baseRight)
    T.stripTransversal n k = x₁ + x₂ + T.baseRight ∧
      T.baseLeft = y₁ + y₂ + T.stripTransversal n k ∧
      y₁ = ((k : ℝ) / ((n : ℝ) - (k : ℝ))) * x₁ ∧
      y₂ = ((k : ℝ) / ((n : ℝ) - (k : ℝ))) * x₂ := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hnk_ne : (n : ℝ) - (k : ℝ) ≠ 0 := ne_of_gt hnk_pos
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  have hdiv : T.stripCutPosition n k / T.height = (k : ℝ) / (n : ℝ) := by
    simp only [EuclideanTrapezoid.stripCutPosition]
    field_simp [hh, hn_ne]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub := T.upperEdge_sub_lowerEdge (T.stripCutPosition n k)
    simp only [EuclideanTrapezoid.stripTransversal]
    linarith
  · have hsub := T.upperEdge_sub_lowerEdge (T.stripCutPosition n k)
    simp only [EuclideanTrapezoid.stripTransversal]
    linarith
  · rw [EuclideanTrapezoid.lowerEdge_apply_eq, hdiv]
    field_simp [hn_ne, hnk_ne]
    ring
  · rw [EuclideanTrapezoid.upperEdge_apply_eq, hdiv]
    field_simp [hn_ne, hnk_ne]
    ring

namespace EuclideanTrapezoid

/-- The `j`-th transversal strip `Λ_j` (`1 ≤ j ≤ n`) of width `h / n` bounded on the left by
`d_{j-1}` and on the right by `d_j`. -/
@[expose] noncomputable def transversalStrip (T : EuclideanTrapezoid) (n j : ℕ) (hj1 : 1 ≤ j)
    (hjn : j ≤ n) : EuclideanTrapezoid where
  baseLeft := T.stripTransversal n (j - 1)
  baseRight := T.stripTransversal n j
  height := T.height / (n : ℝ)
  yA := T.lowerEdge (T.stripCutPosition n (j - 1))
  yB := T.lowerEdge (T.stripCutPosition n j)
  baseLeft_pos := T.stripTransversal_pos ((Nat.sub_le j 1).trans hjn)
  baseRight_pos := T.stripTransversal_pos hjn
  height_pos :=
    div_pos T.height_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hj1.trans hjn)))

/-- Area `((d_{j-1} + d_j) * (h / n)) / 2` of the `j`-th transversal strip `Λ_j`. -/
@[expose] noncomputable def stripArea (T : EuclideanTrapezoid) (n j : ℕ) : ℝ :=
  ((T.stripTransversal n (j - 1) + T.stripTransversal n j) * (T.height / (n : ℝ))) / 2

/-- The `EuclideanTrapezoid.area` of the `j`-th transversal strip `Λ_j` equals `T.stripArea n j`. -/
theorem transversalStrip_area_eq (T : EuclideanTrapezoid) (n j : ℕ) (hj1 : 1 ≤ j)
    (hjn : j ≤ n) :
    (T.transversalStrip n j hj1 hjn).area = T.stripArea n j := rfl

/-- The two-dimensional Lebesgue measure of the `j`-th transversal strip `Λ_j` equals
`T.stripArea n j`. -/
theorem transversalStrip_volume_eq_stripArea (T : EuclideanTrapezoid) (n j : ℕ) (hj1 : 1 ≤ j)
    (hjn : j ≤ n) :
    (MeasureTheory.volume (T.transversalStrip n j hj1 hjn).region).toReal = T.stripArea n j :=
  (T.transversalStrip n j hj1 hjn).volume_region_eq_area

/-- Partial sum `S_k = ∑_{j=1}^k Area(Λ_j)` of the areas of the first `k` transversal strips from
the left. -/
@[expose] noncomputable def leftStripSumArea (T : EuclideanTrapezoid) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, T.stripArea n j

/-- Complementary sum `S'_k = ∑_{j=k+1}^n Area(Λ_j)` of the areas of the remaining `n - k`
transversal strips on the right. -/
@[expose] noncomputable def rightStripSumArea (T : EuclideanTrapezoid) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (k + 1) n, T.stripArea n j

@[simp]
theorem leftStripSumArea_zero (T : EuclideanTrapezoid) (n : ℕ) :
    T.leftStripSumArea n 0 = 0 := by
  change ∑ j ∈ Finset.Icc 1 0, T.stripArea n j = 0
  simp

/-- Closed-form formula for the left partial strip area sum:
`S_k = ((k * h) / (2 * n)) * ((2 - k / n) * a + (k / n) * b)` for `0 < n` and `k ≤ n`. -/
theorem leftStripSumArea_eq (T : EuclideanTrapezoid) {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    T.leftStripSumArea n k =
      ((k : ℝ) * T.height / (2 * (n : ℝ))) *
        ((2 - (k : ℝ) / (n : ℝ)) * T.baseLeft + ((k : ℝ) / (n : ℝ)) * T.baseRight) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    have h1k : 1 ≤ k + 1 := Nat.le_add_left 1 k
    simp only [leftStripSumArea, Finset.sum_Icc_succ_top h1k]
    rw [← leftStripSumArea, ih hkn']
    simp only [stripArea, Nat.add_sub_cancel, T.stripTransversal_eq (Nat.ne_of_gt hn)]
    push_cast
    field_simp [hn_ne]
    ring

/-- The sum of all `n` strip areas `S_n` equals the total trapezoid area `T.area`. -/
theorem leftStripSumArea_self (T : EuclideanTrapezoid) {n : ℕ} (hn : 0 < n) :
    T.leftStripSumArea n n = T.area := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [T.leftStripSumArea_eq hn (le_refl n), area_apply_eq]
  field_simp [hn_ne]
  ring

/-- Additivity of left and right strip area sums: `S_k + S'_k = S_n`. -/
theorem leftStripSumArea_add_rightStripSumArea (T : EuclideanTrapezoid) {n k : ℕ} (hkn : k ≤ n) :
    T.leftStripSumArea n k + T.rightStripSumArea n k = T.leftStripSumArea n n := by
  simp only [leftStripSumArea, rightStripSumArea, ← Finset.Ico_add_one_right_eq_Icc]
  exact Finset.sum_Ico_consecutive (T.stripArea n) (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ n + 1)

/-- Closed-form formula for the right partial strip area sum:
`S'_k = h * (a + b) / 2 - S_k` for `0 < n` and `k ≤ n`. -/
theorem rightStripSumArea_eq (T : EuclideanTrapezoid) {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    T.rightStripSumArea n k =
      T.height * (T.baseLeft + T.baseRight) / 2 - T.leftStripSumArea n k := by
  have hsum := T.leftStripSumArea_add_rightStripSumArea hkn
  have htot := T.leftStripSumArea_self hn
  rw [area_apply_eq] at htot
  linarith

end EuclideanTrapezoid

/-- Quadratic polynomial in the party-wall index `k₀`:
`2 * (a - b) * k₀² - (4 * n * a - 2 * b + 2 * a) * k₀ + n² * (a + b) + 2 * n * a + a - b`. -/
@[expose] def partyWallQuadPoly (a b n k₀ : ℝ) : ℝ :=
  2 * (a - b) * k₀ ^ 2 - (4 * n * a - 2 * b + 2 * a) * k₀ + n ^ 2 * (a + b) + 2 * n * a + a - b

namespace EuclideanTrapezoid

/-- Equal-area condition `S_{k₀ - 1} = S'_{k₀}` across the party-wall strip `Λ_{k₀}` is equivalent
to `S_{k₀} + S_{k₀ - 1} = h * (a + b) / 2`. -/
theorem leftStripSumArea_sub_one_eq_rightStripSumArea_iff (T : EuclideanTrapezoid) {n k₀ : ℕ}
    (hn : 0 < n) (hk0n : k₀ ≤ n) :
    T.leftStripSumArea n (k₀ - 1) = T.rightStripSumArea n k₀ ↔
      T.leftStripSumArea n k₀ + T.leftStripSumArea n (k₀ - 1) =
        T.height * (T.baseLeft + T.baseRight) / 2 := by
  rw [T.rightStripSumArea_eq hn hk0n]
  constructor <;> intro h <;> linarith

/-- Equal-area party-wall bisection `S_{k₀ - 1} = S'_{k₀}` for `2 < n` and `1 < k₀ < n` is
equivalent to the vanishing of `partyWallQuadPoly T.baseLeft T.baseRight n k₀`. -/
theorem partyWallBisection_iff_quadratic (T : EuclideanTrapezoid) {n k₀ : ℕ} (hn : 2 < n)
    (hk0 : 1 < k₀) (hk0n : k₀ < n) :
    T.leftStripSumArea n (k₀ - 1) = T.rightStripSumArea n k₀ ↔
      partyWallQuadPoly T.baseLeft T.baseRight (n : ℝ) (k₀ : ℝ) = 0 := by
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hh_ne : T.height ≠ 0 := ne_of_gt T.height_pos
  have hk0_le : k₀ ≤ n := Nat.le_of_lt hk0n
  have hk0_sub_le : k₀ - 1 ≤ n := by omega
  rw [T.leftStripSumArea_sub_one_eq_rightStripSumArea_iff hn_pos hk0_le,
    T.leftStripSumArea_eq hn_pos hk0_le, T.leftStripSumArea_eq hn_pos hk0_sub_le]
  have hcast : ((k₀ - 1 : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ k₀ by omega), Nat.cast_one]
  rw [hcast]
  have hscale : T.height / (2 * (n : ℝ) ^ 2) ≠ 0 := by positivity [T.height_pos]
  have hid :
      ((k₀ : ℝ) * T.height / (2 * (n : ℝ))) *
          ((2 - (k₀ : ℝ) / (n : ℝ)) * T.baseLeft + ((k₀ : ℝ) / (n : ℝ)) * T.baseRight) +
        (((k₀ : ℝ) - 1) * T.height / (2 * (n : ℝ))) *
          ((2 - ((k₀ : ℝ) - 1) / (n : ℝ)) * T.baseLeft +
            (((k₀ : ℝ) - 1) / (n : ℝ)) * T.baseRight) -
        T.height * (T.baseLeft + T.baseRight) / 2 =
      -(T.height / (2 * (n : ℝ) ^ 2)) *
        partyWallQuadPoly T.baseLeft T.baseRight (n : ℝ) (k₀ : ℝ) := by
    simp only [partyWallQuadPoly]
    field_simp [hn_ne]
    ring
  constructor
  · intro h
    have hdiff :
        -(T.height / (2 * (n : ℝ) ^ 2)) *
          partyWallQuadPoly T.baseLeft T.baseRight (n : ℝ) (k₀ : ℝ) = 0 := by
      linarith
    rcases mul_eq_zero.mp hdiff with hneg | hpoly
    · exact False.elim (hscale (neg_eq_zero.mp hneg))
    · exact hpoly
  · intro hpoly
    rw [hpoly, mul_zero] at hid
    linarith

end EuclideanTrapezoid

/-- Discriminant `Δ = 4 * (2 * n² - 1) * a² + 4 * (2 * n² - 1) * b² + 8 * a * b` of the party-wall
quadratic polynomial. -/
@[expose] def partyWallDiscriminant (a b n : ℝ) : ℝ :=
  4 * (2 * n ^ 2 - 1) * a ^ 2 + 4 * (2 * n ^ 2 - 1) * b ^ 2 + 8 * a * b

/-- Algebraic identity equating the quadratic discriminant `B² - 4AC` of `partyWallQuadPoly` to
`partyWallDiscriminant a b n`. -/
theorem partyWallDiscriminant_eq (a b n : ℝ) :
    (4 * n * a - 2 * b + 2 * a) ^ 2 -
        4 * (2 * (a - b)) * (n ^ 2 * (a + b) + 2 * n * a + a - b) =
      partyWallDiscriminant a b n := by
  simp only [partyWallDiscriminant]
  ring

/-- Positivity of the party-wall discriminant `Δ > 0` for `n > 1` and positive base lengths
`a, b > 0`. -/
theorem partyWallDiscriminant_pos {a b n : ℝ} (hn : 1 < n) (ha : 0 < a) (hb : 0 < b) :
    0 < partyWallDiscriminant a b n := by
  simp only [partyWallDiscriminant]
  have hn2 : 1 < n ^ 2 := by nlinarith
  have h1 : 0 < 4 * (2 * n ^ 2 - 1) * a ^ 2 := by nlinarith [sq_pos_of_pos ha]
  have h2 : 0 < 4 * (2 * n ^ 2 - 1) * b ^ 2 := by nlinarith [sq_pos_of_pos hb]
  have h3 : 0 < 8 * a * b := by positivity
  linarith

/-- Normalized discriminant factor `(2 * n² - 1) * (r² + 1) + 2 * r` when `a = r * b`. -/
@[expose] def ratioDiscriminantCore (r n : ℝ) : ℝ :=
  (2 * n ^ 2 - 1) * (r ^ 2 + 1) + 2 * r

/-- Discriminant factorization `Δ = 4 * b² * ((2 * n² - 1) * (r² + 1) + 2 * r)` when `a = b * r`. -/
theorem partyWallDiscriminant_ratio_eq (b r n : ℝ) :
    partyWallDiscriminant (b * r) b n = 4 * b ^ 2 * ratioDiscriminantCore r n := by
  simp only [partyWallDiscriminant, ratioDiscriminantCore]
  ring

/-- Positivity of `ratioDiscriminantCore r n` for `r > 1` and `n > 1`. -/
theorem ratioDiscriminantCore_pos {r n : ℝ} (hr : 1 < r) (hn : 1 < n) :
    0 < ratioDiscriminantCore r n := by
  simp only [ratioDiscriminantCore]
  have hn2 : 1 < n ^ 2 := by nlinarith
  nlinarith

/-- Explicit root formula for `partyWallQuadPoly (b * r) b n k₀ = 0` when `0 < b`, `1 < r`, and
`1 < n`: `k₀ = ((2 * n + 1) * r - 1 ± √((2 * n² - 1) * (r² + 1) + 2 * r)) / (2 * (r - 1))`. -/
theorem partyWallRoot_formula {b r n k₀ : ℝ} (hb : 0 < b) (hr : 1 < r) (hn : 1 < n) :
    partyWallQuadPoly (b * r) b n k₀ = 0 ↔
      k₀ = ((2 * n + 1) * r - 1 + Real.sqrt (ratioDiscriminantCore r n)) / (2 * (r - 1)) ∨
        k₀ = ((2 * n + 1) * r - 1 - Real.sqrt (ratioDiscriminantCore r n)) / (2 * (r - 1)) := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hr_sub : r - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hr)
  have h2r_sub : 2 * (r - 1) ≠ 0 := mul_ne_zero two_ne_zero hr_sub
  have hcore_nonneg : 0 ≤ ratioDiscriminantCore r n := le_of_lt (ratioDiscriminantCore_pos hr hn)
  have hsq : Real.sqrt (ratioDiscriminantCore r n) ^ 2 = ratioDiscriminantCore r n :=
    Real.sq_sqrt hcore_nonneg
  have hfactor :
      partyWallQuadPoly (b * r) b n k₀ =
        b * (2 * (r - 1) * k₀ ^ 2 - 2 * ((2 * n + 1) * r - 1) * k₀ +
          n ^ 2 * (r + 1) + (2 * n + 1) * r - 1) := by
    simp only [partyWallQuadPoly]
    ring
  have hcomplete :
      2 * (r - 1) * (2 * (r - 1) * k₀ ^ 2 - 2 * ((2 * n + 1) * r - 1) * k₀ +
        n ^ 2 * (r + 1) + (2 * n + 1) * r - 1) =
      (2 * (r - 1) * k₀ - ((2 * n + 1) * r - 1)) ^ 2 -
        Real.sqrt (ratioDiscriminantCore r n) ^ 2 := by
    rw [hsq]
    simp only [ratioDiscriminantCore]
    ring
  rw [hfactor, mul_eq_zero, or_iff_right hb_ne]
  have hmul_iff :
      2 * (r - 1) * k₀ ^ 2 - 2 * ((2 * n + 1) * r - 1) * k₀ +
        n ^ 2 * (r + 1) + (2 * n + 1) * r - 1 = 0 ↔
      (2 * (r - 1) * k₀ - ((2 * n + 1) * r - 1)) ^ 2 =
        Real.sqrt (ratioDiscriminantCore r n) ^ 2 := by
    constructor
    · intro h
      rw [h, mul_zero] at hcomplete
      linarith
    · intro h
      have h0 :
          2 * (r - 1) * (2 * (r - 1) * k₀ ^ 2 - 2 * ((2 * n + 1) * r - 1) * k₀ +
            n ^ 2 * (r + 1) + (2 * n + 1) * r - 1) = 0 := by
        linarith
      exact (mul_eq_zero.mp h0).resolve_left h2r_sub
  rw [hmul_iff, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (hplus | hminus)
    · left
      field_simp [h2r_sub]
      linarith
    · right
      field_simp [h2r_sub]
      linarith
  · rintro (hplus | hminus)
    · left
      field_simp [h2r_sub] at hplus
      linarith
    · right
      field_simp [h2r_sub] at hminus
      linarith

/-- Because the `+` branch root exceeds `n`, any solution `k₀ < n` for `1 < r` and `1 < n` must
take the `-` branch root. -/
theorem partyWallRoot_sub_of_lt_n {b r n k₀ : ℝ} (hb : 0 < b) (hr : 1 < r) (hn : 1 < n)
    (hk0n : k₀ < n) (hroot : partyWallQuadPoly (b * r) b n k₀ = 0) :
    k₀ = ((2 * n + 1) * r - 1 - Real.sqrt (ratioDiscriminantCore r n)) / (2 * (r - 1)) := by
  rcases (partyWallRoot_formula hb hr hn).mp hroot with hplus | hminus
  · exfalso
    have hr_pos : 0 < 2 * (r - 1) := by linarith
    have hs_nonneg : 0 ≤ Real.sqrt (ratioDiscriminantCore r n) := Real.sqrt_nonneg _
    have hmul : k₀ * (2 * (r - 1)) =
        (2 * n + 1) * r - 1 + Real.sqrt (ratioDiscriminantCore r n) := by
      rw [hplus, div_mul_cancel₀ _ (ne_of_gt hr_pos)]
    nlinarith
  · exact hminus

/-- Integer quadratic polynomial governing the party-wall index `k₀` when `a = r * b`. -/
@[expose] def intPartyWallQuad (r n k₀ : ℤ) : ℤ :=
  2 * (r - 1) * k₀ ^ 2 - ((4 * n + 2) * r - 2) * k₀ + n ^ 2 * (r + 1) + (2 * n + 1) * r - 1

/-- Completing-the-square identity for `intPartyWallQuad`:
`(((2 * n + 1) * r - 1) - 2 * (r - 1) * k₀)² - ((2 * n² - 1) * (r² + 1) + 2 * r) =
  2 * (r - 1) * intPartyWallQuad r n k₀`. -/
theorem intPartyWallQuad_complete_square (r n k₀ : ℤ) :
    (((2 * n + 1) * r - 1) - 2 * (r - 1) * k₀) ^ 2 -
        ((2 * n ^ 2 - 1) * (r ^ 2 + 1) + 2 * r) =
      2 * (r - 1) * intPartyWallQuad r n k₀ := by
  simp only [intPartyWallQuad]
  ring

/-- Equivalence between the real party-wall quadratic at `a = b * r` (`b > 0`) and the integer
polynomial `intPartyWallQuad r n k₀ = 0`. -/
theorem partyWallQuadPoly_ratio_iff_int {b : ℝ} (hb : 0 < b) (r n k₀ : ℕ) :
    partyWallQuadPoly (b * (r : ℝ)) b (n : ℝ) (k₀ : ℝ) = 0 ↔
      intPartyWallQuad (r : ℤ) (n : ℤ) (k₀ : ℤ) = 0 := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hid :
      partyWallQuadPoly (b * (r : ℝ)) b (n : ℝ) (k₀ : ℝ) =
        b * ((intPartyWallQuad (r : ℤ) (n : ℤ) (k₀ : ℤ) : ℤ) : ℝ) := by
    simp only [partyWallQuadPoly, intPartyWallQuad]
    push_cast
    ring
  rw [hid, mul_eq_zero, or_iff_right hb_ne, Int.cast_eq_zero]

end Papers.arxiv_2211_11139
