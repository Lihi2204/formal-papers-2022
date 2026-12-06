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

public import Mathlib.Data.Rat.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.SmoothNumbers
public import Papers.arxiv_2211_11139.BabylonianTrapezoid
public import Papers.arxiv_2211_11139.StripClassification
public import Papers.arxiv_2211_11139.TransversalStrips

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourth Problem of Susa Mathematical Text No. 26

This module formalizes the geometric analysis, sexagesimal calculations, and regular-number
optimality of the fourth problem of Susa Mathematical Text No. 26 from Heydari and Muroi:

- **Sexagesimal place-value helpers**: exact rational representations `sexagFrac d₀ d₁ d₂`
  (`d₀ + d₁ / 60 + d₂ / 3600`) and `sexagInt d₂ d₁ d₀` (`d₂ * 3600 + d₁ * 60 + d₀`) for the
  Babylonian and Elamite sexagesimal numbers appearing on the obverse and reverse of the tablet.
- **General party-wall partition of a right trapezoid**: for a right trapezoid `ABCD` with parallel
  bases `a`, `b` and height `h` partitioned into left land `AKLD` of width `h₁`, a dividing party
  wall `KMNL` of thickness `h₀`, and right land `MBCN` of width `h₂` (`h₁ + h₀ + h₂ = h`), we
  establish the similar-triangle edge difference `x = c - e = (h₀ / h) * (a - b)`, the midline
  average `d̄ = (c + e) / 2`, the wall area `S₀ = h₀ * d̄`, the edge formulas
  `c = d̄ + x / 2` and `e = d̄ - x / 2`, and total area additivity.
- **Obverse and reverse tablet calculations**: geometric square-difference identity
  `a² - d(x)² = 2 * ((a - b) / h) * S_{AEFD}`, exact sexagesimal verification of the obverse
  transversal problems (`a = 130, b = 30, h = 225` giving `d = 50`, intact Problem 2 arithmetic,
  and `a = 35, b = 5` giving `d = 25`), metrological conversion `1 kùš 6 šu-si = 0;6 nindan`, and
  the reverse party-wall inheritance problem (`a = 1;40`, `b = 0;20`, `h = 1`, `h₁ = 0;18`,
  `h₀ = 0;6`, `h₂ = 0;36`), proving irrationality and six-place sexagesimal bounds
  `1;12,6,39,41,30 < √13 / 3 < 1;12,6,39,41,31` for the Babylonian line bisector `√(13/9)`, while
  the party-wall midline `d̄ = 1;12 = 6/5`, wall edges `c = 1;16` and `e = 1;8`, wall area
  `S₀ = 0;7,12`, and shares `S_{AKLD} = S_{MBCN} = 0;26,24` are exact and sum to `1`.
- **Coincidence with the `(n, k₀) = (10, 4)` strip partition and regular-number optimality**:
  identification of the Susa partition with the fourth strip of the `n = 10` uniform subdivision,
  characterization of `5`-smooth (Babylonian regular) numbers `Nat.smoothNumbers 6` as products
  `2 ^ p * 3 ^ q * 5 ^ r`, proof that `(r, n, k₀) = (5, 10, 4)` uniquely minimizes `n` among
  the acceptable regular solutions with single-digit base ratio `r ≤ 9` (or regular ratio `r`),
  and the unrestricted regular-`n` counterexample `(17, 8, 3)` with `8 < 10`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_11139

private theorem toEuclideanTrapezoid_baseLeft (T : RightTrapezoid) :
    T.toEuclideanTrapezoid.baseLeft = T.baseLeft := rfl

private theorem toEuclideanTrapezoid_baseRight (T : RightTrapezoid) :
    T.toEuclideanTrapezoid.baseRight = T.baseRight := rfl

private theorem toEuclideanTrapezoid_height (T : RightTrapezoid) :
    T.toEuclideanTrapezoid.height = T.height := rfl

private theorem transversalLength_apply (T : EuclideanTrapezoid) (x : ℝ) :
    T.transversalLength x =
      (1 - x / T.height) * T.baseLeft + (x / T.height) * T.baseRight := rfl

private theorem area_apply (T : EuclideanTrapezoid) :
    T.area = (T.baseLeft + T.baseRight) * T.height / 2 := rfl

private theorem stripArea_apply (T : EuclideanTrapezoid) (n j : ℕ) :
    T.stripArea n j =
      ((T.stripTransversal n (j - 1) + T.stripTransversal n j) * (T.height / (n : ℝ))) / 2 := rfl

/-! ### Sexagesimal Place-Value Helpers -/

/-- Exact rational value `d₀ + d₁ / 60 + d₂ / 3600` of a sexagesimal fraction `d₀;d₁,d₂`. -/
@[expose] def sexagFrac (d₀ d₁ d₂ : ℚ) : ℚ :=
  d₀ + d₁ / 60 + d₂ / 3600

/-- Exact rational value `d₂ * 3600 + d₁ * 60 + d₀` of a three-place sexagesimal integer
`d₂,d₁,d₀`. -/
@[expose] def sexagInt (d₂ d₁ d₀ : ℚ) : ℚ :=
  d₂ * 3600 + d₁ * 60 + d₀

/-- Evaluation of `sexagFrac 1 40 0 = 5 / 3` (`1;40`). -/
theorem sexagFrac_1_40 : sexagFrac 1 40 0 = 5 / 3 := by
  norm_num [sexagFrac]

/-- Evaluation of `sexagFrac 0 20 0 = 1 / 3` (`0;20`). -/
theorem sexagFrac_0_20 : sexagFrac 0 20 0 = 1 / 3 := by
  norm_num [sexagFrac]

/-- Evaluation of `sexagFrac 0 6 0 = 1 / 10` (`0;6`). -/
theorem sexagFrac_0_6 : sexagFrac 0 6 0 = 1 / 10 := by
  norm_num [sexagFrac]

/-- Evaluation of `sexagFrac 0 8 0 = 2 / 15` (`0;8`). -/
theorem sexagFrac_0_8 : sexagFrac 0 8 0 = 2 / 15 := by
  norm_num [sexagFrac]

/-- Evaluation of `sexagFrac 0 4 0 = 1 / 15` (`0;4`). -/
theorem sexagFrac_0_4 : sexagFrac 0 4 0 = 1 / 15 := by
  norm_num [sexagFrac]

/-- Evaluation of `sexagFrac 1 12 0 = 6 / 5` (`1;12`). -/
theorem sexagFrac_1_12 : sexagFrac 1 12 0 = 6 / 5 := by
  norm_num [sexagFrac]

/-- Evaluation of `sexagFrac 1 16 0 = 19 / 15` (`1;16`). -/
theorem sexagFrac_1_16 : sexagFrac 1 16 0 = 19 / 15 := by
  norm_num [sexagFrac]

/-- Evaluation of `sexagFrac 1 8 0 = 17 / 15` (`1;8`). -/
theorem sexagFrac_1_8 : sexagFrac 1 8 0 = 17 / 15 := by
  norm_num [sexagFrac]

/-- Evaluation of `sexagFrac 0 7 12 = 3 / 25` (`0;7,12`). -/
theorem sexagFrac_0_7_12 : sexagFrac 0 7 12 = 3 / 25 := by
  norm_num [sexagFrac]

/-- Evaluation of `sexagFrac 0 26 24 = 11 / 25` (`0;26,24`). -/
theorem sexagFrac_0_26_24 : sexagFrac 0 26 24 = 11 / 25 := by
  norm_num [sexagFrac]

/-- Evaluation of `sexagFrac 0 18 0 = 3 / 10` (`0;18`). -/
theorem sexagFrac_0_18 : sexagFrac 0 18 0 = 3 / 10 := by
  norm_num [sexagFrac]

/-- Evaluation of `sexagFrac 0 36 0 = 3 / 5` (`0;36`). -/
theorem sexagFrac_0_36 : sexagFrac 0 36 0 = 3 / 5 := by
  norm_num [sexagFrac]

/-- Evaluation of `sexagInt 0 2 10 = 130` (`2,10`). -/
theorem sexagInt_2_10 : sexagInt 0 2 10 = 130 := by
  norm_num [sexagInt]

/-- Evaluation of `sexagInt 0 3 45 = 225` (`3,45`). -/
theorem sexagInt_3_45 : sexagInt 0 3 45 = 225 := by
  norm_num [sexagInt]

/-- Evaluation of `sexagInt 4 41 40 = 16900` (`4,41,40`). -/
theorem sexagInt_4_41_40 : sexagInt 4 41 40 = 16900 := by
  norm_num [sexagInt]

/-- Evaluation of `sexagInt 0 41 40 = 2500` (`41,40`). -/
theorem sexagInt_41_40 : sexagInt 0 41 40 = 2500 := by
  norm_num [sexagInt]

/-- Evaluation of `sexagInt 0 20 25 = 1225` (`20,25`). -/
theorem sexagInt_20_25 : sexagInt 0 20 25 = 1225 := by
  norm_num [sexagInt]

/-- Evaluation of `sexagInt 0 10 25 = 625` (`10,25`). -/
theorem sexagInt_10_25 : sexagInt 0 10 25 = 625 := by
  norm_num [sexagInt]

/-! ### General Party-Wall Partition of a Right Trapezoid -/

/-- A partition of a right trapezoid `ABCD` of height `h` into a left strip `AKLD` of width `h₁`,
a dividing party wall `KMNL` of thickness `h₀`, and a right strip `MBCN` of width `h₂`
satisfying `h₁ + h₀ + h₂ = h`. -/
@[ext]
structure PartyWallPartition (T : RightTrapezoid) where
  /-- Horizontal width `h₁ = DL` of the left brother's land `AKLD`. -/
  h₁ : ℝ
  /-- Horizontal thickness `h₀ = LN` of the dividing party wall `KMNL`. -/
  h₀ : ℝ
  /-- Horizontal width `h₂ = NC` of the right brother's land `MBCN`. -/
  h₂ : ℝ
  /-- Positivity of the left strip width `h₁`. -/
  h₁_pos : 0 < h₁
  /-- Positivity of the party-wall thickness `h₀`. -/
  h₀_pos : 0 < h₀
  /-- Positivity of the right strip width `h₂`. -/
  h₂_pos : 0 < h₂
  /-- Partition identity `h₁ + h₀ + h₂ = T.height`. -/
  width_sum : h₁ + h₀ + h₂ = T.height

namespace PartyWallPartition

variable {T : RightTrapezoid}

/-- Length `c = LK` of the left vertical edge of the party wall at horizontal coordinate `h₁`. -/
@[expose] noncomputable def leftWallEdge (P : PartyWallPartition T) : ℝ :=
  T.toEuclideanTrapezoid.transversalLength P.h₁

/-- Length `e = NM` of the right vertical edge of the party wall at horizontal coordinate
`h₁ + h₀`. -/
@[expose] noncomputable def rightWallEdge (P : PartyWallPartition T) : ℝ :=
  T.toEuclideanTrapezoid.transversalLength (P.h₁ + P.h₀)

/-- Length `d̄ = FE` of the middle line bisecting the thickness of the party wall at horizontal
coordinate `h₁ + h₀ / 2`. -/
@[expose] noncomputable def wallMidline (P : PartyWallPartition T) : ℝ :=
  T.toEuclideanTrapezoid.transversalLength (P.h₁ + P.h₀ / 2)

/-- Difference `x = c - e = GK` between the left and right edges of the party wall. -/
@[expose] noncomputable def wallEdgeDiff (P : PartyWallPartition T) : ℝ :=
  P.leftWallEdge - P.rightWallEdge

/-- Base area `S₀ = ((c + e) * h₀) / 2` of the party-wall trapezoid `KMNL`. -/
@[expose] noncomputable def wallArea (P : PartyWallPartition T) : ℝ :=
  ((P.leftWallEdge + P.rightWallEdge) * P.h₀) / 2

/-- Area `S_{AKLD} = ((a + c) * h₁) / 2` of the left brother's trapezoidal land `AKLD`. -/
@[expose] noncomputable def leftLandArea (P : PartyWallPartition T) : ℝ :=
  ((T.baseLeft + P.leftWallEdge) * P.h₁) / 2

/-- Area `S_{MBCN} = ((e + b) * h₂) / 2` of the right brother's trapezoidal land `MBCN`. -/
@[expose] noncomputable def rightLandArea (P : PartyWallPartition T) : ℝ :=
  ((P.rightWallEdge + T.baseRight) * P.h₂) / 2

/-- Positivity of the left party-wall edge `c = LK > 0`. -/
theorem leftWallEdge_pos (P : PartyWallPartition T) : 0 < P.leftWallEdge := by
  have hle : P.h₁ ≤ T.toEuclideanTrapezoid.height := by
    rw [toEuclideanTrapezoid_height]
    linarith [P.h₀_pos, P.h₂_pos, P.width_sum]
  exact T.toEuclideanTrapezoid.transversalLength_pos (le_of_lt P.h₁_pos) hle

/-- Positivity of the right party-wall edge `e = NM > 0`. -/
theorem rightWallEdge_pos (P : PartyWallPartition T) : 0 < P.rightWallEdge := by
  have hpos : 0 ≤ P.h₁ + P.h₀ := by linarith [P.h₁_pos, P.h₀_pos]
  have hle : P.h₁ + P.h₀ ≤ T.toEuclideanTrapezoid.height := by
    rw [toEuclideanTrapezoid_height]
    linarith [P.h₂_pos, P.width_sum]
  exact T.toEuclideanTrapezoid.transversalLength_pos hpos hle

/-- Positivity of the party-wall middle line `d̄ = FE > 0`. -/
theorem wallMidline_pos (P : PartyWallPartition T) : 0 < P.wallMidline := by
  have hpos : 0 ≤ P.h₁ + P.h₀ / 2 := by linarith [P.h₁_pos, P.h₀_pos]
  have hle : P.h₁ + P.h₀ / 2 ≤ T.toEuclideanTrapezoid.height := by
    rw [toEuclideanTrapezoid_height]
    linarith [P.h₀_pos, P.h₂_pos, P.width_sum]
  exact T.toEuclideanTrapezoid.transversalLength_pos hpos hle

/-- Left brother's sub-trapezoid `AKLD` realized as a `EuclideanTrapezoid`. -/
@[expose] noncomputable def leftTrapezoid (P : PartyWallPartition T) : EuclideanTrapezoid where
  baseLeft := T.baseLeft
  baseRight := P.leftWallEdge
  height := P.h₁
  yA := -T.baseLeft
  yB := -P.leftWallEdge
  baseLeft_pos := T.baseLeft_pos
  baseRight_pos := P.leftWallEdge_pos
  height_pos := P.h₁_pos

/-- Party-wall sub-trapezoid `KMNL` realized as a `EuclideanTrapezoid`. -/
@[expose] noncomputable def wallTrapezoid (P : PartyWallPartition T) : EuclideanTrapezoid where
  baseLeft := P.leftWallEdge
  baseRight := P.rightWallEdge
  height := P.h₀
  yA := -P.leftWallEdge
  yB := -P.rightWallEdge
  baseLeft_pos := P.leftWallEdge_pos
  baseRight_pos := P.rightWallEdge_pos
  height_pos := P.h₀_pos

/-- Right brother's sub-trapezoid `MBCN` realized as a `EuclideanTrapezoid`. -/
@[expose] noncomputable def rightTrapezoid (P : PartyWallPartition T) : EuclideanTrapezoid where
  baseLeft := P.rightWallEdge
  baseRight := T.baseRight
  height := P.h₂
  yA := -P.rightWallEdge
  yB := -T.baseRight
  baseLeft_pos := P.rightWallEdge_pos
  baseRight_pos := T.baseRight_pos
  height_pos := P.h₂_pos

@[simp]
theorem leftTrapezoid_area (P : PartyWallPartition T) :
    P.leftTrapezoid.area = P.leftLandArea := rfl

@[simp]
theorem wallTrapezoid_area (P : PartyWallPartition T) :
    P.wallTrapezoid.area = P.wallArea := rfl

@[simp]
theorem rightTrapezoid_area (P : PartyWallPartition T) :
    P.rightTrapezoid.area = P.rightLandArea := rfl

/-- Similar-triangle proportion `x / h₀ = (a - b) / h` from right triangles `△MGK` and `△ABH`. -/
theorem wallEdgeDiff_similar_triangles (P : PartyWallPartition T) :
    P.wallEdgeDiff / P.h₀ = (T.baseLeft - T.baseRight) / T.height := by
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  have hh₀ : P.h₀ ≠ 0 := ne_of_gt P.h₀_pos
  simp only [wallEdgeDiff, leftWallEdge, rightWallEdge, transversalLength_apply,
    toEuclideanTrapezoid_baseLeft, toEuclideanTrapezoid_baseRight, toEuclideanTrapezoid_height]
  field_simp [hh, hh₀]
  ring

/-- Edge difference formula `x = c - e = (h₀ / h) * (a - b)`. -/
theorem wallEdgeDiff_eq (P : PartyWallPartition T) :
    P.wallEdgeDiff = (P.h₀ / T.height) * (T.baseLeft - T.baseRight) := by
  have hh₀ : P.h₀ ≠ 0 := ne_of_gt P.h₀_pos
  have hsim := P.wallEdgeDiff_similar_triangles
  field_simp [hh₀] at hsim ⊢
  linarith

/-- Similar-triangle ratio `(c - d̄) / (h₀ / 2) = (d̄ - e) / (h₀ / 2)` for the party-wall
middle line. -/
theorem wallMidline_similar_triangles (P : PartyWallPartition T) :
    (P.leftWallEdge - P.wallMidline) / (P.h₀ / 2) =
      (P.wallMidline - P.rightWallEdge) / (P.h₀ / 2) := by
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  have hh₀ : P.h₀ ≠ 0 := ne_of_gt P.h₀_pos
  simp only [leftWallEdge, rightWallEdge, wallMidline, transversalLength_apply,
    toEuclideanTrapezoid_baseLeft, toEuclideanTrapezoid_baseRight, toEuclideanTrapezoid_height]
  field_simp [hh, hh₀]
  ring

/-- Arithmetic-mean formula `d̄ = (c + e) / 2` for the middle line of the party wall. -/
theorem wallMidline_eq_avg (P : PartyWallPartition T) :
    P.wallMidline = (P.leftWallEdge + P.rightWallEdge) / 2 := by
  have hh₀ : P.h₀ ≠ 0 := ne_of_gt P.h₀_pos
  have hsim := P.wallMidline_similar_triangles
  have hdiff : P.leftWallEdge - P.wallMidline = P.wallMidline - P.rightWallEdge := by
    field_simp [hh₀] at hsim
    linarith
  linarith

/-- Party-wall area formula `S₀ = h₀ * d̄`. -/
theorem wallArea_eq (P : PartyWallPartition T) :
    P.wallArea = P.h₀ * P.wallMidline := by
  rw [wallArea, P.wallMidline_eq_avg]
  ring

/-- Expressions `c = d̄ + x / 2` and `e = d̄ - x / 2` for the party-wall edges in terms of the
middle line `d̄` and edge difference `x`. -/
theorem wallEdges_from_midline (P : PartyWallPartition T) :
    P.leftWallEdge = P.wallMidline + P.wallEdgeDiff / 2 ∧
      P.rightWallEdge = P.wallMidline - P.wallEdgeDiff / 2 := by
  have hmid := P.wallMidline_eq_avg
  simp only [wallEdgeDiff]
  constructor <;> linarith

/-- Additivity of the three-part partition:
`S_{MBCN} + S₀ + S_{AKLD} = S_{ABCD}`. -/
theorem totalArea_partition (P : PartyWallPartition T) :
    P.rightLandArea + P.wallArea + P.leftLandArea = T.toEuclideanTrapezoid.area := by
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  have hh₂ : P.h₂ = T.height - P.h₁ - P.h₀ := by linarith [P.width_sum]
  simp only [rightLandArea, wallArea, leftLandArea, leftWallEdge, rightWallEdge,
    area_apply, transversalLength_apply, toEuclideanTrapezoid_baseLeft,
    toEuclideanTrapezoid_baseRight, toEuclideanTrapezoid_height, hh₂]
  field_simp [hh]
  ring

end PartyWallPartition

/-! ### Susa Mathematical Text No. 26: Obverse and Reverse Calculations -/

/-- Geometric square-difference identity for the left sub-trapezoid cut at horizontal distance `x`:
`a ^ 2 - d(x) ^ 2 = 2 * ((a - b) / h) * S_{AEFD}`. -/
theorem trapezoid_leftSub_sq_diff (T : EuclideanTrapezoid) {x : ℝ}
    (hx0 : 0 < x) (hxh : x < T.height) :
    T.baseLeft ^ 2 - (T.transversalLength x) ^ 2 =
      2 * ((T.baseLeft - T.baseRight) / T.height) * (T.leftSubTrapezoid x hx0 hxh).area := by
  have hh : T.height ≠ 0 := ne_of_gt T.height_pos
  rw [T.leftSubTrapezoid_area x hx0 hxh, T.transversalLength_eq x]
  field_simp [hh]
  ring

/-- Obverse Problem 1 (`a = 2,10 = 130`, `b = 30`, `h = 3,45 = 225`): verifies
`a - b = 100`, `(1 / 225) * 100 = 4 / 9`, `2 * (4 / 9) * 16200 = 14400`,
`130 ^ 2 - 14400 = 2500`, and `√2500 = 50`. -/
theorem smt26_obverse_problem1 :
    let a : ℝ := (sexagInt 0 2 10 : ℚ)
    let b : ℝ := 30
    let h : ℝ := (sexagInt 0 3 45 : ℚ)
    a - b = 100 ∧
      (1 / h) * (a - b) = 4 / 9 ∧
      2 * ((1 / h) * (a - b)) * 16200 = 14400 ∧
      a ^ 2 - 14400 = (sexagInt 0 41 40 : ℚ) ∧
      Real.sqrt (a ^ 2 - 14400) = 50 := by
  dsimp only
  have hdiff : ((sexagInt 0 2 10 : ℚ) : ℝ) - 30 = 100 := by norm_num [sexagInt]
  have hrecip : (1 / ((sexagInt 0 3 45 : ℚ) : ℝ)) * (((sexagInt 0 2 10 : ℚ) : ℝ) - 30) = 4 / 9 := by
    norm_num [sexagInt]
  have hsub : ((sexagInt 0 2 10 : ℚ) : ℝ) ^ 2 - 14400 = 50 ^ 2 := by
    norm_num [sexagInt]
  refine ⟨hdiff, hrecip, ?_, ?_, ?_⟩
  · norm_num [sexagInt]
  · norm_num [sexagInt]
  · rw [hsub]
    exact Real.sqrt_sq (by norm_num)

/-- Exact sexagesimal intermediate arithmetic for the first obverse transversal calculation:
`0;0,16 = 1 / 3,45`, `0;0,16 * 1,40 = 0;26,40`, `2 * 0;26,40 = 0;53,20`,
`0;53,20 * 4,30,0 = 4,0,0`, `(2,10) ^ 2 = 4,41,40`, and `4,41,40 - 4,0,0 = 41,40`. -/
theorem smt26_obverse_problem1_sexag :
    sexagFrac 0 0 16 = 1 / sexagInt 0 3 45 ∧
      sexagFrac 0 0 16 * sexagInt 0 1 40 = sexagFrac 0 26 40 ∧
      2 * sexagFrac 0 26 40 = sexagFrac 0 53 20 ∧
      sexagFrac 0 53 20 * sexagInt 4 30 0 = sexagInt 4 0 0 ∧
      (sexagInt 0 2 10) ^ 2 = sexagInt 4 41 40 ∧
      sexagInt 4 41 40 - sexagInt 4 0 0 = sexagInt 0 41 40 := by
  norm_num [sexagFrac, sexagInt]

/-- Intact sexagesimal arithmetic steps of the second obverse problem:
`50 - 30 = 20`, `20 * 1,20 = 26,40`, `2 * 26,40 = 53,20`, and `50 ^ 2 = 41,40`. -/
theorem smt26_obverse_problem2 :
    (50 : ℚ) - 30 = 20 ∧
      20 * sexagInt 0 1 20 = sexagInt 0 26 40 ∧
      2 * sexagInt 0 26 40 = sexagInt 0 53 20 ∧
      (50 : ℚ) ^ 2 = sexagInt 0 41 40 := by
  norm_num [sexagInt]

/-- Obverse Problem 3 (`a = 35`, `b = 5`): verifies `(35 ^ 2 + 5 ^ 2) / 2 = 625` (`10,25`) and the
Babylonian transversal bisector `√((35 ^ 2 + 5 ^ 2) / 2) = 25`. -/
theorem smt26_obverse_problem3 :
    let a : ℝ := 35
    let b : ℝ := 5
    a ^ 2 = (sexagInt 0 20 25 : ℚ) ∧
      (a ^ 2 + b ^ 2) / 2 = (sexagInt 0 10 25 : ℚ) ∧
      Real.sqrt ((a ^ 2 + b ^ 2) / 2) = 25 := by
  dsimp only
  have hsq : ((35 : ℝ) ^ 2 + (5 : ℝ) ^ 2) / 2 = 25 ^ 2 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · norm_num [sexagInt]
  · norm_num [sexagInt]
  · rw [hsq]
    exact Real.sqrt_sq (by norm_num)

/-- Exact sexagesimal addition and halving steps for the third obverse calculation:
`20,25 + 25 = 20,50` and `20,50 / 2 = 10,25`. -/
theorem smt26_obverse_problem3_sexag :
    sexagInt 0 20 25 + 25 = sexagInt 0 20 50 ∧
      sexagInt 0 20 50 / 2 = sexagInt 0 10 25 := by
  norm_num [sexagInt]

/-- Metrological unit conversion for the party-wall thickness:
`1 kùš 6 šu-si = 1 / 12 + 6 / (12 * 30) = 0;6 nindan`. -/
theorem smt26_wall_thickness_units :
    (1 : ℚ) / 12 + 6 / (12 * 30) = sexagFrac 0 6 0 := by
  norm_num [sexagFrac]

/-- Right trapezoid of the reverse problem of Susa Mathematical Text No. 26:
`a = 1;40 = 5 / 3`, `b = 0;20 = 1 / 3`, and `h = 1`. -/
@[expose] noncomputable def smt26RightTrapezoid : RightTrapezoid where
  baseLeft := sexagFrac 1 40 0
  baseRight := sexagFrac 0 20 0
  height := 1
  baseLeft_pos := by norm_num [sexagFrac]
  baseRight_pos := by norm_num [sexagFrac]
  height_pos := zero_lt_one

/-- Party-wall partition of `smt26RightTrapezoid` with left width `h₁ = 0;18 = 3 / 10`,
party-wall thickness `h₀ = 0;6 = 1 / 10`, and right width `h₂ = 0;36 = 3 / 5`. -/
@[expose] noncomputable def smt26Partition : PartyWallPartition smt26RightTrapezoid where
  h₁ := sexagFrac 0 18 0
  h₀ := sexagFrac 0 6 0
  h₂ := sexagFrac 0 36 0
  h₁_pos := by norm_num [sexagFrac]
  h₀_pos := by norm_num [sexagFrac]
  h₂_pos := by norm_num [sexagFrac]
  width_sum := by norm_num [smt26RightTrapezoid, sexagFrac]

/-- Edge difference `x = 0;8 = 2 / 15` and half-difference `x / 2 = 0;4 = 1 / 15` on the reverse of
Susa Mathematical Text No. 26. -/
theorem smt26_edge_diff :
    smt26Partition.wallEdgeDiff = sexagFrac 0 8 0 ∧
      smt26Partition.wallEdgeDiff / 2 = sexagFrac 0 4 0 := by
  rw [smt26Partition.wallEdgeDiff_eq]
  norm_num [smt26Partition, smt26RightTrapezoid, sexagFrac]

/-- Exact sexagesimal squaring, addition, and halving steps for the Babylonian line-bisector
radicand `(1;40 ^ 2 + 0;20 ^ 2) / 2 = 1;26,40 = 13 / 9`. -/
theorem smt26_babylonian_transversal_sexag_steps :
    (sexagFrac 1 40 0) ^ 2 = sexagFrac 2 46 40 ∧
      (sexagFrac 0 20 0) ^ 2 = sexagFrac 0 6 40 ∧
      sexagFrac 2 46 40 + sexagFrac 0 6 40 = sexagFrac 2 53 20 ∧
      sexagFrac 2 53 20 / 2 = sexagFrac 1 26 40 ∧
      sexagFrac 1 26 40 = 13 / 9 := by
  norm_num [sexagFrac]

/-- The Babylonian line-bisector formula on `smt26RightTrapezoid` evaluates to the irrational
value `√((a² + b²) / 2) = √13 / 3` (approximated by `1;12 = 6 / 5`). -/
theorem smt26_babylonian_transversal :
    Real.sqrt ((smt26RightTrapezoid.baseLeft ^ 2 + smt26RightTrapezoid.baseRight ^ 2) / 2) =
      Real.sqrt 13 / 3 := by
  have hval :
      (smt26RightTrapezoid.baseLeft ^ 2 + smt26RightTrapezoid.baseRight ^ 2) / 2 =
        (13 : ℝ) / 9 := by
    norm_num [smt26RightTrapezoid, sexagFrac]
  rw [hval, Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Exact six-place sexagesimal bounds `1;12,6,39,41,30 < √13 / 3 < 1;12,6,39,41,31` verifying the
sexagesimal expansion of the Babylonian line bisector `√(1;26,40) = √13 / 3`. -/
theorem smt26_babylonian_transversal_bounds :
    (1 + 12 / 60 + 6 / 60 ^ 2 + 39 / 60 ^ 3 + 41 / 60 ^ 4 + 30 / 60 ^ 5 : ℝ) <
        Real.sqrt 13 / 3 ∧
      Real.sqrt 13 / 3 <
        (1 + 12 / 60 + 6 / 60 ^ 2 + 39 / 60 ^ 3 + 41 / 60 ^ 4 + 31 / 60 ^ 5 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 3), Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3), Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Irrationality of the Babylonian line bisector `√13 / 3`. -/
theorem smt26_babylonian_transversal_irrational : Irrational (Real.sqrt 13 / 3) := by
  have h13 : Irrational (Real.sqrt 13) := by
    simpa using (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 13))
  simpa using h13.div_natCast (m := 3) (by decide)

/-- Exact party-wall middle line `d̄ = 1;12 = 6 / 5`, left edge `c = 1;16 = 19 / 15`, and right
edge `e = 1;8 = 17 / 15` on the reverse of Susa Mathematical Text No. 26. -/
theorem smt26_midline_and_edges :
    smt26Partition.wallMidline = sexagFrac 1 12 0 ∧
      smt26Partition.leftWallEdge = sexagFrac 1 16 0 ∧
      smt26Partition.rightWallEdge = sexagFrac 1 8 0 := by
  norm_num [PartyWallPartition.wallMidline, PartyWallPartition.leftWallEdge,
    PartyWallPartition.rightWallEdge, transversalLength_apply,
    toEuclideanTrapezoid_baseLeft, toEuclideanTrapezoid_baseRight, toEuclideanTrapezoid_height,
    smt26Partition, smt26RightTrapezoid, sexagFrac]

/-- Exact areas on the reverse of Susa Mathematical Text No. 26: party-wall area
`S₀ = 0;7,12 = 3 / 25`, equal brother shares `S_{MBCN} = S_{AKLD} = 0;26,24 = 11 / 25`, and
total area `S_{MBCN} + S_{AKLD} + S₀ = 1 = S_{ABCD}`. -/
theorem smt26_areas :
    smt26Partition.wallArea = sexagFrac 0 7 12 ∧
      smt26Partition.rightLandArea = sexagFrac 0 26 24 ∧
      smt26Partition.leftLandArea = sexagFrac 0 26 24 ∧
      smt26Partition.rightLandArea = smt26Partition.leftLandArea ∧
      smt26Partition.rightLandArea + smt26Partition.leftLandArea + smt26Partition.wallArea = 1 ∧
      smt26RightTrapezoid.toEuclideanTrapezoid.area = 1 := by
  obtain ⟨hmid, hleft, hright⟩ := smt26_midline_and_edges
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smt26Partition.wallArea_eq, hmid]
    norm_num [smt26Partition, sexagFrac]
  · simp only [PartyWallPartition.rightLandArea, hright]
    norm_num [smt26Partition, smt26RightTrapezoid, sexagFrac]
  · simp only [PartyWallPartition.leftLandArea, hleft]
    norm_num [smt26Partition, smt26RightTrapezoid, sexagFrac]
  · simp only [PartyWallPartition.rightLandArea, PartyWallPartition.leftLandArea, hleft, hright]
    norm_num [smt26Partition, smt26RightTrapezoid, sexagFrac]
  · simp only [PartyWallPartition.rightLandArea, PartyWallPartition.leftLandArea,
      PartyWallPartition.wallArea, hleft, hright]
    norm_num [smt26Partition, smt26RightTrapezoid, sexagFrac]
  · norm_num [area_apply, toEuclideanTrapezoid_baseLeft, toEuclideanTrapezoid_baseRight,
      toEuclideanTrapezoid_height, smt26RightTrapezoid, sexagFrac]

/-! ### Exact Coincidence with the `(n, k₀) = (10, 4)` Transversal Strip Partition -/

/-- The Susa Mathematical Text No. 26 party-wall partition coincides identically with the
`k₀ = 4` party-wall strip of the `n = 10` equal-width transversal subdivision of
`smt26RightTrapezoid`. -/
theorem smt26_matches_stripPartition :
    let T := smt26RightTrapezoid.toEuclideanTrapezoid
    smt26Partition.leftWallEdge = T.stripTransversal 10 3 ∧
      smt26Partition.rightWallEdge = T.stripTransversal 10 4 ∧
      smt26Partition.wallMidline =
        (T.stripTransversal 10 3 + T.stripTransversal 10 4) / 2 ∧
      smt26Partition.leftLandArea = T.leftStripSumArea 10 3 ∧
      smt26Partition.wallArea = T.stripArea 10 4 ∧
      smt26Partition.rightLandArea = T.rightStripSumArea 10 4 ∧
      T.leftStripSumArea 10 3 = T.rightStripSumArea 10 4 := by
  dsimp only
  set T := smt26RightTrapezoid.toEuclideanTrapezoid
  have hT_a : T.baseLeft = 5 / 3 := by
    norm_num [T, toEuclideanTrapezoid_baseLeft, smt26RightTrapezoid, sexagFrac]
  have hT_b : T.baseRight = 1 / 3 := by
    norm_num [T, toEuclideanTrapezoid_baseRight, smt26RightTrapezoid, sexagFrac]
  have hT_h : T.height = 1 := by
    norm_num [T, toEuclideanTrapezoid_height, smt26RightTrapezoid]
  have hd3 : T.stripTransversal 10 3 = 19 / 15 := by
    rw [T.stripTransversal_eq (by decide), hT_a, hT_b]
    norm_num
  have hd4 : T.stripTransversal 10 4 = 17 / 15 := by
    rw [T.stripTransversal_eq (by decide), hT_a, hT_b]
    norm_num
  have hS3 : T.leftStripSumArea 10 3 = 11 / 25 := by
    rw [T.leftStripSumArea_eq (by decide) (by decide), hT_a, hT_b, hT_h]
    norm_num
  have hS4 : T.leftStripSumArea 10 4 = 14 / 25 := by
    rw [T.leftStripSumArea_eq (by decide) (by decide), hT_a, hT_b, hT_h]
    norm_num
  have hS4' : T.rightStripSumArea 10 4 = 11 / 25 := by
    rw [T.rightStripSumArea_eq (by decide) (by decide), hS4, hT_a, hT_b, hT_h]
    norm_num
  have hstrip4 : T.stripArea 10 4 = 3 / 25 := by
    rw [stripArea_apply, hd3, hd4, hT_h]
    norm_num
  obtain ⟨hmid, hleft, hright⟩ := smt26_midline_and_edges
  obtain ⟨hwall, hrightA, hleftA, _, _, _⟩ := smt26_areas
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hleft, hd3]
    norm_num [sexagFrac]
  · rw [hright, hd4]
    norm_num [sexagFrac]
  · rw [hmid, hd3, hd4]
    norm_num [sexagFrac]
  · rw [hleftA, hS3]
    norm_num [sexagFrac]
  · rw [hwall, hstrip4]
    norm_num [sexagFrac]
  · rw [hrightA, hS4']
    norm_num [sexagFrac]
  · rw [hS3, hS4']

/-! ### Regular (`5`-Smooth) Number Characterization and Minimal `n = 10` Optimality -/

private theorem pow_mem_smoothNumbers_six {k : ℕ} (hk0 : 0 < k) (hk6 : k < 6) (e : ℕ) :
    k ^ e ∈ Nat.smoothNumbers 6 := by
  induction e with
  | zero =>
    simpa using Nat.mem_smoothNumbers_of_lt (show 0 < 1 by omega) (show 1 < 6 by omega)
  | succ e ih =>
    rw [pow_succ]
    exact Nat.mul_mem_smoothNumbers ih (Nat.mem_smoothNumbers_of_lt hk0 hk6)

/-- Characterization of Babylonian regular (`5`-smooth) numbers: a natural number `n` belongs to
`Nat.smoothNumbers 6` if and only if `n = 2 ^ p * 3 ^ q * 5 ^ r` for some `p, q, r : ℕ`. -/
theorem mem_smoothNumbers_six_iff (n : ℕ) :
    n ∈ Nat.smoothNumbers 6 ↔ ∃ p q r : ℕ, n = 2 ^ p * 3 ^ q * 5 ^ r := by
  constructor
  · intro hn
    have hp5 : Nat.Prime 5 := by decide
    let x5 := (Nat.equivProdNatSmoothNumbers hp5).symm ⟨n, hn⟩
    have hx5 : 5 ^ x5.1 * x5.2.1 = n :=
      congrArg Subtype.val ((Nat.equivProdNatSmoothNumbers hp5).apply_symm_apply ⟨n, hn⟩)
    have hn4 : x5.2.1 ∈ Nat.smoothNumbers 4 := by
      rw [← Nat.smoothNumbers_succ (show ¬ Nat.Prime 4 by decide)]
      exact x5.2.2
    have hp3 : Nat.Prime 3 := by decide
    let x3 := (Nat.equivProdNatSmoothNumbers hp3).symm ⟨x5.2.1, hn4⟩
    have hx3 : 3 ^ x3.1 * x3.2.1 = x5.2.1 :=
      congrArg Subtype.val ((Nat.equivProdNatSmoothNumbers hp3).apply_symm_apply ⟨x5.2.1, hn4⟩)
    have hp2 : Nat.Prime 2 := by decide
    let x2 := (Nat.equivProdNatSmoothNumbers hp2).symm ⟨x3.2.1, x3.2.2⟩
    have hx2 : 2 ^ x2.1 * x2.2.1 = x3.2.1 :=
      congrArg Subtype.val ((Nat.equivProdNatSmoothNumbers hp2).apply_symm_apply ⟨x3.2.1, x3.2.2⟩)
    have hn1 : x2.2.1 ∈ ({1} : Set ℕ) := by
      rw [← Nat.smoothNumbers_one, ← Nat.smoothNumbers_succ (show ¬ Nat.Prime 1 by decide)]
      exact x2.2.2
    have hx1 : x2.2.1 = 1 := Set.mem_singleton_iff.mp hn1
    refine ⟨x2.1, x3.1, x5.1, ?_⟩
    rw [← hx5, ← hx3, ← hx2, hx1, mul_one]
    ring
  · rintro ⟨p, q, r, rfl⟩
    exact Nat.mul_mem_smoothNumbers
      (Nat.mul_mem_smoothNumbers
        (pow_mem_smoothNumbers_six (by omega) (by omega) p)
        (pow_mem_smoothNumbers_six (by omega) (by omega) q))
      (pow_mem_smoothNumbers_six (by omega) (by omega) r)

private theorem mem_smoothNumbers_six_of_exp (n p q r : ℕ) (h : n = 2 ^ p * 3 ^ q * 5 ^ r) :
    n ∈ Nat.smoothNumbers 6 :=
  (mem_smoothNumbers_six_iff n).mpr ⟨p, q, r, h⟩

private theorem not_mem_smoothNumbers_six_of_prime_dvd {n p : ℕ} (hp : Nat.Prime p)
    (hdvd : p ∣ n) (hp6 : 6 ≤ p) : n ∉ Nat.smoothNumbers 6 := by
  intro hn
  have hlt := (Nat.mem_smoothNumbers'.mp hn) p hp hdvd
  omega

private theorem table1Solutions_def :
    table1Solutions =
      [(2, 37, 16), (3, 17, 7), (3, 305, 117), (4, 65, 24), (5, 10, 4), (6, 25, 9),
       (8, 35, 12), (9, 20, 7), (12, 11, 4), (13, 246, 78), (15, 511, 160), (17, 8, 3),
       (17, 505, 157), (18, 89, 28)] := rfl

private theorem smooth_5 : 5 ∈ Nat.smoothNumbers 6 :=
  mem_smoothNumbers_six_of_exp 5 0 0 1 (by norm_num)

private theorem smooth_6 : 6 ∈ Nat.smoothNumbers 6 :=
  mem_smoothNumbers_six_of_exp 6 1 1 0 (by norm_num)

private theorem smooth_8 : 8 ∈ Nat.smoothNumbers 6 :=
  mem_smoothNumbers_six_of_exp 8 3 0 0 (by norm_num)

private theorem smooth_9 : 9 ∈ Nat.smoothNumbers 6 :=
  mem_smoothNumbers_six_of_exp 9 0 2 0 (by norm_num)

private theorem smooth_10 : 10 ∈ Nat.smoothNumbers 6 :=
  mem_smoothNumbers_six_of_exp 10 1 0 1 (by norm_num)

private theorem smooth_20 : 20 ∈ Nat.smoothNumbers 6 :=
  mem_smoothNumbers_six_of_exp 20 2 0 1 (by norm_num)

private theorem smooth_25 : 25 ∈ Nat.smoothNumbers 6 :=
  mem_smoothNumbers_six_of_exp 25 0 0 2 (by norm_num)

private theorem not_smooth_11 : 11 ∉ Nat.smoothNumbers 6 :=
  not_mem_smoothNumbers_six_of_prime_dvd (by decide : Nat.Prime 11) (by norm_num) (by omega)

private theorem not_smooth_13 : 13 ∉ Nat.smoothNumbers 6 :=
  not_mem_smoothNumbers_six_of_prime_dvd (by decide : Nat.Prime 13) (by norm_num) (by omega)

private theorem not_smooth_17 : 17 ∉ Nat.smoothNumbers 6 :=
  not_mem_smoothNumbers_six_of_prime_dvd (by decide : Nat.Prime 17) (by norm_num) (by omega)

private theorem not_smooth_35 : 35 ∉ Nat.smoothNumbers 6 :=
  not_mem_smoothNumbers_six_of_prime_dvd (by decide : Nat.Prime 7) (by norm_num) (by omega)

private theorem not_smooth_37 : 37 ∉ Nat.smoothNumbers 6 :=
  not_mem_smoothNumbers_six_of_prime_dvd (by decide : Nat.Prime 37) (by norm_num) (by omega)

private theorem not_smooth_65 : 65 ∉ Nat.smoothNumbers 6 :=
  not_mem_smoothNumbers_six_of_prime_dvd (by decide : Nat.Prime 13) (by norm_num) (by omega)

private theorem not_smooth_89 : 89 ∉ Nat.smoothNumbers 6 :=
  not_mem_smoothNumbers_six_of_prime_dvd (by decide : Nat.Prime 89) (by norm_num) (by omega)

private theorem not_smooth_246 : 246 ∉ Nat.smoothNumbers 6 :=
  not_mem_smoothNumbers_six_of_prime_dvd (by decide : Nat.Prime 41) (by norm_num) (by omega)

private theorem not_smooth_305 : 305 ∉ Nat.smoothNumbers 6 :=
  not_mem_smoothNumbers_six_of_prime_dvd (by decide : Nat.Prime 61) (by norm_num) (by omega)

private theorem not_smooth_505 : 505 ∉ Nat.smoothNumbers 6 :=
  not_mem_smoothNumbers_six_of_prime_dvd (by decide : Nat.Prime 101) (by norm_num) (by omega)

private theorem not_smooth_511 : 511 ∉ Nat.smoothNumbers 6 :=
  not_mem_smoothNumbers_six_of_prime_dvd (by decide : Nat.Prime 7) (by norm_num) (by omega)

private theorem table1_smooth_iff (t : ℕ × ℕ × ℕ) (ht : t ∈ table1Solutions) :
    t.2.1 ∈ Nat.smoothNumbers 6 ↔
      t = (5, 10, 4) ∨ t = (6, 25, 9) ∨ t = (9, 20, 7) ∨ t = (17, 8, 3) := by
  rw [table1Solutions_def] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun h => False.elim (not_smooth_37 h), by rintro (h | h | h | h) <;> cases h⟩
  · exact ⟨fun h => False.elim (not_smooth_17 h), by rintro (h | h | h | h) <;> cases h⟩
  · exact ⟨fun h => False.elim (not_smooth_305 h), by rintro (h | h | h | h) <;> cases h⟩
  · exact ⟨fun h => False.elim (not_smooth_65 h), by rintro (h | h | h | h) <;> cases h⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => smooth_10⟩
  · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => smooth_25⟩
  · exact ⟨fun h => False.elim (not_smooth_35 h), by rintro (h | h | h | h) <;> cases h⟩
  · exact ⟨fun _ => Or.inr (Or.inr (Or.inl rfl)), fun _ => smooth_20⟩
  · exact ⟨fun h => False.elim (not_smooth_11 h), by rintro (h | h | h | h) <;> cases h⟩
  · exact ⟨fun h => False.elim (not_smooth_246 h), by rintro (h | h | h | h) <;> cases h⟩
  · exact ⟨fun h => False.elim (not_smooth_511 h), by rintro (h | h | h | h) <;> cases h⟩
  · exact ⟨fun _ => Or.inr (Or.inr (Or.inr rfl)), fun _ => smooth_8⟩
  · exact ⟨fun h => False.elim (not_smooth_505 h), by rintro (h | h | h | h) <;> cases h⟩
  · exact ⟨fun h => False.elim (not_smooth_89 h), by rintro (h | h | h | h) <;> cases h⟩

/-- All entries `(r, n, k₀)` of `table1Solutions` (`2 ≤ r ≤ 20`, `3 ≤ n ≤ 1000`) for which the
strip count `n` is a regular (`5`-smooth) number. -/
@[expose] noncomputable def table1AllRegularSolutions : List (ℕ × ℕ × ℕ) :=
  table1Solutions.filter fun t => decide (t.2.1 ∈ Nat.smoothNumbers 6)

/-- Across the full range `2 ≤ r ≤ 20`, `3 ≤ n ≤ 1000`, the four solutions with regular (`5`-smooth)
strip count `n` are `(5, 10, 4)`, `(6, 25, 9)`, `(9, 20, 7)`, and `(17, 8, 3)`. -/
theorem table1AllRegularSolutions_eq :
    table1AllRegularSolutions = [(5, 10, 4), (6, 25, 9), (9, 20, 7), (17, 8, 3)] := by
  simp only [table1AllRegularSolutions, table1Solutions_def, List.filter_cons, List.filter_nil,
    decide_eq_true_eq, smooth_8, smooth_10, smooth_20, smooth_25, not_smooth_11, not_smooth_17,
    not_smooth_35, not_smooth_37, not_smooth_65, not_smooth_89, not_smooth_246, not_smooth_305,
    not_smooth_505, not_smooth_511, ↓reduceIte]

/-- Entries `(r, n, k₀)` of `table1Solutions` in the single-digit ratio range `r ≤ 9`
(`r ∈ {2, 3, 4, 5, 6, 8, 9}`) for which `n` is a regular (`5`-smooth) number. -/
@[expose] noncomputable def table1RegularSolutions : List (ℕ × ℕ × ℕ) :=
  table1Solutions.filter fun t => decide (t.1 ≤ 9 ∧ t.2.1 ∈ Nat.smoothNumbers 6)

/-- In the single-digit ratio range `r ≤ 9`, the acceptable regular (`5`-smooth) solutions are
precisely `(5, 10, 4)`, `(6, 25, 9)`, and `(9, 20, 7)`. -/
theorem table1RegularSolutions_eq :
    table1RegularSolutions = [(5, 10, 4), (6, 25, 9), (9, 20, 7)] := by
  simp [table1RegularSolutions, table1Solutions_def, smooth_10, smooth_20, smooth_25,
    not_smooth_17, not_smooth_35, not_smooth_37, not_smooth_65, not_smooth_305]

/-- The same three solutions `(5, 10, 4)`, `(6, 25, 9)`, `(9, 20, 7)` are singled out across all
of `table1Solutions` when both the base ratio `r` and strip count `n` are regular (`5`-smooth)
numbers. -/
theorem table1BothRegularSolutions_eq :
    (table1Solutions.filter fun t =>
      decide (t.1 ∈ Nat.smoothNumbers 6 ∧ t.2.1 ∈ Nat.smoothNumbers 6)) =
    [(5, 10, 4), (6, 25, 9), (9, 20, 7)] := by
  simp [table1Solutions_def, smooth_5, smooth_6, smooth_9, smooth_10, smooth_20, smooth_25,
    not_smooth_11, not_smooth_17, not_smooth_35, not_smooth_37, not_smooth_65, not_smooth_89,
    not_smooth_246, not_smooth_305, not_smooth_505, not_smooth_511]

/-- Minimal `n = 10` optimality: among all acceptable solutions `(r, n, k₀) ∈ table1Solutions` with
`r ≤ 9` and regular (`5`-smooth) strip count `n`, every solution satisfies `10 ≤ n`, with
equality `n = 10` if and only if `(r, n, k₀) = (5, 10, 4)`. -/
theorem smt26_unique_min_regular_solution :
    ∀ t ∈ table1Solutions, t.1 ≤ 9 → t.2.1 ∈ Nat.smoothNumbers 6 →
      10 ≤ t.2.1 ∧ (t.2.1 = 10 ↔ t = (5, 10, 4)) := by
  intro t ht hr9 hsmooth
  rcases (table1_smooth_iff t ht).mp hsmooth with rfl | rfl | rfl | rfl
  · dsimp only; exact ⟨by omega, by decide⟩
  · dsimp only; exact ⟨by omega, by decide⟩
  · dsimp only; exact ⟨by omega, by decide⟩
  · simp at hr9

/-- Minimal `n = 10` optimality when both `r` and `n` are regular (`5`-smooth) numbers: every
solution `(r, n, k₀) ∈ table1Solutions` with `r, n ∈ Nat.smoothNumbers 6` satisfies `10 ≤ n`,
with equality `n = 10` if and only if `(r, n, k₀) = (5, 10, 4)`. -/
theorem smt26_unique_min_both_regular_solution :
    ∀ t ∈ table1Solutions, t.1 ∈ Nat.smoothNumbers 6 → t.2.1 ∈ Nat.smoothNumbers 6 →
      10 ≤ t.2.1 ∧ (t.2.1 = 10 ↔ t = (5, 10, 4)) := by
  intro t ht hrsmooth hnsmooth
  rcases (table1_smooth_iff t ht).mp hnsmooth with rfl | rfl | rfl | rfl
  · dsimp only; exact ⟨by omega, by decide⟩
  · dsimp only; exact ⟨by omega, by decide⟩
  · dsimp only; exact ⟨by omega, by decide⟩
  · exact False.elim (not_smooth_17 hrsmooth)

/-- Without restricting the base ratio `r` (to `r ≤ 9` or to regular numbers), `n = 10` is not
minimal among regular (`5`-smooth) strip counts in `table1Solutions`: the triple `(17, 8, 3)` has
regular strip count `8 < 10`. -/
theorem table1_not_min_n_10_unrestricted :
    ∃ t ∈ table1Solutions, t.2.1 ∈ Nat.smoothNumbers 6 ∧ t.2.1 < 10 := by
  refine ⟨(17, 8, 3), ?_, smooth_8, by decide⟩
  rw [table1Solutions_def]
  simp

end Papers.arxiv_2211_11139
