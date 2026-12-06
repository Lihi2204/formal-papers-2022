module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyam Murthy, Srinivas Vivek, "Driver
   Locations Harvesting Attack on pRide", arXiv:2210.13263, https://arxiv.org/abs/2210.13263,
   DOI: https://doi.org/10.1007/978-3-031-23020-2_36. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Multiset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Enhanced pRide Protocol and Driver Location Harvesting Attack

Formalizes the spatial grid model, squared Euclidean distance, rectangular grid cells,
homomorphic affine blinding, and private comparison step of the enhanced pRide ride-hailing
protocol from Section 2 (`sec:pride`, `main.tex:307-485`) of Shyam Murthy and Srinivas Vivek,
*Driver Locations Harvesting Attack on pRide* (`arXiv:2210.13263`).

## Main definitions

* `Papers.arxiv_2210_13263.sqDist`: squared Euclidean distance on integer UTM coordinates `ℤ × ℤ`.
* `Papers.arxiv_2210_13263.toEuclidean`: canonical embedding of `ℤ × ℤ` into
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2210_13263.Corner`: the four named corners (`ll`, `lu`, `rl`, `ru`) of a
  rectangular grid cell (`main.tex:407`).
* `Papers.arxiv_2210_13263.RectGrid`: an axis-aligned rectangular grid cell
  `[xMin, xMax] × [yMin, yMax]` with integer UTM coordinates (`main.tex:339-341, 405-408`).
* `Papers.arxiv_2210_13263.GridSystem`: a uniform rectangular grid tiling of `ℤ × ℤ` with
  search-radius `SR = 1` adjacent cells (`main.tex:365, 505, 595-607`) and general `SR ≥ 1` rings
  (`main.tex:724-728`).
* `Papers.arxiv_2210_13263.blind`, `Papers.arxiv_2210_13263.BlindedComparison`,
  `Papers.arxiv_2210_13263.blindComparison`, `Papers.arxiv_2210_13263.privateCompare`: the
  enhanced pRide blinding equations (Eq. (1), `pride:eqn_one`, `main.tex:408-427`) and private
  comparison check.
* `Papers.arxiv_2210_13263.AffineHE`: abstract affine-homomorphic encryption interface modeling
  the FV SHE operations used by the Service Provider in Step 16 (`main.tex:348, 408-424`).

## Main results

* `Papers.arxiv_2210_13263.coe_sqDist_eq_dist_sq`: exact bridge between integer `sqDist` and
  squared distance in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2210_13263.RectGrid.britishFlag`: the British Flag identity
  `D_ll + D_ru = D_lu + D_rl` for any rectangular grid and arbitrary point.
* `Papers.arxiv_2210_13263.RectGrid.maxCornerSqDist_le_diagSq`: for any driver inside a
  rectangular grid, `D_maxdist ≤ D_diag`, showing that enhanced pRide's driver-selection check
  strictly relaxes basic pRide's check (`main.tex:188-191, 386-390`).
* `Papers.arxiv_2210_13263.privateCompare_blindComparison_iff`: correctness of the enhanced pRide
  private comparison protocol for all positive blinding integers `e > 0` (`main.tex:425-427`).
-/

public section

namespace Papers.arxiv_2210_13263

/-! ### Integer UTM coordinates and squared Euclidean distance -/

/-- Squared Euclidean distance between two integer UTM coordinate points (`main.tex:176, 561-563`).
In the paper, the term "distance" refers throughout to squared Euclidean distance. -/
@[expose] def sqDist (p q : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2

/-- Squared Euclidean distance on real planar coordinates `ℝ × ℝ`. -/
@[expose] def sqDistReal (p q : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2

/-- Coordinate formula for integer squared Euclidean distance. -/
theorem sqDist_coord (p q : ℤ × ℤ) : sqDist p q = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := rfl

/-- Coordinate formula for real squared Euclidean distance. -/
theorem sqDistReal_coord (p q : ℝ × ℝ) : sqDistReal p q = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := rfl

/-- Canonical embedding of an integer UTM coordinate pair into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def toEuclidean (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![((p.1 : ℤ) : ℝ), ((p.2 : ℤ) : ℝ)]

/-- Canonical embedding of a real planar coordinate pair into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def toEuclideanReal (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]

@[simp] theorem toEuclidean_apply_zero (p : ℤ × ℤ) : toEuclidean p 0 = (p.1 : ℝ) := by
  simp [toEuclidean]

@[simp] theorem toEuclidean_apply_one (p : ℤ × ℤ) : toEuclidean p 1 = (p.2 : ℝ) := by
  simp [toEuclidean]

@[simp] theorem toEuclideanReal_apply_zero (p : ℝ × ℝ) : toEuclideanReal p 0 = p.1 := by
  simp [toEuclideanReal]

@[simp] theorem toEuclideanReal_apply_one (p : ℝ × ℝ) : toEuclideanReal p 1 = p.2 := by
  simp [toEuclideanReal]

/-- The real embedding of integer points agrees with casting coordinates to `ℝ`. -/
theorem toEuclideanReal_cast (p : ℤ × ℤ) :
    toEuclideanReal ((p.1 : ℝ), (p.2 : ℝ)) = toEuclidean p := by
  ext i
  fin_cases i <;> simp

/-- `sqDistReal` coincides with squared Euclidean distance in `EuclideanSpace ℝ (Fin 2)`. -/
theorem sqDistReal_eq_dist_sq (p q : ℝ × ℝ) :
    sqDistReal p q = dist (toEuclideanReal p) (toEuclideanReal q) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [toEuclideanReal_apply_zero, toEuclideanReal_apply_one, Real.dist_eq, sq_abs]
  unfold sqDistReal
  ring

/-- Integer `sqDist` cast to `ℝ` coincides with squared Euclidean distance in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem coe_sqDist_eq_dist_sq (p q : ℤ × ℤ) :
    ((sqDist p q : ℤ) : ℝ) = dist (toEuclidean p) (toEuclidean q) ^ 2 := by
  rw [← toEuclideanReal_cast, ← toEuclideanReal_cast, ← sqDistReal_eq_dist_sq]
  unfold sqDist sqDistReal
  push_cast
  ring

/-- Integer `sqDist` cast to `ℝ` agrees with `sqDistReal` on cast points. -/
theorem coe_sqDist_eq_sqDistReal (p q : ℤ × ℤ) :
    ((sqDist p q : ℤ) : ℝ) = sqDistReal ((p.1 : ℝ), (p.2 : ℝ)) ((q.1 : ℝ), (q.2 : ℝ)) := by
  unfold sqDist sqDistReal
  push_cast
  ring

/-- Squared Euclidean distance is nonnegative. -/
theorem sqDist_nonneg (p q : ℤ × ℤ) : 0 ≤ sqDist p q := by
  unfold sqDist
  positivity

/-- Squared Euclidean distance is symmetric. -/
theorem sqDist_comm (p q : ℤ × ℤ) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

@[simp] theorem sqDist_self (p : ℤ × ℤ) : sqDist p p = 0 := by
  unfold sqDist
  ring

/-- Squared Euclidean distance vanishes if and only if the two points coincide. -/
theorem sqDist_eq_zero_iff (p q : ℤ × ℤ) : sqDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    unfold sqDist at h
    have h1 : (q.1 - p.1) ^ 2 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
    have h2 : (q.2 - p.2) ^ 2 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
    have hx : q.1 = p.1 := by nlinarith [sq_eq_zero_iff.mp h1]
    have hy : q.2 = p.2 := by nlinarith [sq_eq_zero_iff.mp h2]
    exact Prod.ext hx.symm hy.symm
  · rintro rfl
    exact sqDist_self p

/-- Translation invariance of squared Euclidean distance. -/
theorem sqDist_translate (p q v : ℤ × ℤ) :
    sqDist (p.1 + v.1, p.2 + v.2) (q.1 + v.1, q.2 + v.2) = sqDist p q := by
  unfold sqDist
  ring

/-- Real squared Euclidean distance is symmetric. -/
theorem sqDistReal_comm (p q : ℝ × ℝ) : sqDistReal p q = sqDistReal q p := by
  unfold sqDistReal
  ring

/-- Algebraic difference identity for squared distances from `p` to `c₁` and `c₂`
(Eq. (6), `main.tex:566-570`). -/
theorem sqDist_sub_eq (p c₁ c₂ : ℤ × ℤ) :
    sqDist p c₁ - sqDist p c₂ =
      (c₁.1 - c₂.1) * (c₁.1 + c₂.1 - 2 * p.1) +
      (c₁.2 - c₂.2) * (c₁.2 + c₂.2 - 2 * p.2) := by
  unfold sqDist
  ring

/-! ### Rectangular grid cells and their four corners -/

/-- The four corners of a rectangular grid cell (`main.tex:407, 414-417`):
lower-left (`ll`), left-upper (`lu`), right-lower (`rl`), and right-upper (`ru`). -/
inductive Corner : Type
  /-- Lower-left corner `(xMin, yMin)`. -/
  | ll
  /-- Upper-left corner `(xMin, yMax)`. -/
  | lu
  /-- Lower-right corner `(xMax, yMin)`. -/
  | rl
  /-- Upper-right corner `(xMax, yMax)`. -/
  | ru
  deriving DecidableEq, Repr

/-- Explicit enumeration of all four corners of a rectangular grid cell. -/
@[expose] def Corner.all : List Corner :=
  [.ll, .lu, .rl, .ru]

instance : Fintype Corner where
  elems := {.ll, .lu, .rl, .ru}
  complete c := by cases c <;> simp

@[simp] theorem Corner.card : Fintype.card Corner = 4 := rfl

/-- An axis-aligned rectangular grid cell `[xMin, xMax] × [yMin, yMax]` in integer UTM coordinates
(`main.tex:339-341, 405-408`). -/
@[ext] structure RectGrid where
  /-- Minimum easting (`x`) coordinate of the grid cell. -/
  xMin : ℤ
  /-- Maximum easting (`x`) coordinate of the grid cell. -/
  xMax : ℤ
  /-- Minimum northing (`y`) coordinate of the grid cell. -/
  yMin : ℤ
  /-- Maximum northing (`y`) coordinate of the grid cell. -/
  yMax : ℤ
  /-- Strict positivity of horizontal width. -/
  hx : xMin < xMax
  /-- Strict positivity of vertical height. -/
  hy : yMin < yMax
  deriving DecidableEq, Repr

namespace RectGrid

/-- Width `xMax - xMin` of the rectangular grid cell. -/
@[expose] def width (g : RectGrid) : ℤ := g.xMax - g.xMin

/-- Height `yMax - yMin` of the rectangular grid cell. -/
@[expose] def height (g : RectGrid) : ℤ := g.yMax - g.yMin

/-- Twice the horizontal midpoint coordinate `xMin + xMax`. -/
@[expose] def centerX2 (g : RectGrid) : ℤ := g.xMin + g.xMax

/-- Twice the vertical midpoint coordinate `yMin + yMax`. -/
@[expose] def centerY2 (g : RectGrid) : ℤ := g.yMin + g.yMax

/-- Width expressed as `xMax - xMin`. -/
theorem width_eq_sub (g : RectGrid) : g.width = g.xMax - g.xMin := rfl

/-- Height expressed as `yMax - yMin`. -/
theorem height_eq_sub (g : RectGrid) : g.height = g.yMax - g.yMin := rfl

/-- Negative width identity `xMin - xMax = -width`. -/
theorem xMin_sub_xMax (g : RectGrid) : g.xMin - g.xMax = -g.width := by
  rw [g.width_eq_sub]; ring

/-- Negative height identity `yMin - yMax = -height`. -/
theorem yMin_sub_yMax (g : RectGrid) : g.yMin - g.yMax = -g.height := by
  rw [g.height_eq_sub]; ring

/-- Sum of horizontal bounds expressed via `width`: `xMin + xMax = 2 * xMin + width`. -/
theorem xMin_add_xMax_eq (g : RectGrid) : g.xMin + g.xMax = 2 * g.xMin + g.width := by
  rw [g.width_eq_sub]; ring

/-- Sum of vertical bounds expressed via `height`: `yMin + yMax = 2 * yMin + height`. -/
theorem yMin_add_yMax_eq (g : RectGrid) : g.yMin + g.yMax = 2 * g.yMin + g.height := by
  rw [g.height_eq_sub]; ring

/-- Twice the horizontal midpoint expressed as `xMin + xMax`. -/
theorem centerX2_eq_add (g : RectGrid) : g.centerX2 = g.xMin + g.xMax := rfl

/-- Twice the vertical midpoint expressed as `yMin + yMax`. -/
theorem centerY2_eq_add (g : RectGrid) : g.centerY2 = g.yMin + g.yMax := rfl

/-- Lower horizontal bound expressed via midpoint and half-width in `ℝ`. -/
theorem xMin_real_eq (g : RectGrid) :
    (g.xMin : ℝ) = (g.centerX2 : ℝ) / 2 - (g.width : ℝ) / 2 := by
  rw [g.centerX2_eq_add, g.width_eq_sub]; push_cast; ring

/-- Upper horizontal bound expressed via midpoint and half-width in `ℝ`. -/
theorem xMax_real_eq (g : RectGrid) :
    (g.xMax : ℝ) = (g.centerX2 : ℝ) / 2 + (g.width : ℝ) / 2 := by
  rw [g.centerX2_eq_add, g.width_eq_sub]; push_cast; ring

/-- Lower vertical bound expressed via midpoint and half-height in `ℝ`. -/
theorem yMin_real_eq (g : RectGrid) :
    (g.yMin : ℝ) = (g.centerY2 : ℝ) / 2 - (g.height : ℝ) / 2 := by
  rw [g.centerY2_eq_add, g.height_eq_sub]; push_cast; ring

/-- Upper vertical bound expressed via midpoint and half-height in `ℝ`. -/
theorem yMax_real_eq (g : RectGrid) :
    (g.yMax : ℝ) = (g.centerY2 : ℝ) / 2 + (g.height : ℝ) / 2 := by
  rw [g.centerY2_eq_add, g.height_eq_sub]; push_cast; ring

/-- Squared diagonal length `D_diag = width^2 + height^2` of the grid cell (`main.tex:179, 378`). -/
@[expose] def diagSq (g : RectGrid) : ℤ := g.width ^ 2 + g.height ^ 2

/-- Width of a rectangular grid cell is strictly positive. -/
theorem width_pos (g : RectGrid) : 0 < g.width := sub_pos.mpr g.hx

/-- Height of a rectangular grid cell is strictly positive. -/
theorem height_pos (g : RectGrid) : 0 < g.height := sub_pos.mpr g.hy

/-- Squared diagonal length of a rectangular grid cell is strictly positive. -/
theorem diagSq_pos (g : RectGrid) : 0 < g.diagSq := by
  unfold diagSq
  have hw := g.width_pos
  have hh := g.height_pos
  positivity

/-- Coordinates of corner `c` of grid cell `g`. -/
@[expose] def corner (g : RectGrid) : Corner → ℤ × ℤ
  | .ll => (g.xMin, g.yMin)
  | .lu => (g.xMin, g.yMax)
  | .rl => (g.xMax, g.yMin)
  | .ru => (g.xMax, g.yMax)

@[simp] theorem corner_ll (g : RectGrid) : g.corner .ll = (g.xMin, g.yMin) := rfl
@[simp] theorem corner_lu (g : RectGrid) : g.corner .lu = (g.xMin, g.yMax) := rfl
@[simp] theorem corner_rl (g : RectGrid) : g.corner .rl = (g.xMax, g.yMin) := rfl
@[simp] theorem corner_ru (g : RectGrid) : g.corner .ru = (g.xMax, g.yMax) := rfl

/-- Real planar coordinates of corner `c` of grid cell `g`. -/
@[expose] def cornerReal (g : RectGrid) (c : Corner) : ℝ × ℝ :=
  (((g.corner c).1 : ℝ), ((g.corner c).2 : ℝ))

/-- Closed membership predicate: point `p` lies inside the grid cell `g`. -/
@[expose] def Contains (g : RectGrid) (p : ℤ × ℤ) : Prop :=
  g.xMin ≤ p.1 ∧ p.1 ≤ g.xMax ∧ g.yMin ≤ p.2 ∧ p.2 ≤ g.yMax

/-- Strict interior membership predicate: point `p` lies strictly inside the grid cell `g`. -/
@[expose] def ContainsStrict (g : RectGrid) (p : ℤ × ℤ) : Prop :=
  g.xMin < p.1 ∧ p.1 < g.xMax ∧ g.yMin < p.2 ∧ p.2 < g.yMax

/-- Strict interior membership implies closed membership. -/
theorem ContainsStrict.contains {g : RectGrid} {p : ℤ × ℤ} (h : g.ContainsStrict p) :
    g.Contains p :=
  ⟨le_of_lt h.1, le_of_lt h.2.1, le_of_lt h.2.2.1, le_of_lt h.2.2.2⟩

/-- Squared Euclidean distance from `p` to corner `c` of grid cell `g`. -/
@[expose] def cornerSqDist (g : RectGrid) (p : ℤ × ℤ) (c : Corner) : ℤ :=
  sqDist p (g.corner c)

/-- Real squared Euclidean distance from `p : ℝ × ℝ` to corner `c` of grid cell `g`. -/
@[expose] def cornerSqDistReal (g : RectGrid) (p : ℝ × ℝ) (c : Corner) : ℝ :=
  sqDistReal p (g.cornerReal c)

/-- Evaluation of `cornerSqDist` at any corner `c` as `sqDist p (g.corner c)`. -/
theorem cornerSqDist_eq_sqDist (g : RectGrid) (p : ℤ × ℤ) (c : Corner) :
    g.cornerSqDist p c = sqDist p (g.corner c) := rfl

@[simp] theorem cornerSqDist_ll (g : RectGrid) (p : ℤ × ℤ) :
    g.cornerSqDist p .ll = (g.xMin - p.1) ^ 2 + (g.yMin - p.2) ^ 2 := rfl

@[simp] theorem cornerSqDist_lu (g : RectGrid) (p : ℤ × ℤ) :
    g.cornerSqDist p .lu = (g.xMin - p.1) ^ 2 + (g.yMax - p.2) ^ 2 := rfl

@[simp] theorem cornerSqDist_rl (g : RectGrid) (p : ℤ × ℤ) :
    g.cornerSqDist p .rl = (g.xMax - p.1) ^ 2 + (g.yMin - p.2) ^ 2 := rfl

@[simp] theorem cornerSqDist_ru (g : RectGrid) (p : ℤ × ℤ) :
    g.cornerSqDist p .ru = (g.xMax - p.1) ^ 2 + (g.yMax - p.2) ^ 2 := rfl

@[simp] theorem cornerSqDistReal_ll (g : RectGrid) (p : ℝ × ℝ) :
    g.cornerSqDistReal p .ll = ((g.xMin : ℝ) - p.1) ^ 2 + ((g.yMin : ℝ) - p.2) ^ 2 := rfl

@[simp] theorem cornerSqDistReal_lu (g : RectGrid) (p : ℝ × ℝ) :
    g.cornerSqDistReal p .lu = ((g.xMin : ℝ) - p.1) ^ 2 + ((g.yMax : ℝ) - p.2) ^ 2 := rfl

@[simp] theorem cornerSqDistReal_rl (g : RectGrid) (p : ℝ × ℝ) :
    g.cornerSqDistReal p .rl = ((g.xMax : ℝ) - p.1) ^ 2 + ((g.yMin : ℝ) - p.2) ^ 2 := rfl

@[simp] theorem cornerSqDistReal_ru (g : RectGrid) (p : ℝ × ℝ) :
    g.cornerSqDistReal p .ru = ((g.xMax : ℝ) - p.1) ^ 2 + ((g.yMax : ℝ) - p.2) ^ 2 := rfl

/-- Unordered multiset of the four corner squared distances `(D_ll, D_lu, D_rl, D_ru)`
(`main.tex:271, 592-602`). -/
@[expose] def cornerDistMultiset (g : RectGrid) (p : ℤ × ℤ) : Multiset ℤ :=
  {g.cornerSqDist p .ll, g.cornerSqDist p .lu, g.cornerSqDist p .rl, g.cornerSqDist p .ru}

/-- Unordered multiset of the four real corner squared distances for `p : ℝ × ℝ`. -/
@[expose] def cornerDistMultisetReal (g : RectGrid) (p : ℝ × ℝ) : Multiset ℝ :=
  {g.cornerSqDistReal p .ll, g.cornerSqDistReal p .lu,
   g.cornerSqDistReal p .rl, g.cornerSqDistReal p .ru}

/-- List-quotient presentation of `cornerDistMultiset`. -/
theorem cornerDistMultiset_eq_ofList (g : RectGrid) (p : ℤ × ℤ) :
    g.cornerDistMultiset p =
      ↑[g.cornerSqDist p .ll, g.cornerSqDist p .lu,
        g.cornerSqDist p .rl, g.cornerSqDist p .ru] := rfl

/-- List-quotient presentation of `cornerDistMultisetReal`. -/
theorem cornerDistMultisetReal_eq_ofList (g : RectGrid) (p : ℝ × ℝ) :
    g.cornerDistMultisetReal p =
      ↑[g.cornerSqDistReal p .ll, g.cornerSqDistReal p .lu,
        g.cornerSqDistReal p .rl, g.cornerSqDistReal p .ru] := rfl

/-- Casting the integer corner-distance multiset to `ℝ` yields the real corner-distance multiset. -/
theorem cornerDistMultiset_map_cast (g : RectGrid) (p : ℤ × ℤ) :
    (g.cornerDistMultiset p).map (Int.cast : ℤ → ℝ) =
      g.cornerDistMultisetReal ((p.1 : ℝ), (p.2 : ℝ)) := by
  change Multiset.ofList
    ([g.cornerSqDist p .ll, g.cornerSqDist p .lu,
      g.cornerSqDist p .rl, g.cornerSqDist p .ru].map (Int.cast : ℤ → ℝ)) =
    Multiset.ofList
      [g.cornerSqDistReal ((p.1 : ℝ), (p.2 : ℝ)) .ll,
       g.cornerSqDistReal ((p.1 : ℝ), (p.2 : ℝ)) .lu,
       g.cornerSqDistReal ((p.1 : ℝ), (p.2 : ℝ)) .rl,
       g.cornerSqDistReal ((p.1 : ℝ), (p.2 : ℝ)) .ru]
  simp only [List.map_cons, List.map_nil, cornerSqDist, cornerSqDistReal, cornerReal,
    coe_sqDist_eq_sqDistReal]

/-- Distance `D_maxdist` from `p` to the farthest corner of grid cell `g`
(`main.tex:189, 200-201, 389-390`). -/
@[expose] def maxCornerSqDist (g : RectGrid) (p : ℤ × ℤ) : ℤ :=
  max (max (g.cornerSqDist p .ll) (g.cornerSqDist p .lu))
      (max (g.cornerSqDist p .rl) (g.cornerSqDist p .ru))

/-- Characterization of strict upper bounds on `D_maxdist` in terms of all four corners. -/
theorem maxCornerSqDist_lt_iff (g : RectGrid) (p : ℤ × ℤ) (d : ℤ) :
    g.maxCornerSqDist p < d ↔ ∀ c : Corner, g.cornerSqDist p c < d := by
  unfold maxCornerSqDist
  simp only [max_lt_iff]
  constructor
  · rintro ⟨⟨hll, hlu⟩, ⟨hrl, hru⟩⟩ c
    cases c <;> assumption
  · intro h
    exact ⟨⟨h .ll, h .lu⟩, ⟨h .rl, h .ru⟩⟩

/-- Characterization of non-strict upper bounds on `D_maxdist` in terms of all four corners. -/
theorem maxCornerSqDist_le_iff (g : RectGrid) (p : ℤ × ℤ) (d : ℤ) :
    g.maxCornerSqDist p ≤ d ↔ ∀ c : Corner, g.cornerSqDist p c ≤ d := by
  unfold maxCornerSqDist
  simp only [max_le_iff]
  constructor
  · rintro ⟨⟨hll, hlu⟩, ⟨hrl, hru⟩⟩ c
    cases c <;> assumption
  · intro h
    exact ⟨⟨h .ll, h .lu⟩, ⟨h .rl, h .ru⟩⟩

/-- Every corner squared distance is bounded above by `D_maxdist`. -/
theorem cornerSqDist_le_maxCornerSqDist (g : RectGrid) (p : ℤ × ℤ) (c : Corner) :
    g.cornerSqDist p c ≤ g.maxCornerSqDist p :=
  (g.maxCornerSqDist_le_iff p (g.maxCornerSqDist p)).mp le_rfl c

/-- British Flag identity for any rectangular grid cell `g` and any point `p : ℤ × ℤ`:
`D_ll + D_ru = D_lu + D_rl`. -/
theorem britishFlag (g : RectGrid) (p : ℤ × ℤ) :
    g.cornerSqDist p .ll + g.cornerSqDist p .ru =
      g.cornerSqDist p .lu + g.cornerSqDist p .rl := by
  rw [g.cornerSqDist_ll, g.cornerSqDist_lu, g.cornerSqDist_rl, g.cornerSqDist_ru]
  ring

/-- Horizontal opposite edge differences agree: `D_ll - D_rl = D_lu - D_ru`. -/
theorem cornerSqDist_ll_sub_rl_eq_lu_sub_ru (g : RectGrid) (p : ℤ × ℤ) :
    g.cornerSqDist p .ll - g.cornerSqDist p .rl =
      g.cornerSqDist p .lu - g.cornerSqDist p .ru := by
  linarith [g.britishFlag p]

/-- Vertical opposite edge differences agree: `D_ll - D_lu = D_rl - D_ru`. -/
theorem cornerSqDist_ll_sub_lu_eq_rl_sub_ru (g : RectGrid) (p : ℤ × ℤ) :
    g.cornerSqDist p .ll - g.cornerSqDist p .lu =
      g.cornerSqDist p .rl - g.cornerSqDist p .ru := by
  linarith [g.britishFlag p]

/-- Closed-form expression for `D_maxdist` for a driver `p` inside grid cell `g`. -/
theorem maxCornerSqDist_eq_max_sq_add_max_sq {g : RectGrid} {p : ℤ × ℤ} (hp : g.Contains p) :
    g.maxCornerSqDist p =
      max (p.1 - g.xMin) (g.xMax - p.1) ^ 2 + max (p.2 - g.yMin) (g.yMax - p.2) ^ 2 := by
  have hx1 : 0 ≤ p.1 - g.xMin := sub_nonneg.mpr hp.1
  have hx2 : 0 ≤ g.xMax - p.1 := sub_nonneg.mpr hp.2.1
  have hy1 : 0 ≤ p.2 - g.yMin := sub_nonneg.mpr hp.2.2.1
  have hy2 : 0 ≤ g.yMax - p.2 := sub_nonneg.mpr hp.2.2.2
  have hsq : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → max (a ^ 2) (b ^ 2) = max a b ^ 2 := by
    intro a b ha hb
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (by nlinarith)]
    · rw [max_eq_left h, max_eq_left (by nlinarith)]
  unfold maxCornerSqDist cornerSqDist sqDist
  simp only [corner_ll, corner_lu, corner_rl, corner_ru]
  have hll : (g.xMin - p.1) ^ 2 + (g.yMin - p.2) ^ 2 = (p.1 - g.xMin) ^ 2 + (p.2 - g.yMin) ^ 2 := by
    ring
  have hlu : (g.xMin - p.1) ^ 2 + (g.yMax - p.2) ^ 2 = (p.1 - g.xMin) ^ 2 + (g.yMax - p.2) ^ 2 := by
    ring
  have hrl : (g.xMax - p.1) ^ 2 + (g.yMin - p.2) ^ 2 = (g.xMax - p.1) ^ 2 + (p.2 - g.yMin) ^ 2 := by
    ring
  rw [hll, hlu, hrl, ← add_max, ← add_max, ← max_add, hsq _ _ hx1 hx2, hsq _ _ hy1 hy2]

/-- Motivation for enhanced pRide (`main.tex:188-191, 386-390`): for any driver `p` inside
grid cell `g`, the farthest-corner distance satisfies `D_maxdist ≤ D_diag`. -/
theorem maxCornerSqDist_le_diagSq {g : RectGrid} {p : ℤ × ℤ} (hp : g.Contains p) :
    g.maxCornerSqDist p ≤ g.diagSq := by
  rw [maxCornerSqDist_eq_max_sq_add_max_sq hp, diagSq, width, height]
  have hx : max (p.1 - g.xMin) (g.xMax - p.1) ≤ g.xMax - g.xMin :=
    max_le (by linarith [hp.2.1]) (by linarith [hp.1])
  have hy : max (p.2 - g.yMin) (g.yMax - p.2) ≤ g.yMax - g.yMin :=
    max_le (by linarith [hp.2.2.2]) (by linarith [hp.2.2.1])
  have hx0 : 0 ≤ max (p.1 - g.xMin) (g.xMax - p.1) := le_max_of_le_left (sub_nonneg.mpr hp.1)
  have hy0 : 0 ≤ max (p.2 - g.yMin) (g.yMax - p.2) := le_max_of_le_left (sub_nonneg.mpr hp.2.2.1)
  nlinarith

/-- Strict improvement of enhanced pRide over basic pRide (`main.tex:188-191, 386-390`):
for any driver `p` strictly inside grid cell `g`, `D_maxdist < D_diag`. -/
theorem maxCornerSqDist_lt_diagSq {g : RectGrid} {p : ℤ × ℤ} (hp : g.ContainsStrict p) :
    g.maxCornerSqDist p < g.diagSq := by
  rw [maxCornerSqDist_eq_max_sq_add_max_sq hp.contains, diagSq, width, height]
  have hx : max (p.1 - g.xMin) (g.xMax - p.1) < g.xMax - g.xMin :=
    max_lt (by linarith [hp.2.1]) (by linarith [hp.1])
  have hy : max (p.2 - g.yMin) (g.yMax - p.2) < g.yMax - g.yMin :=
    max_lt (by linarith [hp.2.2.2]) (by linarith [hp.2.2.1])
  have hx0 : 0 ≤ max (p.1 - g.xMin) (g.xMax - p.1) :=
    le_max_of_le_left (sub_nonneg.mpr (le_of_lt hp.1))
  have hy0 : 0 ≤ max (p.2 - g.yMin) (g.yMax - p.2) :=
    le_max_of_le_left (sub_nonneg.mpr (le_of_lt hp.2.2.1))
  nlinarith

/-- Lower bound on `D_maxdist`: `4 * D_maxdist ≥ D_diag` for every driver in `g`
(attained at the midpoint). -/
theorem diagSq_le_four_mul_maxCornerSqDist {g : RectGrid} {p : ℤ × ℤ} (hp : g.Contains p) :
    g.diagSq ≤ 4 * g.maxCornerSqDist p := by
  rw [maxCornerSqDist_eq_max_sq_add_max_sq hp, diagSq, width, height]
  have hx : g.xMax - g.xMin ≤ 2 * max (p.1 - g.xMin) (g.xMax - p.1) := by
    have h1 : p.1 - g.xMin ≤ max (p.1 - g.xMin) (g.xMax - p.1) := le_max_left _ _
    have h2 : g.xMax - p.1 ≤ max (p.1 - g.xMin) (g.xMax - p.1) := le_max_right _ _
    linarith
  have hy : g.yMax - g.yMin ≤ 2 * max (p.2 - g.yMin) (g.yMax - p.2) := by
    have h1 : p.2 - g.yMin ≤ max (p.2 - g.yMin) (g.yMax - p.2) := le_max_left _ _
    have h2 : g.yMax - p.2 ≤ max (p.2 - g.yMin) (g.yMax - p.2) := le_max_right _ _
    linarith
  have hw : 0 < g.xMax - g.xMin := sub_pos.mpr g.hx
  have hh : 0 < g.yMax - g.yMin := sub_pos.mpr g.hy
  nlinarith

/-- Enhanced pRide's driver-selection inequality `2 D_0 - D_i > D_maxdist` is satisfied whenever
basic pRide's inequality `2 D_0 - D_i > D_diag` holds (`main.tex:178, 200, 377, 399`). -/
theorem enhanced_check_of_basic_check {g : RectGrid} {p : ℤ × ℤ} (hp : g.Contains p)
    {d0 di : ℤ} (hbasic : g.diagSq < 2 * d0 - di) :
    g.maxCornerSqDist p < 2 * d0 - di :=
  lt_of_le_of_lt (maxCornerSqDist_le_diagSq hp) hbasic

end RectGrid

/-! ### Uniform rectangular grid systems and search radius `SR = 1` -/

/-- A uniform rectangular grid tiling of `ℤ × ℤ` published by the Service Provider during system
initialization (`main.tex:339-341, 365, 595-607`). -/
@[ext] structure GridSystem where
  /-- Easting origin of cell `(0, 0)`. -/
  originX : ℤ
  /-- Northing origin of cell `(0, 0)`. -/
  originY : ℤ
  /-- Uniform cell width. -/
  width : ℤ
  /-- Uniform cell height. -/
  height : ℤ
  /-- Positivity of cell width. -/
  hwidth : 0 < width
  /-- Positivity of cell height. -/
  hheight : 0 < height
  deriving DecidableEq, Repr

namespace GridSystem

/-- Rectangular grid cell indexed by `(i, j) : ℤ × ℤ`. -/
@[expose, simps] def cell (sys : GridSystem) (idx : ℤ × ℤ) : RectGrid where
  xMin := sys.originX + idx.1 * sys.width
  xMax := sys.originX + (idx.1 + 1) * sys.width
  yMin := sys.originY + idx.2 * sys.height
  yMax := sys.originY + (idx.2 + 1) * sys.height
  hx := by nlinarith [sys.hwidth]
  hy := by nlinarith [sys.hheight]

@[simp] theorem cell_width (sys : GridSystem) (idx : ℤ × ℤ) :
    (sys.cell idx).width = sys.width := by
  unfold RectGrid.width cell
  ring

@[simp] theorem cell_height (sys : GridSystem) (idx : ℤ × ℤ) :
    (sys.cell idx).height = sys.height := by
  unfold RectGrid.height cell
  ring

/-- The four orthogonally adjacent grid cells searched around the rider's grid for search radius
`SR = 1` (`main.tex:257, 365, 505, 595-607`). -/
@[expose] def adjacentCells (riderCell : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(riderCell.1 - 1, riderCell.2), (riderCell.1 + 1, riderCell.2),
   (riderCell.1, riderCell.2 - 1), (riderCell.1, riderCell.2 + 1)}

/-- For `SR = 1`, there are exactly 4 adjacent grids around the rider's grid. -/
@[simp] theorem card_adjacentCells (riderCell : ℤ × ℤ) :
    (adjacentCells riderCell).card = 4 := by
  unfold adjacentCells
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton, Prod.ext_iff]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega

/-- In pRide, the rider's own grid is never included in the `SR = 1` search (`main.tex:363-365`). -/
theorem self_notMem_adjacentCells (riderCell : ℤ × ℤ) :
    riderCell ∉ adjacentCells riderCell := by
  unfold adjacentCells
  simp [Prod.ext_iff]
  omega

/-- Distinct cells in a uniform `GridSystem` have disjoint strict interiors. -/
theorem disjoint_containsStrict (sys : GridSystem) {idx₁ idx₂ : ℤ × ℤ} (hne : idx₁ ≠ idx₂)
    {p : ℤ × ℤ} (h1 : (sys.cell idx₁).ContainsStrict p) :
    ¬ (sys.cell idx₂).ContainsStrict p := by
  intro h2
  have hw := sys.hwidth
  have hh := sys.hheight
  rcases h1 with ⟨hx1l, hx1u, hy1l, hy1u⟩
  rcases h2 with ⟨hx2l, hx2u, hy2l, hy2u⟩
  simp only [cell] at hx1l hx1u hy1l hy1u hx2l hx2u hy2l hy2u
  have hxi : idx₁.1 = idx₂.1 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have : idx₁.1 + 1 ≤ idx₂.1 := hlt
      nlinarith
    · have : idx₂.1 + 1 ≤ idx₁.1 := hgt
      nlinarith
  have hyi : idx₁.2 = idx₂.2 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have : idx₁.2 + 1 ≤ idx₂.2 := hlt
      nlinarith
    · have : idx₂.2 + 1 ≤ idx₁.2 := hgt
      nlinarith
  exact hne (Prod.ext hxi hyi)

/-- Translation of a point `p` from cell `src` to the same relative offset inside cell `dst`. -/
@[expose] def translatePoint (sys : GridSystem) (src dst p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + (dst.1 - src.1) * sys.width, p.2 + (dst.2 - src.2) * sys.height)

@[simp] theorem translatePoint_fst (sys : GridSystem) (src dst p : ℤ × ℤ) :
    (sys.translatePoint src dst p).1 = p.1 + (dst.1 - src.1) * sys.width := rfl

@[simp] theorem translatePoint_snd (sys : GridSystem) (src dst p : ℤ × ℤ) :
    (sys.translatePoint src dst p).2 = p.2 + (dst.2 - src.2) * sys.height := rfl

/-- Translating a point preserves its horizontal offset from the cell midline. -/
theorem centerX2_sub_two_mul_translatePoint (sys : GridSystem) (src dst p : ℤ × ℤ) :
    (sys.cell dst).centerX2 - 2 * (sys.translatePoint src dst p).1 =
      (sys.cell src).centerX2 - 2 * p.1 := by
  rw [sys.translatePoint_fst]
  unfold RectGrid.centerX2 cell
  ring

/-- Translating a point preserves its vertical offset from the cell midline. -/
theorem centerY2_sub_two_mul_translatePoint (sys : GridSystem) (src dst p : ℤ × ℤ) :
    (sys.cell dst).centerY2 - 2 * (sys.translatePoint src dst p).2 =
      (sys.cell src).centerY2 - 2 * p.2 := by
  rw [sys.translatePoint_snd]
  unfold RectGrid.centerY2 cell
  ring

/-- Translating a point between two cells preserves its exact squared distance to every corner. -/
theorem cornerSqDist_translatePoint (sys : GridSystem) (src dst p : ℤ × ℤ) (c : Corner) :
    (sys.cell dst).cornerSqDist (sys.translatePoint src dst p) c =
      (sys.cell src).cornerSqDist p c := by
  cases c <;> simp only [RectGrid.cornerSqDist_ll, RectGrid.cornerSqDist_lu,
    RectGrid.cornerSqDist_rl, RectGrid.cornerSqDist_ru,
    sys.translatePoint_fst, sys.translatePoint_snd, cell] <;> ring

/-- Translating a point between two cells preserves its corner-distance multiset. -/
theorem cornerDistMultiset_translatePoint (sys : GridSystem) (src dst p : ℤ × ℤ) :
    (sys.cell dst).cornerDistMultiset (sys.translatePoint src dst p) =
      (sys.cell src).cornerDistMultiset p := by
  unfold RectGrid.cornerDistMultiset
  simp only [sys.cornerSqDist_translatePoint]

/-- Translating a point between cells preserves closed cell membership. -/
theorem contains_translatePoint (sys : GridSystem) (src dst p : ℤ × ℤ)
    (hp : (sys.cell src).Contains p) :
    (sys.cell dst).Contains (sys.translatePoint src dst p) := by
  rcases hp with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [cell, translatePoint] at * <;> nlinarith

/-- Translating a point between cells preserves strict interior membership. -/
theorem containsStrict_translatePoint (sys : GridSystem) (src dst p : ℤ × ℤ)
    (hp : (sys.cell src).ContainsStrict p) :
    (sys.cell dst).ContainsStrict (sys.translatePoint src dst p) := by
  rcases hp with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [cell, translatePoint] at * <;> nlinarith

end GridSystem

/-! ### Homomorphic affine blinding and private comparison (`pride:eqn_one`) -/

/-- Affine integer blinding `V = e * D + r` performed homomorphically by the Service Provider in
Step 16 (Eq. (1), `pride:eqn_one`, `main.tex:408-420`). -/
@[expose] def blind (e r d : ℤ) : ℤ :=
  e * d + r

/-- Formula for affine blinding `blind e r d = e * d + r`. -/
theorem blind_eq_mul_add (e r d : ℤ) : blind e r d = e * d + r := rfl

/-- The five decrypted blinded values `(V', V_ll, V_lu, V_rl, V_ru)` received by the rider in
Steps 16–17 (`main.tex:411-427, 511-525`). -/
@[ext] structure BlindedComparison where
  /-- Blinded rider threshold `V' = e * D' + r`. -/
  vThreshold : ℤ
  /-- Blinded squared distance `V_c = e * D_c + r` to each corner `c`. -/
  vCorner : Corner → ℤ

/-- Construct the blinded comparison payload produced by the SP for blinding integers `(e, r)`,
rider threshold `dThreshold` (`D' = 2 D_0 - D_i`), grid cell `g`, and driver location `p`
(Eq. (1), `main.tex:411-420`). -/
@[expose, simps] def blindComparison (e r dThreshold : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    BlindedComparison where
  vThreshold := blind e r dThreshold
  vCorner c := blind e r (g.cornerSqDist p c)

/-- The rider's private comparison algorithm in Step 17 (`main.tex:425-427`): checks whether `V'`
is strictly greater than all four blinded corner distances `(V_ll, V_lu, V_rl, V_ru)`. -/
@[expose] def privateCompare (bc : BlindedComparison) : Bool :=
  decide (∀ c : Corner, bc.vCorner c < bc.vThreshold)

/-- Characterization of `privateCompare` as the decision procedure checking all four corners. -/
theorem privateCompare_eq_decide (bc : BlindedComparison) :
    privateCompare bc = decide (∀ c : Corner, bc.vCorner c < bc.vThreshold) := rfl

/-- Strict monotonicity of affine blinding for `e > 0`. -/
theorem blind_lt_blind_iff {e : ℤ} (he : 0 < e) (r d₁ d₂ : ℤ) :
    blind e r d₁ < blind e r d₂ ↔ d₁ < d₂ := by
  unfold blind
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Correctness of the enhanced pRide private comparison protocol (Step 17, `main.tex:425-427`):
for any positive multiplicative blinding integer `e > 0` and any additive blinding integer `r`,
`privateCompare` returns `true` if and only if `D' > D_maxdist`. -/
theorem privateCompare_blindComparison_iff {e : ℤ} (he : 0 < e) (r dThreshold : ℤ)
    (g : RectGrid) (p : ℤ × ℤ) :
    privateCompare (blindComparison e r dThreshold g p) = true ↔
      g.maxCornerSqDist p < dThreshold := by
  unfold privateCompare
  rw [decide_eq_true_iff, g.maxCornerSqDist_lt_iff]
  simp only [blindComparison_vCorner, blindComparison_vThreshold, blind_lt_blind_iff he]

/-- Permuted blinded comparison payload produced by the SP from `(e, r, σ)`, `dThreshold`, `g`,
and driver location `p` (`main.tex:408-420, 529, 592-594`). -/
@[expose, simps] def permutedBlindComparison (e r dThreshold : ℤ) (σ : Equiv.Perm Corner)
    (g : RectGrid) (p : ℤ × ℤ) : BlindedComparison where
  vThreshold := blind e r dThreshold
  vCorner c := blind e r (g.cornerSqDist p (σ c))

/-- Identity permutation recovers the unpermuted `blindComparison` payload. -/
theorem permutedBlindComparison_refl (e r dThreshold : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    permutedBlindComparison e r dThreshold (Equiv.refl Corner) g p =
      blindComparison e r dThreshold g p := rfl

/-- Private comparison is invariant under arbitrary corner permutations `σ : Equiv.Perm Corner`. -/
theorem privateCompare_permutedBlindComparison {e : ℤ} (he : 0 < e) (r dThreshold : ℤ)
    (σ : Equiv.Perm Corner) (g : RectGrid) (p : ℤ × ℤ) :
    privateCompare (permutedBlindComparison e r dThreshold σ g p) =
      decide (g.maxCornerSqDist p < dThreshold) := by
  rw [privateCompare_eq_decide]
  apply decide_eq_decide.mpr
  rw [g.maxCornerSqDist_lt_iff]
  simp only [permutedBlindComparison_vCorner, permutedBlindComparison_vThreshold,
    blind_lt_blind_iff he]
  exact ⟨fun h c => by simpa using h (σ.symm c), fun h c => h (σ c)⟩

/-- Data interface for an affine-homomorphic encryption scheme over integer plaintexts, abstracting
the ciphertext addition and plaintext-scalar multiplication of the FV SHE scheme used in pRide
(`main.tex:348, 408-424`). Correctness laws are separated into `AffineHE.Sound`. -/
structure AffineHE (PK SK CT : Type*) where
  /-- Encrypt an integer plaintext under a public key. -/
  enc : PK → ℤ → CT
  /-- Decrypt a ciphertext under the matching secret key. -/
  dec : SK → CT → ℤ
  /-- Homomorphic addition of two ciphertexts. -/
  hAdd : PK → CT → CT → CT
  /-- Homomorphic multiplication of a ciphertext by a plaintext integer. -/
  hSMul : PK → ℤ → CT → CT
  /-- Decidable key-pair validity check. -/
  validKeyPair : PK → SK → Bool

namespace AffineHE

/-- Decryption soundness predicate for `AffineHE`: fresh decryption, homomorphic ciphertext
addition, and homomorphic plaintext-scalar multiplication hold for every valid key pair. -/
@[expose] def Sound {PK SK CT : Type*} (he : AffineHE PK SK CT) : Prop :=
  (∀ {pk sk}, he.validKeyPair pk sk = true → ∀ m, he.dec sk (he.enc pk m) = m) ∧
  (∀ {pk sk}, he.validKeyPair pk sk = true → ∀ c₁ c₂,
    he.dec sk (he.hAdd pk c₁ c₂) = he.dec sk c₁ + he.dec sk c₂) ∧
  (∀ {pk sk}, he.validKeyPair pk sk = true → ∀ a c,
    he.dec sk (he.hSMul pk a c) = a * he.dec sk c)

/-- Homomorphic affine blinding `e · enc(D) + enc(r)` computed by the Service Provider in Step 16
(Eq. (1), `main.tex:413-417`). -/
@[expose] def blindCT {PK SK CT : Type*} (he : AffineHE PK SK CT) (pk : PK)
    (e r : ℤ) (ctD : CT) : CT :=
  he.hAdd pk (he.hSMul pk e ctD) (he.enc pk r)

/-- Decrypting a homomorphically blinded ciphertext yields the plaintext blinded value `e * D + r`
(`main.tex:413-417, 513-525`). -/
theorem dec_blindCT {PK SK CT : Type*} (he : AffineHE PK SK CT) (hs : he.Sound) {pk sk : _}
    (hkp : he.validKeyPair pk sk = true) (e r d : ℤ) :
    he.dec sk (he.blindCT pk e r (he.enc pk d)) = blind e r d := by
  rcases hs with ⟨h_enc, h_add, h_smul⟩
  unfold blindCT blind
  rw [h_add hkp, h_smul hkp, h_enc hkp, h_enc hkp]

/-- Decrypting a homomorphically blinded ciphertext `ctD` whose decryption is `d` yields
`blind e r d`. -/
theorem dec_blindCT_of_dec {PK SK CT : Type*} (he : AffineHE PK SK CT) (hs : he.Sound) {pk sk : _}
    (hkp : he.validKeyPair pk sk = true) {e r d : ℤ} {ctD : CT} (hct : he.dec sk ctD = d) :
    he.dec sk (he.blindCT pk e r ctD) = blind e r d := by
  rcases hs with ⟨h_enc, h_add, h_smul⟩
  unfold blindCT blind
  rw [h_add hkp, h_smul hkp, hct, h_enc hkp]

/-- Concrete non-degenerate instantiation of `AffineHE` over `ℤ × ℤ` where ciphertexts carry a
linearly masked pair `(m + k * u, u)` and decryption recovers `c.1 - k * c.2`. -/
@[expose] def linearMaskInst : AffineHE ℤ ℤ (ℤ × ℤ) where
  enc pk m := (m + pk, 1)
  dec sk c := c.1 - sk * c.2
  hAdd _ c₁ c₂ := (c₁.1 + c₂.1, c₁.2 + c₂.2)
  hSMul _ a c := (a * c.1, a * c.2)
  validKeyPair pk sk := decide (pk = sk ∧ sk ≠ 0)

/-- Soundness of `AffineHE.linearMaskInst`. -/
theorem linearMaskInst_sound : linearMaskInst.Sound := by
  refine ⟨?_, ?_, ?_⟩
  · intro pk sk hkp m
    obtain ⟨rfl, _⟩ := of_decide_eq_true hkp
    dsimp [linearMaskInst]
    ring
  · intro pk sk hkp c₁ c₂
    obtain ⟨rfl, _⟩ := of_decide_eq_true hkp
    dsimp [linearMaskInst]
    ring
  · intro pk sk hkp a c
    obtain ⟨rfl, _⟩ := of_decide_eq_true hkp
    dsimp [linearMaskInst]
    ring

end AffineHE

/-- Somewhat Homomorphic Encryption (`SHE`) data interface extending `AffineHE` with homomorphic
ciphertext-ciphertext multiplication (`main.tex:139-149, 370-371`). -/
structure SHE (PK SK CT : Type*) extends AffineHE PK SK CT where
  /-- Homomorphic multiplication of two ciphertexts. -/
  hMul : PK → CT → CT → CT

namespace SHE

/-- Soundness predicate for `SHE`: `toAffineHE.Sound` plus homomorphic ciphertext multiplication. -/
@[expose] def Sound {PK SK CT : Type*} (he : SHE PK SK CT) : Prop :=
  he.toAffineHE.Sound ∧
  ∀ {pk sk}, he.validKeyPair pk sk = true → ∀ c₁ c₂,
    he.dec sk (he.hMul pk c₁ c₂) = he.dec sk c₁ * he.dec sk c₂

/-- Homomorphic computation of squared Euclidean distance `(x₂ - x₁)^2 + (y₂ - y₁)^2` from
encrypted coordinates `ctP = (Enc(x₁), Enc(y₁))` and `ctQ = (Enc(x₂), Enc(y₂))`
(Step 8, `main.tex:370-371`). -/
@[expose] def sqDistCT {PK SK CT : Type*} (he : SHE PK SK CT) (pk : PK)
    (ctP ctQ : CT × CT) : CT :=
  let dx := he.hAdd pk ctQ.1 (he.hSMul pk (-1) ctP.1)
  let dy := he.hAdd pk ctQ.2 (he.hSMul pk (-1) ctP.2)
  he.hAdd pk (he.hMul pk dx dx) (he.hMul pk dy dy)

/-- Decrypting `sqDistCT` of two encrypted points yields `sqDist p q`. -/
theorem dec_sqDistCT {PK SK CT : Type*} (he : SHE PK SK CT) (hs : he.Sound) {pk sk : _}
    (hkp : he.validKeyPair pk sk = true) (p q : ℤ × ℤ) :
    he.dec sk (he.sqDistCT pk (he.enc pk p.1, he.enc pk p.2) (he.enc pk q.1, he.enc pk q.2)) =
      sqDist p q := by
  rcases hs with ⟨⟨h_enc, h_add, h_smul⟩, h_mul⟩
  unfold sqDistCT sqDist
  rw [h_add hkp, h_mul hkp, h_mul hkp, h_add hkp, h_add hkp,
      h_smul hkp, h_smul hkp, h_enc hkp, h_enc hkp, h_enc hkp, h_enc hkp]
  ring

/-- Concrete non-degenerate `SHE` instantiation using polynomial evaluation at `sk`
(`enc pk m x = m + (x - pk)`, `dec sk c = c sk`). -/
@[expose] def polyEvalInst : SHE ℤ ℤ (ℤ → ℤ) where
  enc pk m := fun x => m + (x - pk)
  dec sk c := c sk
  hAdd _ c₁ c₂ := fun x => c₁ x + c₂ x
  hSMul _ a c := fun x => a * c x
  hMul _ c₁ c₂ := fun x => c₁ x * c₂ x
  validKeyPair pk sk := decide (pk = sk ∧ sk ≠ 0)

/-- Soundness of `SHE.polyEvalInst`. -/
theorem polyEvalInst_sound : polyEvalInst.Sound := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro pk sk hkp m
    obtain ⟨rfl, _⟩ := of_decide_eq_true hkp
    dsimp [polyEvalInst]
    ring
  · intro pk sk hkp c₁ c₂
    obtain ⟨rfl, _⟩ := of_decide_eq_true hkp
    dsimp [polyEvalInst]
  · intro pk sk hkp a c
    obtain ⟨rfl, _⟩ := of_decide_eq_true hkp
    dsimp [polyEvalInst]
  · intro pk sk hkp c₁ c₂
    obtain ⟨rfl, _⟩ := of_decide_eq_true hkp
    dsimp [polyEvalInst]

end SHE

end Papers.arxiv_2210_13263
