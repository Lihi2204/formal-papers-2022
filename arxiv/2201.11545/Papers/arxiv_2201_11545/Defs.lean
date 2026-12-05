module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Keleti, Stephen Lacina, Changshuo
   Liu, Mengzhen Liu, José Ramón Tuirán Rangel, "Tiling of rectangles with squares via
   Diophantine approximation", arXiv:2201.11545, https://arxiv.org/abs/2201.11545. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoxIntegral.Partition.Basic
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.Convex.TakagiFunction
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Core Definitions and Tiling Carriers

Core definitions, predicates, and affine actions for *Tiling of rectangles with squares and
related problems via Diophantine approximation* (`arXiv:2201.11545`).

## Main declarations

- `halfShiftedVerticalLine`, `halfShiftedHorizontalLine`, `halfIntOpenSet`, `halfIntClosedSet`,
  `halfIntOpenCount`, `halfIntClosedCount`: Half-shifted grid lines (Definition `verthordef`) and
  line-counting functions.
- `IsSquare`, `IsHypercube`, `HasAspectRatio`, `IsSimilarTo`, `boxScale`, `boxTranslate`,
  `boxSwap`: Canonical `BoxIntegral.Box` predicates and affine actions.
- `obliqueEquiv`, `ObliqueTriangle`, `IsEquilateralTiling`, `ObliqueTriangle.scale`: The `60°`
  oblique coordinate system `Ψ(a, b) = (a + b/2, √3 b / 2)` into `EuclideanSpace ℝ (Fin 2)` and
  equilateral triangles `T(a, b, c)`.
- `HorizTrapOrTri`, `IsHorizTrapOrTriTiling`: Closed horizontal-base trapezoids and triangles in
  `EuclideanSpace ℝ (Fin 2)`.
-/

namespace Papers.arxiv_2201_11545

public section

open BoxIntegral

/-! ### Half-Shifted Grid Lines -/

/-- A `1/2`-shifted vertical grid line `{k + 1/2} × ℝ` in `Fin 2 → ℝ`. -/
def halfShiftedVerticalLine (k : ℤ) : Set (Fin 2 → ℝ) :=
  {p | p 0 = (k : ℝ) + 1 / 2}

/-- A `1/2`-shifted horizontal grid line `ℝ × {k + 1/2}` in `Fin 2 → ℝ`. -/
def halfShiftedHorizontalLine (k : ℤ) : Set (Fin 2 → ℝ) :=
  {p | p 1 = (k : ℝ) + 1 / 2}

theorem halfShiftedVerticalLine_def (k : ℤ) :
    halfShiftedVerticalLine k = {p | p 0 = (k : ℝ) + 1 / 2} := by rfl

theorem halfShiftedHorizontalLine_def (k : ℤ) :
    halfShiftedHorizontalLine k = {p | p 1 = (k : ℝ) + 1 / 2} := by rfl

@[simp]
theorem mem_halfShiftedVerticalLine {k : ℤ} {p : Fin 2 → ℝ} :
    p ∈ halfShiftedVerticalLine k ↔ p 0 = (k : ℝ) + 1 / 2 := Iff.rfl

@[simp]
theorem mem_halfShiftedHorizontalLine {k : ℤ} {p : Fin 2 → ℝ} :
    p ∈ halfShiftedHorizontalLine k ↔ p 1 = (k : ℝ) + 1 / 2 := Iff.rfl

/-- The set of integers `k` such that `k + 1/2` lies strictly between `a` and `b`. -/
def halfIntOpenSet (a b : ℝ) : Set ℤ :=
  {k : ℤ | a < (k : ℝ) + 1 / 2 ∧ (k : ℝ) + 1 / 2 < b}

/-- The set of integers `k` such that `k + 1/2` lies in the closed interval `[a, b]`. -/
def halfIntClosedSet (a b : ℝ) : Set ℤ :=
  {k : ℤ | a ≤ (k : ℝ) + 1 / 2 ∧ (k : ℝ) + 1 / 2 ≤ b}

theorem halfIntOpenSet_def (a b : ℝ) :
    halfIntOpenSet a b = {k : ℤ | a < (k : ℝ) + 1 / 2 ∧ (k : ℝ) + 1 / 2 < b} := by rfl

theorem halfIntClosedSet_def (a b : ℝ) :
    halfIntClosedSet a b = {k : ℤ | a ≤ (k : ℝ) + 1 / 2 ∧ (k : ℝ) + 1 / 2 ≤ b} := by rfl

@[simp]
theorem mem_halfIntOpenSet {a b : ℝ} {k : ℤ} :
    k ∈ halfIntOpenSet a b ↔ a < (k : ℝ) + 1 / 2 ∧ (k : ℝ) + 1 / 2 < b := Iff.rfl

@[simp]
theorem mem_halfIntClosedSet {a b : ℝ} {k : ℤ} :
    k ∈ halfIntClosedSet a b ↔ a ≤ (k : ℝ) + 1 / 2 ∧ (k : ℝ) + 1 / 2 ≤ b := Iff.rfl

/-- The number of `1/2`-shifted integers `k + 1/2` strictly inside `(a, b)`. -/
noncomputable def halfIntOpenCount (a b : ℝ) : ℕ := (halfIntOpenSet a b).ncard

/-- The number of `1/2`-shifted integers `k + 1/2` in the closed interval `[a, b]`. -/
noncomputable def halfIntClosedCount (a b : ℝ) : ℕ := (halfIntClosedSet a b).ncard

theorem halfIntOpenCount_def (a b : ℝ) :
    halfIntOpenCount a b = (halfIntOpenSet a b).ncard := by rfl

theorem halfIntClosedCount_def (a b : ℝ) :
    halfIntClosedCount a b = (halfIntClosedSet a b).ncard := by rfl

/-! ### Box Predicates and Affine Actions -/

/-- A rectangle `B : Box (Fin 2)` is a square if its horizontal and vertical sides are equal. -/
def IsSquare (B : Box (Fin 2)) : Prop :=
  B.upper 0 - B.lower 0 = B.upper 1 - B.lower 1

/-- A `d`-dimensional hypercuboid `B : Box (Fin d)` is a hypercube if all sides are equal. -/
def IsHypercube {d : ℕ} (B : Box (Fin d)) : Prop :=
  ∀ i j : Fin d, B.upper i - B.lower i = B.upper j - B.lower j

/-- A rectangle `B : Box (Fin 2)` has vertical-to-horizontal side ratio `p / q`. -/
def HasAspectRatio (B : Box (Fin 2)) (p q : ℕ) : Prop :=
  (q : ℝ) * (B.upper 1 - B.lower 1) = (p : ℝ) * (B.upper 0 - B.lower 0)

/-- A `d`-dimensional hypercuboid `B : Box (Fin d)` is similar to `q 0 × ... × q (d - 1)`. -/
def IsSimilarTo {d : ℕ} (B : Box (Fin d)) (q : Fin d → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ j : Fin d, B.upper j - B.lower j = c * (q j : ℝ)

theorem isSquare_def (B : Box (Fin 2)) :
    IsSquare B ↔ B.upper 0 - B.lower 0 = B.upper 1 - B.lower 1 := Iff.rfl

theorem isHypercube_def {d : ℕ} (B : Box (Fin d)) :
    IsHypercube B ↔ ∀ i j : Fin d, B.upper i - B.lower i = B.upper j - B.lower j := Iff.rfl

theorem hasAspectRatio_def (B : Box (Fin 2)) (p q : ℕ) :
    HasAspectRatio B p q ↔
      (q : ℝ) * (B.upper 1 - B.lower 1) = (p : ℝ) * (B.upper 0 - B.lower 0) := Iff.rfl

theorem isSimilarTo_def {d : ℕ} (B : Box (Fin d)) (q : Fin d → ℕ) :
    IsSimilarTo B q ↔ ∃ c : ℝ, 0 < c ∧ ∀ j : Fin d, B.upper j - B.lower j = c * (q j : ℝ) :=
  Iff.rfl

/-- Positive homothetic scaling of a `Box ι` by factor `t > 0`. -/
@[expose] def boxScale {ι : Type*} (t : ℝ) (ht : 0 < t) (B : Box ι) : Box ι where
  lower := fun i ↦ t * B.lower i
  upper := fun i ↦ t * B.upper i
  lower_lt_upper := fun i ↦ mul_lt_mul_of_pos_left (B.lower_lt_upper i) ht

/-- Translation of a `Box ι` by a vector `v : ι → ℝ`. -/
@[expose] def boxTranslate {ι : Type*} (v : ι → ℝ) (B : Box ι) : Box ι where
  lower := fun i ↦ B.lower i + v i
  upper := fun i ↦ B.upper i + v i
  lower_lt_upper := fun i ↦ by linarith [B.lower_lt_upper i]

/-- Coordinate transposition of a planar `Box (Fin 2)`, swapping the `x`- and `y`-axes. -/
@[expose] def boxSwap (B : Box (Fin 2)) : Box (Fin 2) where
  lower := fun i ↦ B.lower (Fin.rev i)
  upper := fun i ↦ B.upper (Fin.rev i)
  lower_lt_upper := fun i ↦ B.lower_lt_upper (Fin.rev i)

/-! ### Oblique `60°` Coordinates, Equilateral Triangles, and Horizontal Trapezoids -/

/-- The `60°` oblique coordinate isomorphism `Ψ(a, b) = (a + b / 2, √3 b / 2)` from `ℝ × ℝ` onto
the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def obliqueEquiv : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.1 + p.2 / 2, Real.sqrt 3 * p.2 / 2]
  invFun v := (v 0 - v 1 / Real.sqrt 3, 2 * v 1 / Real.sqrt 3)
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r p := by ext i; fin_cases i <;> simp <;> ring
  left_inv p := by
    have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    ext
    · change (p.1 + p.2 / 2) - (Real.sqrt 3 * p.2 / 2) / Real.sqrt 3 = p.1
      field_simp [h3]; ring
    · change 2 * (Real.sqrt 3 * p.2 / 2) / Real.sqrt 3 = p.2
      field_simp [h3]
  right_inv v := by
    have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    ext i; fin_cases i
    · change (v 0 - v 1 / Real.sqrt 3) + (2 * v 1 / Real.sqrt 3) / 2 = v 0
      field_simp [h3]; ring
    · change Real.sqrt 3 * (2 * v 1 / Real.sqrt 3) / 2 = v 1
      field_simp [h3]

@[simp] theorem obliqueEquiv_apply_zero (p : ℝ × ℝ) : obliqueEquiv p 0 = p.1 + p.2 / 2 := by rfl

@[simp] theorem obliqueEquiv_apply_one (p : ℝ × ℝ) :
    obliqueEquiv p 1 = Real.sqrt 3 * p.2 / 2 := by rfl

theorem obliqueEquiv_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    obliqueEquiv.symm v = (v 0 - v 1 / Real.sqrt 3, 2 * v 1 / Real.sqrt 3) := by rfl

/-- An equilateral triangle `T(x, y, side)` in the `60°` oblique coordinate system (`side ≠ 0`). -/
@[ext]
structure ObliqueTriangle where
  /-- First `Ψ`-coordinate of the base vertex. -/
  x : ℝ
  /-- Second `Ψ`-coordinate of the base vertex. -/
  y : ℝ
  /-- Signed side length in `Ψ`-coordinates (nonzero). -/
  side : ℝ
  side_ne_zero : side ≠ 0

/-- The three vertices of `T : ObliqueTriangle` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ObliqueTriangle.vertices (T : ObliqueTriangle) :
    Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => obliqueEquiv (T.x, T.y)
  | 1 => obliqueEquiv (T.x + T.side, T.y)
  | 2 => obliqueEquiv (T.x, T.y + T.side)

@[simp] theorem ObliqueTriangle.vertices_zero (T : ObliqueTriangle) :
    T.vertices 0 = obliqueEquiv (T.x, T.y) := by rfl

@[simp] theorem ObliqueTriangle.vertices_one (T : ObliqueTriangle) :
    T.vertices 1 = obliqueEquiv (T.x + T.side, T.y) := by rfl

@[simp] theorem ObliqueTriangle.vertices_two (T : ObliqueTriangle) :
    T.vertices 2 = obliqueEquiv (T.x, T.y + T.side) := by rfl

/-- The closed region of `T : ObliqueTriangle` in `Ψ`-coordinates `ℝ × ℝ`. -/
noncomputable def ObliqueTriangle.coordsSet (T : ObliqueTriangle) : Set (ℝ × ℝ) :=
  if 0 < T.side then {p | T.x ≤ p.1 ∧ T.y ≤ p.2 ∧ p.1 + p.2 ≤ T.x + T.y + T.side}
  else {p | p.1 ≤ T.x ∧ p.2 ≤ T.y ∧ T.x + T.y + T.side ≤ p.1 + p.2}

/-- The open interior of `T : ObliqueTriangle` in `Ψ`-coordinates `ℝ × ℝ`. -/
noncomputable def ObliqueTriangle.interiorCoordsSet (T : ObliqueTriangle) : Set (ℝ × ℝ) :=
  if 0 < T.side then {p | T.x < p.1 ∧ T.y < p.2 ∧ p.1 + p.2 < T.x + T.y + T.side}
  else {p | p.1 < T.x ∧ p.2 < T.y ∧ T.x + T.y + T.side < p.1 + p.2}

theorem ObliqueTriangle.coordsSet_def (T : ObliqueTriangle) :
    T.coordsSet = if 0 < T.side then {p | T.x ≤ p.1 ∧ T.y ≤ p.2 ∧ p.1 + p.2 ≤ T.x + T.y + T.side}
      else {p | p.1 ≤ T.x ∧ p.2 ≤ T.y ∧ T.x + T.y + T.side ≤ p.1 + p.2} := by rfl

theorem ObliqueTriangle.interiorCoordsSet_def (T : ObliqueTriangle) :
    T.interiorCoordsSet =
      if 0 < T.side then {p | T.x < p.1 ∧ T.y < p.2 ∧ p.1 + p.2 < T.x + T.y + T.side}
      else {p | p.1 < T.x ∧ p.2 < T.y ∧ T.x + T.y + T.side < p.1 + p.2} := by rfl

/-- The closed equilateral triangle `T(x, y, side)` as a subset of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ObliqueTriangle.toSet (T : ObliqueTriangle) :
    Set (EuclideanSpace ℝ (Fin 2)) := obliqueEquiv '' T.coordsSet

/-- The open interior of `T(x, y, side)` as a subset of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ObliqueTriangle.interiorSet (T : ObliqueTriangle) :
    Set (EuclideanSpace ℝ (Fin 2)) := obliqueEquiv '' T.interiorCoordsSet

theorem ObliqueTriangle.toSet_def (T : ObliqueTriangle) :
    T.toSet = obliqueEquiv '' T.coordsSet := by rfl

theorem ObliqueTriangle.interiorSet_def (T : ObliqueTriangle) :
    T.interiorSet = obliqueEquiv '' T.interiorCoordsSet := by rfl

/-- A finite collection `tiles` of `ObliqueTriangle`s tiles a region `Ω ⊆ EuclideanSpace ℝ (Fin 2)`
if their closed sets cover `Ω` and their open interiors are pairwise disjoint. -/
def IsEquilateralTiling (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (tiles : Finset ObliqueTriangle) : Prop :=
  (⋃ T ∈ tiles, T.toSet) = Ω ∧
    Set.Pairwise (tiles : Set ObliqueTriangle) (Function.onFun Disjoint ObliqueTriangle.interiorSet)

theorem isEquilateralTiling_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (tiles : Finset ObliqueTriangle) :
    IsEquilateralTiling Ω tiles ↔ (⋃ T ∈ tiles, T.toSet) = Ω ∧
      Set.Pairwise (tiles : Set ObliqueTriangle)
        (Function.onFun Disjoint ObliqueTriangle.interiorSet) := Iff.rfl

/-- Positive homothetic scaling of an `ObliqueTriangle` by `t > 0`. -/
@[expose] def ObliqueTriangle.scale (t : ℝ) (ht : 0 < t) (T : ObliqueTriangle) :
    ObliqueTriangle where
  x := t * T.x
  y := t * T.y
  side := t * T.side
  side_ne_zero := mul_ne_zero ht.ne' T.side_ne_zero

/-- A closed trapezoid with two horizontal sides or triangle with a horizontal side in
`EuclideanSpace ℝ (Fin 2)`. -/
@[ext]
structure HorizTrapOrTri where
  /-- Bottom Euclidean `y`-coordinate. -/
  yBot : ℝ
  /-- Top Euclidean `y`-coordinate. -/
  yTop : ℝ
  /-- Left endpoint `x`-coordinate on the bottom horizontal edge. -/
  xBotL : ℝ
  /-- Right endpoint `x`-coordinate on the bottom horizontal edge. -/
  xBotR : ℝ
  /-- Left endpoint `x`-coordinate on the top horizontal edge. -/
  xTopL : ℝ
  /-- Right endpoint `x`-coordinate on the top horizontal edge. -/
  xTopR : ℝ
  yBot_lt_yTop : yBot < yTop
  bot_le : xBotL ≤ xBotR
  top_le : xTopL ≤ xTopR
  nondeg : xBotL < xBotR ∨ xTopL < xTopR

/-- Affine parametrization of the left slant line of `T : HorizTrapOrTri` as a function of `y`. -/
noncomputable def HorizTrapOrTri.leftX (T : HorizTrapOrTri) (y : ℝ) : ℝ :=
  T.xBotL + (y - T.yBot) / (T.yTop - T.yBot) * (T.xTopL - T.xBotL)

/-- Affine parametrization of the right slant line of `T : HorizTrapOrTri` as a function of `y`. -/
noncomputable def HorizTrapOrTri.rightX (T : HorizTrapOrTri) (y : ℝ) : ℝ :=
  T.xBotR + (y - T.yBot) / (T.yTop - T.yBot) * (T.xTopR - T.xBotR)

theorem HorizTrapOrTri.leftX_def (T : HorizTrapOrTri) (y : ℝ) :
    T.leftX y = T.xBotL + (y - T.yBot) / (T.yTop - T.yBot) * (T.xTopL - T.xBotL) := by rfl

theorem HorizTrapOrTri.rightX_def (T : HorizTrapOrTri) (y : ℝ) :
    T.rightX y = T.xBotR + (y - T.yBot) / (T.yTop - T.yBot) * (T.xTopR - T.xBotR) := by rfl

/-- The closed region in `EuclideanSpace ℝ (Fin 2)` represented by `T : HorizTrapOrTri`. -/
noncomputable def HorizTrapOrTri.toSet (T : HorizTrapOrTri) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | T.yBot ≤ v 1 ∧ v 1 ≤ T.yTop ∧ T.leftX (v 1) ≤ v 0 ∧ v 0 ≤ T.rightX (v 1)}

/-- The open interior in `EuclideanSpace ℝ (Fin 2)` represented by `T : HorizTrapOrTri`. -/
noncomputable def HorizTrapOrTri.interiorSet (T : HorizTrapOrTri) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | T.yBot < v 1 ∧ v 1 < T.yTop ∧ T.leftX (v 1) < v 0 ∧ v 0 < T.rightX (v 1)}

/-- Predicate distinguishing genuine trapezoids from triangles with one horizontal side. -/
def HorizTrapOrTri.IsHorizTrapezoid (T : HorizTrapOrTri) : Prop :=
  T.xBotL < T.xBotR ∧ T.xTopL < T.xTopR

theorem HorizTrapOrTri.toSet_def (T : HorizTrapOrTri) : T.toSet =
    {v | T.yBot ≤ v 1 ∧ v 1 ≤ T.yTop ∧ T.leftX (v 1) ≤ v 0 ∧ v 0 ≤ T.rightX (v 1)} := by rfl

theorem HorizTrapOrTri.interiorSet_def (T : HorizTrapOrTri) : T.interiorSet =
    {v | T.yBot < v 1 ∧ v 1 < T.yTop ∧ T.leftX (v 1) < v 0 ∧ v 0 < T.rightX (v 1)} := by rfl

theorem HorizTrapOrTri.isHorizTrapezoid_def (T : HorizTrapOrTri) :
    T.IsHorizTrapezoid ↔ T.xBotL < T.xBotR ∧ T.xTopL < T.xTopR := Iff.rfl

@[simp] theorem HorizTrapOrTri.mem_toSet {T : HorizTrapOrTri} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ T.toSet ↔
      T.yBot ≤ v 1 ∧ v 1 ≤ T.yTop ∧ T.leftX (v 1) ≤ v 0 ∧ v 0 ≤ T.rightX (v 1) := Iff.rfl

@[simp] theorem HorizTrapOrTri.mem_interiorSet {T : HorizTrapOrTri}
    {v : EuclideanSpace ℝ (Fin 2)} : v ∈ T.interiorSet ↔
      T.yBot < v 1 ∧ v 1 < T.yTop ∧ T.leftX (v 1) < v 0 ∧ v 0 < T.rightX (v 1) := Iff.rfl

/-- A finite collection `tiles` of `HorizTrapOrTri`s tiles `Ω` if their closed sets cover `Ω`
and their open interiors are pairwise disjoint. -/
def IsHorizTrapOrTriTiling (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (tiles : Finset HorizTrapOrTri) : Prop :=
  (⋃ S ∈ tiles, S.toSet) = Ω ∧
    Set.Pairwise (tiles : Set HorizTrapOrTri) (Function.onFun Disjoint HorizTrapOrTri.interiorSet)

theorem isHorizTrapOrTriTiling_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (tiles : Finset HorizTrapOrTri) :
    IsHorizTrapOrTriTiling Ω tiles ↔ (⋃ S ∈ tiles, S.toSet) = Ω ∧
      Set.Pairwise (tiles : Set HorizTrapOrTri)
        (Function.onFun Disjoint HorizTrapOrTri.interiorSet) := Iff.rfl

end

end Papers.arxiv_2201_11545
