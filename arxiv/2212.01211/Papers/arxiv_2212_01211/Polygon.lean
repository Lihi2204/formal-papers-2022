module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Meijer, Tillmann Miltzow, "Sometimes
   Two Irrational Guards are Needed", arXiv:2212.01211, https://arxiv.org/abs/2212.01211, DOI:
   https://doi.org/10.46298/dmtcs.11563. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01211.SimplePolyCheck
public import Papers.arxiv_2212_01211.SlabGeometry

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The 26-Vertex Monotone Art Gallery Polygon (Section 5)

Defines the 26-vertex rational simple monotone polygon `repairedPolygon` from Section 5 of
*Sometimes Two Irrational Guards are Needed* (`arXiv:2212.01211`), matching all five stated
supporting lines in Section 5.1 (the guard segments `y = x + 8` and `y = x - 5.7` and the three
quadrilateral pocket walls), together with the irrational optimal guards `guardL` and `guardT`,
the three window ends `windowW1`, `windowW2`, `windowW3`, and its 11-slab decomposition
`repairedSlabChain`.

Note: Table 1 of `arXiv:2212.01211` (`main.tex:543–553`) contains three typographical discrepancies
(`v₁₁ = (11.4, 6)` instead of `(11.7, 6)`, `v₁₃ = (12, 624712/107015)` instead of
`(12, 624712/107175)`, and a sign typo in `w₃`). `repairedPolygon` uses the supporting-line
consistent vertices `v₁₁ = (11.7, 6)` and `v₁₃ = (12, 624712/107175)`; see `Table1Notes.lean` for
the formal analysis and integer-guard counterexample for the literal Table 1 coordinates.

## Main definitions

* `repairedVertsQ`: the 26 rational vertex coordinates (`Fin 26 → QPt`).
* `repairedPolygon`: the certified `TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))`.
* `guardL`, `guardT`: the two irrational guards `l*` and `t*`.
* `windowW1`, `windowW2`, `windowW3`: the three window ends `w₁, w₂, w₃`.
* `topWallY`, `rightWallY`, `bottomWallY`: supporting-line equations of the three pocket walls.
* `repairedSlabChain`: 11-slab x-monotone decomposition of `polygonRegion repairedPolygon`.

## Main results

* `repairedPolygon_isSimple`: simplicity of the 26-gon.
* `polygonRegion_repairedPolygon`: `polygonRegion repairedPolygon = repairedSlabChain.region`.
* `hasRationalVertices_repairedPolygon`: rationality of all 26 vertices.
* `isMonotonePolygon_repairedPolygon`: monotonicity of `repairedPolygon`.
* Region exclusion lemmas characterizing the exterior pockets used in `Uniqueness.lean`.
-/

public section

namespace Papers.arxiv_2212_01211

open Set

/-! ### Wall supporting lines and rational vertices -/

/-- Top pocket wall supporting line: `y = (-76567 * x + 771790) / 29357` (`main.tex:578`). -/
noncomputable def topWallY (x : ℝ) : ℝ := (-76567 / 29357 : ℝ) * x + (771790 / 29357 : ℝ)

/-- Right pocket wall supporting line: `y = (101007 * x - 587372) / 107175` (`main.tex:579`). -/
noncomputable def rightWallY (x : ℝ) : ℝ := (33669 / 35725 : ℝ) * x + (-587372 / 107175 : ℝ)

/-- Bottom pocket wall supporting line: `y = (29343 * x - 201500) / 34407` (`main.tex:580`). -/
noncomputable def bottomWallY (x : ℝ) : ℝ := (9781 / 11469 : ℝ) * x + (-201500 / 34407 : ℝ)

/-- Lower boundary line between `v₂₀ = (4.33, -1.37)` and `v₁₉ = (4.5, -138913/68814)`. -/
noncomputable def botPocketDiagY (x : ℝ) : ℝ :=
  (-2231891 / 584919 : ℝ) * x + (8862749 / 584919 : ℝ)

/-- Formula for `topWallY`. -/
theorem topWallY_eq (x : ℝ) : topWallY x = (-76567 / 29357 : ℝ) * x + 771790 / 29357 := by rfl

/-- Formula for `rightWallY`. -/
theorem rightWallY_eq (x : ℝ) : rightWallY x = (33669 / 35725 : ℝ) * x + -587372 / 107175 := by rfl

/-- Formula for `bottomWallY`. -/
theorem bottomWallY_eq (x : ℝ) : bottomWallY x = (9781 / 11469 : ℝ) * x + -201500 / 34407 := by rfl

/-- Formula for `botPocketDiagY`. -/
theorem botPocketDiagY_eq (x : ℝ) :
    botPocketDiagY x = (-2231891 / 584919 : ℝ) * x + 8862749 / 584919 := by rfl

/-- The 26 rational vertices `v₁, ..., v₂₆` of the supporting-line-consistent polygon
(Table 1 with `v₁₁ = (11.7, 6)` on `y = x - 5.7` and `v₁₃ = (12, 624712/107175)` on the right
pocket wall). -/
@[expose] def repairedVertsQ (i : Fin 26) : QPt :=
  match i.val with
  | 0  => ⟨0, 1, 10, 1, by decide, by decide⟩
  | 1  => ⟨2, 1, 10, 1, by decide, by decide⟩
  | 2  => ⟨5, 2, 21, 2, by decide, by decide⟩
  | 3  => ⟨5, 2, 10, 1, by decide, by decide⟩
  | 4  => ⟨4, 1, 10, 1, by decide, by decide⟩
  | 5  => ⟨4, 1, 465522, 29357, by decide, by decide⟩
  | 6  => ⟨6, 1, 312388, 29357, by decide, by decide⟩
  | 7  => ⟨6, 1, 10, 1, by decide, by decide⟩
  | 8  => ⟨10, 1, 10, 1, by decide, by decide⟩
  | 9  => ⟨10, 1, 6, 1, by decide, by decide⟩
  | 10 => ⟨117, 10, 6, 1, by decide, by decide⟩
  | 11 => ⟨12, 1, 63, 10, by decide, by decide⟩
  | 12 => ⟨12, 1, 624712, 107175, by decide, by decide⟩
  | 13 => ⟨1016072, 101007, 4, 1, by decide, by decide⟩
  | 14 => ⟨10, 1, 4, 1, by decide, by decide⟩
  | 15 => ⟨10, 1, 0, 1, by decide, by decide⟩
  | 16 => ⟨6, 1, 0, 1, by decide, by decide⟩
  | 17 => ⟨6, 1, -25442, 34407, by decide, by decide⟩
  | 18 => ⟨9, 2, -138913, 68814, by decide, by decide⟩
  | 19 => ⟨433, 100, -137, 100, by decide, by decide⟩
  | 20 => ⟨4, 1, -17, 10, by decide, by decide⟩
  | 21 => ⟨4, 1, 0, 1, by decide, by decide⟩
  | 22 => ⟨0, 1, 0, 1, by decide, by decide⟩
  | 23 => ⟨0, 1, 8, 1, by decide, by decide⟩
  | 24 => ⟨-1, 2, 15, 2, by decide, by decide⟩
  | _  => ⟨0, 1, 83, 10, by decide, by decide⟩

/-- The 26-vertex rational polygon is simple. -/
theorem repairedPolygon_isSimple : (qptPolygon repairedVertsQ).IsSimple ℝ := by
  refine isSimple_qptPolygon_of_rows fun i ↦ ?_
  fin_cases i <;> decide

/-- The certified 26-vertex simple polygon `repairedPolygon`. -/
@[expose] noncomputable def repairedPolygon :
    TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)) where
  numVertices := 26
  toPolygon := qptPolygon repairedVertsQ
  isSimple := repairedPolygon_isSimple

/-- All 26 vertices of `repairedPolygon` have rational coordinates. -/
theorem hasRationalVertices_repairedPolygon : HasRationalVertices repairedPolygon :=
  hasRationalVertices_of_qptPolygon repairedVertsQ repairedPolygon_isSimple

/-! ### Optimal irrational guards and window ends -/

/-- Upper-left irrational guard `l* = (3.7 - 2.2√2, 11.7 - 2.2√2)` (`main.tex:548, 589`). -/
noncomputable def guardL : EuclideanSpace ℝ (Fin 2) :=
  pt (37 / 10 - 22 / 10 * Real.sqrt 2) (117 / 10 - 22 / 10 * Real.sqrt 2)

/-- Lower-right irrational guard `t* = (7.4 - 0.5√2, 1.7 - 0.5√2)` (`main.tex:549, 589`). -/
noncomputable def guardT : EuclideanSpace ℝ (Fin 2) :=
  pt (74 / 10 - 5 / 10 * Real.sqrt 2) (17 / 10 - 5 / 10 * Real.sqrt 2)

/-- Top-pocket window end `w₁` (`main.tex:550`). -/
noncomputable def windowW1 : EuclideanSpace ℝ (Fin 2) :=
  pt ((293570 * Real.sqrt 2 + 8052346) / 1425913)
     ((-765670 * Real.sqrt 2 + 16485384) / 1425913)

/-- Right-pocket window end `w₂` (`main.tex:551`). -/
noncomputable def windowW2 : EuclideanSpace ℝ (Fin 2) :=
  pt ((1071750 * Real.sqrt 2 + 29733818) / 2673483)
     ((1010070 * Real.sqrt 2 + 13370606) / 2673483)

/-- Bottom-pocket window end `w₃` (with corrected `-1804526` constant term on the bottom wall;
cf. `main.tex:552` and `Table1Notes.lean`). -/
noncomputable def windowW3 : EuclideanSpace ℝ (Fin 2) :=
  pt ((344070 * Real.sqrt 2 + 3108526) / 760803)
     ((293430 * Real.sqrt 2 - 1804526) / 760803)

/-- First coordinate of `guardL`. -/
theorem guardL_zero : guardL 0 = 37 / 10 - 22 / 10 * Real.sqrt 2 := by simp [guardL]

/-- Second coordinate of `guardL`. -/
theorem guardL_one : guardL 1 = 117 / 10 - 22 / 10 * Real.sqrt 2 := by simp [guardL]

/-- First coordinate of `guardT`. -/
theorem guardT_zero : guardT 0 = 74 / 10 - 5 / 10 * Real.sqrt 2 := by simp [guardT]

/-- Second coordinate of `guardT`. -/
theorem guardT_one : guardT 1 = 17 / 10 - 5 / 10 * Real.sqrt 2 := by simp [guardT]

/-- First coordinate of `windowW1`. -/
theorem windowW1_zero : windowW1 0 = (293570 * Real.sqrt 2 + 8052346) / 1425913 := by
  simp [windowW1]

/-- Second coordinate of `windowW1`. -/
theorem windowW1_one : windowW1 1 = (-765670 * Real.sqrt 2 + 16485384) / 1425913 := by
  simp [windowW1]

/-- First coordinate of `windowW2`. -/
theorem windowW2_zero : windowW2 0 = (1071750 * Real.sqrt 2 + 29733818) / 2673483 := by
  simp [windowW2]

/-- Second coordinate of `windowW2`. -/
theorem windowW2_one : windowW2 1 = (1010070 * Real.sqrt 2 + 13370606) / 2673483 := by
  simp [windowW2]

/-- First coordinate of `windowW3`. -/
theorem windowW3_zero : windowW3 0 = (344070 * Real.sqrt 2 + 3108526) / 760803 := by
  simp [windowW3]

/-- Second coordinate of `windowW3`. -/
theorem windowW3_one : windowW3 1 = (293430 * Real.sqrt 2 - 1804526) / 760803 := by
  simp [windowW3]

/-- `guardL` lies on the upper-left guard-segment line `y = x + 8`. -/
theorem guardL_on_line : guardL 1 = guardL 0 + 8 := by
  rw [guardL_zero, guardL_one]; ring

/-- `guardT` lies on the lower-right guard-segment line `y = x - 5.7`. -/
theorem guardT_on_line : guardT 1 = guardT 0 - 57 / 10 := by
  rw [guardT_zero, guardT_one]; ring

/-- `windowW1` lies on the top pocket wall supporting line. -/
theorem windowW1_on_topWall : windowW1 1 = topWallY (windowW1 0) := by
  rw [windowW1_zero, windowW1_one, topWallY_eq]; ring

/-- `windowW2` lies on the right pocket wall supporting line. -/
theorem windowW2_on_rightWall : windowW2 1 = rightWallY (windowW2 0) := by
  rw [windowW2_zero, windowW2_one, rightWallY_eq]; ring

/-- `windowW3` lies on the bottom pocket wall supporting line. -/
theorem windowW3_on_bottomWall : windowW3 1 = bottomWallY (windowW3 0) := by
  rw [windowW3_zero, windowW3_one, bottomWallY_eq]; ring

/-! ### 11-slab x-monotone decomposition of `repairedPolygon` -/

private noncomputable def slab0 : Slab where
  a := -1 / 2
  b := 0
  hab := by norm_num
  mLo := 1
  cLo := 8
  mHi := 8 / 5
  cHi := 83 / 10
  lo_le_hi_left := by norm_num
  lo_le_hi_right := by norm_num
  lo_lt_hi_end := Or.inr (by norm_num)

private noncomputable def slab1 : Slab where
  a := 0
  b := 2
  hab := by norm_num
  mLo := 0
  cLo := 0
  mHi := 0
  cHi := 10
  lo_le_hi_left := by norm_num
  lo_le_hi_right := by norm_num
  lo_lt_hi_end := Or.inl (by norm_num)

private noncomputable def slab2 : Slab where
  a := 2
  b := 5 / 2
  hab := by norm_num
  mLo := 0
  cLo := 0
  mHi := 1
  cHi := 8
  lo_le_hi_left := by norm_num
  lo_le_hi_right := by norm_num
  lo_lt_hi_end := Or.inl (by norm_num)

private noncomputable def slab3 : Slab where
  a := 5 / 2
  b := 4
  hab := by norm_num
  mLo := 0
  cLo := 0
  mHi := 0
  cHi := 10
  lo_le_hi_left := by norm_num
  lo_le_hi_right := by norm_num
  lo_lt_hi_end := Or.inl (by norm_num)

private noncomputable def slab4 : Slab where
  a := 4
  b := 433 / 100
  hab := by norm_num
  mLo := 1
  cLo := -57 / 10
  mHi := -76567 / 29357
  cHi := 771790 / 29357
  lo_le_hi_left := by norm_num
  lo_le_hi_right := by norm_num
  lo_lt_hi_end := Or.inl (by norm_num)

private noncomputable def slab5 : Slab where
  a := 433 / 100
  b := 9 / 2
  hab := by norm_num
  mLo := -2231891 / 584919
  cLo := 8862749 / 584919
  mHi := -76567 / 29357
  cHi := 771790 / 29357
  lo_le_hi_left := by norm_num
  lo_le_hi_right := by norm_num
  lo_lt_hi_end := Or.inl (by norm_num)

private noncomputable def slab6 : Slab where
  a := 9 / 2
  b := 6
  hab := by norm_num
  mLo := 9781 / 11469
  cLo := -201500 / 34407
  mHi := -76567 / 29357
  cHi := 771790 / 29357
  lo_le_hi_left := by norm_num
  lo_le_hi_right := by norm_num
  lo_lt_hi_end := Or.inl (by norm_num)

private noncomputable def slab7 : Slab where
  a := 6
  b := 10
  hab := by norm_num
  mLo := 0
  cLo := 0
  mHi := 0
  cHi := 10
  lo_le_hi_left := by norm_num
  lo_le_hi_right := by norm_num
  lo_lt_hi_end := Or.inl (by norm_num)

private noncomputable def slab8 : Slab where
  a := 10
  b := 1016072 / 101007
  hab := by norm_num
  mLo := 0
  cLo := 4
  mHi := 0
  cHi := 6
  lo_le_hi_left := by norm_num
  lo_le_hi_right := by norm_num
  lo_lt_hi_end := Or.inl (by norm_num)

private noncomputable def slab9 : Slab where
  a := 1016072 / 101007
  b := 117 / 10
  hab := by norm_num
  mLo := 33669 / 35725
  cLo := -587372 / 107175
  mHi := 0
  cHi := 6
  lo_le_hi_left := by norm_num
  lo_le_hi_right := by norm_num
  lo_lt_hi_end := Or.inl (by norm_num)

private noncomputable def slab10 : Slab where
  a := 117 / 10
  b := 12
  hab := by norm_num
  mLo := 33669 / 35725
  cLo := -587372 / 107175
  mHi := 1
  cHi := -57 / 10
  lo_le_hi_left := by norm_num
  lo_le_hi_right := by norm_num
  lo_lt_hi_end := Or.inl (by norm_num)

private noncomputable def repairedSlabs (i : Fin 11) : Slab :=
  match i.val with
  | 0  => slab0
  | 1  => slab1
  | 2  => slab2
  | 3  => slab3
  | 4  => slab4
  | 5  => slab5
  | 6  => slab6
  | 7  => slab7
  | 8  => slab8
  | 9  => slab9
  | _  => slab10

/-- The 11-slab x-monotone chain decomposing `repairedPolygon`. -/
noncomputable def repairedSlabChain : SlabChain 11 where
  hn := by norm_num
  slabs := repairedSlabs
  join_eq := by
    intro k hk
    have hk' : k < 10 := by omega
    interval_cases k <;> rfl
  join_overlap := by
    intro k hk
    have hk' : k < 10 := by omega
    interval_cases k <;>
      simp only [repairedSlabs, slab0, slab1, slab2, slab3, slab4, slab5,
        slab6, slab7, slab8, slab9, slab10, Slab.lo_eq, Slab.hi_eq] <;> norm_num

/-! ### Identification of `polygonRegion repairedPolygon` with `repairedSlabChain.region` -/

private lemma vert_eq (i : Fin 26) {x y : ℝ}
    (hx : ((repairedVertsQ i).nx : ℝ) / ((repairedVertsQ i).dx : ℝ) = x)
    (hy : ((repairedVertsQ i).ny : ℝ) / ((repairedVertsQ i).dy : ℝ) = y) :
    (qptPolygon repairedVertsQ).vertices i = pt x y := by
  rw [qptPolygon_apply, qptReal_eq, hx, hy]

private lemma edgeSet_eq (i : Fin 26) {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : ((repairedVertsQ i).nx : ℝ) / ((repairedVertsQ i).dx : ℝ) = x₁)
    (hy₁ : ((repairedVertsQ i).ny : ℝ) / ((repairedVertsQ i).dy : ℝ) = y₁)
    (hx₂ : ((repairedVertsQ (nextIdx i)).nx : ℝ) /
      ((repairedVertsQ (nextIdx i)).dx : ℝ) = x₂)
    (hy₂ : ((repairedVertsQ (nextIdx i)).ny : ℝ) /
      ((repairedVertsQ (nextIdx i)).dy : ℝ) = y₂) :
    repairedPolygon.toPolygon.edgeSet ℝ i = affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂) := by
  change affineSegment ℝ ((qptPolygon repairedVertsQ).vertices i)
    ((qptPolygon repairedVertsQ).vertices (finRotate 26 i)) = _
  rw [← nextIdx_eq_finRotate, vert_eq i hx₁ hy₁, vert_eq (nextIdx i) hx₂ hy₂]

private lemma edgeSet_eq_rev (i : Fin 26) {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : ((repairedVertsQ i).nx : ℝ) / ((repairedVertsQ i).dx : ℝ) = x₂)
    (hy₁ : ((repairedVertsQ i).ny : ℝ) / ((repairedVertsQ i).dy : ℝ) = y₂)
    (hx₂ : ((repairedVertsQ (nextIdx i)).nx : ℝ) /
      ((repairedVertsQ (nextIdx i)).dx : ℝ) = x₁)
    (hy₂ : ((repairedVertsQ (nextIdx i)).ny : ℝ) /
      ((repairedVertsQ (nextIdx i)).dy : ℝ) = y₁) :
    repairedPolygon.toPolygon.edgeSet ℝ i = affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂) := by
  rw [edgeSet_eq i hx₁ hy₁ hx₂ hy₂, affineSegment_comm]

private lemma seg_subset_boundary_fwd (i : Fin 26) {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : ((repairedVertsQ i).nx : ℝ) / ((repairedVertsQ i).dx : ℝ) = x₁)
    (hy₁ : ((repairedVertsQ i).ny : ℝ) / ((repairedVertsQ i).dy : ℝ) = y₁)
    (hx₂ : ((repairedVertsQ (nextIdx i)).nx : ℝ) /
      ((repairedVertsQ (nextIdx i)).dx : ℝ) = x₂)
    (hy₂ : ((repairedVertsQ (nextIdx i)).ny : ℝ) /
      ((repairedVertsQ (nextIdx i)).dy : ℝ) = y₂)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂)) :
    p ∈ repairedPolygon.toPolygon.boundary ℝ := by
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rwa [edgeSet_eq i hx₁ hy₁ hx₂ hy₂]

private lemma seg_subset_boundary_rev (i : Fin 26) {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : ((repairedVertsQ i).nx : ℝ) / ((repairedVertsQ i).dx : ℝ) = x₂)
    (hy₁ : ((repairedVertsQ i).ny : ℝ) / ((repairedVertsQ i).dy : ℝ) = y₂)
    (hx₂ : ((repairedVertsQ (nextIdx i)).nx : ℝ) /
      ((repairedVertsQ (nextIdx i)).dx : ℝ) = x₁)
    (hy₂ : ((repairedVertsQ (nextIdx i)).ny : ℝ) /
      ((repairedVertsQ (nextIdx i)).dy : ℝ) = y₁)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂)) :
    p ∈ repairedPolygon.toPolygon.boundary ℝ := by
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rw [edgeSet_eq i hx₁ hy₁ hx₂ hy₂, affineSegment_comm]
  exact hp

private lemma subseg_subset_boundary {i : Fin 26} {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ repairedPolygon.toPolygon.edgeSet ℝ i)
    (hb : b ∈ repairedPolygon.toPolygon.edgeSet ℝ i)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ affineSegment ℝ a b) :
    p ∈ repairedPolygon.toPolygon.boundary ℝ := by
  refine mem_iUnion.mpr ⟨i, ?_⟩
  have hconv : Convex ℝ (repairedPolygon.toPolygon.edgeSet ℝ i) := by
    change Convex ℝ (affineSegment ℝ _ _)
    rw [affineSegment_eq_segment]
    exact convex_segment _ _
  rw [affineSegment_eq_segment] at hp
  exact hconv.segment_subset ha hb hp

private lemma edge_mem_of_affine {i : Fin 26} {a b m c : ℝ} (hab : a < b)
    (heq : repairedPolygon.toPolygon.edgeSet ℝ i =
      affineSegment ℝ (pt a (m * a + c)) (pt b (m * b + c)))
    (x y : ℝ) (hxa : a ≤ x) (hxb : x ≤ b) (hy : y = m * x + c) :
    pt x y ∈ repairedPolygon.toPolygon.edgeSet ℝ i := by
  rw [heq, mem_affineSegment_affine hab]
  exact ⟨by simpa using hxa, by simpa using hxb, by simpa using hy⟩

private lemma repairedSlabChain_boundarySet_subset :
    repairedSlabChain.boundarySet ⊆ repairedPolygon.toPolygon.boundary ℝ := by
  have he5 : repairedPolygon.toPolygon.edgeSet ℝ 5 =
      affineSegment ℝ (pt 4 ((-76567 / 29357 : ℝ) * 4 + 771790 / 29357))
                      (pt 6 ((-76567 / 29357 : ℝ) * 6 + 771790 / 29357)) :=
    edgeSet_eq 5 (by norm_num [repairedVertsQ]) (by norm_num [repairedVertsQ])
      (by norm_num [nextIdx_val, repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
  have he9 : repairedPolygon.toPolygon.edgeSet ℝ 9 =
      affineSegment ℝ (pt 10 ((0 : ℝ) * 10 + 6)) (pt (117 / 10) ((0 : ℝ) * (117 / 10) + 6)) :=
    edgeSet_eq 9 (by norm_num [repairedVertsQ]) (by norm_num [repairedVertsQ])
      (by norm_num [nextIdx_val, repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
  have he12 : repairedPolygon.toPolygon.edgeSet ℝ 12 =
      affineSegment ℝ (pt (1016072 / 101007) ((33669 / 35725 : ℝ) * (1016072 / 101007) +
        (-587372 / 107175)))
        (pt 12 ((33669 / 35725 : ℝ) * 12 + (-587372 / 107175))) :=
    edgeSet_eq_rev 12 (by norm_num [repairedVertsQ]) (by norm_num [repairedVertsQ])
      (by norm_num [nextIdx_val, repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
  have he21 : repairedPolygon.toPolygon.edgeSet ℝ 21 =
      affineSegment ℝ (pt 0 ((0 : ℝ) * 0 + 0)) (pt 4 ((0 : ℝ) * 4 + 0)) :=
    edgeSet_eq_rev 21 (by norm_num [repairedVertsQ]) (by norm_num [repairedVertsQ])
      (by norm_num [nextIdx_val, repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
  have hsub5 : ∀ x₁ y₁ x₂ y₂ : ℝ, 4 ≤ x₁ → x₁ ≤ 6 →
      y₁ = (-76567 / 29357 : ℝ) * x₁ + 771790 / 29357 →
      4 ≤ x₂ → x₂ ≤ 6 → y₂ = (-76567 / 29357 : ℝ) * x₂ + 771790 / 29357 →
      ∀ {q}, q ∈ affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂) →
        q ∈ repairedPolygon.toPolygon.boundary ℝ :=
    fun x₁ y₁ x₂ y₂ h1 h2 h3 h4 h5 h6 _ hp ↦ subseg_subset_boundary
      (edge_mem_of_affine (by norm_num) he5 x₁ y₁ h1 h2 h3)
      (edge_mem_of_affine (by norm_num) he5 x₂ y₂ h4 h5 h6) hp
  have hsub9 : ∀ x₁ y₁ x₂ y₂ : ℝ, 10 ≤ x₁ → x₁ ≤ 117 / 10 → y₁ = 6 →
      10 ≤ x₂ → x₂ ≤ 117 / 10 → y₂ = 6 →
      ∀ {q}, q ∈ affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂) → q ∈ repairedPolygon.toPolygon.boundary ℝ :=
    fun x₁ y₁ x₂ y₂ h1 h2 h3 h4 h5 h6 _ hp ↦ subseg_subset_boundary
      (edge_mem_of_affine (by norm_num) he9 x₁ y₁ h1 h2 (by linarith))
      (edge_mem_of_affine (by norm_num) he9 x₂ y₂ h4 h5 (by linarith)) hp
  have hsub12 : ∀ x₁ y₁ x₂ y₂ : ℝ, 1016072 / 101007 ≤ x₁ → x₁ ≤ 12 →
      y₁ = (33669 / 35725 : ℝ) * x₁ + (-587372 / 107175) →
      1016072 / 101007 ≤ x₂ → x₂ ≤ 12 →
      y₂ = (33669 / 35725 : ℝ) * x₂ + (-587372 / 107175) →
      ∀ {q}, q ∈ affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂) → q ∈ repairedPolygon.toPolygon.boundary ℝ :=
    fun x₁ y₁ x₂ y₂ h1 h2 h3 h4 h5 h6 _ hp ↦ subseg_subset_boundary
      (edge_mem_of_affine (by norm_num) he12 x₁ y₁ h1 h2 h3)
      (edge_mem_of_affine (by norm_num) he12 x₂ y₂ h4 h5 h6) hp
  have hsub21 : ∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ x₁ → x₁ ≤ 4 → y₁ = 0 →
      0 ≤ x₂ → x₂ ≤ 4 → y₂ = 0 →
      ∀ {q}, q ∈ affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂) → q ∈ repairedPolygon.toPolygon.boundary ℝ :=
    fun x₁ y₁ x₂ y₂ h1 h2 h3 h4 h5 h6 _ hp ↦ subseg_subset_boundary
      (edge_mem_of_affine (by norm_num) he21 x₁ y₁ h1 h2 (by linarith))
      (edge_mem_of_affine (by norm_num) he21 x₂ y₂ h4 h5 (by linarith)) hp
  have hpt_bd : ∀ (i : Fin 26) (x y : ℝ),
      ((repairedVertsQ i).nx : ℝ) / ((repairedVertsQ i).dx : ℝ) = x →
      ((repairedVertsQ i).ny : ℝ) / ((repairedVertsQ i).dy : ℝ) = y →
      ∀ {q}, q ∈ affineSegment ℝ (pt x y) (pt x y) → q ∈ repairedPolygon.toPolygon.boundary ℝ := by
    intro i x y hx hy q hq
    have hv : pt x y ∈ repairedPolygon.toPolygon.edgeSet ℝ i := by
      have h : (qptPolygon repairedVertsQ).vertices i ∈ repairedPolygon.toPolygon.edgeSet ℝ i :=
        repairedPolygon.toPolygon.apply_mem_edgeSet_self ℝ i
      rwa [vert_eq i hx hy] at h
    exact subseg_subset_boundary hv hv hq
  intro p hp
  rw [SlabChain.mem_boundarySet_iff] at hp
  rcases hp with ⟨k, hbot | htop⟩ | hleft | hright | ⟨m, hm, hstep⟩
  · fin_cases k <;> dsimp only [repairedSlabChain, repairedSlabs, slab0, slab1, slab2, slab3,
        slab4, slab5, slab6, slab7, slab8, slab9, slab10] at hbot <;>
      simp only [Slab.lo_eq] at hbot
    · exact seg_subset_boundary_rev 23 (by norm_num [repairedVertsQ])
        (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) hbot
    · exact hsub21 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hbot
    · exact hsub21 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hbot
    · exact hsub21 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hbot
    · exact seg_subset_boundary_rev 19 (by norm_num [repairedVertsQ])
        (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) hbot
    · exact seg_subset_boundary_rev 18 (by norm_num [repairedVertsQ])
        (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) hbot
    · exact seg_subset_boundary_rev 17 (by norm_num [repairedVertsQ])
        (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) hbot
    · exact seg_subset_boundary_rev 15 (by norm_num [repairedVertsQ])
        (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) hbot
    · exact seg_subset_boundary_rev 13 (by norm_num [repairedVertsQ])
        (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) hbot
    · exact hsub12 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hbot
    · exact hsub12 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hbot
  · fin_cases k <;> dsimp only [repairedSlabChain, repairedSlabs, slab0, slab1, slab2, slab3,
        slab4, slab5, slab6, slab7, slab8, slab9, slab10] at htop <;>
      simp only [Slab.hi_eq] at htop
    · exact seg_subset_boundary_fwd 24 (by norm_num [repairedVertsQ])
        (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) htop
    · exact seg_subset_boundary_fwd 0 (by norm_num [repairedVertsQ])
        (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) htop
    · exact seg_subset_boundary_fwd 1 (by norm_num [repairedVertsQ])
        (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) htop
    · exact seg_subset_boundary_fwd 3 (by norm_num [repairedVertsQ])
        (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) htop
    · exact hsub5 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) htop
    · exact hsub5 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) htop
    · exact hsub5 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) htop
    · exact seg_subset_boundary_fwd 7 (by norm_num [repairedVertsQ])
        (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) htop
    · exact hsub9 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) htop
    · exact hsub9 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) htop
    · exact seg_subset_boundary_fwd 10 (by norm_num [repairedVertsQ])
        (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) htop
  · dsimp only [repairedSlabChain, repairedSlabs, slab0] at hleft
    simp only [Slab.lo_eq, Slab.hi_eq] at hleft
    have h1 : (1 : ℝ) * (-1 / 2) + 8 = 15 / 2 := by norm_num
    have h2 : (8 / 5 : ℝ) * (-1 / 2) + 83 / 10 = 15 / 2 := by norm_num
    rw [h1, h2] at hleft
    exact hpt_bd 24 (-1 / 2) (15 / 2)
      (by norm_num [repairedVertsQ]) (by norm_num [repairedVertsQ]) hleft
  · dsimp only [repairedSlabChain, repairedSlabs, slab10] at hright
    simp only [Slab.lo_eq, Slab.hi_eq] at hright
    exact seg_subset_boundary_rev 11 (by norm_num [repairedVertsQ])
      (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
      (by norm_num [nextIdx_val, repairedVertsQ]) hright
  · have hm' : m < 10 := by omega
    interval_cases m <;> dsimp only [repairedSlabChain, repairedSlabs, slab0, slab1, slab2, slab3,
        slab4, slab5, slab6, slab7, slab8, slab9, slab10] at hstep <;>
      simp only [Slab.lo_eq, Slab.hi_eq] at hstep
    · rcases hstep with hbot | htop
      · exact seg_subset_boundary_fwd 22 (by norm_num [repairedVertsQ])
          (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
          (by norm_num [nextIdx_val, repairedVertsQ]) hbot
      · exact seg_subset_boundary_fwd 25 (by norm_num [repairedVertsQ])
          (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
          (by norm_num [nextIdx_val, repairedVertsQ]) htop
    · rcases hstep with hbot | htop
      · exact hsub21 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hbot
      · have h1 : min ((0 : ℝ) * 2 + 10) ((1 : ℝ) * 2 + 8) = 10 := by norm_num
        have h2 : max ((0 : ℝ) * 2 + 10) ((1 : ℝ) * 2 + 8) = 10 := by norm_num
        rw [h1, h2] at htop
        exact hpt_bd 1 2 10 (by norm_num [repairedVertsQ]) (by norm_num [repairedVertsQ]) htop
    · rcases hstep with hbot | htop
      · exact hsub21 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hbot
      · exact seg_subset_boundary_rev 2 (by norm_num [repairedVertsQ])
          (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
          (by norm_num [nextIdx_val, repairedVertsQ]) htop
    · rcases hstep with hbot | htop
      · exact seg_subset_boundary_fwd 20 (by norm_num [repairedVertsQ])
          (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
          (by norm_num [nextIdx_val, repairedVertsQ]) hbot
      · exact seg_subset_boundary_fwd 4 (by norm_num [repairedVertsQ])
          (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
          (by norm_num [nextIdx_val, repairedVertsQ]) htop
    · rcases hstep with hbot | htop
      · have h1 : min ((1 : ℝ) * (433 / 100) + -57 / 10)
            ((-2231891 / 584919 : ℝ) * (433 / 100) + 8862749 / 584919) = -137 / 100 := by norm_num
        have h2 : max ((1 : ℝ) * (433 / 100) + -57 / 10)
            ((-2231891 / 584919 : ℝ) * (433 / 100) + 8862749 / 584919) = -137 / 100 := by norm_num
        rw [h1, h2] at hbot
        exact hpt_bd 19 (433 / 100) (-137 / 100)
          (by norm_num [repairedVertsQ]) (by norm_num [repairedVertsQ]) hbot
      · exact hsub5 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) htop
    · rcases hstep with hbot | htop
      · have h1 : min ((-2231891 / 584919 : ℝ) * (9 / 2) + 8862749 / 584919)
            ((9781 / 11469 : ℝ) * (9 / 2) + -201500 / 34407) = -138913 / 68814 := by norm_num
        have h2 : max ((-2231891 / 584919 : ℝ) * (9 / 2) + 8862749 / 584919)
            ((9781 / 11469 : ℝ) * (9 / 2) + -201500 / 34407) = -138913 / 68814 := by norm_num
        rw [h1, h2] at hbot
        exact hpt_bd 18 (9 / 2) (-138913 / 68814)
          (by norm_num [repairedVertsQ]) (by norm_num [repairedVertsQ]) hbot
      · exact hsub5 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) htop
    · rcases hstep with hbot | htop
      · exact seg_subset_boundary_rev 16 (by norm_num [repairedVertsQ])
          (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
          (by norm_num [nextIdx_val, repairedVertsQ]) hbot
      · exact seg_subset_boundary_rev 6 (by norm_num [repairedVertsQ])
          (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
          (by norm_num [nextIdx_val, repairedVertsQ]) htop
    · rcases hstep with hbot | htop
      · exact seg_subset_boundary_rev 14 (by norm_num [repairedVertsQ])
          (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
          (by norm_num [nextIdx_val, repairedVertsQ]) hbot
      · exact seg_subset_boundary_rev 8 (by norm_num [repairedVertsQ])
          (by norm_num [repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
          (by norm_num [nextIdx_val, repairedVertsQ]) htop
    · rcases hstep with hbot | htop
      · have h1 : min ((0 : ℝ) * (1016072 / 101007) + 4)
            ((33669 / 35725 : ℝ) * (1016072 / 101007) + -587372 / 107175) = 4 := by norm_num
        have h2 : max ((0 : ℝ) * (1016072 / 101007) + 4)
            ((33669 / 35725 : ℝ) * (1016072 / 101007) + -587372 / 107175) = 4 := by norm_num
        rw [h1, h2] at hbot
        exact hpt_bd 13 (1016072 / 101007) 4
          (by norm_num [repairedVertsQ]) (by norm_num [repairedVertsQ]) hbot
      · exact hsub9 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) htop
    · rcases hstep with hbot | htop
      · exact hsub12 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hbot
      · have h1 : min ((0 : ℝ) * (117 / 10) + 6) ((1 : ℝ) * (117 / 10) + -57 / 10) = 6 := by
          norm_num
        have h2 : max ((0 : ℝ) * (117 / 10) + 6) ((1 : ℝ) * (117 / 10) + -57 / 10) = 6 := by
          norm_num
        rw [h1, h2] at htop
        exact hpt_bd 10 (117 / 10) 6
          (by norm_num [repairedVertsQ]) (by norm_num [repairedVertsQ]) htop

private lemma edge_subset_slab (i : Fin 26) (k : Fin 11)
    (h1 : (qptPolygon repairedVertsQ).vertices i ∈ (repairedSlabChain.slabs k).region)
    (h2 : (qptPolygon repairedVertsQ).vertices (nextIdx i) ∈ (repairedSlabChain.slabs k).region) :
    repairedPolygon.toPolygon.edgeSet ℝ i ⊆ repairedSlabChain.region := by
  intro p hp
  change p ∈ affineSegment ℝ ((qptPolygon repairedVertsQ).vertices i)
    ((qptPolygon repairedVertsQ).vertices (finRotate 26 i)) at hp
  rw [← nextIdx_eq_finRotate, affineSegment_eq_segment] at hp
  rw [SlabChain.mem_region_iff]
  exact ⟨k, (repairedSlabChain.slabs k).convex_region.segment_subset h1 h2 hp⟩

private lemma repairedPolygon_boundary_subset_region :
    repairedPolygon.toPolygon.boundary ℝ ⊆ repairedSlabChain.region := by
  intro p hp
  change p ∈ ⋃ i : Fin 26, (qptPolygon repairedVertsQ).edgeSet ℝ i at hp
  rw [mem_iUnion] at hp
  obtain ⟨i, hi⟩ := hp
  have hv : ∀ (idx : Fin 26) (k : Fin 11),
      ((repairedSlabChain.slabs k).a ≤
          ((repairedVertsQ idx).nx : ℝ) / ((repairedVertsQ idx).dx : ℝ) ∧
       ((repairedVertsQ idx).nx : ℝ) / ((repairedVertsQ idx).dx : ℝ) ≤
          (repairedSlabChain.slabs k).b ∧
       (repairedSlabChain.slabs k).mLo *
          (((repairedVertsQ idx).nx : ℝ) / ((repairedVertsQ idx).dx : ℝ)) +
          (repairedSlabChain.slabs k).cLo ≤
          ((repairedVertsQ idx).ny : ℝ) / ((repairedVertsQ idx).dy : ℝ) ∧
       ((repairedVertsQ idx).ny : ℝ) / ((repairedVertsQ idx).dy : ℝ) ≤
          (repairedSlabChain.slabs k).mHi *
          (((repairedVertsQ idx).nx : ℝ) / ((repairedVertsQ idx).dx : ℝ)) +
          (repairedSlabChain.slabs k).cHi) →
      (qptPolygon repairedVertsQ).vertices idx ∈ (repairedSlabChain.slabs k).region := by
    intro idx k ⟨h1, h2, h3, h4⟩
    change qptPolygon repairedVertsQ idx ∈ (repairedSlabChain.slabs k).region
    rw [Slab.mem_region_iff, qptPolygon_apply, qptReal_eq, pt_zero, pt_one,
      Slab.lo_eq, Slab.hi_eq]
    exact ⟨h1, h2, h3, h4⟩
  fin_cases i
  · exact edge_subset_slab 0 1
      (hv 0 1 (by simp [repairedSlabChain, repairedSlabs, slab1, repairedVertsQ]))
      (hv 1 1 (by simp [repairedSlabChain, repairedSlabs, slab1, repairedVertsQ])) hi
  · exact edge_subset_slab 1 2
      (hv 1 2 (by simp [repairedSlabChain, repairedSlabs, slab2, repairedVertsQ]; norm_num))
      (hv 2 2 (by simp [repairedSlabChain, repairedSlabs, slab2, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 2 2
      (hv 2 2 (by simp [repairedSlabChain, repairedSlabs, slab2, repairedVertsQ]; norm_num))
      (hv 3 2 (by simp [repairedSlabChain, repairedSlabs, slab2, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 3 3
      (hv 3 3 (by simp [repairedSlabChain, repairedSlabs, slab3, repairedVertsQ]; norm_num))
      (hv 4 3 (by simp [repairedSlabChain, repairedSlabs, slab3, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 4 4
      (hv 4 4 (by simp [repairedSlabChain, repairedSlabs, slab4, repairedVertsQ]; norm_num))
      (hv 5 4 (by simp [repairedSlabChain, repairedSlabs, slab4, repairedVertsQ]; norm_num)) hi
  · have he5 : (qptPolygon repairedVertsQ).edgeSet ℝ 5 =
        affineSegment ℝ (pt 4 ((-76567 / 29357 : ℝ) * 4 + 771790 / 29357))
                        (pt 6 ((-76567 / 29357 : ℝ) * 6 + 771790 / 29357)) :=
      edgeSet_eq 5 (by norm_num [repairedVertsQ]) (by norm_num [repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
    change p ∈ (qptPolygon repairedVertsQ).edgeSet ℝ 5 at hi
    rw [he5, mem_affineSegment_affine (by norm_num)] at hi
    rcases hi with ⟨hxa, hxb, hy⟩
    rw [SlabChain.mem_region_iff]
    by_cases h1 : p 0 ≤ 433 / 100
    · refine ⟨4, ?_⟩
      change p ∈ slab4.region
      rw [Slab.mem_region_iff]
      simp only [slab4, Slab.lo_eq, Slab.hi_eq]
      exact ⟨hxa, h1, by linarith, by linarith⟩
    · by_cases h2 : p 0 ≤ 9 / 2
      · refine ⟨5, ?_⟩
        change p ∈ slab5.region
        rw [Slab.mem_region_iff]
        simp only [slab5, Slab.lo_eq, Slab.hi_eq]
        exact ⟨by linarith, h2, by linarith, by linarith⟩
      · refine ⟨6, ?_⟩
        change p ∈ slab6.region
        rw [Slab.mem_region_iff]
        simp only [slab6, Slab.lo_eq, Slab.hi_eq]
        exact ⟨by linarith, hxb, by linarith, by linarith⟩
  · exact edge_subset_slab 6 6
      (hv 6 6 (by simp [repairedSlabChain, repairedSlabs, slab6, repairedVertsQ]; norm_num))
      (hv 7 6 (by simp [repairedSlabChain, repairedSlabs, slab6, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 7 7
      (hv 7 7 (by simp [repairedSlabChain, repairedSlabs, slab7, repairedVertsQ]; norm_num))
      (hv 8 7 (by simp [repairedSlabChain, repairedSlabs, slab7, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 8 7
      (hv 8 7 (by simp [repairedSlabChain, repairedSlabs, slab7, repairedVertsQ]; norm_num))
      (hv 9 7 (by simp [repairedSlabChain, repairedSlabs, slab7, repairedVertsQ]; norm_num)) hi
  · have he9 : (qptPolygon repairedVertsQ).edgeSet ℝ 9 =
        affineSegment ℝ (pt 10 ((0 : ℝ) * 10 + 6)) (pt (117 / 10) ((0 : ℝ) * (117 / 10) + 6)) :=
      edgeSet_eq 9 (by norm_num [repairedVertsQ]) (by norm_num [repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
    change p ∈ (qptPolygon repairedVertsQ).edgeSet ℝ 9 at hi
    rw [he9, mem_affineSegment_affine (by norm_num)] at hi
    rcases hi with ⟨hxa, hxb, hy⟩
    rw [SlabChain.mem_region_iff]
    by_cases h1 : p 0 ≤ 1016072 / 101007
    · refine ⟨8, ?_⟩
      change p ∈ slab8.region
      rw [Slab.mem_region_iff]
      simp only [slab8, Slab.lo_eq, Slab.hi_eq]
      exact ⟨hxa, h1, by linarith, by linarith⟩
    · refine ⟨9, ?_⟩
      change p ∈ slab9.region
      rw [Slab.mem_region_iff]
      simp only [slab9, Slab.lo_eq, Slab.hi_eq]
      exact ⟨by linarith, hxb, by linarith, by linarith⟩
  · exact edge_subset_slab 10 10
      (hv 10 10 (by simp [repairedSlabChain, repairedSlabs, slab10, repairedVertsQ]; norm_num))
      (hv 11 10 (by simp [repairedSlabChain, repairedSlabs, slab10, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 11 10
      (hv 11 10 (by simp [repairedSlabChain, repairedSlabs, slab10, repairedVertsQ]; norm_num))
      (hv 12 10 (by simp [repairedSlabChain, repairedSlabs, slab10, repairedVertsQ]; norm_num)) hi
  · have he12 : (qptPolygon repairedVertsQ).edgeSet ℝ 12 =
        affineSegment ℝ (pt (1016072 / 101007) ((33669 / 35725 : ℝ) * (1016072 / 101007) +
          (-587372 / 107175)))
          (pt 12 ((33669 / 35725 : ℝ) * 12 + (-587372 / 107175))) :=
      edgeSet_eq_rev 12 (by norm_num [repairedVertsQ]) (by norm_num [repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
    change p ∈ (qptPolygon repairedVertsQ).edgeSet ℝ 12 at hi
    rw [he12, mem_affineSegment_affine (by norm_num)] at hi
    rcases hi with ⟨hxa, hxb, hy⟩
    rw [SlabChain.mem_region_iff]
    by_cases h1 : p 0 ≤ 117 / 10
    · refine ⟨9, ?_⟩
      change p ∈ slab9.region
      rw [Slab.mem_region_iff]
      simp only [slab9, Slab.lo_eq, Slab.hi_eq]
      exact ⟨hxa, h1, by linarith, by linarith⟩
    · refine ⟨10, ?_⟩
      change p ∈ slab10.region
      rw [Slab.mem_region_iff]
      simp only [slab10, Slab.lo_eq, Slab.hi_eq]
      exact ⟨by linarith, hxb, by linarith, by linarith⟩
  · exact edge_subset_slab 13 8
      (hv 13 8 (by simp [repairedSlabChain, repairedSlabs, slab8, repairedVertsQ]; norm_num))
      (hv 14 8 (by simp [repairedSlabChain, repairedSlabs, slab8, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 14 7
      (hv 14 7 (by simp [repairedSlabChain, repairedSlabs, slab7, repairedVertsQ]; norm_num))
      (hv 15 7 (by simp [repairedSlabChain, repairedSlabs, slab7, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 15 7
      (hv 15 7 (by simp [repairedSlabChain, repairedSlabs, slab7, repairedVertsQ]; norm_num))
      (hv 16 7 (by simp [repairedSlabChain, repairedSlabs, slab7, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 16 6
      (hv 16 6 (by simp [repairedSlabChain, repairedSlabs, slab6, repairedVertsQ]; norm_num))
      (hv 17 6 (by simp [repairedSlabChain, repairedSlabs, slab6, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 17 6
      (hv 17 6 (by simp [repairedSlabChain, repairedSlabs, slab6, repairedVertsQ]; norm_num))
      (hv 18 6 (by simp [repairedSlabChain, repairedSlabs, slab6, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 18 5
      (hv 18 5 (by simp [repairedSlabChain, repairedSlabs, slab5, repairedVertsQ]; norm_num))
      (hv 19 5 (by simp [repairedSlabChain, repairedSlabs, slab5, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 19 4
      (hv 19 4 (by simp [repairedSlabChain, repairedSlabs, slab4, repairedVertsQ]; norm_num))
      (hv 20 4 (by simp [repairedSlabChain, repairedSlabs, slab4, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 20 4
      (hv 20 4 (by simp [repairedSlabChain, repairedSlabs, slab4, repairedVertsQ]; norm_num))
      (hv 21 4 (by simp [repairedSlabChain, repairedSlabs, slab4, repairedVertsQ]; norm_num)) hi
  · have he21 : (qptPolygon repairedVertsQ).edgeSet ℝ 21 =
        affineSegment ℝ (pt 0 ((0 : ℝ) * 0 + 0)) (pt 4 ((0 : ℝ) * 4 + 0)) :=
      edgeSet_eq_rev 21 (by norm_num [repairedVertsQ]) (by norm_num [repairedVertsQ])
        (by norm_num [nextIdx_val, repairedVertsQ]) (by norm_num [nextIdx_val, repairedVertsQ])
    change p ∈ (qptPolygon repairedVertsQ).edgeSet ℝ 21 at hi
    rw [he21, mem_affineSegment_affine (by norm_num)] at hi
    rcases hi with ⟨hxa, hxb, hy⟩
    rw [SlabChain.mem_region_iff]
    by_cases h1 : p 0 ≤ 2
    · refine ⟨1, ?_⟩
      change p ∈ slab1.region
      rw [Slab.mem_region_iff]
      simp only [slab1, Slab.lo_eq, Slab.hi_eq]
      exact ⟨hxa, h1, by linarith, by linarith⟩
    · by_cases h2 : p 0 ≤ 5 / 2
      · refine ⟨2, ?_⟩
        change p ∈ slab2.region
        rw [Slab.mem_region_iff]
        simp only [slab2, Slab.lo_eq, Slab.hi_eq]
        exact ⟨by linarith, h2, by linarith, by linarith⟩
      · refine ⟨3, ?_⟩
        change p ∈ slab3.region
        rw [Slab.mem_region_iff]
        simp only [slab3, Slab.lo_eq, Slab.hi_eq]
        exact ⟨by linarith, hxb, by linarith, by linarith⟩
  · exact edge_subset_slab 22 1
      (hv 22 1 (by simp [repairedSlabChain, repairedSlabs, slab1, repairedVertsQ]))
      (hv 23 1 (by simp [repairedSlabChain, repairedSlabs, slab1, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 23 0
      (hv 23 0 (by simp [repairedSlabChain, repairedSlabs, slab0, repairedVertsQ]; norm_num))
      (hv 24 0 (by simp [repairedSlabChain, repairedSlabs, slab0, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 24 0
      (hv 24 0 (by simp [repairedSlabChain, repairedSlabs, slab0, repairedVertsQ]; norm_num))
      (hv 25 0 (by simp [repairedSlabChain, repairedSlabs, slab0, repairedVertsQ]; norm_num)) hi
  · exact edge_subset_slab 25 1
      (hv 25 1 (by simp [repairedSlabChain, repairedSlabs, slab1, repairedVertsQ]; norm_num))
      (hv 0 1 (by simp [repairedSlabChain, repairedSlabs, slab1, repairedVertsQ])) hi

/-- **Exact region characterization**: the closed Jordan region of `repairedPolygon` equals the
11-slab union `repairedSlabChain.region`. -/
theorem polygonRegion_repairedPolygon :
    polygonRegion repairedPolygon = repairedSlabChain.region :=
  repairedSlabChain.polygonRegion_eq_of_boundarySet repairedPolygon
    repairedSlabChain_boundarySet_subset repairedPolygon_boundary_subset_region

/-- `repairedPolygon` is a monotone polygon (monotone along the x-axis). -/
theorem isMonotonePolygon_repairedPolygon : IsMonotonePolygon repairedPolygon :=
  repairedSlabChain.isMonotonePolygon_of_polygonRegion_eq repairedPolygon
    polygonRegion_repairedPolygon

/-! ### Explicit region bounds and exclusion lemmas for `polygonRegion repairedPolygon` -/

private lemma mem_repairedRegion_cases {p : EuclideanSpace ℝ (Fin 2)} {P : Prop}
    (hp : p ∈ polygonRegion repairedPolygon)
    (h : ∀ k : Fin 11, (repairedSlabs k).a ≤ p 0 → p 0 ≤ (repairedSlabs k).b →
      (repairedSlabs k).lo (p 0) ≤ p 1 → p 1 ≤ (repairedSlabs k).hi (p 0) → P) : P := by
  rw [polygonRegion_repairedPolygon, SlabChain.mem_region_iff] at hp
  obtain ⟨k, hk⟩ := hp
  rw [Slab.mem_region_iff] at hk
  exact h k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2

/-- Every point in `polygonRegion repairedPolygon` has `-1/2 ≤ p 0 ≤ 12` and `-3 ≤ p 1`. -/
theorem mem_repairedRegion_bounds {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ polygonRegion repairedPolygon) :
    (-1 / 2 : ℝ) ≤ p 0 ∧ p 0 ≤ 12 ∧ (-3 : ℝ) ≤ p 1 := by
  refine mem_repairedRegion_cases hp fun k hxa hxb hlo _ ↦ ?_
  fin_cases k <;>
    simp only [repairedSlabs, slab0, slab1, slab2, slab3, slab4, slab5, slab6, slab7, slab8,
      slab9, slab10, Slab.lo_eq] at hxa hxb hlo <;>
    exact ⟨by linarith, by linarith, by linarith⟩

/-- In the strip `2 < x < 4` and `y > 10`, every point of `repairedPolygon` lies in the upper-left
triangular pocket `T₁` (`x ≤ 5/2 ∧ y ≤ x + 8`). -/
theorem mem_repairedRegion_T1_wedge {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ polygonRegion repairedPolygon) (hx1 : 2 < p 0) (hx2 : p 0 < 4) (hy : 10 < p 1) :
    p 0 ≤ 5 / 2 ∧ p 1 ≤ p 0 + 8 := by
  refine mem_repairedRegion_cases hp fun k hxa hxb _ hhi ↦ ?_
  fin_cases k <;>
    simp only [repairedSlabs, slab0, slab1, slab2, slab3, slab4, slab5, slab6, slab7, slab8,
      slab9, slab10, Slab.hi_eq] at hxa hxb hhi <;>
    exact ⟨by linarith, by linarith⟩

/-- Every point of `repairedPolygon` with `x < 0` lies in `T₂` (`y ≥ x + 8`). -/
theorem mem_repairedRegion_of_x_lt_zero {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ polygonRegion repairedPolygon) (hx : p 0 < 0) :
    p 0 + 8 ≤ p 1 := by
  refine mem_repairedRegion_cases hp fun k hxa hxb hlo _ ↦ ?_
  fin_cases k <;>
    simp only [repairedSlabs, slab0, slab1, slab2, slab3, slab4, slab5, slab6, slab7, slab8,
      slab9, slab10, Slab.lo_eq] at hxa hxb hlo <;> linarith

/-- Every point of `repairedPolygon` with `5/2 < x < 4` satisfies `y ≤ 10`. -/
theorem mem_repairedRegion_of_x_in_Ioo_25_4 {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ polygonRegion repairedPolygon) (hx1 : 5 / 2 < p 0) (hx2 : p 0 < 4) :
    p 1 ≤ 10 := by
  refine mem_repairedRegion_cases hp fun k hxa hxb _ hhi ↦ ?_
  fin_cases k <;>
    simp only [repairedSlabs, slab0, slab1, slab2, slab3, slab4, slab5, slab6, slab7, slab8,
      slab9, slab10, Slab.hi_eq] at hxa hxb hhi <;> linarith

/-- Every point of `repairedPolygon` with `6 < x` satisfies `y ≤ 10`. -/
theorem mem_repairedRegion_of_x_gt_six {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ polygonRegion repairedPolygon) (hx : 6 < p 0) :
    p 1 ≤ 10 := by
  refine mem_repairedRegion_cases hp fun k hxa hxb _ hhi ↦ ?_
  fin_cases k <;>
    simp only [repairedSlabs, slab0, slab1, slab2, slab3, slab4, slab5, slab6, slab7, slab8,
      slab9, slab10, Slab.hi_eq] at hxa hxb hhi <;> linarith

/-- Every point of `repairedPolygon` with `10 < x < 11.7` satisfies `y ≤ 6`. -/
theorem mem_repairedRegion_of_x_in_Ioo_10_117 {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ polygonRegion repairedPolygon) (hx1 : 10 < p 0) (hx2 : p 0 < 117 / 10) :
    p 1 ≤ 6 := by
  refine mem_repairedRegion_cases hp fun k hxa hxb _ hhi ↦ ?_
  fin_cases k <;>
    simp only [repairedSlabs, slab0, slab1, slab2, slab3, slab4, slab5, slab6, slab7, slab8,
      slab9, slab10, Slab.hi_eq] at hxa hxb hhi <;> linarith

/-- Every point of `repairedPolygon` with `11.7 < x` satisfies `y ≤ x - 5.7`. -/
theorem mem_repairedRegion_of_x_gt_117 {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ polygonRegion repairedPolygon) (hx : 117 / 10 < p 0) :
    p 1 ≤ p 0 - 57 / 10 := by
  refine mem_repairedRegion_cases hp fun k hxa hxb _ hhi ↦ ?_
  fin_cases k <;>
    simp only [repairedSlabs, slab0, slab1, slab2, slab3, slab4, slab5, slab6, slab7, slab8,
      slab9, slab10, Slab.hi_eq] at hxa hxb hhi <;> linarith

/-- Every point of `repairedPolygon` with `10 < x` satisfies `4 ≤ y`. -/
theorem mem_repairedRegion_of_x_gt_ten {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ polygonRegion repairedPolygon) (hx : 10 < p 0) :
    4 ≤ p 1 := by
  refine mem_repairedRegion_cases hp fun k hxa hxb hlo _ ↦ ?_
  fin_cases k <;>
    simp only [repairedSlabs, slab0, slab1, slab2, slab3, slab4, slab5, slab6, slab7, slab8,
      slab9, slab10, Slab.lo_eq] at hxa hxb hlo <;> linarith

/-- Every point of `repairedPolygon` with `x < 4` satisfies `0 ≤ y`. -/
theorem mem_repairedRegion_of_x_lt_four {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ polygonRegion repairedPolygon) (hx : p 0 < 4) :
    0 ≤ p 1 := by
  refine mem_repairedRegion_cases hp fun k hxa hxb hlo _ ↦ ?_
  fin_cases k <;>
    simp only [repairedSlabs, slab0, slab1, slab2, slab3, slab4, slab5, slab6, slab7, slab8,
      slab9, slab10, Slab.lo_eq] at hxa hxb hlo <;> linarith

/-- Every point of `repairedPolygon` with `6 < x` satisfies `0 ≤ y`. -/
theorem mem_repairedRegion_of_x_gt_six_y_nonneg {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ polygonRegion repairedPolygon) (hx : 6 < p 0) :
    0 ≤ p 1 := by
  refine mem_repairedRegion_cases hp fun k hxa hxb hlo _ ↦ ?_
  fin_cases k <;>
    simp only [repairedSlabs, slab0, slab1, slab2, slab3, slab4, slab5, slab6, slab7, slab8,
      slab9, slab10, Slab.lo_eq] at hxa hxb hlo <;> linarith

/-- Every point of `repairedPolygon` with `x < 4.33` and `y < 0` lies in `T₄`
(`4 ≤ x ∧ x - 5.7 ≤ y`). -/
theorem mem_repairedRegion_T4_wedge {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ polygonRegion repairedPolygon) (hx : p 0 < 433 / 100) (hy : p 1 < 0) :
    4 ≤ p 0 ∧ p 0 - 57 / 10 ≤ p 1 := by
  refine mem_repairedRegion_cases hp fun k hxa hxb hlo _ ↦ ?_
  fin_cases k <;>
    simp only [repairedSlabs, slab0, slab1, slab2, slab3, slab4, slab5, slab6, slab7, slab8,
      slab9, slab10, Slab.lo_eq] at hxa hxb hlo <;>
    exact ⟨by linarith, by linarith⟩

/-- Every point of the top wall `v₆ v₇` lies in `polygonRegion repairedPolygon`. -/
theorem mem_repairedRegion_topWall {x : ℝ} (hx1 : 4 ≤ x) (hx2 : x ≤ 6) :
    pt x (topWallY x) ∈ polygonRegion repairedPolygon := by
  rw [polygonRegion_repairedPolygon, SlabChain.mem_region_iff]
  by_cases h1 : x ≤ 433 / 100
  · refine ⟨4, ?_⟩
    change pt x (topWallY x) ∈ slab4.region
    rw [Slab.mem_region_iff]
    simp only [slab4, Slab.lo_eq, Slab.hi_eq, topWallY_eq, pt_zero, pt_one]
    exact ⟨hx1, h1, by linarith, by linarith⟩
  · by_cases h2 : x ≤ 9 / 2
    · refine ⟨5, ?_⟩
      change pt x (topWallY x) ∈ slab5.region
      rw [Slab.mem_region_iff]
      simp only [slab5, Slab.lo_eq, Slab.hi_eq, topWallY_eq, pt_zero, pt_one]
      exact ⟨by linarith, h2, by linarith, by linarith⟩
    · refine ⟨6, ?_⟩
      change pt x (topWallY x) ∈ slab6.region
      rw [Slab.mem_region_iff]
      simp only [slab6, Slab.lo_eq, Slab.hi_eq, topWallY_eq, pt_zero, pt_one]
      exact ⟨by linarith, hx2, by linarith, by linarith⟩

/-- Every point of the right wall `v₁₄ v₁₃` lies in `polygonRegion repairedPolygon`. -/
theorem mem_repairedRegion_rightWall {x : ℝ} (hx1 : 1016072 / 101007 ≤ x) (hx2 : x ≤ 12) :
    pt x (rightWallY x) ∈ polygonRegion repairedPolygon := by
  rw [polygonRegion_repairedPolygon, SlabChain.mem_region_iff]
  by_cases h1 : x ≤ 117 / 10
  · refine ⟨9, ?_⟩
    change pt x (rightWallY x) ∈ slab9.region
    rw [Slab.mem_region_iff]
    simp only [slab9, Slab.lo_eq, Slab.hi_eq, rightWallY_eq, pt_zero, pt_one]
    exact ⟨hx1, h1, by linarith, by linarith⟩
  · refine ⟨10, ?_⟩
    change pt x (rightWallY x) ∈ slab10.region
    rw [Slab.mem_region_iff]
    simp only [slab10, Slab.lo_eq, Slab.hi_eq, rightWallY_eq, pt_zero, pt_one]
    exact ⟨by linarith, hx2, by linarith, by linarith⟩

/-- Every point of the bottom wall `v₁₉ v₁₈` lies in `polygonRegion repairedPolygon`. -/
theorem mem_repairedRegion_bottomWall {x : ℝ} (hx1 : 9 / 2 ≤ x) (hx2 : x ≤ 6) :
    pt x (bottomWallY x) ∈ polygonRegion repairedPolygon := by
  rw [polygonRegion_repairedPolygon, SlabChain.mem_region_iff]
  refine ⟨6, ?_⟩
  change pt x (bottomWallY x) ∈ slab6.region
  rw [Slab.mem_region_iff]
  simp only [slab6, Slab.lo_eq, Slab.hi_eq, bottomWallY_eq, pt_zero, pt_one]
  exact ⟨hx1, hx2, by linarith, by linarith⟩

/-- Every point of the core square `[0, 10] × [0, 10]` lies in `polygonRegion repairedPolygon`. -/
theorem mem_repairedRegion_core {p : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 ≤ p 0) (hx10 : p 0 ≤ 10) (hy0 : 0 ≤ p 1) (hy10 : p 1 ≤ 10) :
    p ∈ polygonRegion repairedPolygon := by
  rw [polygonRegion_repairedPolygon, SlabChain.mem_region_iff]
  by_cases h1 : p 0 ≤ 2
  · refine ⟨1, ?_⟩; change p ∈ slab1.region; rw [Slab.mem_region_iff]
    simp only [slab1, Slab.lo_eq, Slab.hi_eq]
    exact ⟨hx0, h1, by linarith, by linarith⟩
  · by_cases h2 : p 0 ≤ 5 / 2
    · refine ⟨2, ?_⟩; change p ∈ slab2.region; rw [Slab.mem_region_iff]
      simp only [slab2, Slab.lo_eq, Slab.hi_eq]
      exact ⟨by linarith, h2, by linarith, by linarith⟩
    · by_cases h3 : p 0 ≤ 4
      · refine ⟨3, ?_⟩; change p ∈ slab3.region; rw [Slab.mem_region_iff]
        simp only [slab3, Slab.lo_eq, Slab.hi_eq]
        exact ⟨by linarith, h3, by linarith, by linarith⟩
      · by_cases h4 : p 0 ≤ 433 / 100
        · refine ⟨4, ?_⟩; change p ∈ slab4.region; rw [Slab.mem_region_iff]
          simp only [slab4, Slab.lo_eq, Slab.hi_eq]
          exact ⟨by linarith, h4, by linarith, by linarith⟩
        · by_cases h5 : p 0 ≤ 9 / 2
          · refine ⟨5, ?_⟩; change p ∈ slab5.region; rw [Slab.mem_region_iff]
            simp only [slab5, Slab.lo_eq, Slab.hi_eq]
            exact ⟨by linarith, h5, by linarith, by linarith⟩
          · by_cases h6 : p 0 ≤ 6
            · refine ⟨6, ?_⟩; change p ∈ slab6.region; rw [Slab.mem_region_iff]
              simp only [slab6, Slab.lo_eq, Slab.hi_eq]
              exact ⟨by linarith, h6, by linarith, by linarith⟩
            · refine ⟨7, ?_⟩; change p ∈ slab7.region; rw [Slab.mem_region_iff]
              simp only [slab7, Slab.lo_eq, Slab.hi_eq]
              exact ⟨by linarith, hx10, by linarith, by linarith⟩

/-- Explicit 11-slab inequality characterization of `polygonRegion repairedPolygon`. -/
theorem mem_repairedRegion_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ polygonRegion repairedPolygon ↔
      ((-1 / 2 ≤ p 0 ∧ p 0 ≤ 0 ∧ p 0 + 8 ≤ p 1 ∧ p 1 ≤ 8 / 5 * p 0 + 83 / 10) ∨
       (0 ≤ p 0 ∧ p 0 ≤ 2 ∧ 0 ≤ p 1 ∧ p 1 ≤ 10) ∨
       (2 ≤ p 0 ∧ p 0 ≤ 5 / 2 ∧ 0 ≤ p 1 ∧ p 1 ≤ p 0 + 8) ∨
       (5 / 2 ≤ p 0 ∧ p 0 ≤ 4 ∧ 0 ≤ p 1 ∧ p 1 ≤ 10) ∨
       (4 ≤ p 0 ∧ p 0 ≤ 433 / 100 ∧ p 0 - 57 / 10 ≤ p 1 ∧ p 1 ≤ topWallY (p 0)) ∨
       (433 / 100 ≤ p 0 ∧ p 0 ≤ 9 / 2 ∧ botPocketDiagY (p 0) ≤ p 1 ∧ p 1 ≤ topWallY (p 0)) ∨
       (9 / 2 ≤ p 0 ∧ p 0 ≤ 6 ∧ bottomWallY (p 0) ≤ p 1 ∧ p 1 ≤ topWallY (p 0)) ∨
       (6 ≤ p 0 ∧ p 0 ≤ 10 ∧ 0 ≤ p 1 ∧ p 1 ≤ 10) ∨
       (10 ≤ p 0 ∧ p 0 ≤ 1016072 / 101007 ∧ 4 ≤ p 1 ∧ p 1 ≤ 6) ∨
       (1016072 / 101007 ≤ p 0 ∧ p 0 ≤ 117 / 10 ∧ rightWallY (p 0) ≤ p 1 ∧ p 1 ≤ 6) ∨
       (117 / 10 ≤ p 0 ∧ p 0 ≤ 12 ∧ rightWallY (p 0) ≤ p 1 ∧ p 1 ≤ p 0 - 57 / 10)) := by
  rw [polygonRegion_repairedPolygon, SlabChain.mem_region_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [Slab.mem_region_iff] at hk
    rcases hk with ⟨h1, h2, h3, h4⟩
    fin_cases k <;>
      dsimp only [repairedSlabChain, repairedSlabs, slab0, slab1, slab2, slab3, slab4, slab5,
        slab6, slab7, slab8, slab9, slab10] at h1 h2 h3 h4 <;>
      simp only [Slab.lo_eq, Slab.hi_eq] at h3 h4 <;>
      simp only [topWallY_eq, rightWallY_eq, bottomWallY_eq, botPocketDiagY_eq]
    · exact Or.inl ⟨h1, h2, by linarith, by linarith⟩
    · exact Or.inr (Or.inl ⟨h1, h2, by linarith, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by linarith, by linarith⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by linarith, by linarith⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by linarith, by linarith⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h1, h2, by linarith, by linarith⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h1, h2, by linarith, by linarith⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h1, h2, by linarith, by linarith⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h1, h2, by linarith, by linarith⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨h1, h2, by linarith, by linarith⟩)))))))))
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · refine ⟨0, ?_⟩; change p ∈ slab0.region; rw [Slab.mem_region_iff]
      simp only [slab0, Slab.lo_eq, Slab.hi_eq]; exact ⟨h1, h2, by linarith, by linarith⟩
    · refine ⟨1, ?_⟩; change p ∈ slab1.region; rw [Slab.mem_region_iff]
      simp only [slab1, Slab.lo_eq, Slab.hi_eq]; exact ⟨h1, h2, by linarith, by linarith⟩
    · refine ⟨2, ?_⟩; change p ∈ slab2.region; rw [Slab.mem_region_iff]
      simp only [slab2, Slab.lo_eq, Slab.hi_eq]; exact ⟨h1, h2, by linarith, by linarith⟩
    · refine ⟨3, ?_⟩; change p ∈ slab3.region; rw [Slab.mem_region_iff]
      simp only [slab3, Slab.lo_eq, Slab.hi_eq]; exact ⟨h1, h2, by linarith, by linarith⟩
    · refine ⟨4, ?_⟩; change p ∈ slab4.region; rw [Slab.mem_region_iff]
      simp only [slab4, Slab.lo_eq, Slab.hi_eq]
      rw [topWallY_eq] at h4; exact ⟨h1, h2, by linarith, by linarith⟩
    · refine ⟨5, ?_⟩; change p ∈ slab5.region; rw [Slab.mem_region_iff]
      simp only [slab5, Slab.lo_eq, Slab.hi_eq]
      rw [botPocketDiagY_eq] at h3; rw [topWallY_eq] at h4; exact ⟨h1, h2, by linarith, by linarith⟩
    · refine ⟨6, ?_⟩; change p ∈ slab6.region; rw [Slab.mem_region_iff]
      simp only [slab6, Slab.lo_eq, Slab.hi_eq]
      rw [bottomWallY_eq] at h3; rw [topWallY_eq] at h4; exact ⟨h1, h2, by linarith, by linarith⟩
    · refine ⟨7, ?_⟩; change p ∈ slab7.region; rw [Slab.mem_region_iff]
      simp only [slab7, Slab.lo_eq, Slab.hi_eq]; exact ⟨h1, h2, by linarith, by linarith⟩
    · refine ⟨8, ?_⟩; change p ∈ slab8.region; rw [Slab.mem_region_iff]
      simp only [slab8, Slab.lo_eq, Slab.hi_eq]; exact ⟨h1, h2, by linarith, by linarith⟩
    · refine ⟨9, ?_⟩; change p ∈ slab9.region; rw [Slab.mem_region_iff]
      simp only [slab9, Slab.lo_eq, Slab.hi_eq]
      rw [rightWallY_eq] at h3; exact ⟨h1, h2, by linarith, by linarith⟩
    · refine ⟨10, ?_⟩; change p ∈ slab10.region; rw [Slab.mem_region_iff]
      simp only [slab10, Slab.lo_eq, Slab.hi_eq]
      rw [rightWallY_eq] at h3; exact ⟨h1, h2, by linarith, by linarith⟩

end Papers.arxiv_2212_01211
