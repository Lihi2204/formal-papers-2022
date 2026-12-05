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

public import Papers.arxiv_2212_01211.Guarding

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Analysis of the Literal Table 1 Coordinates (`main.tex:543–553`)

Documents and formally verifies three minor typographical discrepancies in Table 1 of
`arXiv:2212.01211` (`main.tex:543–553`) relative to the supporting
lines stated in Section 5.1 (`main.tex:568–580`):

1. `v₁₁` is printed as `(11.4, 6)` instead of `(11.7, 6)`, whereas the lower-right guard segment
   `y = x - 5.7` (`main.tex:569`) intersects `y = 6` at `x = 11.7`.
2. `v₁₃` is printed as `(12, 624712/107015)` instead of `(12, 624712/107175)`, whereas the right
   pocket wall `y = (101007 x - 587372) / 107175` (`main.tex:579`) evaluates to `624712/107175` at
   `x = 12`.
3. `w₃` is printed with `+1804526` instead of `-1804526` in its second coordinate (`main.tex:552`),
   placing it off the bottom pocket wall `y = (29343 x - 201500) / 34407` (`main.tex:580`).

Moreover, we prove that the literal Table 1 26-gon `table1Polygon` is simple and monotone, yet is
guarded by the two **integer** guards `(0, 8)` and `(6, 1)`, showing that the literal Table 1
coordinates do not satisfy the irrational-guard uniqueness claim until `v₁₁` and `v₁₃` are
reconciled with Section 5.1 (as in `repairedPolygon`).

## Main definitions

* `table1VertsQ`: the literal Table 1 vertex coordinates (`Fin 26 → QPt`).
* `table1Polygon`: the certified simple 26-gon with the literal Table 1 coordinates.
* `table1W3`: the literal Table 1 printed coordinates for `w₃`.

## Main results

* `table1_v11_not_on_guardLine`, `table1_v13_not_on_rightWallLine`,
  `table1_w3_not_on_bottomWallLine`: formal verification of the three Table 1 mismatches.
* `table1Polygon_isSimple`, `isMonotonePolygon_table1Polygon`, `hasRationalVertices_table1Polygon`:
  the literal Table 1 polygon is a simple monotone rational polygon.
* `table1Polygon_guarded_by_two_integer_guards`: `table1Polygon` is guarded by the two integer
  points `(0, 8)` and `(6, 1)`.
-/

public section

namespace Papers.arxiv_2212_01211

open Set

/-! ### Three literal Table 1 mismatches with Section 5.1 (`main.tex:543–580`) -/

/-- Literal Table 1 printed vertex `v₁₁ = (11.4, 6)` (`main.tex:553`). -/
noncomputable def table1V11 : EuclideanSpace ℝ (Fin 2) := pt (57 / 5) 6

/-- Literal Table 1 printed vertex `v₁₃ = (12, 624712/107015)` (`main.tex:544`). -/
noncomputable def table1V13 : EuclideanSpace ℝ (Fin 2) := pt 12 (624712 / 107015)

/-- Literal Table 1 printed window end `w₃` (`main.tex:552`, with `+1804526`). -/
noncomputable def table1W3 : EuclideanSpace ℝ (Fin 2) :=
  pt ((344070 * Real.sqrt 2 + 3108526) / 760803)
     ((293430 * Real.sqrt 2 + 1804526) / 760803)

/-- The printed `v₁₁ = (11.4, 6)` does not lie on the guard-segment line `y = x - 5.7`
(`main.tex:553, 569`). -/
theorem table1_v11_not_on_guardLine : table1V11 1 ≠ table1V11 0 - 57 / 10 := by
  simp only [table1V11, pt_zero, pt_one]
  norm_num

/-- The printed `v₁₃ = (12, 624712/107015)` does not lie on the right pocket wall
`y = (101007 x - 587372) / 107175` (`main.tex:544, 579`). -/
theorem table1_v13_not_on_rightWallLine : table1V13 1 ≠ rightWallY (table1V13 0) := by
  simp only [table1V13, pt_zero, pt_one, rightWallY_eq]
  norm_num

/-- The printed `w₃` with `+1804526` does not lie on the bottom pocket wall
`y = (29343 x - 201500) / 34407` (`main.tex:552, 580`). -/
theorem table1_w3_not_on_bottomWallLine : table1W3 1 ≠ bottomWallY (table1W3 0) := by
  simp only [table1W3, pt_zero, pt_one, bottomWallY_eq]
  intro h
  linarith

/-! ### The literal Table 1 26-gon, its simplicity, and its 11-slab decomposition -/

/-- Right wall line connecting `v₁₄ = (1016072/101007, 4)` to literal Table 1
`v₁₃ = (12, 624712/107015)`. -/
noncomputable def table1RightWallY (x : ℝ) : ℝ :=
  (4965807141 / 5244056045 : ℝ) * x + (-28976923556 / 5244056045 : ℝ)

/-- Formula for `table1RightWallY`. -/
theorem table1RightWallY_eq (x : ℝ) :
    table1RightWallY x =
      (4965807141 / 5244056045 : ℝ) * x + (-28976923556 / 5244056045 : ℝ) := by rfl

/-- The 26 literal Table 1 vertex coordinates (`main.tex:543–553`), with `v₁₁ = (11.4, 6)` and
`v₁₃ = (12, 624712/107015)`. -/
@[expose] def table1VertsQ (i : Fin 26) : QPt :=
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
  | 10 => ⟨57, 5, 6, 1, by decide, by decide⟩
  | 11 => ⟨12, 1, 63, 10, by decide, by decide⟩
  | 12 => ⟨12, 1, 624712, 107015, by decide, by decide⟩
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

/-- The literal Table 1 26-gon is simple. -/
theorem table1Polygon_isSimple : (qptPolygon table1VertsQ).IsSimple ℝ := by
  refine isSimple_qptPolygon_of_rows fun i ↦ ?_
  fin_cases i <;> decide

/-- The certified simple 26-gon with the literal Table 1 coordinates. -/
@[expose] noncomputable def table1Polygon :
    TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)) where
  numVertices := 26
  toPolygon := qptPolygon table1VertsQ
  isSimple := table1Polygon_isSimple

/-- All 26 vertices of `table1Polygon` have rational coordinates. -/
theorem hasRationalVertices_table1Polygon : HasRationalVertices table1Polygon :=
  hasRationalVertices_of_qptPolygon table1VertsQ table1Polygon_isSimple

private noncomputable def t1Slab0 : Slab where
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

private noncomputable def t1Slab1 : Slab where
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

private noncomputable def t1Slab2 : Slab where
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

private noncomputable def t1Slab3 : Slab where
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

private noncomputable def t1Slab4 : Slab where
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

private noncomputable def t1Slab5 : Slab where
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

private noncomputable def t1Slab6 : Slab where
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

private noncomputable def t1Slab7 : Slab where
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

private noncomputable def t1Slab8 : Slab where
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

private noncomputable def t1Slab9 : Slab where
  a := 1016072 / 101007
  b := 57 / 5
  hab := by norm_num
  mLo := 4965807141 / 5244056045
  cLo := -28976923556 / 5244056045
  mHi := 0
  cHi := 6
  lo_le_hi_left := by norm_num
  lo_le_hi_right := by norm_num
  lo_lt_hi_end := Or.inl (by norm_num)

private noncomputable def t1Slab10 : Slab where
  a := 57 / 5
  b := 12
  hab := by norm_num
  mLo := 4965807141 / 5244056045
  cLo := -28976923556 / 5244056045
  mHi := 1 / 2
  cHi := 3 / 10
  lo_le_hi_left := by norm_num
  lo_le_hi_right := by norm_num
  lo_lt_hi_end := Or.inl (by norm_num)

private noncomputable def table1Slabs (i : Fin 11) : Slab :=
  match i.val with
  | 0  => t1Slab0
  | 1  => t1Slab1
  | 2  => t1Slab2
  | 3  => t1Slab3
  | 4  => t1Slab4
  | 5  => t1Slab5
  | 6  => t1Slab6
  | 7  => t1Slab7
  | 8  => t1Slab8
  | 9  => t1Slab9
  | _  => t1Slab10

/-- The 11-slab x-monotone chain decomposing `table1Polygon`. -/
noncomputable def table1SlabChain : SlabChain 11 where
  hn := by norm_num
  slabs := table1Slabs
  join_eq := by
    intro k hk
    have hk' : k < 10 := by omega
    interval_cases k <;> rfl
  join_overlap := by
    intro k hk
    have hk' : k < 10 := by omega
    interval_cases k <;>
      simp only [table1Slabs, t1Slab0, t1Slab1, t1Slab2, t1Slab3, t1Slab4, t1Slab5,
        t1Slab6, t1Slab7, t1Slab8, t1Slab9, t1Slab10, Slab.lo_eq, Slab.hi_eq] <;> norm_num

private lemma t1_vert_eq (i : Fin 26) {x y : ℝ}
    (hx : ((table1VertsQ i).nx : ℝ) / ((table1VertsQ i).dx : ℝ) = x)
    (hy : ((table1VertsQ i).ny : ℝ) / ((table1VertsQ i).dy : ℝ) = y) :
    (qptPolygon table1VertsQ).vertices i = pt x y := by
  rw [qptPolygon_apply, qptReal_eq, hx, hy]

private lemma t1_edgeSet_eq (i : Fin 26) {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : ((table1VertsQ i).nx : ℝ) / ((table1VertsQ i).dx : ℝ) = x₁)
    (hy₁ : ((table1VertsQ i).ny : ℝ) / ((table1VertsQ i).dy : ℝ) = y₁)
    (hx₂ : ((table1VertsQ (nextIdx i)).nx : ℝ) /
      ((table1VertsQ (nextIdx i)).dx : ℝ) = x₂)
    (hy₂ : ((table1VertsQ (nextIdx i)).ny : ℝ) /
      ((table1VertsQ (nextIdx i)).dy : ℝ) = y₂) :
    table1Polygon.toPolygon.edgeSet ℝ i = affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂) := by
  change affineSegment ℝ ((qptPolygon table1VertsQ).vertices i)
    ((qptPolygon table1VertsQ).vertices (finRotate 26 i)) = _
  rw [← nextIdx_eq_finRotate, t1_vert_eq i hx₁ hy₁, t1_vert_eq (nextIdx i) hx₂ hy₂]

private lemma t1_edgeSet_eq_rev (i : Fin 26) {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : ((table1VertsQ i).nx : ℝ) / ((table1VertsQ i).dx : ℝ) = x₂)
    (hy₁ : ((table1VertsQ i).ny : ℝ) / ((table1VertsQ i).dy : ℝ) = y₂)
    (hx₂ : ((table1VertsQ (nextIdx i)).nx : ℝ) /
      ((table1VertsQ (nextIdx i)).dx : ℝ) = x₁)
    (hy₂ : ((table1VertsQ (nextIdx i)).ny : ℝ) /
      ((table1VertsQ (nextIdx i)).dy : ℝ) = y₁) :
    table1Polygon.toPolygon.edgeSet ℝ i = affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂) := by
  rw [t1_edgeSet_eq i hx₁ hy₁ hx₂ hy₂, affineSegment_comm]

private lemma t1_seg_fwd (i : Fin 26) {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : ((table1VertsQ i).nx : ℝ) / ((table1VertsQ i).dx : ℝ) = x₁)
    (hy₁ : ((table1VertsQ i).ny : ℝ) / ((table1VertsQ i).dy : ℝ) = y₁)
    (hx₂ : ((table1VertsQ (nextIdx i)).nx : ℝ) /
      ((table1VertsQ (nextIdx i)).dx : ℝ) = x₂)
    (hy₂ : ((table1VertsQ (nextIdx i)).ny : ℝ) /
      ((table1VertsQ (nextIdx i)).dy : ℝ) = y₂)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂)) :
    p ∈ table1Polygon.toPolygon.boundary ℝ := by
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rwa [t1_edgeSet_eq i hx₁ hy₁ hx₂ hy₂]

private lemma t1_seg_rev (i : Fin 26) {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : ((table1VertsQ i).nx : ℝ) / ((table1VertsQ i).dx : ℝ) = x₂)
    (hy₁ : ((table1VertsQ i).ny : ℝ) / ((table1VertsQ i).dy : ℝ) = y₂)
    (hx₂ : ((table1VertsQ (nextIdx i)).nx : ℝ) /
      ((table1VertsQ (nextIdx i)).dx : ℝ) = x₁)
    (hy₂ : ((table1VertsQ (nextIdx i)).ny : ℝ) /
      ((table1VertsQ (nextIdx i)).dy : ℝ) = y₁)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂)) :
    p ∈ table1Polygon.toPolygon.boundary ℝ := by
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rw [t1_edgeSet_eq i hx₁ hy₁ hx₂ hy₂, affineSegment_comm]
  exact hp

private lemma t1_subseg {i : Fin 26} {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ table1Polygon.toPolygon.edgeSet ℝ i)
    (hb : b ∈ table1Polygon.toPolygon.edgeSet ℝ i)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ affineSegment ℝ a b) :
    p ∈ table1Polygon.toPolygon.boundary ℝ := by
  refine mem_iUnion.mpr ⟨i, ?_⟩
  have hconv : Convex ℝ (table1Polygon.toPolygon.edgeSet ℝ i) := by
    change Convex ℝ (affineSegment ℝ _ _)
    rw [affineSegment_eq_segment]
    exact convex_segment _ _
  rw [affineSegment_eq_segment] at hp
  exact hconv.segment_subset ha hb hp

private lemma t1_edge_mem {i : Fin 26} {a b m c : ℝ} (hab : a < b)
    (heq : table1Polygon.toPolygon.edgeSet ℝ i =
      affineSegment ℝ (pt a (m * a + c)) (pt b (m * b + c)))
    (x y : ℝ) (hxa : a ≤ x) (hxb : x ≤ b) (hy : y = m * x + c) :
    pt x y ∈ table1Polygon.toPolygon.edgeSet ℝ i := by
  rw [heq, mem_affineSegment_affine hab]
  exact ⟨by simpa using hxa, by simpa using hxb, by simpa using hy⟩

private lemma table1SlabChain_boundarySet_subset :
    table1SlabChain.boundarySet ⊆ table1Polygon.toPolygon.boundary ℝ := by
  have he5 : table1Polygon.toPolygon.edgeSet ℝ 5 =
      affineSegment ℝ (pt 4 ((-76567 / 29357 : ℝ) * 4 + 771790 / 29357))
                      (pt 6 ((-76567 / 29357 : ℝ) * 6 + 771790 / 29357)) :=
    t1_edgeSet_eq 5 (by norm_num [table1VertsQ])
      (by norm_num [table1VertsQ])
      (by norm_num [nextIdx_val, table1VertsQ])
      (by norm_num [nextIdx_val, table1VertsQ])
  have he9 : table1Polygon.toPolygon.edgeSet ℝ 9 =
      affineSegment ℝ (pt 10 ((0 : ℝ) * 10 + 6)) (pt (57 / 5) ((0 : ℝ) * (57 / 5) + 6)) :=
    t1_edgeSet_eq 9 (by norm_num [table1VertsQ])
      (by norm_num [table1VertsQ])
      (by norm_num [nextIdx_val, table1VertsQ])
      (by norm_num [nextIdx_val, table1VertsQ])
  have he12 : table1Polygon.toPolygon.edgeSet ℝ 12 =
      affineSegment ℝ (pt (1016072 / 101007)
          ((4965807141 / 5244056045 : ℝ) * (1016072 / 101007) + (-28976923556 / 5244056045)))
        (pt 12 ((4965807141 / 5244056045 : ℝ) * 12 + (-28976923556 / 5244056045))) :=
    t1_edgeSet_eq_rev 12 (by norm_num [table1VertsQ])
      (by norm_num [table1VertsQ])
      (by norm_num [nextIdx_val, table1VertsQ])
      (by norm_num [nextIdx_val, table1VertsQ])
  have he21 : table1Polygon.toPolygon.edgeSet ℝ 21 =
      affineSegment ℝ (pt 0 ((0 : ℝ) * 0 + 0)) (pt 4 ((0 : ℝ) * 4 + 0)) :=
    t1_edgeSet_eq_rev 21 (by norm_num [table1VertsQ])
      (by norm_num [table1VertsQ])
      (by norm_num [nextIdx_val, table1VertsQ])
      (by norm_num [nextIdx_val, table1VertsQ])
  have hsub5 : ∀ x₁ y₁ x₂ y₂ : ℝ, 4 ≤ x₁ → x₁ ≤ 6 →
      y₁ = (-76567 / 29357 : ℝ) * x₁ + 771790 / 29357 →
      4 ≤ x₂ → x₂ ≤ 6 → y₂ = (-76567 / 29357 : ℝ) * x₂ + 771790 / 29357 →
      ∀ {q}, q ∈ affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂) →
        q ∈ table1Polygon.toPolygon.boundary ℝ :=
    fun x₁ y₁ x₂ y₂ h1 h2 h3 h4 h5 h6 _ hp ↦ t1_subseg
      (t1_edge_mem (by norm_num) he5 x₁ y₁ h1 h2 h3)
      (t1_edge_mem (by norm_num) he5 x₂ y₂ h4 h5 h6) hp
  have hsub9 : ∀ x₁ y₁ x₂ y₂ : ℝ, 10 ≤ x₁ → x₁ ≤ 57 / 5 → y₁ = 6 →
      10 ≤ x₂ → x₂ ≤ 57 / 5 → y₂ = 6 →
      ∀ {q}, q ∈ affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂) →
        q ∈ table1Polygon.toPolygon.boundary ℝ :=
    fun x₁ y₁ x₂ y₂ h1 h2 h3 h4 h5 h6 _ hp ↦ t1_subseg
      (t1_edge_mem (by norm_num) he9 x₁ y₁ h1 h2 (by linarith))
      (t1_edge_mem (by norm_num) he9 x₂ y₂ h4 h5 (by linarith)) hp
  have hsub12 : ∀ x₁ y₁ x₂ y₂ : ℝ, 1016072 / 101007 ≤ x₁ → x₁ ≤ 12 →
      y₁ = (4965807141 / 5244056045 : ℝ) * x₁ + (-28976923556 / 5244056045) →
      1016072 / 101007 ≤ x₂ → x₂ ≤ 12 →
      y₂ = (4965807141 / 5244056045 : ℝ) * x₂ + (-28976923556 / 5244056045) →
      ∀ {q}, q ∈ affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂) →
        q ∈ table1Polygon.toPolygon.boundary ℝ :=
    fun x₁ y₁ x₂ y₂ h1 h2 h3 h4 h5 h6 _ hp ↦ t1_subseg
      (t1_edge_mem (by norm_num) he12 x₁ y₁ h1 h2 h3)
      (t1_edge_mem (by norm_num) he12 x₂ y₂ h4 h5 h6) hp
  have hsub21 : ∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ x₁ → x₁ ≤ 4 → y₁ = 0 →
      0 ≤ x₂ → x₂ ≤ 4 → y₂ = 0 →
      ∀ {q}, q ∈ affineSegment ℝ (pt x₁ y₁) (pt x₂ y₂) →
        q ∈ table1Polygon.toPolygon.boundary ℝ :=
    fun x₁ y₁ x₂ y₂ h1 h2 h3 h4 h5 h6 _ hp ↦ t1_subseg
      (t1_edge_mem (by norm_num) he21 x₁ y₁ h1 h2 (by linarith))
      (t1_edge_mem (by norm_num) he21 x₂ y₂ h4 h5 (by linarith)) hp
  have hpt_bd : ∀ (i : Fin 26) (x y : ℝ),
      ((table1VertsQ i).nx : ℝ) / ((table1VertsQ i).dx : ℝ) = x →
      ((table1VertsQ i).ny : ℝ) / ((table1VertsQ i).dy : ℝ) = y →
      ∀ {q}, q ∈ affineSegment ℝ (pt x y) (pt x y) →
        q ∈ table1Polygon.toPolygon.boundary ℝ := by
    intro i x y hx hy q hq
    have hv : pt x y ∈ table1Polygon.toPolygon.edgeSet ℝ i := by
      have h : (qptPolygon table1VertsQ).vertices i ∈ table1Polygon.toPolygon.edgeSet ℝ i :=
        table1Polygon.toPolygon.apply_mem_edgeSet_self ℝ i
      rwa [t1_vert_eq i hx hy] at h
    exact t1_subseg hv hv hq
  intro p hp
  rw [SlabChain.mem_boundarySet_iff] at hp
  rcases hp with ⟨k, hbot | htop⟩ | hleft | hright | ⟨m, hm, hstep⟩
  · fin_cases k <;> dsimp only [table1SlabChain, table1Slabs, t1Slab0, t1Slab1, t1Slab2, t1Slab3,
        t1Slab4, t1Slab5, t1Slab6, t1Slab7, t1Slab8, t1Slab9, t1Slab10] at hbot <;>
      simp only [Slab.lo_eq] at hbot
    · exact t1_seg_rev 23 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ]) hbot
    · exact hsub21 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hbot
    · exact hsub21 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hbot
    · exact hsub21 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hbot
    · exact t1_seg_rev 19 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ]) hbot
    · exact t1_seg_rev 18 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ]) hbot
    · exact t1_seg_rev 17 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ]) hbot
    · exact t1_seg_rev 15 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ]) hbot
    · exact t1_seg_rev 13 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ]) hbot
    · exact hsub12 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hbot
    · exact hsub12 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hbot
  · fin_cases k <;> dsimp only [table1SlabChain, table1Slabs, t1Slab0, t1Slab1, t1Slab2, t1Slab3,
        t1Slab4, t1Slab5, t1Slab6, t1Slab7, t1Slab8, t1Slab9, t1Slab10] at htop <;>
      simp only [Slab.hi_eq] at htop
    · exact t1_seg_fwd 24 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ]) htop
    · exact t1_seg_fwd 0 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ]) htop
    · exact t1_seg_fwd 1 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ]) htop
    · exact t1_seg_fwd 3 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ]) htop
    · exact hsub5 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) htop
    · exact hsub5 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) htop
    · exact hsub5 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) htop
    · exact t1_seg_fwd 7 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ]) htop
    · exact hsub9 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) htop
    · exact hsub9 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) htop
    · exact t1_seg_fwd 10 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ]) htop
  · dsimp only [table1SlabChain, table1Slabs, t1Slab0] at hleft
    simp only [Slab.lo_eq, Slab.hi_eq] at hleft
    have h1 : (1 : ℝ) * (-1 / 2) + 8 = 15 / 2 := by norm_num
    have h2 : (8 / 5 : ℝ) * (-1 / 2) + 83 / 10 = 15 / 2 := by norm_num
    rw [h1, h2] at hleft
    exact hpt_bd 24 (-1 / 2) (15 / 2) (by norm_num [table1VertsQ])
      (by norm_num [table1VertsQ]) hleft
  · dsimp only [table1SlabChain, table1Slabs, t1Slab10] at hright
    simp only [Slab.lo_eq, Slab.hi_eq] at hright
    exact t1_seg_rev 11 (by norm_num [table1VertsQ])
      (by norm_num [table1VertsQ])
      (by norm_num [nextIdx_val, table1VertsQ])
      (by norm_num [nextIdx_val, table1VertsQ]) hright
  · have hm' : m < 10 := by omega
    interval_cases m <;> dsimp only [table1SlabChain, table1Slabs, t1Slab0, t1Slab1, t1Slab2,
        t1Slab3, t1Slab4, t1Slab5, t1Slab6, t1Slab7, t1Slab8, t1Slab9, t1Slab10] at hstep <;>
      simp only [Slab.lo_eq, Slab.hi_eq] at hstep
    · rcases hstep with hbot | htop
      · exact t1_seg_fwd 22 (by norm_num [table1VertsQ])
          (by norm_num [table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ]) hbot
      · exact t1_seg_fwd 25 (by norm_num [table1VertsQ])
          (by norm_num [table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ]) htop
    · rcases hstep with hbot | htop
      · exact hsub21 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hbot
      · have h1 : min ((0 : ℝ) * 2 + 10) ((1 : ℝ) * 2 + 8) = 10 := by norm_num
        have h2 : max ((0 : ℝ) * 2 + 10) ((1 : ℝ) * 2 + 8) = 10 := by norm_num
        rw [h1, h2] at htop
        exact hpt_bd 1 2 10 (by norm_num [table1VertsQ])
          (by norm_num [table1VertsQ]) htop
    · rcases hstep with hbot | htop
      · exact hsub21 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hbot
      · exact t1_seg_rev 2 (by norm_num [table1VertsQ])
          (by norm_num [table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ]) htop
    · rcases hstep with hbot | htop
      · exact t1_seg_fwd 20 (by norm_num [table1VertsQ])
          (by norm_num [table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ]) hbot
      · exact t1_seg_fwd 4 (by norm_num [table1VertsQ])
          (by norm_num [table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ]) htop
    · rcases hstep with hbot | htop
      · have h1 : min ((1 : ℝ) * (433 / 100) + -57 / 10)
            ((-2231891 / 584919 : ℝ) * (433 / 100) + 8862749 / 584919) = -137 / 100 := by norm_num
        have h2 : max ((1 : ℝ) * (433 / 100) + -57 / 10)
            ((-2231891 / 584919 : ℝ) * (433 / 100) + 8862749 / 584919) = -137 / 100 := by norm_num
        rw [h1, h2] at hbot
        exact hpt_bd 19 (433 / 100) (-137 / 100) (by norm_num [table1VertsQ])
          (by norm_num [table1VertsQ]) hbot
      · exact hsub5 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) htop
    · rcases hstep with hbot | htop
      · have h1 : min ((-2231891 / 584919 : ℝ) * (9 / 2) + 8862749 / 584919)
            ((9781 / 11469 : ℝ) * (9 / 2) + -201500 / 34407) = -138913 / 68814 := by norm_num
        have h2 : max ((-2231891 / 584919 : ℝ) * (9 / 2) + 8862749 / 584919)
            ((9781 / 11469 : ℝ) * (9 / 2) + -201500 / 34407) = -138913 / 68814 := by norm_num
        rw [h1, h2] at hbot
        exact hpt_bd 18 (9 / 2) (-138913 / 68814) (by norm_num [table1VertsQ])
          (by norm_num [table1VertsQ]) hbot
      · exact hsub5 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) htop
    · rcases hstep with hbot | htop
      · exact t1_seg_rev 16 (by norm_num [table1VertsQ])
          (by norm_num [table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ]) hbot
      · exact t1_seg_rev 6 (by norm_num [table1VertsQ])
          (by norm_num [table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ]) htop
    · rcases hstep with hbot | htop
      · exact t1_seg_rev 14 (by norm_num [table1VertsQ])
          (by norm_num [table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ]) hbot
      · exact t1_seg_rev 8 (by norm_num [table1VertsQ])
          (by norm_num [table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ])
          (by norm_num [nextIdx_val, table1VertsQ]) htop
    · rcases hstep with hbot | htop
      · have h1 : min ((0 : ℝ) * (1016072 / 101007) + 4)
            ((4965807141 / 5244056045 : ℝ) * (1016072 / 101007) + -28976923556 / 5244056045) =
            4 := by norm_num
        have h2 : max ((0 : ℝ) * (1016072 / 101007) + 4)
            ((4965807141 / 5244056045 : ℝ) * (1016072 / 101007) + -28976923556 / 5244056045) =
            4 := by norm_num
        rw [h1, h2] at hbot
        exact hpt_bd 13 (1016072 / 101007) 4 (by norm_num [table1VertsQ])
          (by norm_num [table1VertsQ]) hbot
      · exact hsub9 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) htop
    · rcases hstep with hbot | htop
      · exact hsub12 _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hbot
      · have h1 : min ((0 : ℝ) * (57 / 5) + 6) ((1 / 2 : ℝ) * (57 / 5) + 3 / 10) = 6 := by
          norm_num
        have h2 : max ((0 : ℝ) * (57 / 5) + 6) ((1 / 2 : ℝ) * (57 / 5) + 3 / 10) = 6 := by
          norm_num
        rw [h1, h2] at htop
        exact hpt_bd 10 (57 / 5) 6 (by norm_num [table1VertsQ])
          (by norm_num [table1VertsQ]) htop

private lemma t1_edge_subset_slab (i : Fin 26) (k : Fin 11)
    (h1 : (qptPolygon table1VertsQ).vertices i ∈ (table1SlabChain.slabs k).region)
    (h2 : (qptPolygon table1VertsQ).vertices (nextIdx i) ∈ (table1SlabChain.slabs k).region) :
    (qptPolygon table1VertsQ).edgeSet ℝ i ⊆ table1SlabChain.region := by
  intro p hp
  change p ∈ affineSegment ℝ ((qptPolygon table1VertsQ).vertices i)
    ((qptPolygon table1VertsQ).vertices (finRotate 26 i)) at hp
  rw [← nextIdx_eq_finRotate, affineSegment_eq_segment] at hp
  rw [SlabChain.mem_region_iff]
  exact ⟨k, (table1SlabChain.slabs k).convex_region.segment_subset h1 h2 hp⟩

private lemma table1Polygon_boundary_subset_region :
    table1Polygon.toPolygon.boundary ℝ ⊆ table1SlabChain.region := by
  intro p hp
  change p ∈ ⋃ i : Fin 26, (qptPolygon table1VertsQ).edgeSet ℝ i at hp
  rw [mem_iUnion] at hp
  obtain ⟨i, hi⟩ := hp
  have hv : ∀ (idx : Fin 26) (k : Fin 11),
      ((table1SlabChain.slabs k).a ≤
          ((table1VertsQ idx).nx : ℝ) / ((table1VertsQ idx).dx : ℝ) ∧
       ((table1VertsQ idx).nx : ℝ) / ((table1VertsQ idx).dx : ℝ) ≤
          (table1SlabChain.slabs k).b ∧
       (table1SlabChain.slabs k).mLo *
          (((table1VertsQ idx).nx : ℝ) / ((table1VertsQ idx).dx : ℝ)) +
          (table1SlabChain.slabs k).cLo ≤
          ((table1VertsQ idx).ny : ℝ) / ((table1VertsQ idx).dy : ℝ) ∧
       ((table1VertsQ idx).ny : ℝ) / ((table1VertsQ idx).dy : ℝ) ≤
          (table1SlabChain.slabs k).mHi *
          (((table1VertsQ idx).nx : ℝ) / ((table1VertsQ idx).dx : ℝ)) +
          (table1SlabChain.slabs k).cHi) →
      (qptPolygon table1VertsQ).vertices idx ∈ (table1SlabChain.slabs k).region := by
    intro idx k ⟨h1, h2, h3, h4⟩
    change qptPolygon table1VertsQ idx ∈ (table1SlabChain.slabs k).region
    rw [Slab.mem_region_iff, qptPolygon_apply, qptReal_eq, pt_zero, pt_one, Slab.lo_eq, Slab.hi_eq]
    exact ⟨h1, h2, h3, h4⟩
  fin_cases i
  · exact t1_edge_subset_slab 0 1
      (hv 0 1 (by simp [table1SlabChain, table1Slabs, t1Slab1, table1VertsQ]))
      (hv 1 1 (by simp [table1SlabChain, table1Slabs, t1Slab1, table1VertsQ])) hi
  · exact t1_edge_subset_slab 1 2
      (hv 1 2 (by
        simp [table1SlabChain, table1Slabs, t1Slab2, table1VertsQ]; norm_num))
      (hv 2 2 (by
        simp [table1SlabChain, table1Slabs, t1Slab2, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 2 2
      (hv 2 2 (by
        simp [table1SlabChain, table1Slabs, t1Slab2, table1VertsQ]; norm_num))
      (hv 3 2 (by
        simp [table1SlabChain, table1Slabs, t1Slab2, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 3 3
      (hv 3 3 (by
        simp [table1SlabChain, table1Slabs, t1Slab3, table1VertsQ]; norm_num))
      (hv 4 3 (by
        simp [table1SlabChain, table1Slabs, t1Slab3, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 4 4
      (hv 4 4 (by
        simp [table1SlabChain, table1Slabs, t1Slab4, table1VertsQ]; norm_num))
      (hv 5 4 (by
        simp [table1SlabChain, table1Slabs, t1Slab4, table1VertsQ]; norm_num)) hi
  · have he5 : (qptPolygon table1VertsQ).edgeSet ℝ 5 =
        affineSegment ℝ (pt 4 ((-76567 / 29357 : ℝ) * 4 + 771790 / 29357))
                        (pt 6 ((-76567 / 29357 : ℝ) * 6 + 771790 / 29357)) :=
      t1_edgeSet_eq 5 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
    change p ∈ (qptPolygon table1VertsQ).edgeSet ℝ 5 at hi
    rw [he5, mem_affineSegment_affine (by norm_num)] at hi
    rcases hi with ⟨hxa, hxb, hy⟩
    rw [SlabChain.mem_region_iff]
    by_cases h1 : p 0 ≤ 433 / 100
    · refine ⟨4, ?_⟩; change p ∈ t1Slab4.region; rw [Slab.mem_region_iff]
      simp only [t1Slab4, Slab.lo_eq, Slab.hi_eq]; exact ⟨hxa, h1, by linarith, by linarith⟩
    · by_cases h2 : p 0 ≤ 9 / 2
      · refine ⟨5, ?_⟩; change p ∈ t1Slab5.region; rw [Slab.mem_region_iff]
        simp only [t1Slab5, Slab.lo_eq, Slab.hi_eq]
        exact ⟨by linarith, h2, by linarith, by linarith⟩
      · refine ⟨6, ?_⟩; change p ∈ t1Slab6.region; rw [Slab.mem_region_iff]
        simp only [t1Slab6, Slab.lo_eq, Slab.hi_eq]
        exact ⟨by linarith, hxb, by linarith, by linarith⟩
  · exact t1_edge_subset_slab 6 6
      (hv 6 6 (by
        simp [table1SlabChain, table1Slabs, t1Slab6, table1VertsQ]; norm_num))
      (hv 7 6 (by
        simp [table1SlabChain, table1Slabs, t1Slab6, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 7 7
      (hv 7 7 (by
        simp [table1SlabChain, table1Slabs, t1Slab7, table1VertsQ]; norm_num))
      (hv 8 7 (by
        simp [table1SlabChain, table1Slabs, t1Slab7, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 8 7
      (hv 8 7 (by
        simp [table1SlabChain, table1Slabs, t1Slab7, table1VertsQ]; norm_num))
      (hv 9 7 (by
        simp [table1SlabChain, table1Slabs, t1Slab7, table1VertsQ]; norm_num)) hi
  · have he9 : (qptPolygon table1VertsQ).edgeSet ℝ 9 =
        affineSegment ℝ (pt 10 ((0 : ℝ) * 10 + 6)) (pt (57 / 5) ((0 : ℝ) * (57 / 5) + 6)) :=
      t1_edgeSet_eq 9 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
    change p ∈ (qptPolygon table1VertsQ).edgeSet ℝ 9 at hi
    rw [he9, mem_affineSegment_affine (by norm_num)] at hi
    rcases hi with ⟨hxa, hxb, hy⟩
    rw [SlabChain.mem_region_iff]
    by_cases h1 : p 0 ≤ 1016072 / 101007
    · refine ⟨8, ?_⟩; change p ∈ t1Slab8.region; rw [Slab.mem_region_iff]
      simp only [t1Slab8, Slab.lo_eq, Slab.hi_eq]; exact ⟨hxa, h1, by linarith, by linarith⟩
    · refine ⟨9, ?_⟩; change p ∈ t1Slab9.region; rw [Slab.mem_region_iff]
      simp only [t1Slab9, Slab.lo_eq, Slab.hi_eq]
      exact ⟨by linarith, hxb, by linarith, by linarith⟩
  · exact t1_edge_subset_slab 10 10
      (hv 10 10 (by simp [table1SlabChain, table1Slabs, t1Slab10, table1VertsQ]; norm_num))
      (hv 11 10 (by
        simp [table1SlabChain, table1Slabs, t1Slab10, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 11 10
      (hv 11 10 (by
        simp [table1SlabChain, table1Slabs, t1Slab10, table1VertsQ]; norm_num))
      (hv 12 10 (by simp [table1SlabChain, table1Slabs, t1Slab10, table1VertsQ]; norm_num)) hi
  · have he12 : (qptPolygon table1VertsQ).edgeSet ℝ 12 =
        affineSegment ℝ (pt (1016072 / 101007)
            ((4965807141 / 5244056045 : ℝ) * (1016072 / 101007) + (-28976923556 / 5244056045)))
          (pt 12 ((4965807141 / 5244056045 : ℝ) * 12 + (-28976923556 / 5244056045))) :=
      t1_edgeSet_eq_rev 12 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
    change p ∈ (qptPolygon table1VertsQ).edgeSet ℝ 12 at hi
    rw [he12, mem_affineSegment_affine (by norm_num)] at hi
    rcases hi with ⟨hxa, hxb, hy⟩
    rw [SlabChain.mem_region_iff]
    by_cases h1 : p 0 ≤ 57 / 5
    · refine ⟨9, ?_⟩; change p ∈ t1Slab9.region; rw [Slab.mem_region_iff]
      simp only [t1Slab9, Slab.lo_eq, Slab.hi_eq]; exact ⟨hxa, h1, by linarith, by linarith⟩
    · refine ⟨10, ?_⟩; change p ∈ t1Slab10.region; rw [Slab.mem_region_iff]
      simp only [t1Slab10, Slab.lo_eq, Slab.hi_eq]
      exact ⟨by linarith, hxb, by linarith, by linarith⟩
  · exact t1_edge_subset_slab 13 8
      (hv 13 8 (by
        simp [table1SlabChain, table1Slabs, t1Slab8, table1VertsQ]; norm_num))
      (hv 14 8 (by
        simp [table1SlabChain, table1Slabs, t1Slab8, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 14 7
      (hv 14 7 (by
        simp [table1SlabChain, table1Slabs, t1Slab7, table1VertsQ]; norm_num))
      (hv 15 7 (by
        simp [table1SlabChain, table1Slabs, t1Slab7, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 15 7
      (hv 15 7 (by
        simp [table1SlabChain, table1Slabs, t1Slab7, table1VertsQ]; norm_num))
      (hv 16 7 (by
        simp [table1SlabChain, table1Slabs, t1Slab7, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 16 6
      (hv 16 6 (by
        simp [table1SlabChain, table1Slabs, t1Slab6, table1VertsQ]; norm_num))
      (hv 17 6 (by
        simp [table1SlabChain, table1Slabs, t1Slab6, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 17 6
      (hv 17 6 (by
        simp [table1SlabChain, table1Slabs, t1Slab6, table1VertsQ]; norm_num))
      (hv 18 6 (by
        simp [table1SlabChain, table1Slabs, t1Slab6, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 18 5
      (hv 18 5 (by
        simp [table1SlabChain, table1Slabs, t1Slab5, table1VertsQ]; norm_num))
      (hv 19 5 (by
        simp [table1SlabChain, table1Slabs, t1Slab5, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 19 4
      (hv 19 4 (by
        simp [table1SlabChain, table1Slabs, t1Slab4, table1VertsQ]; norm_num))
      (hv 20 4 (by
        simp [table1SlabChain, table1Slabs, t1Slab4, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 20 4
      (hv 20 4 (by
        simp [table1SlabChain, table1Slabs, t1Slab4, table1VertsQ]; norm_num))
      (hv 21 4 (by
        simp [table1SlabChain, table1Slabs, t1Slab4, table1VertsQ]; norm_num)) hi
  · have he21 : (qptPolygon table1VertsQ).edgeSet ℝ 21 =
        affineSegment ℝ (pt 0 ((0 : ℝ) * 0 + 0)) (pt 4 ((0 : ℝ) * 4 + 0)) :=
      t1_edgeSet_eq_rev 21 (by norm_num [table1VertsQ])
        (by norm_num [table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
        (by norm_num [nextIdx_val, table1VertsQ])
    change p ∈ (qptPolygon table1VertsQ).edgeSet ℝ 21 at hi
    rw [he21, mem_affineSegment_affine (by norm_num)] at hi
    rcases hi with ⟨hxa, hxb, hy⟩
    rw [SlabChain.mem_region_iff]
    by_cases h1 : p 0 ≤ 2
    · refine ⟨1, ?_⟩; change p ∈ t1Slab1.region; rw [Slab.mem_region_iff]
      simp only [t1Slab1, Slab.lo_eq, Slab.hi_eq]; exact ⟨hxa, h1, by linarith, by linarith⟩
    · by_cases h2 : p 0 ≤ 5 / 2
      · refine ⟨2, ?_⟩; change p ∈ t1Slab2.region; rw [Slab.mem_region_iff]
        simp only [t1Slab2, Slab.lo_eq, Slab.hi_eq]
        exact ⟨by linarith, h2, by linarith, by linarith⟩
      · refine ⟨3, ?_⟩; change p ∈ t1Slab3.region; rw [Slab.mem_region_iff]
        simp only [t1Slab3, Slab.lo_eq, Slab.hi_eq]
        exact ⟨by linarith, hxb, by linarith, by linarith⟩
  · exact t1_edge_subset_slab 22 1
      (hv 22 1 (by simp [table1SlabChain, table1Slabs, t1Slab1, table1VertsQ]))
      (hv 23 1 (by
        simp [table1SlabChain, table1Slabs, t1Slab1, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 23 0
      (hv 23 0 (by
        simp [table1SlabChain, table1Slabs, t1Slab0, table1VertsQ]; norm_num))
      (hv 24 0 (by
        simp [table1SlabChain, table1Slabs, t1Slab0, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 24 0
      (hv 24 0 (by
        simp [table1SlabChain, table1Slabs, t1Slab0, table1VertsQ]; norm_num))
      (hv 25 0 (by
        simp [table1SlabChain, table1Slabs, t1Slab0, table1VertsQ]; norm_num)) hi
  · exact t1_edge_subset_slab 25 1
      (hv 25 1 (by
        simp [table1SlabChain, table1Slabs, t1Slab1, table1VertsQ]; norm_num))
      (hv 0 1 (by simp [table1SlabChain, table1Slabs, t1Slab1, table1VertsQ])) hi

/-- Exact region characterization for `table1Polygon`. -/
theorem polygonRegion_table1Polygon :
    polygonRegion table1Polygon = table1SlabChain.region :=
  table1SlabChain.polygonRegion_eq_of_boundarySet table1Polygon
    table1SlabChain_boundarySet_subset table1Polygon_boundary_subset_region

/-- `table1Polygon` is a monotone polygon (monotone along the x-axis). -/
theorem isMonotonePolygon_table1Polygon : IsMonotonePolygon table1Polygon :=
  table1SlabChain.isMonotonePolygon_of_polygonRegion_eq table1Polygon polygonRegion_table1Polygon

/-! ### Counterexample: two integer guards `(0, 8)` and `(6, 1)` guard `table1Polygon` -/

private def t1PocketQ2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 10 ≤ p 0 ∧ p 0 ≤ 12 ∧ 4 ≤ p 1 ∧ p 1 ≤ 6 ∧ table1RightWallY (p 0) ≤ p 1}

private def t1PocketT3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 57 / 5 ≤ p 0 ∧ p 0 ≤ 12 ∧ 6 ≤ p 1 ∧ p 1 ≤ 1 / 2 * p 0 + 3 / 10}

private lemma convex_t1PocketQ2 : Convex ℝ t1PocketQ2 := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4, hy5⟩
  rw [table1RightWallY_eq] at hx5 hy5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [table1RightWallY_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> nlinarith

private lemma convex_t1PocketT3 : Convex ℝ t1PocketT3 := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3, hx4⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith

private lemma mem_t1_of_repaired_left {p : EuclideanSpace ℝ (Fin 2)} (hx : p 0 ≤ 10)
    (hp : p ∈ polygonRegion repairedPolygon) : p ∈ polygonRegion table1Polygon := by
  rw [polygonRegion_table1Polygon, SlabChain.mem_region_iff]
  rw [mem_repairedRegion_iff] at hp
  rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨0, ?_⟩; change p ∈ t1Slab0.region; rw [Slab.mem_region_iff]
    simp only [t1Slab0, Slab.lo_eq, Slab.hi_eq]; exact ⟨h1, h2, by linarith, by linarith⟩
  · refine ⟨1, ?_⟩; change p ∈ t1Slab1.region; rw [Slab.mem_region_iff]
    simp only [t1Slab1, Slab.lo_eq, Slab.hi_eq]; exact ⟨h1, h2, by linarith, by linarith⟩
  · refine ⟨2, ?_⟩; change p ∈ t1Slab2.region; rw [Slab.mem_region_iff]
    simp only [t1Slab2, Slab.lo_eq, Slab.hi_eq]; exact ⟨h1, h2, by linarith, by linarith⟩
  · refine ⟨3, ?_⟩; change p ∈ t1Slab3.region; rw [Slab.mem_region_iff]
    simp only [t1Slab3, Slab.lo_eq, Slab.hi_eq]; exact ⟨h1, h2, by linarith, by linarith⟩
  · refine ⟨4, ?_⟩; change p ∈ t1Slab4.region; rw [Slab.mem_region_iff]
    simp only [t1Slab4, Slab.lo_eq, Slab.hi_eq]
    rw [topWallY_eq] at h4; exact ⟨h1, h2, by linarith, by linarith⟩
  · refine ⟨5, ?_⟩; change p ∈ t1Slab5.region; rw [Slab.mem_region_iff]
    simp only [t1Slab5, Slab.lo_eq, Slab.hi_eq]
    rw [botPocketDiagY_eq] at h3; rw [topWallY_eq] at h4; exact ⟨h1, h2, by linarith, by linarith⟩
  · refine ⟨6, ?_⟩; change p ∈ t1Slab6.region; rw [Slab.mem_region_iff]
    simp only [t1Slab6, Slab.lo_eq, Slab.hi_eq]
    rw [bottomWallY_eq] at h3; rw [topWallY_eq] at h4; exact ⟨h1, h2, by linarith, by linarith⟩
  · refine ⟨7, ?_⟩; change p ∈ t1Slab7.region; rw [Slab.mem_region_iff]
    simp only [t1Slab7, Slab.lo_eq, Slab.hi_eq]; exact ⟨h1, h2, by linarith, by linarith⟩
  · refine ⟨8, ?_⟩; change p ∈ t1Slab8.region; rw [Slab.mem_region_iff]
    simp only [t1Slab8, Slab.lo_eq, Slab.hi_eq]; exact ⟨h1, h2, by linarith, by linarith⟩
  · exfalso; linarith
  · exfalso; linarith

private lemma t1_core_subset : coreSet ⊆ polygonRegion table1Polygon := fun p hp ↦ by
  rw [mem_coreSet_iff] at hp
  exact mem_t1_of_repaired_left hp.2.1 (mem_repairedRegion_core hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)

private lemma t1_T1_subset : pocketT1 ⊆ polygonRegion table1Polygon := fun p hp ↦ by
  rw [mem_pocketT1_iff] at hp
  refine mem_t1_of_repaired_left (by linarith [hp.2.1]) ?_
  rw [mem_repairedRegion_iff]
  exact Or.inr (Or.inr (Or.inl ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], hp.2.2.2⟩))

private lemma t1_T2_subset : pocketT2 ⊆ polygonRegion table1Polygon := fun p hp ↦ by
  rw [mem_pocketT2_iff] at hp
  refine mem_t1_of_repaired_left (by linarith [hp.2.1]) ?_
  rw [mem_repairedRegion_iff]
  exact Or.inl hp

private lemma t1_Q1_subset : pocketQ1 ⊆ polygonRegion table1Polygon := fun p hp ↦ by
  rw [mem_pocketQ1_iff] at hp
  refine mem_t1_of_repaired_left (by linarith [hp.2.1]) ?_
  rw [mem_repairedRegion_iff]
  rcases hp with ⟨h1, h2, h3, h4⟩
  by_cases hx1 : p 0 ≤ 433 / 100
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hx1, by linarith, h4⟩))))
  · by_cases hx2 : p 0 ≤ 9 / 2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, hx2, by rw [botPocketDiagY_eq]; linarith, h4⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, h2, by rw [bottomWallY_eq]; linarith, h4⟩))))))

private lemma t1_Q3_subset : pocketQ3 ⊆ polygonRegion table1Polygon := fun p hp ↦ by
  rw [mem_pocketQ3_iff] at hp
  refine mem_t1_of_repaired_left (by linarith [hp.2.1]) ?_
  rw [mem_repairedRegion_iff]
  rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩
  by_cases hx1 : p 0 ≤ 433 / 100
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h1, hx1, by linarith, by rw [topWallY_eq]; linarith⟩))))
  · by_cases hx2 : p 0 ≤ 9 / 2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, hx2, h5, by rw [topWallY_eq]; linarith⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, h2, h4, by rw [topWallY_eq]; linarith⟩))))))

private lemma t1_T4_subset : pocketT4 ⊆ polygonRegion table1Polygon := fun p hp ↦ by
  rw [mem_pocketT4_iff] at hp
  refine mem_t1_of_repaired_left (by linarith [hp.2.1]) ?_
  rw [mem_repairedRegion_iff]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨hp.1, hp.2.1, hp.2.2.1, by rw [topWallY_eq]; linarith [hp.1, hp.2.1, hp.2.2.2]⟩))))

private lemma t1_Q2_subset : t1PocketQ2 ⊆ polygonRegion table1Polygon := by
  intro p ⟨h1, h2, h3, h4, h5⟩
  rw [polygonRegion_table1Polygon, SlabChain.mem_region_iff]
  by_cases hx1 : p 0 ≤ 1016072 / 101007
  · refine ⟨8, ?_⟩; change p ∈ t1Slab8.region; rw [Slab.mem_region_iff]
    simp only [t1Slab8, Slab.lo_eq, Slab.hi_eq]; exact ⟨h1, hx1, by linarith, by linarith⟩
  · by_cases hx2 : p 0 ≤ 57 / 5
    · refine ⟨9, ?_⟩; change p ∈ t1Slab9.region; rw [Slab.mem_region_iff]
      simp only [t1Slab9, Slab.lo_eq, Slab.hi_eq]
      rw [table1RightWallY_eq] at h5; exact ⟨by linarith, hx2, by linarith, by linarith⟩
    · refine ⟨10, ?_⟩; change p ∈ t1Slab10.region; rw [Slab.mem_region_iff]
      simp only [t1Slab10, Slab.lo_eq, Slab.hi_eq]
      rw [table1RightWallY_eq] at h5; exact ⟨by linarith, h2, by linarith, by linarith⟩

private lemma t1_T3_subset : t1PocketT3 ⊆ polygonRegion table1Polygon := by
  intro p ⟨h1, h2, h3, h4⟩
  rw [polygonRegion_table1Polygon, SlabChain.mem_region_iff]
  refine ⟨10, ?_⟩; change p ∈ t1Slab10.region; rw [Slab.mem_region_iff]
  simp only [t1Slab10, Slab.lo_eq, Slab.hi_eq]
  exact ⟨h1, h2, by linarith, by linarith⟩

private lemma table1Region_cover {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ polygonRegion table1Polygon) :
    p ∈ coreSet ∨ p ∈ pocketT1 ∨ p ∈ pocketT2 ∨ p ∈ pocketQ1 ∨
      p ∈ t1PocketQ2 ∨ p ∈ t1PocketT3 ∨ p ∈ pocketQ3 ∨ p ∈ pocketT4 := by
  rw [polygonRegion_table1Polygon, SlabChain.mem_region_iff] at hp
  obtain ⟨k, hk⟩ := hp
  rw [Slab.mem_region_iff] at hk
  rcases hk with ⟨h1, h2, h3, h4⟩
  simp only [mem_coreSet_iff, mem_pocketT1_iff, mem_pocketT2_iff, mem_pocketQ1_iff,
    mem_pocketQ3_iff, mem_pocketT4_iff]
  fin_cases k <;>
    dsimp only [table1SlabChain, table1Slabs] at h1 h2 h3 h4 <;>
    simp only [t1Slab0, t1Slab1, t1Slab2, t1Slab3, t1Slab4, t1Slab5, t1Slab6, t1Slab7,
      t1Slab8, t1Slab9, t1Slab10, Slab.lo_eq, Slab.hi_eq] at h1 h2 h3 h4
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by linarith, by linarith⟩))
  · exact Or.inl ⟨h1, by linarith, by linarith, by linarith⟩
  · by_cases hy : p 1 ≤ 10
    · exact Or.inl ⟨by linarith, by linarith, by linarith, hy⟩
    · exact Or.inr (Or.inl ⟨h1, h2, by linarith, by linarith⟩)
  · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
  · by_cases hy1 : 10 ≤ p 1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by linarith, hy1, by rw [topWallY_eq]; linarith⟩)))
    · by_cases hy0 : 0 ≤ p 1
      · exact Or.inl ⟨by linarith, by linarith, hy0, by linarith⟩
      · by_cases hd : (-137 / 33 : ℝ) * (p 0 - 4) ≤ p 1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨h1, by linarith, by linarith, by rw [bottomWallY_eq]; linarith,
              by rw [botPocketDiagY_eq]; linarith, hd⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨h1, h2, by linarith, by linarith⟩))))))
  · by_cases hy1 : 10 ≤ p 1
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, hy1, by rw [topWallY_eq]; linarith⟩)))
    · by_cases hy0 : 0 ≤ p 1
      · exact Or.inl ⟨by linarith, by linarith, hy0, by linarith⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by linarith, by linarith, by linarith, by rw [bottomWallY_eq]; linarith,
            by rw [botPocketDiagY_eq]; linarith, by linarith⟩))))))
  · by_cases hy1 : 10 ≤ p 1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, h2, hy1, by rw [topWallY_eq]; linarith⟩)))
    · by_cases hy0 : 0 ≤ p 1
      · exact Or.inl ⟨by linarith, by linarith, hy0, by linarith⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by linarith, h2, by linarith, by rw [bottomWallY_eq]; linarith,
            by rw [botPocketDiagY_eq]; linarith, by linarith⟩))))))
  · exact Or.inl ⟨by linarith, h2, by linarith, by linarith⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h1, by linarith, by linarith, by linarith, by rw [table1RightWallY_eq]; linarith⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by linarith, by linarith, by linarith, by linarith,
        by rw [table1RightWallY_eq]; linarith⟩))))
  · by_cases hy : p 1 ≤ 6
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, h2, by linarith, hy, by rw [table1RightWallY_eq]; linarith⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by linarith, by linarith⟩)))))

/-- **Counterexample for the literal Table 1 polygon (`main.tex:543–553`)**:
The simple monotone polygon `table1Polygon` with the literal Table 1 vertex coordinates
(`v₁₁ = (11.4, 6)` and `v₁₃ = (12, 624712/107015)`) is guarded by the two **integer** guards
`(0, 8)` and `(6, 1)`. -/
theorem table1Polygon_guarded_by_two_integer_guards :
    HasIntegerCoords (pt 0 8) ∧ HasIntegerCoords (pt 6 1) ∧
    IsGuardSet (polygonRegion table1Polygon) {pt 0 8, pt 6 1} := by
  have hg1C : pt 0 8 ∈ coreSet := by rw [mem_coreSet_iff, pt_zero, pt_one]; norm_num
  have hg2C : pt 6 1 ∈ coreSet := by rw [mem_coreSet_iff, pt_zero, pt_one]; norm_num
  have hg1T2 : pt 0 8 ∈ pocketT2 := by rw [mem_pocketT2_iff, pt_zero, pt_one]; norm_num
  refine ⟨hasIntegerCoords_iff.mpr ⟨⟨0, by simp⟩, ⟨8, by simp⟩⟩,
    hasIntegerCoords_iff.mpr ⟨⟨6, by simp⟩, ⟨1, by simp⟩⟩, ?_⟩
  rw [isGuardSet_iff]
  refine ⟨?_, fun p hp ↦ ?_⟩
  · intro g hg
    rcases hg with rfl | rfl
    · exact t1_core_subset hg1C
    · exact t1_core_subset hg2C
  · rcases table1Region_cover hp with hpC | hpT1 | hpT2 | hpQ1 | hpQ2 | hpT3 | hpQ3 | hpT4
    · exact ⟨pt 0 8, by simp, (sees_of_convex convex_coreSet hg1C hpC).mono t1_core_subset⟩
    · refine ⟨pt 0 8, by simp, ?_⟩
      rw [mem_pocketT1_iff] at hpT1
      rcases hpT1 with ⟨hp1, hp2, hp3, hp4⟩
      have hd : 0 < p 1 - 8 := by linarith
      let t : ℝ := 2 / (p 1 - 8)
      have ht0 : 0 ≤ t := div_nonneg (by norm_num) hd.le
      have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
      have hqy : AffineMap.lineMap (pt 0 8) p t 1 = 10 := by
        rw [lineMap_one, pt_one]; dsimp only [t]; field_simp [hd.ne']; ring
      have hqx_lo : 2 ≤ AffineMap.lineMap (pt 0 8) p t 0 := by
        rw [lineMap_zero, pt_zero]; dsimp only [t]; rw [← sub_nonneg]
        have heq : (1 - 2 / (p 1 - 8)) * 0 + 2 / (p 1 - 8) * p 0 - 2 =
            (2 * (p 0 + 8 - p 1)) / (p 1 - 8) := by field_simp [hd.ne']; ring
        rw [heq]; exact div_nonneg (by linarith) hd.le
      have hqx_hi : AffineMap.lineMap (pt 0 8) p t 0 ≤ 5 / 2 := by
        rw [lineMap_zero, pt_zero]; nlinarith
      exact (sees_union_of_crossing convex_coreSet convex_pocketT1 hg1C
        (mem_pocketT1_iff.mpr ⟨hp1, hp2, hp3, hp4⟩) ht0
        (mem_coreSet_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩)
        (mem_pocketT1_iff.mpr ⟨hqx_lo, hqx_hi, by linarith, by linarith⟩)).mono
        (union_subset t1_core_subset t1_T1_subset)
    · exact ⟨pt 0 8, by simp, (sees_of_convex convex_pocketT2 hg1T2 hpT2).mono t1_T2_subset⟩
    · refine ⟨pt 6 1, by simp, ?_⟩
      rw [mem_pocketQ1_iff] at hpQ1
      rcases hpQ1 with ⟨hp1, hp2, hp3, hp4⟩
      have hd : 0 < p 1 - 1 := by linarith
      let t : ℝ := 9 / (p 1 - 1)
      have ht0 : 0 ≤ t := div_nonneg (by norm_num) hd.le
      have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
      have hqy : AffineMap.lineMap (pt 6 1) p t 1 = 10 := by
        rw [lineMap_one, pt_one]; dsimp only [t]; field_simp [hd.ne']; ring
      have hqx_lo : 4 ≤ AffineMap.lineMap (pt 6 1) p t 0 := by
        rw [lineMap_zero, pt_zero]; nlinarith
      have hqx_hi : AffineMap.lineMap (pt 6 1) p t 0 ≤ 6 := by
        rw [lineMap_zero, pt_zero]; nlinarith
      exact (sees_union_of_crossing convex_coreSet convex_pocketQ1 hg2C
        (mem_pocketQ1_iff.mpr ⟨hp1, hp2, hp3, hp4⟩) ht0
        (mem_coreSet_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩)
        (mem_pocketQ1_iff.mpr ⟨hqx_lo, hqx_hi, by linarith, by rw [topWallY_eq]; linarith⟩)).mono
        (union_subset t1_core_subset t1_Q1_subset)
    · rcases hpQ2 with ⟨hp1, hp2, hp3, hp4, hp5⟩
      by_cases h2 : 3 * (p 0 - 10) ≤ 4 * (p 1 - 4)
      · refine ⟨pt 6 1, by simp, ?_⟩
        have hd : 0 < p 0 - 6 := by linarith
        let t : ℝ := 4 / (p 0 - 6)
        have ht0 : 0 ≤ t := div_nonneg (by norm_num) hd.le
        have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
        have hqx : AffineMap.lineMap (pt 6 1) p t 0 = 10 := by
          rw [lineMap_zero, pt_zero]; dsimp only [t]; field_simp [hd.ne']; ring
        have hqy_lo : 4 ≤ AffineMap.lineMap (pt 6 1) p t 1 := by
          rw [lineMap_one, pt_one]; dsimp only [t]; rw [← sub_nonneg]
          have heq : (1 - 4 / (p 0 - 6)) * 1 + 4 / (p 0 - 6) * p 1 - 4 =
              (4 * (p 1 - 4) - 3 * (p 0 - 10)) / (p 0 - 6) := by field_simp [hd.ne']; ring
          rw [heq]; exact div_nonneg (by linarith) hd.le
        have hqy_hi : AffineMap.lineMap (pt 6 1) p t 1 ≤ 6 := by
          rw [lineMap_one, pt_one]; nlinarith
        exact (sees_union_of_crossing convex_coreSet convex_t1PocketQ2 hg2C
          ⟨hp1, hp2, hp3, hp4, hp5⟩ ht0
          (mem_coreSet_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩)
          ⟨by linarith, by linarith, hqy_lo, hqy_hi,
            by rw [table1RightWallY_eq]; linarith⟩).mono
          (union_subset t1_core_subset t1_Q2_subset)
      · refine ⟨pt 0 8, by simp, ?_⟩
        have h1 : p 0 - 10 ≤ 5 * (6 - p 1) := by linarith
        have hd : 0 < p 0 := by linarith
        let t : ℝ := 10 / p 0
        have ht0 : 0 ≤ t := div_nonneg (by norm_num) hd.le
        have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
        have hqx : AffineMap.lineMap (pt 0 8) p t 0 = 10 := by
          rw [lineMap_zero, pt_zero]; dsimp only [t]; field_simp [hd.ne']; ring
        have hqy_lo : 4 ≤ AffineMap.lineMap (pt 0 8) p t 1 := by
          rw [lineMap_one, pt_one]; nlinarith
        have hqy_hi : AffineMap.lineMap (pt 0 8) p t 1 ≤ 6 := by
          rw [lineMap_one, pt_one]; dsimp only [t]; rw [← sub_nonneg]
          have heq : 6 - ((1 - 10 / p 0) * 8 + 10 / p 0 * p 1) =
              (2 * (5 * (6 - p 1) - (p 0 - 10))) / p 0 := by field_simp [hd.ne']; ring
          rw [heq]; exact div_nonneg (by linarith) hd.le
        exact (sees_union_of_crossing convex_coreSet convex_t1PocketQ2 hg1C
          ⟨hp1, hp2, hp3, hp4, hp5⟩ ht0
          (mem_coreSet_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩)
          ⟨by linarith, by linarith, hqy_lo, hqy_hi,
            by rw [table1RightWallY_eq]; linarith⟩).mono
          (union_subset t1_core_subset t1_Q2_subset)
    · refine ⟨pt 6 1, by simp, ?_⟩
      rcases hpT3 with ⟨hp1, hp2, hp3, hp4⟩
      have hd1 : 0 < p 0 - 6 := by linarith
      have hd2 : 0 < p 1 - 1 := by linarith
      let t₁ : ℝ := 4 / (p 0 - 6)
      let t₂ : ℝ := 5 / (p 1 - 1)
      have ht₁0 : 0 ≤ t₁ := div_nonneg (by norm_num) hd1.le
      have hq₁x : AffineMap.lineMap (pt 6 1) p t₁ 0 = 10 := by
        rw [lineMap_zero, pt_zero]; dsimp only [t₁]; field_simp [hd1.ne']; ring
      have hq₁y_lo : 4 ≤ AffineMap.lineMap (pt 6 1) p t₁ 1 := by
        rw [lineMap_one, pt_one]; dsimp only [t₁]; rw [← sub_nonneg]
        have heq : (1 - 4 / (p 0 - 6)) * 1 + 4 / (p 0 - 6) * p 1 - 4 =
            (4 * (p 1 - 1) - 3 * (p 0 - 6)) / (p 0 - 6) := by field_simp [hd1.ne']; ring
        rw [heq]; exact div_nonneg (by linarith) hd1.le
      have hq₁y_hi : AffineMap.lineMap (pt 6 1) p t₁ 1 ≤ 6 := by
        rw [lineMap_one, pt_one]; dsimp only [t₁]; rw [← sub_nonneg]
        have heq : 6 - ((1 - 4 / (p 0 - 6)) * 1 + 4 / (p 0 - 6) * p 1) =
            (5 * (p 0 - 6) - 4 * (p 1 - 1)) / (p 0 - 6) := by field_simp [hd1.ne']; ring
        rw [heq]; exact div_nonneg (by linarith) hd1.le
      have hq₂y : AffineMap.lineMap (pt 6 1) p t₂ 1 = 6 := by
        rw [lineMap_one, pt_one]; dsimp only [t₂]; field_simp [hd2.ne']; ring
      have hq₂x_lo : 57 / 5 ≤ AffineMap.lineMap (pt 6 1) p t₂ 0 := by
        rw [lineMap_zero, pt_zero]; dsimp only [t₂]; rw [← sub_nonneg]
        have heq : (1 - 5 / (p 1 - 1)) * 6 + 5 / (p 1 - 1) * p 0 - 57 / 5 =
            ((25 * (p 0 - 6) - 27 * (p 1 - 1)) / 5) / (p 1 - 1) := by field_simp [hd2.ne']; ring
        rw [heq]; exact div_nonneg (by linarith) hd2.le
      have hq₂x_hi : AffineMap.lineMap (pt 6 1) p t₂ 0 ≤ 12 := by
        rw [lineMap_zero, pt_zero]
        have ht₂0 : 0 ≤ t₂ := div_nonneg (by norm_num) hd2.le
        have ht₂1 : t₂ ≤ 1 := (div_le_one hd2).mpr (by linarith)
        nlinarith
      exact (sees_union₃_of_crossings convex_coreSet convex_t1PocketQ2 convex_t1PocketT3
        hg2C ⟨hp1, hp2, hp3, hp4⟩ ht₁0
        (mem_coreSet_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩)
        ⟨by linarith, by linarith, hq₁y_lo, hq₁y_hi, by rw [table1RightWallY_eq]; linarith⟩
        ⟨by linarith, hq₂x_hi, by linarith, by linarith, by rw [table1RightWallY_eq]; linarith⟩
        ⟨hq₂x_lo, hq₂x_hi, by linarith, by linarith⟩).mono
        (union_subset (union_subset t1_core_subset t1_Q2_subset) t1_T3_subset)
    · refine ⟨pt 6 1, by simp, ?_⟩
      rw [mem_pocketQ3_iff] at hpQ3
      rcases hpQ3 with ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩
      have hd : 0 < 1 - p 1 := by linarith
      let t : ℝ := 1 / (1 - p 1)
      have ht0 : 0 ≤ t := div_nonneg (by norm_num) hd.le
      have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
      have hqy : AffineMap.lineMap (pt 6 1) p t 1 = 0 := by
        rw [lineMap_one, pt_one]; dsimp only [t]; field_simp [hd.ne']; ring
      have hqx_lo : 4 ≤ AffineMap.lineMap (pt 6 1) p t 0 := by
        rw [lineMap_zero, pt_zero]; nlinarith
      have hqx_hi : AffineMap.lineMap (pt 6 1) p t 0 ≤ 6 := by
        rw [lineMap_zero, pt_zero]; nlinarith
      exact (sees_union_of_crossing convex_coreSet convex_pocketQ3 hg2C
        (mem_pocketQ3_iff.mpr ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩) ht0
        (mem_coreSet_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩)
        (mem_pocketQ3_iff.mpr ⟨hqx_lo, hqx_hi, by linarith, by rw [bottomWallY_eq]; linarith,
          by rw [botPocketDiagY_eq]; linarith, by linarith⟩)).mono
        (union_subset t1_core_subset t1_Q3_subset)
    · refine ⟨pt 6 1, by simp, ?_⟩
      rw [mem_pocketT4_iff] at hpT4
      rcases hpT4 with ⟨hp1, hp2, hp3, hp4⟩
      have hp_neg : p 1 ≤ 0 := by linarith
      have hd1 : 0 < 1 - p 1 := by linarith
      let t₁ : ℝ := 1 / (1 - p 1)
      have ht₁0 : 0 ≤ t₁ := div_nonneg (by norm_num) hd1.le
      have ht₁1 : t₁ ≤ 1 := (div_le_one hd1).mpr (by linarith)
      have hq₁y : AffineMap.lineMap (pt 6 1) p t₁ 1 = 0 := by
        rw [lineMap_one, pt_one]; dsimp only [t₁]; field_simp [hd1.ne']; ring
      have hq₁x_lo : 4 ≤ AffineMap.lineMap (pt 6 1) p t₁ 0 := by
        rw [lineMap_zero, pt_zero]; nlinarith
      have hq₁x_hi : AffineMap.lineMap (pt 6 1) p t₁ 0 ≤ 6 := by
        rw [lineMap_zero, pt_zero]; nlinarith
      let fp : ℝ := 137 * p 0 + 33 * p 1 - 548
      have hfp : fp ≤ 0 := by dsimp only [fp]; linarith
      have hd2 : 0 < 307 - fp := by linarith
      let t₂ : ℝ := 307 / (307 - fp)
      have ht₂0 : 0 ≤ t₂ := div_nonneg (by norm_num) hd2.le
      have ht₂1 : t₂ ≤ 1 := (div_le_one hd2).mpr (by linarith)
      have hq₂_line : AffineMap.lineMap (pt 6 1) p t₂ 1 =
          (-137 / 33 : ℝ) * (AffineMap.lineMap (pt 6 1) p t₂ 0 - 4) := by
        rw [lineMap_zero, lineMap_one, pt_zero, pt_one]
        dsimp only [t₂, fp]
        have hd2' : 307 - (137 * p 0 + 33 * p 1 - 548) ≠ 0 := hd2.ne'
        field_simp [hd2']; ring
      have hq₂x_lo : 4 ≤ AffineMap.lineMap (pt 6 1) p t₂ 0 := by
        rw [lineMap_zero, pt_zero]; nlinarith
      have hq₂_above : AffineMap.lineMap (pt 6 1) p t₂ 0 - 57 / 10 ≤
          AffineMap.lineMap (pt 6 1) p t₂ 1 := by
        rw [lineMap_zero, lineMap_one, pt_zero, pt_one]
        nlinarith
      have hq₂x_hi : AffineMap.lineMap (pt 6 1) p t₂ 0 ≤ 433 / 100 := by linarith
      exact (sees_union₃_of_crossings convex_coreSet convex_pocketQ3 convex_pocketT4 hg2C
        (mem_pocketT4_iff.mpr ⟨hp1, hp2, hp3, hp4⟩) ht₁0
        (mem_coreSet_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩)
        (mem_pocketQ3_iff.mpr ⟨hq₁x_lo, hq₁x_hi, by linarith, by rw [bottomWallY_eq]; linarith,
          by rw [botPocketDiagY_eq]; linarith, by linarith⟩)
        (mem_pocketQ3_iff.mpr ⟨hq₂x_lo, by linarith, by linarith, by rw [bottomWallY_eq]; linarith,
          by rw [botPocketDiagY_eq]; linarith, by linarith⟩)
        (mem_pocketT4_iff.mpr ⟨hq₂x_lo, hq₂x_hi, hq₂_above, by linarith⟩)).mono
        (union_subset (union_subset t1_core_subset t1_Q3_subset) t1_T4_subset)

end Papers.arxiv_2212_01211
