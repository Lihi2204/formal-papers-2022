module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antal Joós, "Perfect packing of squares",
   arXiv:2212.04121, https://arxiv.org/abs/2212.04121. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Packing.RectanglePacking.Regions

import Mathlib.Tactic

/-!
# Axis-Parallel Boxes, Box Sets, and Splitting Primitives

Formalizes the axis-parallel boxes, finite box collections, Lemma 1 (`a(ℬ) ≤ w(ℬ) h(ℬ)`), and
geometric cutting operations used in Chalcraft's algorithms `b` and `c` from Antal Joós,
*Perfect packing of squares*.

## Main declarations

- `Box`, `Box.area`, `Box.semiPerim`, `Box.width`, `Box.height`, `Box.closedRegion`,
  `Box.openRegion`, `Box.squareAt`, `Box.disjoint_openRegion_iff`, `Box.width_mul_height_eq_area`
- `IsDisjointBoxSet`, `boxSetArea`, `boxSetHeight`, `boxSetWidth`,
  `lemma1_boxSetArea_le_width_mul_height`
- `Box.snugSquarePos`, `Box.remAfterSnug?`, `Box.splitAlongAxis`, `Box.splitPrefix`

## Source correspondence

- Section 3 (Notation): `Box`, `Box.area`, `Box.semiPerim`, `Box.width`, `Box.height`,
  `boxSetArea`, `boxSetHeight`, `boxSetWidth`.
- Section 4 (Chalcraft's Algorithm): geometric cutting primitives `Box.snugSquarePos`,
  `Box.remAfterSnug?`, `Box.splitAlongAxis`, `Box.splitPrefix`.
- Section 5, Lemma 1: `lemma1_boxSetArea_le_width_mul_height`.

## Formalization Notes

None.
-/

public section

open PaperLib

namespace Papers.arxiv_2212_04121

/-! ### Axis-parallel boxes and basic invariants -/

/-- An axis-parallel box `[x₀, x₀ + dx] × [y₀, y₀ + dy]` in `ℝ²` with positive side lengths. -/
@[ext]
structure Box where
  /-- Left x-coordinate `x₀` of the box. -/
  x₀ : ℝ
  /-- Bottom y-coordinate `y₀` of the box. -/
  y₀ : ℝ
  /-- Positive horizontal side length `dx`. -/
  dx : ℝ
  /-- Positive vertical side length `dy`. -/
  dy : ℝ
  /-- Positivity of the horizontal side length `dx`. -/
  dx_pos : 0 < dx
  /-- Positivity of the vertical side length `dy`. -/
  dy_pos : 0 < dy

noncomputable instance : DecidableEq Box := Classical.decEq _

namespace Box

/-- Area `dx * dy` of a box. -/
@[expose] def area (B : Box) : ℝ := B.dx * B.dy

theorem area_def (B : Box) : B.area = B.dx * B.dy := rfl

@[simp, grind =]
theorem area_eq (B : Box) : B.area = B.dx * B.dy := rfl

theorem area_pos (B : Box) : 0 < B.area :=
  mul_pos B.dx_pos B.dy_pos

/-- Semi-perimeter `dx + dy` of a box. -/
@[expose] def semiPerim (B : Box) : ℝ := B.dx + B.dy

theorem semiPerim_def (B : Box) : B.semiPerim = B.dx + B.dy := rfl

@[simp, grind =]
theorem semiPerim_eq (B : Box) : B.semiPerim = B.dx + B.dy := rfl

/-- Shorter side length `min dx dy` of a box. -/
@[expose] def width (B : Box) : ℝ := min B.dx B.dy

theorem width_def (B : Box) : B.width = min B.dx B.dy := rfl

@[simp, grind =]
theorem width_eq (B : Box) : B.width = min B.dx B.dy := rfl

theorem width_pos (B : Box) : 0 < B.width :=
  lt_min B.dx_pos B.dy_pos

theorem width_le_dx (B : Box) : B.width ≤ B.dx :=
  min_le_left _ _

theorem width_le_dy (B : Box) : B.width ≤ B.dy :=
  min_le_right _ _

/-- Longer side length `max dx dy` of a box. -/
@[expose] def height (B : Box) : ℝ := max B.dx B.dy

theorem height_def (B : Box) : B.height = max B.dx B.dy := rfl

@[simp, grind =]
theorem height_eq (B : Box) : B.height = max B.dx B.dy := rfl

theorem height_pos (B : Box) : 0 < B.height :=
  lt_max_of_lt_left B.dx_pos

theorem width_le_height (B : Box) : B.width ≤ B.height :=
  min_le_max

theorem dx_le_height (B : Box) : B.dx ≤ B.height :=
  le_max_left _ _

theorem dy_le_height (B : Box) : B.dy ≤ B.height :=
  le_max_right _ _

theorem width_mul_height_eq_area (B : Box) : B.width * B.height = B.area := by
  simp only [width_eq, height_eq, area_eq]
  exact min_mul_max B.dx B.dy

/-- Closed rectangular region `[x₀, x₀ + dx] × [y₀, y₀ + dy]` occupied by a box. -/
def closedRegion (B : Box) : Set (ℝ × ℝ) :=
  Set.Icc B.x₀ (B.x₀ + B.dx) ×ˢ Set.Icc B.y₀ (B.y₀ + B.dy)

theorem closedRegion_def (B : Box) :
    B.closedRegion = Set.Icc B.x₀ (B.x₀ + B.dx) ×ˢ Set.Icc B.y₀ (B.y₀ + B.dy) := by
  rw [closedRegion]

/-- Open interior `(x₀, x₀ + dx) × (y₀, y₀ + dy)` of a box. -/
def openRegion (B : Box) : Set (ℝ × ℝ) :=
  Set.Ioo B.x₀ (B.x₀ + B.dx) ×ˢ Set.Ioo B.y₀ (B.y₀ + B.dy)

theorem openRegion_def (B : Box) :
    B.openRegion = Set.Ioo B.x₀ (B.x₀ + B.dx) ×ˢ Set.Ioo B.y₀ (B.y₀ + B.dy) := by
  rw [openRegion]

theorem openRegion_subset_closedRegion (B : Box) : B.openRegion ⊆ B.closedRegion :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

theorem openRegion_nonempty (B : Box) : B.openRegion.Nonempty :=
  ⟨(B.x₀ + B.dx / 2, B.y₀ + B.dy / 2),
    ⟨by linarith [B.dx_pos], by linarith [B.dx_pos]⟩,
    ⟨by linarith [B.dy_pos], by linarith [B.dy_pos]⟩⟩

theorem disjoint_openRegion_iff (B₁ B₂ : Box) :
    Disjoint B₁.openRegion B₂.openRegion ↔
      B₁.x₀ + B₁.dx ≤ B₂.x₀ ∨ B₂.x₀ + B₂.dx ≤ B₁.x₀ ∨
        B₁.y₀ + B₁.dy ≤ B₂.y₀ ∨ B₂.y₀ + B₂.dy ≤ B₁.y₀ := by
  rw [openRegion_def, openRegion_def]
  constructor
  · intro hdisj
    by_contra hnot
    push Not at hnot
    obtain ⟨hx1, hx2, hy1, hy2⟩ := hnot
    have hx_lt : max B₁.x₀ B₂.x₀ < min (B₁.x₀ + B₁.dx) (B₂.x₀ + B₂.dx) :=
      max_lt (lt_min (by linarith [B₁.dx_pos]) hx2) (lt_min hx1 (by linarith [B₂.dx_pos]))
    have hy_lt : max B₁.y₀ B₂.y₀ < min (B₁.y₀ + B₁.dy) (B₂.y₀ + B₂.dy) :=
      max_lt (lt_min (by linarith [B₁.dy_pos]) hy2) (lt_min hy1 (by linarith [B₂.dy_pos]))
    obtain ⟨x, hx_mem⟩ := exists_between hx_lt
    obtain ⟨y, hy_mem⟩ := exists_between hy_lt
    have hmem₁ : (x, y) ∈ Set.Ioo B₁.x₀ (B₁.x₀ + B₁.dx) ×ˢ Set.Ioo B₁.y₀ (B₁.y₀ + B₁.dy) :=
      ⟨⟨lt_of_le_of_lt (le_max_left _ _) hx_mem.1, lt_of_lt_of_le hx_mem.2 (min_le_left _ _)⟩,
       ⟨lt_of_le_of_lt (le_max_left _ _) hy_mem.1, lt_of_lt_of_le hy_mem.2 (min_le_left _ _)⟩⟩
    have hmem₂ : (x, y) ∈ Set.Ioo B₂.x₀ (B₂.x₀ + B₂.dx) ×ˢ Set.Ioo B₂.y₀ (B₂.y₀ + B₂.dy) :=
      ⟨⟨lt_of_le_of_lt (le_max_right _ _) hx_mem.1, lt_of_lt_of_le hx_mem.2 (min_le_right _ _)⟩,
       ⟨lt_of_le_of_lt (le_max_right _ _) hy_mem.1, lt_of_lt_of_le hy_mem.2 (min_le_right _ _)⟩⟩
    exact Set.disjoint_left.mp hdisj hmem₁ hmem₂
  · intro hsep
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ⟨⟨hx3, hx4⟩, ⟨hy3, hy4⟩⟩
    rcases hsep with h | h | h | h <;> linarith

theorem closedRegion_subset_iff (B₁ B₂ : Box) :
    B₁.closedRegion ⊆ B₂.closedRegion ↔
      B₂.x₀ ≤ B₁.x₀ ∧ B₁.x₀ + B₁.dx ≤ B₂.x₀ + B₂.dx ∧
        B₂.y₀ ≤ B₁.y₀ ∧ B₁.y₀ + B₁.dy ≤ B₂.y₀ + B₂.dy := by
  rw [closedRegion_def, closedRegion_def]
  constructor
  · intro hsub
    have hlo := hsub (show (B₁.x₀, B₁.y₀) ∈
        Set.Icc B₁.x₀ (B₁.x₀ + B₁.dx) ×ˢ Set.Icc B₁.y₀ (B₁.y₀ + B₁.dy) from
      ⟨⟨le_rfl, by linarith [B₁.dx_pos]⟩, ⟨le_rfl, by linarith [B₁.dy_pos]⟩⟩)
    have hhi := hsub (show (B₁.x₀ + B₁.dx, B₁.y₀ + B₁.dy) ∈
        Set.Icc B₁.x₀ (B₁.x₀ + B₁.dx) ×ˢ Set.Icc B₁.y₀ (B₁.y₀ + B₁.dy) from
      ⟨⟨by linarith [B₁.dx_pos], le_rfl⟩, ⟨by linarith [B₁.dy_pos], le_rfl⟩⟩)
    exact ⟨hlo.1.1, hhi.1.2, hlo.2.1, hhi.2.2⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩ ⟨x, y⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨hx1.trans h1, h2.trans hx2⟩, ⟨hy1.trans h3, h4.trans hy2⟩⟩

/-- Square box `[x₀, x₀ + s] × [y₀, y₀ + s]` of side length `s > 0`. -/
@[expose] def squareAt (x₀ y₀ s : ℝ) (hs : 0 < s) : Box :=
  ⟨x₀, y₀, s, s, hs, hs⟩

@[simp]
theorem squareAt_x₀ (x₀ y₀ s : ℝ) (hs : 0 < s) : (squareAt x₀ y₀ s hs).x₀ = x₀ := rfl

@[simp]
theorem squareAt_y₀ (x₀ y₀ s : ℝ) (hs : 0 < s) : (squareAt x₀ y₀ s hs).y₀ = y₀ := rfl

@[simp]
theorem squareAt_dx (x₀ y₀ s : ℝ) (hs : 0 < s) : (squareAt x₀ y₀ s hs).dx = s := rfl

@[simp]
theorem squareAt_dy (x₀ y₀ s : ℝ) (hs : 0 < s) : (squareAt x₀ y₀ s hs).dy = s := rfl

theorem squareAt_width (x₀ y₀ s : ℝ) (hs : 0 < s) : (squareAt x₀ y₀ s hs).width = s :=
  min_self s

theorem squareAt_height (x₀ y₀ s : ℝ) (hs : 0 < s) : (squareAt x₀ y₀ s hs).height = s :=
  max_self s

@[simp]
theorem squareAt_area (x₀ y₀ s : ℝ) (hs : 0 < s) : (squareAt x₀ y₀ s hs).area = s * s := rfl

end Box

/-! ### Finite sets of interior-disjoint boxes and Lemma 1 -/

/-- A finite collection of boxes is interior-disjoint if distinct boxes in it have disjoint open
interiors. -/
def IsDisjointBoxSet (B : Finset Box) : Prop :=
  ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint b₁.openRegion b₂.openRegion

theorem isDisjointBoxSet_def (B : Finset Box) :
    IsDisjointBoxSet B =
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint b₁.openRegion b₂.openRegion) := by
  rw [IsDisjointBoxSet]

theorem isDisjointBoxSet_iff {B : Finset Box} :
    IsDisjointBoxSet B ↔
      ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint b₁.openRegion b₂.openRegion := by
  rw [isDisjointBoxSet_def]

/-- An interior-disjoint finite collection of boxes contained in `Ω` induces an axis-parallel
rectangle packing in `Ω`. -/
theorem IsDisjointBoxSet.isAxisParallelRectPackingInBox {ℬ : Finset Box} {Ω : Box}
    (hdisj : IsDisjointBoxSet ℬ) (hsub : ∀ b ∈ ℬ, b.closedRegion ⊆ Ω.closedRegion) :
    EuclideanGeometry.IsAxisParallelRectPackingInBox
      (fun b : ℬ ↦ b.1.dx) (fun b : ℬ ↦ b.1.dy) Ω.x₀ Ω.y₀ Ω.dx Ω.dy
      (fun b : ℬ ↦ b.1.x₀) (fun b : ℬ ↦ b.1.y₀) := by
  rw [EuclideanGeometry.isAxisParallelRectPackingInBox_iff_Icc_disjoint_Ioo
    (le_of_lt Ω.dx_pos) (le_of_lt Ω.dy_pos)]
  refine ⟨fun b _ ↦ ?_, fun b₁ b₂ hne _ _ ↦ ?_⟩
  · simpa only [Box.closedRegion_def] using hsub b.1 b.2
  · have hne' : b₁.1 ≠ b₂.1 := fun h ↦ hne (Subtype.ext h)
    simpa only [Box.openRegion_def] using hdisj b₁.1 b₁.2 b₂.1 b₂.2 hne'

/-- Total area `a(ℬ) = ∑ b ∈ ℬ, b.area` of a finite set of boxes. -/
noncomputable def boxSetArea (B : Finset Box) : ℝ :=
  ∑ b ∈ B, b.area

theorem boxSetArea_def (B : Finset Box) : boxSetArea B = ∑ b ∈ B, b.area := by
  rw [boxSetArea]

@[simp]
theorem boxSetArea_empty : boxSetArea ∅ = 0 :=
  Finset.sum_empty

theorem boxSetArea_nonneg (B : Finset Box) : 0 ≤ boxSetArea B :=
  Finset.sum_nonneg fun b _ ↦ le_of_lt b.area_pos

theorem boxSetArea_union_disjoint {B₁ B₂ : Finset Box} (h : Disjoint B₁ B₂) :
    boxSetArea (B₁ ∪ B₂) = boxSetArea B₁ + boxSetArea B₂ :=
  Finset.sum_union h

theorem boxSetArea_insert {b : Box} {B : Finset Box} (hb : b ∉ B) :
    boxSetArea (insert b B) = b.area + boxSetArea B :=
  Finset.sum_insert hb

theorem boxSetArea_erase {b : Box} {B : Finset Box} (hb : b ∈ B) :
    boxSetArea (B.erase b) + b.area = boxSetArea B :=
  Finset.sum_erase_add B Box.area hb

/-- Total height `h(ℬ) = ∑ b ∈ ℬ, b.height` of a finite set of boxes. -/
noncomputable def boxSetHeight (B : Finset Box) : ℝ :=
  ∑ b ∈ B, b.height

theorem boxSetHeight_def (B : Finset Box) : boxSetHeight B = ∑ b ∈ B, b.height := by
  rw [boxSetHeight]

@[simp]
theorem boxSetHeight_empty : boxSetHeight ∅ = 0 :=
  Finset.sum_empty

theorem boxSetHeight_nonneg (B : Finset Box) : 0 ≤ boxSetHeight B :=
  Finset.sum_nonneg fun b _ ↦ le_of_lt b.height_pos

theorem boxSetHeight_union_disjoint {B₁ B₂ : Finset Box} (h : Disjoint B₁ B₂) :
    boxSetHeight (B₁ ∪ B₂) = boxSetHeight B₁ + boxSetHeight B₂ :=
  Finset.sum_union h

theorem boxSetHeight_insert {b : Box} {B : Finset Box} (hb : b ∉ B) :
    boxSetHeight (insert b B) = b.height + boxSetHeight B :=
  Finset.sum_insert hb

theorem boxSetHeight_erase {b : Box} {B : Finset Box} (hb : b ∈ B) :
    boxSetHeight (B.erase b) + b.height = boxSetHeight B :=
  Finset.sum_erase_add B Box.height hb

/-- Maximum width `w(ℬ) = max_{b ∈ ℬ} b.width` of a finite set of boxes, with `w(∅) = 0`. -/
noncomputable def boxSetWidth (B : Finset Box) : ℝ :=
  B.fold max 0 Box.width

theorem boxSetWidth_def (B : Finset Box) : boxSetWidth B = B.fold max 0 Box.width := by
  rw [boxSetWidth]

@[simp]
theorem boxSetWidth_empty : boxSetWidth ∅ = 0 :=
  Finset.fold_empty

theorem boxSetWidth_nonneg (B : Finset Box) : 0 ≤ boxSetWidth B := by
  classical
  induction B using Finset.induction with
  | empty => simp
  | @insert b B hb ih =>
    simp only [boxSetWidth_def, Finset.fold_insert hb]
    exact le_max_of_le_right ih

theorem width_le_boxSetWidth {b : Box} {B : Finset Box} (hb : b ∈ B) :
    b.width ≤ boxSetWidth B := by
  classical
  induction B using Finset.induction with
  | empty => exact absurd hb (Finset.notMem_empty _)
  | @insert a B ha ih =>
    simp only [boxSetWidth_def, Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hb')

theorem boxSetWidth_le {B : Finset Box} {r : ℝ} (hr : 0 ≤ r)
    (hB : ∀ b ∈ B, b.width ≤ r) : boxSetWidth B ≤ r := by
  classical
  induction B using Finset.induction with
  | empty => simpa using hr
  | @insert a B ha ih =>
    simp only [boxSetWidth_def, Finset.fold_insert ha]
    exact max_le (hB a (Finset.mem_insert_self _ _))
      (ih fun b hb ↦ hB b (Finset.mem_insert_of_mem hb))

theorem boxSetWidth_insert (b : Box) (B : Finset Box) :
    boxSetWidth (insert b B) = max b.width (boxSetWidth B) := by
  by_cases hb : b ∈ B
  · rw [Finset.insert_eq_of_mem hb, max_eq_right (width_le_boxSetWidth hb)]
  · simp only [boxSetWidth_def]
    rw [Finset.fold_insert hb]

theorem boxSetWidth_union (B₁ B₂ : Finset Box) :
    boxSetWidth (B₁ ∪ B₂) = max (boxSetWidth B₁) (boxSetWidth B₂) := by
  apply le_antisymm
  · refine boxSetWidth_le (le_max_of_le_left (boxSetWidth_nonneg B₁)) fun b hb ↦ ?_
    rcases Finset.mem_union.mp hb with hb₁ | hb₂
    · exact le_max_of_le_left (width_le_boxSetWidth hb₁)
    · exact le_max_of_le_right (width_le_boxSetWidth hb₂)
  · exact max_le
      (boxSetWidth_le (boxSetWidth_nonneg _) fun b hb ↦
        width_le_boxSetWidth (Finset.mem_union_left B₂ hb))
      (boxSetWidth_le (boxSetWidth_nonneg _) fun b hb ↦
        width_le_boxSetWidth (Finset.mem_union_right B₁ hb))

/-- **Lemma 1 of Joós**: For every finite set of boxes `ℬ`, `a(ℬ) ≤ w(ℬ) * h(ℬ)`. -/
theorem lemma1_boxSetArea_le_width_mul_height (B : Finset Box) :
    boxSetArea B ≤ boxSetWidth B * boxSetHeight B := by
  calc
    boxSetArea B = ∑ b ∈ B, b.width * b.height := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact b.width_mul_height_eq_area.symm
    _ ≤ ∑ b ∈ B, boxSetWidth B * b.height := by
      refine Finset.sum_le_sum fun b hb ↦ ?_
      exact mul_le_mul_of_nonneg_right (width_le_boxSetWidth hb) (le_of_lt b.height_pos)
    _ = boxSetWidth B * boxSetHeight B := by
      rw [boxSetHeight_def, Finset.mul_sum]

/-! ### Geometric cutting primitives for Algorithms `b` and `c` -/

namespace Box

/-- Lower-left corner `(B.x₀, B.y₀)` for placing the snug square of side `B.width` at one end
of `B`. -/
@[expose] def snugSquarePos (B : Box) : ℝ × ℝ :=
  (B.x₀, B.y₀)

theorem snugSquarePos_def (B : Box) : B.snugSquarePos = (B.x₀, B.y₀) := rfl

/-- The snug square of side `B.width` placed at `B.snugSquarePos`. -/
@[expose] def snugSquare (B : Box) : Box :=
  squareAt B.snugSquarePos.1 B.snugSquarePos.2 B.width B.width_pos

theorem snugSquare_closedRegion (B : Box) :
    B.snugSquare.closedRegion =
      Set.Icc B.x₀ (B.x₀ + B.width) ×ˢ Set.Icc B.y₀ (B.y₀ + B.width) := by
  rw [closedRegion_def]; rfl

theorem snugSquare_openRegion (B : Box) :
    B.snugSquare.openRegion =
      Set.Ioo B.x₀ (B.x₀ + B.width) ×ˢ Set.Ioo B.y₀ (B.y₀ + B.width) := by
  rw [openRegion_def]; rfl

theorem snugSquare_closedRegion_subset (B : Box) :
    B.snugSquare.closedRegion ⊆ B.closedRegion := by
  rw [closedRegion_subset_iff]
  refine ⟨le_rfl, ?_, le_rfl, ?_⟩
  · simp [snugSquare, snugSquarePos]
  · simp [snugSquare, snugSquarePos]

/-- Remaining sub-box after placing the snug square of side `B.width` at `(B.x₀, B.y₀)`, or
`none` when `B` is already a square (`B.dx = B.dy`). -/
noncomputable def remAfterSnug? (B : Box) : Option Box :=
  if hxy : B.dx < B.dy then
    some ⟨B.x₀, B.y₀ + B.dx, B.dx, B.dy - B.dx, B.dx_pos, sub_pos.mpr hxy⟩
  else if hyx : B.dy < B.dx then
    some ⟨B.x₀ + B.dy, B.y₀, B.dx - B.dy, B.dy, sub_pos.mpr hyx, B.dy_pos⟩
  else
    none

theorem remAfterSnug?_eq_none_iff (B : Box) :
    B.remAfterSnug? = none ↔ B.dx = B.dy := by
  simp only [remAfterSnug?]
  split_ifs with h1 h2
  · exact ⟨fun h ↦ by simp at h, fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ by simp at h, fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ le_antisymm (not_lt.mp h2) (not_lt.mp h1), fun _ ↦ rfl⟩

theorem remAfterSnug?_eq_some_iff_lt (B : Box) :
    B.remAfterSnug?.isSome ↔ B.width < B.height := by
  by_cases h : B.dx = B.dy
  · have hnone : B.remAfterSnug? = none := (remAfterSnug?_eq_none_iff B).mpr h
    simp [hnone, width_eq, height_eq, h]
  · have hlt : B.width < B.height := by
      rw [width_eq, height_eq, min_lt_max]
      exact h
    have hs : B.remAfterSnug? ≠ none := by
      intro hnone
      exact h ((remAfterSnug?_eq_none_iff B).mp hnone)
    cases hopt : B.remAfterSnug? with
    | none => exact absurd hopt hs
    | some _ => exact iff_of_true rfl hlt

theorem remAfterSnug?_closedRegion_subset {B R : Box}
    (hR : B.remAfterSnug? = some R) : R.closedRegion ⊆ B.closedRegion := by
  simp only [remAfterSnug?] at hR
  split_ifs at hR with h1 h2
  · obtain rfl := Option.some.inj hR
    rw [closedRegion_subset_iff]
    exact ⟨le_rfl, le_rfl, by linarith [B.dx_pos], by ring_nf; rfl⟩
  · obtain rfl := Option.some.inj hR
    rw [closedRegion_subset_iff]
    exact ⟨by linarith [B.dy_pos], by ring_nf; rfl, le_rfl, le_rfl⟩

theorem remAfterSnug?_disjoint_snugSquare {B R : Box}
    (hR : B.remAfterSnug? = some R) :
    Disjoint B.snugSquare.openRegion R.openRegion := by
  simp only [remAfterSnug?] at hR
  rw [disjoint_openRegion_iff]
  split_ifs at hR with h1 h2
  · obtain rfl := Option.some.inj hR
    refine Or.inr (Or.inr (Or.inl ?_))
    simp [snugSquare, snugSquarePos, width_eq, min_eq_left h1.le]
  · obtain rfl := Option.some.inj hR
    refine Or.inl ?_
    simp [snugSquare, snugSquarePos, width_eq, min_eq_right h2.le]

theorem remAfterSnug?_dims {B R : Box} (hR : B.remAfterSnug? = some R) :
    (R.dx = B.width ∧ R.dy = B.height - B.width) ∨
      (R.dy = B.width ∧ R.dx = B.height - B.width) := by
  simp only [remAfterSnug?] at hR
  split_ifs at hR with h1 h2
  · obtain rfl := Option.some.inj hR
    exact Or.inl ⟨by simp [width_eq, min_eq_left h1.le],
      by simp [height_eq, width_eq, max_eq_right h1.le, min_eq_left h1.le]⟩
  · obtain rfl := Option.some.inj hR
    exact Or.inr ⟨by simp [width_eq, min_eq_right h2.le],
      by simp [height_eq, width_eq, max_eq_left h2.le, min_eq_right h2.le]⟩

theorem remAfterSnug?_width_le {B R : Box} (hR : B.remAfterSnug? = some R) :
    R.width ≤ B.width := by
  rcases remAfterSnug?_dims hR with ⟨hx, _⟩ | ⟨hy, _⟩
  · exact R.width_le_dx.trans hx.le
  · exact R.width_le_dy.trans hy.le

theorem remAfterSnug?_area_add {B R : Box} (hR : B.remAfterSnug? = some R) :
    R.area + B.width ^ 2 = B.area := by
  rcases remAfterSnug?_dims hR with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · rw [area_eq, hx, hy, ← B.width_mul_height_eq_area]; ring
  · rw [area_eq, hx, hy, ← B.width_mul_height_eq_area]; ring

theorem remAfterSnug?_height_eq_of_le {B R : Box} (hR : B.remAfterSnug? = some R)
    (hle : B.width ≤ B.height - B.width) :
    R.height = B.height - B.width := by
  rcases remAfterSnug?_dims hR with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · rw [height_eq, hx, hy, max_eq_right hle]
  · rw [height_eq, hx, hy, max_eq_left hle]

/-- Splits `B` along the x-axis (when `horiz = true`) or the y-axis (when `horiz = false`) at
offset `s`, yielding `(C, D)` with `C` taking the prefix of length `s` and `D` taking the
remainder. -/
def splitAlongAxis (B : Box) (horiz : Bool) (s : ℝ) (hs : 0 < s)
    (hsl : s < if horiz then B.dx else B.dy) : Box × Box :=
  if hh : horiz then
    let hsl' : s < B.dx := by simpa [hh] using hsl
    (⟨B.x₀, B.y₀, s, B.dy, hs, B.dy_pos⟩,
     ⟨B.x₀ + s, B.y₀, B.dx - s, B.dy, sub_pos.mpr hsl', B.dy_pos⟩)
  else
    let hsl' : s < B.dy := by simpa [hh] using hsl
    (⟨B.x₀, B.y₀, B.dx, s, B.dx_pos, hs⟩,
     ⟨B.x₀, B.y₀ + s, B.dx, B.dy - s, B.dx_pos, sub_pos.mpr hsl'⟩)

theorem splitAlongAxis_fst_closedRegion_subset (B : Box) (horiz : Bool) (s : ℝ)
    (hs : 0 < s) (hsl : s < if horiz then B.dx else B.dy) :
    (B.splitAlongAxis horiz s hs hsl).1.closedRegion ⊆ B.closedRegion := by
  rw [closedRegion_subset_iff]
  cases horiz
  · simp only [splitAlongAxis, Bool.false_eq_true, ↓reduceDIte]
    have hsl' : s < B.dy := by simpa using hsl
    exact ⟨le_rfl, le_rfl, le_rfl, by linarith⟩
  · simp only [splitAlongAxis, ↓reduceDIte]
    have hsl' : s < B.dx := by simpa using hsl
    exact ⟨le_rfl, by linarith, le_rfl, le_rfl⟩

theorem splitAlongAxis_snd_closedRegion_subset (B : Box) (horiz : Bool) (s : ℝ)
    (hs : 0 < s) (hsl : s < if horiz then B.dx else B.dy) :
    (B.splitAlongAxis horiz s hs hsl).2.closedRegion ⊆ B.closedRegion := by
  rw [closedRegion_subset_iff]
  cases horiz
  · simp only [splitAlongAxis, Bool.false_eq_true, ↓reduceDIte]
    exact ⟨le_rfl, le_rfl, by linarith, by ring_nf; rfl⟩
  · simp only [splitAlongAxis, ↓reduceDIte]
    exact ⟨by linarith, by ring_nf; rfl, le_rfl, le_rfl⟩

theorem splitAlongAxis_disjoint (B : Box) (horiz : Bool) (s : ℝ)
    (hs : 0 < s) (hsl : s < if horiz then B.dx else B.dy) :
    Disjoint (B.splitAlongAxis horiz s hs hsl).1.openRegion
      (B.splitAlongAxis horiz s hs hsl).2.openRegion := by
  rw [disjoint_openRegion_iff]
  cases horiz
  · simp only [splitAlongAxis, Bool.false_eq_true, ↓reduceDIte]
    exact Or.inr (Or.inr (Or.inl le_rfl))
  · simp only [splitAlongAxis, ↓reduceDIte]
    exact Or.inl le_rfl

theorem splitAlongAxis_area_add (B : Box) (horiz : Bool) (s : ℝ)
    (hs : 0 < s) (hsl : s < if horiz then B.dx else B.dy) :
    (B.splitAlongAxis horiz s hs hsl).1.area +
      (B.splitAlongAxis horiz s hs hsl).2.area = B.area := by
  cases horiz <;> simp [splitAlongAxis] <;> ring

@[simp]
theorem splitAlongAxis_true_fst_dx (B : Box) (s : ℝ) (hs : 0 < s) (hsl : s < B.dx) :
    (B.splitAlongAxis true s hs hsl).1.dx = s := by
  simp [splitAlongAxis]

@[simp]
theorem splitAlongAxis_true_fst_dy (B : Box) (s : ℝ) (hs : 0 < s) (hsl : s < B.dx) :
    (B.splitAlongAxis true s hs hsl).1.dy = B.dy := by
  simp [splitAlongAxis]

@[simp]
theorem splitAlongAxis_true_snd_dx (B : Box) (s : ℝ) (hs : 0 < s) (hsl : s < B.dx) :
    (B.splitAlongAxis true s hs hsl).2.dx = B.dx - s := by
  simp [splitAlongAxis]

@[simp]
theorem splitAlongAxis_true_snd_dy (B : Box) (s : ℝ) (hs : 0 < s) (hsl : s < B.dx) :
    (B.splitAlongAxis true s hs hsl).2.dy = B.dy := by
  simp [splitAlongAxis]

@[simp]
theorem splitAlongAxis_false_fst_dx (B : Box) (s : ℝ) (hs : 0 < s) (hsl : s < B.dy) :
    (B.splitAlongAxis false s hs hsl).1.dx = B.dx := by
  simp [splitAlongAxis]

@[simp]
theorem splitAlongAxis_false_fst_dy (B : Box) (s : ℝ) (hs : 0 < s) (hsl : s < B.dy) :
    (B.splitAlongAxis false s hs hsl).1.dy = s := by
  simp [splitAlongAxis]

@[simp]
theorem splitAlongAxis_false_snd_dx (B : Box) (s : ℝ) (hs : 0 < s) (hsl : s < B.dy) :
    (B.splitAlongAxis false s hs hsl).2.dx = B.dx := by
  simp [splitAlongAxis]

@[simp]
theorem splitAlongAxis_false_snd_dy (B : Box) (s : ℝ) (hs : 0 < s) (hsl : s < B.dy) :
    (B.splitAlongAxis false s hs hsl).2.dy = B.dy - s := by
  simp [splitAlongAxis]

/-- Splits `B` along its longer side at prefix length `s < B.height` (with `s ≤ B.width`). -/
noncomputable def splitPrefix (B : Box) (s : ℝ) (hs : 0 < s) (_hsw : s ≤ B.width)
    (hs_lt : s < B.height) : Box × Box :=
  B.splitAlongAxis (decide (B.dy ≤ B.dx)) s hs (by
    by_cases h : B.dy ≤ B.dx
    · simpa [h, height_eq, max_eq_left h] using hs_lt
    · have h' : B.dx < B.dy := lt_of_not_ge h
      simpa [h, height_eq, max_eq_right h'.le] using hs_lt)

theorem splitPrefix_fst_closedRegion_subset (B : Box) (s : ℝ) (hs : 0 < s)
    (hsw : s ≤ B.width) (hs_lt : s < B.height) :
    (B.splitPrefix s hs hsw hs_lt).1.closedRegion ⊆ B.closedRegion :=
  splitAlongAxis_fst_closedRegion_subset B _ s hs _

theorem splitPrefix_snd_closedRegion_subset (B : Box) (s : ℝ) (hs : 0 < s)
    (hsw : s ≤ B.width) (hs_lt : s < B.height) :
    (B.splitPrefix s hs hsw hs_lt).2.closedRegion ⊆ B.closedRegion :=
  splitAlongAxis_snd_closedRegion_subset B _ s hs _

theorem splitPrefix_disjoint (B : Box) (s : ℝ) (hs : 0 < s)
    (hsw : s ≤ B.width) (hs_lt : s < B.height) :
    Disjoint (B.splitPrefix s hs hsw hs_lt).1.openRegion
      (B.splitPrefix s hs hsw hs_lt).2.openRegion :=
  splitAlongAxis_disjoint B _ s hs _

theorem splitPrefix_fst_width (B : Box) (s : ℝ) (hs : 0 < s)
    (hsw : s ≤ B.width) (hs_lt : s < B.height) :
    (B.splitPrefix s hs hsw hs_lt).1.width = s := by
  unfold splitPrefix
  by_cases h : B.dy ≤ B.dx
  · have hsy : s ≤ B.dy := hsw.trans B.width_le_dy
    simp only [decide_eq_true_eq, h, ↓reduceDIte, splitAlongAxis, width_eq]
    exact min_eq_left hsy
  · have hsx : s ≤ B.dx := hsw.trans B.width_le_dx
    simp only [decide_eq_true_eq, h, ↓reduceDIte, splitAlongAxis, width_eq]
    exact min_eq_right hsx

theorem splitPrefix_fst_height (B : Box) (s : ℝ) (hs : 0 < s)
    (hsw : s ≤ B.width) (hs_lt : s < B.height) :
    (B.splitPrefix s hs hsw hs_lt).1.height = B.width := by
  unfold splitPrefix
  by_cases h : B.dy ≤ B.dx
  · have hsy : s ≤ B.dy := hsw.trans B.width_le_dy
    simp only [decide_eq_true_eq, h, ↓reduceDIte, splitAlongAxis, height_eq, width_eq]
    rw [max_eq_right hsy, min_eq_right h]
  · have h' : B.dx < B.dy := lt_of_not_ge h
    have hsx : s ≤ B.dx := hsw.trans B.width_le_dx
    simp only [decide_eq_true_eq, h, ↓reduceDIte, splitAlongAxis, height_eq, width_eq]
    rw [max_eq_left hsx, min_eq_left h'.le]

theorem splitPrefix_snd_width (B : Box) (s : ℝ) (hs : 0 < s)
    (hsw : s ≤ B.width) (hs_lt : s < B.height) :
    (B.splitPrefix s hs hsw hs_lt).2.width = min B.width (B.height - s) := by
  unfold splitPrefix
  by_cases h : B.dy ≤ B.dx
  · simp only [decide_eq_true_eq, h, ↓reduceDIte, splitAlongAxis, width_eq, height_eq]
    rw [max_eq_left h, min_eq_right h, min_comm]
  · have h' : B.dx < B.dy := lt_of_not_ge h
    simp only [decide_eq_true_eq, h, ↓reduceDIte, splitAlongAxis, width_eq, height_eq]
    rw [max_eq_right h'.le, min_eq_left h'.le]

theorem splitPrefix_snd_height (B : Box) (s : ℝ) (hs : 0 < s)
    (hsw : s ≤ B.width) (hs_lt : s < B.height) :
    (B.splitPrefix s hs hsw hs_lt).2.height = max B.width (B.height - s) := by
  unfold splitPrefix
  by_cases h : B.dy ≤ B.dx
  · simp only [decide_eq_true_eq, h, ↓reduceDIte, splitAlongAxis, width_eq, height_eq]
    rw [max_eq_left h, min_eq_right h, max_comm]
  · have h' : B.dx < B.dy := lt_of_not_ge h
    simp only [decide_eq_true_eq, h, ↓reduceDIte, splitAlongAxis, width_eq, height_eq]
    rw [max_eq_right h'.le, min_eq_left h'.le]

theorem splitPrefix_snd_height_le (B : Box) (s : ℝ) (hs : 0 < s)
    (hsw : s ≤ B.width) (hs_lt : s < B.height) :
    (B.splitPrefix s hs hsw hs_lt).2.height ≤ B.height := by
  rw [splitPrefix_snd_height]
  exact max_le B.width_le_height (by linarith)

theorem splitPrefix_area_add (B : Box) (s : ℝ) (hs : 0 < s)
    (hsw : s ≤ B.width) (hs_lt : s < B.height) :
    (B.splitPrefix s hs hsw hs_lt).1.area + (B.splitPrefix s hs hsw hs_lt).2.area = B.area :=
  splitAlongAxis_area_add B _ s hs _

end Box

end Papers.arxiv_2212_04121
