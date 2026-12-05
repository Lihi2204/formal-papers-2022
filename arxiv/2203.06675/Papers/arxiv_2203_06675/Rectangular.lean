module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Miller, Mitchel O'Connor, Nathan
   Shank, "Clumsy Packing of Polyominoes in Finite Space", arXiv:2203.06675,
   https://arxiv.org/abs/2203.06675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06675.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clumsy Packing of Rectangular Polyominoes

This module formalizes Section 3.1 (*Rectangular Polyominoes*) and the verified rectangular bounds
from Section 4.1 (*Open Conjectures and Questions*) of Emma Miller, Mitchel O'Connor, and Nathan
Shank, *"Clumsy Packing of Polyominoes in Finite Space"* (`arXiv:2203.06675`).

## Main declarations

- **Rectangular and straight polyominoes and anchors**:
  `Papers.arxiv_2203_06675.rectPoly`, `Papers.arxiv_2203_06675.rectAnchor`,
  `Papers.arxiv_2203_06675.straightVert`, `Papers.arxiv_2203_06675.straightHoriz`,
  `Papers.arxiv_2203_06675.straightVertAnchor`,
  `Papers.arxiv_2203_06675.straightHorizAnchor`, with connectedness, cardinality, shift, and
  rotation equivalence lemmas.
- **Trivial $1 \times 1$ and straight polyominoes**:
  `Papers.arxiv_2203_06675.cpFixed_rectPoly_one_one`,
  `Papers.arxiv_2203_06675.cpFree_rectPoly_one_one`,
  `Papers.arxiv_2203_06675.cpFixed_straightVert`,
  `Papers.arxiv_2203_06675.cpFixed_straightHoriz`,
  `Papers.arxiv_2203_06675.cpFree_straightVert`,
  `Papers.arxiv_2203_06675.cpFree_straightHoriz`, and
  `Papers.arxiv_2203_06675.straight_polyominoes_cp`.
- **General fixed rectangular polyominoes ($a, b \ge 2$)**:
  `Papers.arxiv_2203_06675.rectFixedPacking` and `Papers.arxiv_2203_06675.cpFixed_rectPoly`,
  proving
  $cp^{fix}(R_{a,b}) = \lceil (ab - a + 1)/(2a - 1)\rceil \lceil (ab - b + 1)/(2b - 1)\rceil$.
- **Free rectangular bounds**:
  `Papers.arxiv_2203_06675.cpFixed_rectPoly_three_six`,
  `Papers.arxiv_2203_06675.cpFree_rectPoly_three_six_le`,
  `Papers.arxiv_2203_06675.cpFixed_rectPoly_three_nine`, and
  `Papers.arxiv_2203_06675.cpFree_rectPoly_three_nine_le` (including an explicit $9$-piece free
  packing of $R_{3,9}$ on the $27 \times 27$ board leaving $7 \times 8$ corner regions empty).

## Source correspondence

- `PolyPaperMarch2022.tex`:
  - Section 3.1 (`def:rectangular polyomino`, `def:anchor`, `def:straight vertical polyomino`,
    `def:straight horizontal polyomino`, line 176 $R_{1,1}$ remark, `thm:straight polyominoes`,
    `thm:fixed rectangular where a,b geq 2`)
  - Section 4.1 (`ques:free rectangular polyominoes`: verified upper bounds for $R_{3,6}$ and
    $R_{3,9}$).

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2203_06675

open Combinatorics.Grid

/-! ### Rectangular polyominoes, straight polyominoes, and anchors -/

section RectangularDefinitions

/-- The $a \times b$ rectangular polyomino
$R_{a,b} = \{C_{i,j} : 1 \le i \le a,\ 1 \le j \le b\}$. -/
def rectPoly (a b : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc 1 (a : ℤ) ×ˢ Finset.Icc 1 (b : ℤ)

/-- Definitional unfolding of `rectPoly`. -/
lemma rectPoly_def (a b : ℕ) :
    rectPoly a b = Finset.Icc 1 (a : ℤ) ×ˢ Finset.Icc 1 (b : ℤ) := rfl

/-- Membership characterization for `rectPoly`. -/
@[simp, grind =] lemma mem_rectPoly {a b : ℕ} {v : ℤ × ℤ} :
    v ∈ rectPoly a b ↔ 1 ≤ v.1 ∧ v.1 ≤ (a : ℤ) ∧ 1 ≤ v.2 ∧ v.2 ≤ (b : ℤ) := by
  simp only [rectPoly_def, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- The cardinality of `rectPoly a b` is $a b$. -/
@[simp, grind =] lemma card_rectPoly (a b : ℕ) : (rectPoly a b).card = a * b := by
  rw [rectPoly_def, Finset.card_product]
  have ha : (Finset.Icc (1 : ℤ) a).card = a := by rw [Int.card_Icc]; omega
  have hb : (Finset.Icc (1 : ℤ) b).card = b := by rw [Int.card_Icc]; omega
  rw [ha, hb]

/-- `rectPoly a b` is nonempty iff $1 \le a$ and $1 \le b$. -/
lemma rectPoly_nonempty_iff {a b : ℕ} : (rectPoly a b).Nonempty ↔ 1 ≤ a ∧ 1 ≤ b := by
  constructor
  · rintro ⟨v, hv⟩
    rw [mem_rectPoly] at hv
    omega
  · rintro ⟨ha, hb⟩
    exact ⟨(1, 1), mem_rectPoly.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩⟩

/-- `rectPoly a b` is nonempty whenever $1 \le a$ and $1 \le b$. -/
lemma rectPoly_nonempty {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : (rectPoly a b).Nonempty :=
  rectPoly_nonempty_iff.mpr ⟨ha, hb⟩

/-- The square $n \times n$ rectangular polyomino equals `squareBoardFinset n`. -/
lemma rectPoly_diag (n : ℕ) : rectPoly n n = squareBoardFinset n := rfl

/-- The $1 \times 1$ rectangular polyomino consists solely of the cell $(1, 1)$. -/
lemma rectPoly_one_one : rectPoly 1 1 = {(1, 1)} := by
  ext v
  simp only [mem_rectPoly, Nat.cast_one, Finset.mem_singleton, Prod.ext_iff]
  omega

/-- For $1 \le a$ and $1 \le b$, `rectPoly a b` fits inside `squareBoardFinset (a * b)`. -/
lemma rectPoly_subset_squareBoardFinset {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    rectPoly a b ⊆ squareBoardFinset (a * b) := by
  intro v hv
  rw [mem_rectPoly] at hv
  rw [mem_squareBoardFinset]
  have ha_le : (a : ℤ) ≤ (a * b : ℕ) := by
    exact_mod_cast Nat.le_mul_of_pos_right a hb
  have hb_le : (b : ℤ) ≤ (a * b : ℕ) := by
    exact_mod_cast Nat.le_mul_of_pos_left b ha
  omega

/-- For $1 \le a$ and $1 \le b$, `rectPoly a b` fits on `squareBoardFinset (rectPoly a b).card`. -/
lemma rectPoly_subset_squareBoardFinset_card {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    rectPoly a b ⊆ squareBoardFinset (rectPoly a b).card := by
  rw [card_rectPoly]
  exact rectPoly_subset_squareBoardFinset ha hb

private lemma rectPoly_reachable_row_one {a b : ℕ} (hb : 1 ≤ b) :
    ∀ (k : ℕ) (hk : k < a),
      (polyominoGraph (rectPoly a b)).Reachable
        ⟨(1, 1), mem_rectPoly.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩⟩
        ⟨((k : ℤ) + 1, 1), mem_rectPoly.mpr ⟨by omega, by omega, le_rfl, by omega⟩⟩ := by
  intro k
  induction k with
  | zero => exact fun _ ↦ .refl _
  | succ k ih =>
    intro hk
    have hadj : (polyominoGraph (rectPoly a b)).Adj
        ⟨((k : ℤ) + 1, 1), mem_rectPoly.mpr ⟨by omega, by omega, le_rfl, by omega⟩⟩
        ⟨((k + 1 : ℕ) + 1, 1), mem_rectPoly.mpr ⟨by omega, by omega, le_rfl, by omega⟩⟩ := by
      rw [polyominoGraph_adj, gridGraphZ2_adj]; dsimp; omega
    exact (ih (Nat.lt_of_succ_lt hk)).trans hadj.reachable

private lemma rectPoly_reachable_col {a b : ℕ} {x : ℤ} (hx1 : 1 ≤ x) (hxa : x ≤ (a : ℤ)) :
    ∀ (k : ℕ) (hk : k < b),
      (polyominoGraph (rectPoly a b)).Reachable
        ⟨(x, 1), mem_rectPoly.mpr ⟨hx1, hxa, le_rfl, by omega⟩⟩
        ⟨(x, (k : ℤ) + 1), mem_rectPoly.mpr ⟨hx1, hxa, by omega, by omega⟩⟩ := by
  intro k
  induction k with
  | zero => exact fun _ ↦ .refl _
  | succ k ih =>
    intro hk
    have hadj : (polyominoGraph (rectPoly a b)).Adj
        ⟨(x, (k : ℤ) + 1), mem_rectPoly.mpr ⟨hx1, hxa, by omega, by omega⟩⟩
        ⟨(x, (k + 1 : ℕ) + 1), mem_rectPoly.mpr ⟨hx1, hxa, by omega, by omega⟩⟩ := by
      rw [polyominoGraph_adj, gridGraphZ2_adj]; dsimp; omega
    exact (ih (Nat.lt_of_succ_lt hk)).trans hadj.reachable

/-- Every nonempty rectangular cell set `rectPoly a b` ($a, b \ge 1$) is a connected polyomino. -/
theorem isPolyomino_rectPoly {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsPolyomino (rectPoly a b) := by
  refine ⟨rectPoly_nonempty ha hb, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have h11 : (1, 1) ∈ rectPoly a b :=
    mem_rectPoly.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩
  refine ⟨⟨(1, 1), h11⟩, fun u ↦ ?_⟩
  rcases u with ⟨⟨x, y⟩, hxy⟩
  have hmem := mem_rectPoly.mp hxy
  let kx : ℕ := (x - 1).toNat
  let ky : ℕ := (y - 1).toNat
  have hkx : kx < a := by omega
  have hky : ky < b := by omega
  have hkx_eq : (kx : ℤ) + 1 = x := by omega
  have hky_eq : (ky : ℤ) + 1 = y := by omega
  have h1 := rectPoly_reachable_row_one (a := a) (b := b) hb kx hkx
  have h2 := rectPoly_reachable_col (a := a) (b := b) hmem.1 hmem.2.1 ky hky
  have hu1 : (⟨((kx : ℤ) + 1, 1), mem_rectPoly.mpr ⟨by omega, by omega, le_rfl, by omega⟩⟩ :
      rectPoly a b) = ⟨(x, 1), mem_rectPoly.mpr ⟨hmem.1, hmem.2.1, le_rfl, by omega⟩⟩ := by
    ext <;> simp [hkx_eq]
  have hu2 : (⟨(x, (ky : ℤ) + 1), mem_rectPoly.mpr ⟨hmem.1, hmem.2.1, by omega, by omega⟩⟩ :
      rectPoly a b) = ⟨(x, y), hxy⟩ := by
    ext <;> simp [hky_eq]
  rw [hu1] at h1
  rw [hu2] at h2
  exact h1.trans h2

/-- For $1 \le a$ and $1 \le b$, `rectPoly a b` is an $(ab)$-omino. -/
theorem isNOmino_rectPoly {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsNOmino (a * b) (rectPoly a b) :=
  ⟨isPolyomino_rectPoly ha hb, card_rectPoly a b⟩

/-- The anchor of a rectangular polyomino $R_{a,b}$ (for $a, b > 1$):
$C_{\lfloor a/2 \rfloor, \lfloor b/2 \rfloor}$. -/
def rectAnchor (a b : ℕ) : ℤ × ℤ :=
  (((a / 2 : ℕ) : ℤ), ((b / 2 : ℕ) : ℤ))

/-- Definitional unfolding of `rectAnchor`. -/
lemma rectAnchor_def (a b : ℕ) : rectAnchor a b = (((a / 2 : ℕ) : ℤ), ((b / 2 : ℕ) : ℤ)) := rfl

/-- When $a, b \ge 2$, the anchor `rectAnchor a b` belongs to `rectPoly a b`. -/
lemma rectAnchor_mem_rectPoly {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    rectAnchor a b ∈ rectPoly a b := by
  rw [rectAnchor_def, mem_rectPoly]
  have ha1 : 1 ≤ a / 2 := Nat.div_pos ha (by decide)
  have ha2 : a / 2 ≤ a := Nat.div_le_self a 2
  have hb1 : 1 ≤ b / 2 := Nat.div_pos hb (by decide)
  have hb2 : b / 2 ≤ b := Nat.div_le_self b 2
  omega

/-- Membership characterization for a shifted copy of `rectPoly a b`. -/
lemma mem_shiftPolyomino_rectPoly {a b : ℕ} {c d : ℤ} {v : ℤ × ℤ} :
    v ∈ shiftPolyomino (rectPoly a b) c d ↔
      c + 1 ≤ v.1 ∧ v.1 ≤ c + (a : ℤ) ∧ d + 1 ≤ v.2 ∧ v.2 ≤ d + (b : ℤ) := by
  simp only [mem_shiftPolyomino, mem_rectPoly]
  omega

/-- A shifted copy of `rectPoly a b` is a Cartesian product of integer intervals. -/
lemma shiftPolyomino_rectPoly_eq_product (a b : ℕ) (c d : ℤ) :
    shiftPolyomino (rectPoly a b) c d =
      Finset.Icc (c + 1) (c + (a : ℤ)) ×ˢ Finset.Icc (d + 1) (d + (b : ℤ)) := by
  ext v
  simp only [mem_shiftPolyomino_rectPoly, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- Shifting `rectPoly a b` by $(x_0 - 1, y_0 - 1)$ places its corner at $(x_0, y_0)$, spanning
$[x_0, x_0 + a - 1] \times [y_0, y_0 + b - 1]$. -/
lemma shiftPolyomino_rectPoly_corner (a b : ℕ) (x₀ y₀ : ℤ) :
    shiftPolyomino (rectPoly a b) (x₀ - 1) (y₀ - 1) =
      Finset.Icc x₀ (x₀ + (a : ℤ) - 1) ×ˢ Finset.Icc y₀ (y₀ + (b : ℤ) - 1) := by
  rw [shiftPolyomino_rectPoly_eq_product]
  congr 1 <;> congr 1 <;> omega

/-- When $a, b \ge 2$, the shifted anchor lies inside `shiftPolyomino (rectPoly a b) c d`. -/
lemma rectAnchor_shift_mem {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (c d : ℤ) :
    (c + (rectAnchor a b).1, d + (rectAnchor a b).2) ∈ shiftPolyomino (rectPoly a b) c d := by
  rw [mem_shiftPolyomino]
  have hsub : ((c + (rectAnchor a b).1 - c, d + (rectAnchor a b).2 - d) : ℤ × ℤ) =
      rectAnchor a b := by
    ext <;> dsimp <;> omega
  rw [hsub]
  exact rectAnchor_mem_rectPoly ha hb

/-- Recovering a shifted copy of `rectPoly a b` from its anchor $(x, y)$. -/
lemma shiftPolyomino_rectPoly_of_anchor (a b : ℕ) (x y : ℤ) :
    shiftPolyomino (rectPoly a b) (x - (rectAnchor a b).1) (y - (rectAnchor a b).2) =
      Finset.Icc (x - ((a / 2 : ℕ) : ℤ) + 1) (x - ((a / 2 : ℕ) : ℤ) + a) ×ˢ
        Finset.Icc (y - ((b / 2 : ℕ) : ℤ) + 1) (y - ((b / 2 : ℕ) : ℤ) + b) := by
  ext v
  simp only [mem_shiftPolyomino_rectPoly, Finset.mem_product, Finset.mem_Icc, rectAnchor_def]
  omega

/-- Characterization of `FixedEquiv (rectPoly a b) Q` by corner coordinates $(x_0, y_0)$. -/
lemma fixedEquiv_rectPoly_iff {a b : ℕ} {Q : Finset (ℤ × ℤ)} :
    FixedEquiv (rectPoly a b) Q ↔
      ∃ x₀ y₀ : ℤ, Q = shiftPolyomino (rectPoly a b) (x₀ - 1) (y₀ - 1) := by
  constructor
  · rintro ⟨c, d, rfl⟩
    refine ⟨c + 1, d + 1, ?_⟩
    congr 1 <;> omega
  · rintro ⟨x₀, y₀, rfl⟩
    exact ⟨x₀ - 1, y₀ - 1, rfl⟩

private lemma rect_corner_bounds {w h N : ℕ} {x₀ y₀ : ℤ} (hw : 1 ≤ w) (hh : 1 ≤ h)
    (hsub : shiftPolyomino (rectPoly w h) (x₀ - 1) (y₀ - 1) ⊆ squareBoardFinset N) :
    1 ≤ x₀ ∧ x₀ + (w : ℤ) - 1 ≤ N ∧ 1 ≤ y₀ ∧ y₀ + (h : ℤ) - 1 ≤ N := by
  have hm1 : (x₀, y₀) ∈ shiftPolyomino (rectPoly w h) (x₀ - 1) (y₀ - 1) := by
    rw [mem_shiftPolyomino_rectPoly]; omega
  have hm2 : (x₀ + (w : ℤ) - 1, y₀ + (h : ℤ) - 1) ∈
      shiftPolyomino (rectPoly w h) (x₀ - 1) (y₀ - 1) := by
    rw [mem_shiftPolyomino_rectPoly]; omega
  have hb1 := mem_squareBoardFinset.mp (hsub hm1)
  have hb2 := mem_squareBoardFinset.mp (hsub hm2)
  omega

/-- Rotating `rectPoly a b` clockwise by $90^\circ$ produces a shift of `rectPoly b a`. -/
lemma rotatePolyomino_rectPoly_one (a b : ℕ) :
    rotatePolyomino (rectPoly a b) 1 = shiftPolyomino (rectPoly b a) (-(b : ℤ) - 1) 0 := by
  ext v
  simp only [mem_rotatePolyomino_one, mem_rectPoly, mem_shiftPolyomino_rectPoly]
  omega

/-- Rotating `rectPoly a b` clockwise by $180^\circ$ produces a shift of `rectPoly a b`. -/
lemma rotatePolyomino_rectPoly_two (a b : ℕ) :
    rotatePolyomino (rectPoly a b) 2 =
      shiftPolyomino (rectPoly a b) (-(a : ℤ) - 1) (-(b : ℤ) - 1) := by
  ext v
  simp only [mem_rotatePolyomino_two, mem_rectPoly, mem_shiftPolyomino_rectPoly]
  omega

/-- Rotating `rectPoly a b` clockwise by $270^\circ$ produces a shift of `rectPoly b a`. -/
lemma rotatePolyomino_rectPoly_three (a b : ℕ) :
    rotatePolyomino (rectPoly a b) 3 = shiftPolyomino (rectPoly b a) 0 (-(a : ℤ) - 1) := by
  ext v
  simp only [mem_rotatePolyomino_three, mem_rectPoly, mem_shiftPolyomino_rectPoly]
  omega

/-- Free equivalence to `rectPoly a b` is fixed equivalence to `rectPoly a b` or `rectPoly b a`. -/
lemma freeEquiv_rectPoly_iff {a b : ℕ} {Q : Finset (ℤ × ℤ)} :
    FreeEquiv (rectPoly a b) Q ↔ FixedEquiv (rectPoly a b) Q ∨ FixedEquiv (rectPoly b a) Q := by
  constructor
  · intro h
    obtain ⟨m, hm, c, d, rfl⟩ := freeEquiv_iff_exists_fin_four.mp h
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨c, d, by simp⟩
    · refine Or.inr ?_
      rw [rotatePolyomino_rectPoly_one, shiftPolyomino_add]
      exact ⟨-(b : ℤ) - 1 + c, 0 + d, rfl⟩
    · refine Or.inl ?_
      rw [rotatePolyomino_rectPoly_two, shiftPolyomino_add]
      exact ⟨-(a : ℤ) - 1 + c, -(b : ℤ) - 1 + d, rfl⟩
    · refine Or.inr ?_
      rw [rotatePolyomino_rectPoly_three, shiftPolyomino_add]
      exact ⟨0 + c, -(a : ℤ) - 1 + d, rfl⟩
  · rintro (h | h)
    · exact h.freeEquiv
    · obtain ⟨c, d, rfl⟩ := h
      refine ⟨1, c + (b : ℤ) + 1, d, ?_⟩
      rw [rotatePolyomino_rectPoly_one, shiftPolyomino_add]
      congr 1 <;> omega

/-- The straight vertical polyomino $SV_n = R_{1,n}$. -/
def straightVert (n : ℕ) : Finset (ℤ × ℤ) := rectPoly 1 n

/-- The straight horizontal polyomino $SH_n = R_{n,1}$. -/
def straightHoriz (n : ℕ) : Finset (ℤ × ℤ) := rectPoly n 1

/-- The anchor of $SV_n$: $C_{1, \lfloor n/2 \rfloor}$. -/
def straightVertAnchor (n : ℕ) : ℤ × ℤ := (1, ((n / 2 : ℕ) : ℤ))

/-- The anchor of $SH_n$: $C_{\lfloor n/2 \rfloor, 1}$. -/
def straightHorizAnchor (n : ℕ) : ℤ × ℤ := (((n / 2 : ℕ) : ℤ), 1)

/-- Definitional unfolding of `straightVert`. -/
lemma straightVert_def (n : ℕ) : straightVert n = rectPoly 1 n := rfl

/-- Definitional unfolding of `straightHoriz`. -/
lemma straightHoriz_def (n : ℕ) : straightHoriz n = rectPoly n 1 := rfl

/-- Definitional unfolding of `straightVertAnchor`. -/
lemma straightVertAnchor_def (n : ℕ) : straightVertAnchor n = (1, ((n / 2 : ℕ) : ℤ)) := rfl

/-- Definitional unfolding of `straightHorizAnchor`. -/
lemma straightHorizAnchor_def (n : ℕ) : straightHorizAnchor n = (((n / 2 : ℕ) : ℤ), 1) := rfl

/-- Membership characterization for `straightVert`. -/
@[simp, grind =] lemma mem_straightVert {n : ℕ} {v : ℤ × ℤ} :
    v ∈ straightVert n ↔ v.1 = 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ (n : ℤ) := by
  rw [straightVert_def, mem_rectPoly]
  omega

/-- Membership characterization for `straightHoriz`. -/
@[simp, grind =] lemma mem_straightHoriz {n : ℕ} {v : ℤ × ℤ} :
    v ∈ straightHoriz n ↔ 1 ≤ v.1 ∧ v.1 ≤ (n : ℤ) ∧ v.2 = 1 := by
  rw [straightHoriz_def, mem_rectPoly]
  omega

/-- `straightVert n` has cardinality $n$. -/
@[simp, grind =] lemma card_straightVert (n : ℕ) : (straightVert n).card = n := by
  rw [straightVert_def, card_rectPoly, one_mul]

/-- `straightHoriz n` has cardinality $n$. -/
@[simp, grind =] lemma card_straightHoriz (n : ℕ) : (straightHoriz n).card = n := by
  rw [straightHoriz_def, card_rectPoly, mul_one]

/-- `straightVert n` is nonempty when $1 \le n$. -/
lemma straightVert_nonempty {n : ℕ} (hn : 1 ≤ n) : (straightVert n).Nonempty :=
  rectPoly_nonempty le_rfl hn

/-- `straightHoriz n` is nonempty when $1 \le n$. -/
lemma straightHoriz_nonempty {n : ℕ} (hn : 1 ≤ n) : (straightHoriz n).Nonempty :=
  rectPoly_nonempty hn le_rfl

/-- For $1 \le n$, `straightVert n` is a polyomino. -/
theorem isPolyomino_straightVert {n : ℕ} (hn : 1 ≤ n) : IsPolyomino (straightVert n) :=
  isPolyomino_rectPoly le_rfl hn

/-- For $1 \le n$, `straightHoriz n` is a polyomino. -/
theorem isPolyomino_straightHoriz {n : ℕ} (hn : 1 ≤ n) : IsPolyomino (straightHoriz n) :=
  isPolyomino_rectPoly hn le_rfl

/-- For $1 \le n$, `straightVert n` is an $n$-omino. -/
theorem isNOmino_straightVert {n : ℕ} (hn : 1 ≤ n) : IsNOmino n (straightVert n) :=
  ⟨isPolyomino_straightVert hn, card_straightVert n⟩

/-- For $1 \le n$, `straightHoriz n` is an $n$-omino. -/
theorem isNOmino_straightHoriz {n : ℕ} (hn : 1 ≤ n) : IsNOmino n (straightHoriz n) :=
  ⟨isPolyomino_straightHoriz hn, card_straightHoriz n⟩

/-- For $2 \le n$, `straightVertAnchor n` belongs to `straightVert n`. -/
lemma straightVertAnchor_mem {n : ℕ} (hn : 2 ≤ n) :
    straightVertAnchor n ∈ straightVert n := by
  rw [straightVertAnchor_def, mem_straightVert]
  have h1 : 1 ≤ n / 2 := Nat.div_pos hn (by decide)
  have h2 : n / 2 ≤ n := Nat.div_le_self n 2
  omega

/-- For $2 \le n$, `straightHorizAnchor n` belongs to `straightHoriz n`. -/
lemma straightHorizAnchor_mem {n : ℕ} (hn : 2 ≤ n) :
    straightHorizAnchor n ∈ straightHoriz n := by
  rw [straightHorizAnchor_def, mem_straightHoriz]
  have h1 : 1 ≤ n / 2 := Nat.div_pos hn (by decide)
  have h2 : n / 2 ≤ n := Nat.div_le_self n 2
  omega

/-- Rotating `straightVert n` clockwise by $90^\circ$ yields a shift of `straightHoriz n`. -/
lemma rotatePolyomino_straightVert_one (n : ℕ) :
    rotatePolyomino (straightVert n) 1 = shiftPolyomino (straightHoriz n) (-(n : ℤ) - 1) 0 :=
  rotatePolyomino_rectPoly_one 1 n

/-- Rotating `straightHoriz n` clockwise by $90^\circ$ yields a shift of `straightVert n`. -/
lemma rotatePolyomino_straightHoriz_one (n : ℕ) :
    rotatePolyomino (straightHoriz n) 1 = shiftPolyomino (straightVert n) (-2) 0 := by
  rw [straightHoriz_def, straightVert_def, rotatePolyomino_rectPoly_one]
  norm_num

/-- `rotatePolyomino (straightVert n) 1` is fixed equivalent to `straightHoriz n`. -/
lemma fixedEquiv_rotate_straightVert_one (n : ℕ) :
    FixedEquiv (straightHoriz n) (rotatePolyomino (straightVert n) 1) :=
  ⟨-(n : ℤ) - 1, 0, rotatePolyomino_straightVert_one n⟩

/-- `rotatePolyomino (straightHoriz n) 1` is fixed equivalent to `straightVert n`. -/
lemma fixedEquiv_rotate_straightHoriz_one (n : ℕ) :
    FixedEquiv (straightVert n) (rotatePolyomino (straightHoriz n) 1) :=
  ⟨-2, 0, rotatePolyomino_straightHoriz_one n⟩

/-- `straightVert n` and `straightHoriz n` are free equivalent. -/
lemma freeEquiv_straightVert_straightHoriz (n : ℕ) :
    FreeEquiv (straightVert n) (straightHoriz n) :=
  freeEquiv_rectPoly_iff.mpr (Or.inr (FixedEquiv.refl (straightHoriz n)))

/-- Free equivalence to `straightVert n` is fixed equivalence to `straightVert n` or
`straightHoriz n`. -/
lemma freeEquiv_straightVert_iff {n : ℕ} {Q : Finset (ℤ × ℤ)} :
    FreeEquiv (straightVert n) Q ↔ FixedEquiv (straightVert n) Q ∨ FixedEquiv (straightHoriz n) Q :=
  freeEquiv_rectPoly_iff

/-- Free equivalence to `straightHoriz n` is fixed equivalence to `straightVert n` or
`straightHoriz n`. -/
lemma freeEquiv_straightHoriz_iff {n : ℕ} {Q : Finset (ℤ × ℤ)} :
    FreeEquiv (straightHoriz n) Q ↔
      FixedEquiv (straightVert n) Q ∨ FixedEquiv (straightHoriz n) Q := by
  rw [straightHoriz_def, straightVert_def, freeEquiv_rectPoly_iff, or_comm]

end RectangularDefinitions

/-! ### Straight polyominoes and the $1 \times 1$ case -/

section StraightPolyominoes

private lemma fixedEquiv_straightVert_subset_iff {n : ℕ} (hn : 1 ≤ n) {Q : Finset (ℤ × ℤ)} :
    FixedEquiv (straightVert n) Q ∧ Q ⊆ squareBoardFinset n ↔
      ∃ i : ℤ, 1 ≤ i ∧ i ≤ (n : ℤ) ∧ Q = boardCol n i := by
  constructor
  · rintro ⟨⟨c, d, rfl⟩, hsub⟩
    have hm1 : (1 + c, 1 + d) ∈ shiftPolyomino (straightVert n) c d := by
      rw [mem_shiftPolyomino, mem_straightVert]; omega
    have hm2 : (1 + c, (n : ℤ) + d) ∈ shiftPolyomino (straightVert n) c d := by
      rw [mem_shiftPolyomino, mem_straightVert]; omega
    have hb1 := mem_squareBoardFinset.mp (hsub hm1)
    have hbn := mem_squareBoardFinset.mp (hsub hm2)
    refine ⟨1 + c, by omega, by omega, ?_⟩
    ext v; simp only [mem_shiftPolyomino, mem_straightVert, mem_boardCol]; omega
  · rintro ⟨i, hi1, hin, rfl⟩
    refine ⟨⟨i - 1, 0, ?_⟩, boardCol_subset_squareBoardFinset hi1 hin⟩
    ext v; simp only [mem_boardCol, mem_shiftPolyomino, mem_straightVert]; omega

private lemma fixedEquiv_straightHoriz_subset_iff {n : ℕ} (hn : 1 ≤ n) {Q : Finset (ℤ × ℤ)} :
    FixedEquiv (straightHoriz n) Q ∧ Q ⊆ squareBoardFinset n ↔
      ∃ j : ℤ, 1 ≤ j ∧ j ≤ (n : ℤ) ∧ Q = boardRow n j := by
  constructor
  · rintro ⟨⟨c, d, rfl⟩, hsub⟩
    have hm1 : (1 + c, 1 + d) ∈ shiftPolyomino (straightHoriz n) c d := by
      rw [mem_shiftPolyomino, mem_straightHoriz]; omega
    have hm2 : ((n : ℤ) + c, 1 + d) ∈ shiftPolyomino (straightHoriz n) c d := by
      rw [mem_shiftPolyomino, mem_straightHoriz]; omega
    have hb1 := mem_squareBoardFinset.mp (hsub hm1)
    have hbn := mem_squareBoardFinset.mp (hsub hm2)
    refine ⟨1 + d, by omega, by omega, ?_⟩
    ext v; simp only [mem_shiftPolyomino, mem_straightHoriz, mem_boardRow]; omega
  · rintro ⟨j, hj1, hjn, rfl⟩
    refine ⟨⟨0, j - 1, ?_⟩, boardRow_subset_squareBoardFinset hj1 hjn⟩
    ext v; simp only [mem_boardRow, mem_shiftPolyomino, mem_straightHoriz]; omega

private lemma freeEquiv_straightVert_subset_iff {n : ℕ} (hn : 1 ≤ n) {Q : Finset (ℤ × ℤ)} :
    FreeEquiv (straightVert n) Q ∧ Q ⊆ squareBoardFinset n ↔
      (∃ i : ℤ, 1 ≤ i ∧ i ≤ (n : ℤ) ∧ Q = boardCol n i) ∨
        (∃ j : ℤ, 1 ≤ j ∧ j ≤ (n : ℤ) ∧ Q = boardRow n j) := by
  rw [freeEquiv_straightVert_iff, or_and_right,
    fixedEquiv_straightVert_subset_iff hn, fixedEquiv_straightHoriz_subset_iff hn]

private def colPacking (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (Finset.Icc 1 (n : ℤ)).image (boardCol n)

private def rowPacking (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (Finset.Icc 1 (n : ℤ)).image (boardRow n)

private lemma card_colPacking {n : ℕ} (hn : 1 ≤ n) : (colPacking n).card = n := by
  rw [colPacking, Finset.card_image_of_injOn]
  · rw [Int.card_Icc]; omega
  · intro i₁ _ i₂ _ heq
    have hmem : (i₁, (1 : ℤ)) ∈ boardCol n i₁ := mem_boardCol.mpr ⟨rfl, le_rfl, by omega⟩
    rw [heq, mem_boardCol] at hmem; exact hmem.1

private lemma card_rowPacking {n : ℕ} (hn : 1 ≤ n) : (rowPacking n).card = n := by
  rw [rowPacking, Finset.card_image_of_injOn]
  · rw [Int.card_Icc]; omega
  · intro j₁ _ j₂ _ heq
    have hmem : ((1 : ℤ), j₁) ∈ boardRow n j₁ := mem_boardRow.mpr ⟨le_rfl, by omega, rfl⟩
    rw [heq, mem_boardRow] at hmem; exact hmem.2.2

private lemma isValidArrangement_colPacking (n : ℕ) :
    IsValidArrangement (squareBoardFinset n) (colPacking n) := by
  refine ⟨fun Q hQ ↦ ?_, fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQ
    rw [Finset.mem_Icc] at hi; exact boardCol_subset_squareBoardFinset hi.1 hi.2
  · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
    exact disjoint_boardCol fun h ↦ hne (congrArg (boardCol n) h)

private lemma isValidArrangement_rowPacking (n : ℕ) :
    IsValidArrangement (squareBoardFinset n) (rowPacking n) := by
  refine ⟨fun Q hQ ↦ ?_, fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hQ
    rw [Finset.mem_Icc] at hj; exact boardRow_subset_squareBoardFinset hj.1 hj.2
  · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
    exact disjoint_boardRow fun h ↦ hne (congrArg (boardRow n) h)

private lemma isFixedPacking_colPacking {n : ℕ} (hn : 1 ≤ n) :
    IsFixedPacking (squareBoardFinset n) (straightVert n) (colPacking n) := by
  rw [isFixedPacking_iff_of_nonempty (straightVert_nonempty hn)]
  refine ⟨fun Q hQ ↦ ?_, isValidArrangement_colPacking n, fun Q hPQ hQB ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQ; rw [Finset.mem_Icc] at hi
    exact ((fixedEquiv_straightVert_subset_iff hn).mpr ⟨i, hi.1, hi.2, rfl⟩).1
  · obtain ⟨v, hvQ⟩ := hPQ.nonempty_iff.mpr (straightVert_nonempty hn)
    have hvB := mem_squareBoardFinset.mp (hQB hvQ)
    exact ⟨boardCol n v.1, Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hvB.1, hvB.2.1⟩),
      Finset.not_disjoint_iff.mpr ⟨v, hvQ, mem_boardCol.mpr ⟨rfl, hvB.2.2.1, hvB.2.2.2⟩⟩⟩

private lemma isFixedPacking_rowPacking {n : ℕ} (hn : 1 ≤ n) :
    IsFixedPacking (squareBoardFinset n) (straightHoriz n) (rowPacking n) := by
  rw [isFixedPacking_iff_of_nonempty (straightHoriz_nonempty hn)]
  refine ⟨fun Q hQ ↦ ?_, isValidArrangement_rowPacking n, fun Q hPQ hQB ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hQ; rw [Finset.mem_Icc] at hj
    exact ((fixedEquiv_straightHoriz_subset_iff hn).mpr ⟨j, hj.1, hj.2, rfl⟩).1
  · obtain ⟨v, hvQ⟩ := hPQ.nonempty_iff.mpr (straightHoriz_nonempty hn)
    have hvB := mem_squareBoardFinset.mp (hQB hvQ)
    exact ⟨boardRow n v.2, Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hvB.2.2.1, hvB.2.2.2⟩),
      Finset.not_disjoint_iff.mpr ⟨v, hvQ, mem_boardRow.mpr ⟨hvB.1, hvB.2.1, rfl⟩⟩⟩

private lemma isFreePacking_colPacking {n : ℕ} (hn : 1 ≤ n) :
    IsFreePacking (squareBoardFinset n) (straightVert n) (colPacking n) := by
  rw [isFreePacking_iff_of_nonempty (straightVert_nonempty hn)]
  refine ⟨fun Q hQ ↦ ?_, isValidArrangement_colPacking n, fun Q hPQ hQB ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQ; rw [Finset.mem_Icc] at hi
    exact (((fixedEquiv_straightVert_subset_iff hn).mpr ⟨i, hi.1, hi.2, rfl⟩).1).freeEquiv
  · obtain ⟨v, hvQ⟩ := hPQ.nonempty_iff.mpr (straightVert_nonempty hn)
    have hvB := mem_squareBoardFinset.mp (hQB hvQ)
    exact ⟨boardCol n v.1, Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hvB.1, hvB.2.1⟩),
      Finset.not_disjoint_iff.mpr ⟨v, hvQ, mem_boardCol.mpr ⟨rfl, hvB.2.2.1, hvB.2.2.2⟩⟩⟩

private lemma boardCol_ne_boardRow {n : ℕ} (hn : 2 ≤ n) (i j : ℤ) :
    boardCol n i ≠ boardRow n j := by
  intro heq
  by_cases hj : j = 1
  · have hmem : (i, (2 : ℤ)) ∈ boardCol n i := mem_boardCol.mpr ⟨rfl, by omega, by omega⟩
    rw [heq, mem_boardRow] at hmem
    omega
  · have hmem : (i, (1 : ℤ)) ∈ boardCol n i := mem_boardCol.mpr ⟨rfl, by omega, by omega⟩
    rw [heq, mem_boardRow] at hmem
    exact hj hmem.2.2.symm

private lemma not_disjoint_boardCol_boardRow {n : ℕ} {i j : ℤ}
    (hi1 : 1 ≤ i) (hin : i ≤ (n : ℤ)) (hj1 : 1 ≤ j) (hjn : j ≤ (n : ℤ)) :
    ¬ Disjoint (boardCol n i) (boardRow n j) := by
  rw [Finset.not_disjoint_iff]
  exact ⟨(i, j), mem_boardCol.mpr ⟨rfl, hj1, hjn⟩, mem_boardRow.mpr ⟨hi1, hin, rfl⟩⟩

/-- Clumsy fixed packing number of the straight vertical polyomino $SV_n$ ($n \ge 1$):
$cp^{fix}(SV_n) = n$. -/
theorem cpFixed_straightVert {n : ℕ} (hn : 1 ≤ n) : cpFixed (straightVert n) = n := by
  rw [cpFixed_def, card_straightVert]
  refine le_antisymm ?_ ?_
  · calc cpFixedOn (squareBoardFinset n) (straightVert n)
        ≤ (colPacking n).card := cpFixedOn_le_of_isFixedPacking (isFixedPacking_colPacking hn)
      _ = n := card_colPacking hn
  · refine le_cpFixedOn_of_forall fun ℙ hℙ ↦ ?_
    have hcov := (isFixedPacking_iff_of_nonempty (straightVert_nonempty hn) ℙ).mp hℙ
    have hsub : colPacking n ⊆ ℙ := by
      intro R hR
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hR
      rw [Finset.mem_Icc] at hi
      have hfit := (fixedEquiv_straightVert_subset_iff hn).mpr ⟨i, hi.1, hi.2, rfl⟩
      obtain ⟨Q, hQℙ, hnd⟩ := hcov.2.2 (boardCol n i) hfit.1 hfit.2
      obtain ⟨i', _, _, rfl⟩ :=
        (fixedEquiv_straightVert_subset_iff hn).mp ⟨hℙ.1 Q hQℙ, hℙ.2.1.1 Q hQℙ⟩
      have hii' : i = i' := Classical.byContradiction fun hne ↦ hnd (disjoint_boardCol hne)
      rwa [← hii'] at hQℙ
    calc n = (colPacking n).card := (card_colPacking hn).symm
      _ ≤ ℙ.card := Finset.card_le_card hsub

/-- Clumsy fixed packing number of the straight horizontal polyomino $SH_n$ ($n \ge 1$):
$cp^{fix}(SH_n) = n$. -/
theorem cpFixed_straightHoriz {n : ℕ} (hn : 1 ≤ n) : cpFixed (straightHoriz n) = n := by
  rw [cpFixed_def, card_straightHoriz]
  refine le_antisymm ?_ ?_
  · calc cpFixedOn (squareBoardFinset n) (straightHoriz n)
        ≤ (rowPacking n).card := cpFixedOn_le_of_isFixedPacking (isFixedPacking_rowPacking hn)
      _ = n := card_rowPacking hn
  · refine le_cpFixedOn_of_forall fun ℙ hℙ ↦ ?_
    have hcov := (isFixedPacking_iff_of_nonempty (straightHoriz_nonempty hn) ℙ).mp hℙ
    have hsub : rowPacking n ⊆ ℙ := by
      intro R hR
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hR
      rw [Finset.mem_Icc] at hj
      have hfit := (fixedEquiv_straightHoriz_subset_iff hn).mpr ⟨j, hj.1, hj.2, rfl⟩
      obtain ⟨Q, hQℙ, hnd⟩ := hcov.2.2 (boardRow n j) hfit.1 hfit.2
      obtain ⟨j', _, _, rfl⟩ :=
        (fixedEquiv_straightHoriz_subset_iff hn).mp ⟨hℙ.1 Q hQℙ, hℙ.2.1.1 Q hQℙ⟩
      have hjj' : j = j' := Classical.byContradiction fun hne ↦ hnd (disjoint_boardRow hne)
      rwa [← hjj'] at hQℙ
    calc n = (rowPacking n).card := (card_rowPacking hn).symm
      _ ≤ ℙ.card := Finset.card_le_card hsub

/-- Clumsy free packing number of the straight vertical polyomino $SV_n$ ($n \ge 1$):
$cp^{free}(SV_n) = n$. -/
theorem cpFree_straightVert {n : ℕ} (hn : 1 ≤ n) : cpFree (straightVert n) = n := by
  rw [cpFree_def, card_straightVert]
  refine le_antisymm ?_ ?_
  · calc cpFreeOn (squareBoardFinset n) (straightVert n)
        ≤ (colPacking n).card := cpFreeOn_le_of_isFreePacking (isFreePacking_colPacking hn)
      _ = n := card_colPacking hn
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · exact one_le_cpFreeOn_of_subset (boardCol_subset_squareBoardFinset le_rfl le_rfl)
    · refine le_cpFreeOn_of_forall fun ℙ hℙ ↦ ?_
      have hcov := (isFreePacking_iff_of_nonempty (straightVert_nonempty hn) ℙ).mp hℙ
      have h1 := (fixedEquiv_straightVert_subset_iff hn).mpr ⟨1, le_rfl, by omega, rfl⟩
      obtain ⟨Q₀, hQ₀ℙ, _⟩ := hcov.2.2 (boardCol n 1) h1.1.freeEquiv h1.2
      rcases (freeEquiv_straightVert_subset_iff hn).mp
          ⟨hℙ.1 Q₀ hQ₀ℙ, hℙ.2.1.1 Q₀ hQ₀ℙ⟩ with
          ⟨i₀, hi₀1, hi₀n, hQ₀⟩ | ⟨j₀, hj₀1, hj₀n, hQ₀⟩
      · subst hQ₀
        have hsub : colPacking n ⊆ ℙ := by
          intro R hR
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hR
          rw [Finset.mem_Icc] at hi
          have hfit := (fixedEquiv_straightVert_subset_iff hn).mpr ⟨i, hi.1, hi.2, rfl⟩
          obtain ⟨Q, hQℙ, hnd⟩ := hcov.2.2 (boardCol n i) hfit.1.freeEquiv hfit.2
          rcases (freeEquiv_straightVert_subset_iff hn).mp
              ⟨hℙ.1 Q hQℙ, hℙ.2.1.1 Q hQℙ⟩ with
              ⟨i', _, _, rfl⟩ | ⟨j', hj'1, hj'n, rfl⟩
          · have hii' : i = i' := Classical.byContradiction fun hne ↦ hnd (disjoint_boardCol hne)
            rwa [← hii'] at hQℙ
          · exact False.elim (not_disjoint_boardCol_boardRow hi₀1 hi₀n hj'1 hj'n
              (hℙ.2.1.2 (Finset.mem_coe.mpr hQ₀ℙ) (Finset.mem_coe.mpr hQℙ)
                (boardCol_ne_boardRow hn2 i₀ j')))
        calc n = (colPacking n).card := (card_colPacking hn).symm
          _ ≤ ℙ.card := Finset.card_le_card hsub
      · subst hQ₀
        have hsub : rowPacking n ⊆ ℙ := by
          intro R hR
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hR
          rw [Finset.mem_Icc] at hj
          have hfit := (fixedEquiv_straightHoriz_subset_iff hn).mpr ⟨j, hj.1, hj.2, rfl⟩
          obtain ⟨Q, hQℙ, hnd⟩ :=
            hcov.2.2 (boardRow n j) (freeEquiv_straightVert_iff.mpr (Or.inr hfit.1)) hfit.2
          rcases (freeEquiv_straightVert_subset_iff hn).mp
              ⟨hℙ.1 Q hQℙ, hℙ.2.1.1 Q hQℙ⟩ with
              ⟨i', hi'1, hi'n, rfl⟩ | ⟨j', _, _, rfl⟩
          · exact False.elim (not_disjoint_boardCol_boardRow hi'1 hi'n hj₀1 hj₀n
              (hℙ.2.1.2 (Finset.mem_coe.mpr hQℙ) (Finset.mem_coe.mpr hQ₀ℙ)
                (boardCol_ne_boardRow hn2 i' j₀)))
          · have hjj' : j = j' := Classical.byContradiction fun hne ↦ hnd (disjoint_boardRow hne)
            rwa [← hjj'] at hQℙ
        calc n = (rowPacking n).card := (card_rowPacking hn).symm
          _ ≤ ℙ.card := Finset.card_le_card hsub

/-- Clumsy free packing number of the straight horizontal polyomino $SH_n$ ($n \ge 1$):
$cp^{free}(SH_n) = n$. -/
theorem cpFree_straightHoriz {n : ℕ} (hn : 1 ≤ n) : cpFree (straightHoriz n) = n := by
  have heq : cpFree (straightHoriz n) = cpFree (straightVert n) := by
    simp only [cpFree_def, card_straightHoriz, card_straightVert]
    have hset : ∀ ℙ, IsFreePolyominoSet (straightHoriz n) ℙ ↔
        IsFreePolyominoSet (straightVert n) ℙ := fun ℙ ↦ by
      simp only [isFreePolyominoSet_def, freeEquiv_straightHoriz_iff, freeEquiv_straightVert_iff]
    have hpack : ∀ ℙ, IsFreePacking (squareBoardFinset n) (straightHoriz n) ℙ ↔
        IsFreePacking (squareBoardFinset n) (straightVert n) ℙ := fun ℙ ↦ by
      simp only [isFreePacking_def, hset, freeEquiv_straightHoriz_iff, freeEquiv_straightVert_iff]
    simp only [cpFreeOn_def, hpack]
  rw [heq, cpFree_straightVert hn]

/-- Combined straight-polyomino theorem: for any $n \ge 1$,
$cp^{free}(SV_n) = cp^{free}(SH_n) = cp^{fix}(SV_n) = cp^{fix}(SH_n) = n$. -/
theorem straight_polyominoes_cp {n : ℕ} (hn : 1 ≤ n) :
    cpFree (straightVert n) = n ∧ cpFree (straightHoriz n) = n ∧
      cpFixed (straightVert n) = n ∧ cpFixed (straightHoriz n) = n :=
  ⟨cpFree_straightVert hn, cpFree_straightHoriz hn,
    cpFixed_straightVert hn, cpFixed_straightHoriz hn⟩

/-- For the $1 \times 1$ rectangular polyomino $R_{1,1}$, $cp^{fix}(R_{1,1}) = 1$. -/
theorem cpFixed_rectPoly_one_one : cpFixed (rectPoly 1 1) = 1 :=
  cpFixed_straightVert le_rfl

/-- For the $1 \times 1$ rectangular polyomino $R_{1,1}$, $cp^{free}(R_{1,1}) = 1$. -/
theorem cpFree_rectPoly_one_one : cpFree (rectPoly 1 1) = 1 :=
  cpFree_straightVert le_rfl

end StraightPolyominoes

/-! ### Fixed rectangular polyominoes for $a, b \ge 2$ -/

section FixedRectangular

/-- Pure natural-number division form of the ceiling of a ratio of natural numbers. -/
lemma natCeil_div_eq (x d : ℕ) (hd : 0 < d) :
    ⌈(x : ℝ) / (d : ℝ)⌉₊ = (x + d - 1) / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rcases eq_or_ne x 0 with rfl | hx
  · have hdiv : (d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]
  · have hxpos : 0 < x := Nat.pos_of_ne_zero hx
    set q := (x + d - 1) / d
    have hq_pos : 1 ≤ q := Nat.div_pos (by omega) hd
    have hlt : (q - 1) * d < x := by
      have hq' : q = (x - 1) / d + 1 := by
        dsimp [q]
        have hsub : x + d - 1 = (x - 1) + 1 * d := by omega
        rw [hsub, Nat.add_mul_div_right _ _ hd]
      have hdiv := Nat.div_add_mod (x - 1) d
      have hmod := Nat.mod_lt (x - 1) hd
      have hmul : (q - 1) * d = d * ((x - 1) / d) := by rw [hq', Nat.add_sub_cancel, mul_comm]
      omega
    have hle : x ≤ q * d := by
      have hdiv := Nat.div_add_mod (x + d - 1) d
      have hmod := Nat.mod_lt (x + d - 1) hd
      have hmul : q * d = d * ((x + d - 1) / d) := mul_comm _ _
      omega
    rw [Nat.ceil_eq_iff (by omega : q ≠ 0)]
    exact ⟨(lt_div_iff₀ hdR).mpr (by exact_mod_cast hlt),
      (div_le_iff₀ hdR).mpr (by exact_mod_cast hle)⟩

/-- Floor-ceiling duality used in the anchor-region bound:
$\lceil T / B \rceil = \lfloor (T - 1 - B) / B \rfloor + 2$ for integers $T, B$ with $B > 0$. -/
lemma ceil_div_eq_floor_sub_add_two (T B : ℤ) (hB : 0 < B) :
    ⌈(T : ℝ) / (B : ℝ)⌉ = ⌊((T : ℝ) - 1 - B) / B⌋ + 2 := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hid : ((T : ℝ) - 1 - B) / B = ((T : ℝ) + B - 1) / B - ((2 : ℤ) : ℝ) := by
    field_simp
    norm_num
    ring
  rw [hid, Int.floor_sub_intCast, sub_add_cancel]
  have hdiv := Int.mul_ediv_add_emod (T + B - 1) B
  have hmod0 : 0 ≤ (T + B - 1) % B := Int.emod_nonneg _ hB.ne'
  have hmodB : (T + B - 1) % B < B := Int.emod_lt_of_pos _ hB
  have hceil : ⌈(T : ℝ) / (B : ℝ)⌉ = (T + B - 1) / B := Int.ceil_eq_iff.mpr
    ⟨(lt_div_iff₀ hBR).mpr (by exact_mod_cast (by nlinarith : ((T + B - 1) / B - 1) * B < T)),
     (div_le_iff₀ hBR).mpr (by exact_mod_cast (by nlinarith : T ≤ ((T + B - 1) / B) * B))⟩
  have hfloor : ⌊((T : ℝ) + B - 1) / (B : ℝ)⌋ = (T + B - 1) / B := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hBR).mpr (by exact_mod_cast (by nlinarith :
        ((T + B - 1) / B) * B ≤ T + B - 1)),
     (div_lt_iff₀ hBR).mpr (by exact_mod_cast (by nlinarith :
        T + B - 1 < ((T + B - 1) / B + 1) * B))⟩
  rw [hceil, hfloor]

private lemma ceil_rect_eq (N a : ℕ) (ha : 1 ≤ a) (hN : a ≤ N) :
    ⌈((N : ℝ) - a + 1) / (2 * a - 1)⌉₊ = (N + a - 1) / (2 * a - 1) := by
  have h := natCeil_div_eq (N - a + 1) (2 * a - 1) (by omega)
  have hcast : (((N - a + 1 : ℕ) : ℝ) / ((2 * a - 1 : ℕ) : ℝ)) =
      ((N : ℝ) - a + 1) / (2 * a - 1) := by
    have h1 : (1 : ℕ) ≤ 2 * a := by omega
    rw [Nat.cast_add, Nat.cast_sub hN, Nat.cast_sub h1]
    push_cast
    ring
  have hnum : N - a + 1 + (2 * a - 1) - 1 = N + a - 1 := by omega
  rw [← hcast, h, hnum]

private lemma ceil_rect_spec (N a : ℕ) (ha : 1 ≤ a) (hN : a ≤ N) :
    let p := (N + a - 1) / (2 * a - 1)
    1 ≤ p ∧ ((p : ℤ) - 1) * (2 * (a : ℤ) - 1) < (N : ℤ) - a + 1 ∧
      (N : ℤ) - a + 1 ≤ (p : ℤ) * (2 * (a : ℤ) - 1) := by
  set p := (N + a - 1) / (2 * a - 1)
  have hp_eq : p = ⌈((N : ℝ) - a + 1) / (2 * a - 1)⌉₊ := (ceil_rect_eq N a ha hN).symm
  have hp1 : 1 ≤ p := Nat.div_pos (by omega) (by omega)
  have haR : (0 : ℝ) < 2 * (a : ℝ) - 1 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hlt_ceil : ((p - 1 : ℕ) : ℝ) < ((N : ℝ) - a + 1) / (2 * a - 1) := by
    rw [hp_eq]
    exact Nat.lt_ceil.mp (by omega)
  have hlt_int : ((p : ℤ) - 1) * (2 * (a : ℤ) - 1) < (N : ℤ) - a + 1 := by
    rw [lt_div_iff₀ haR] at hlt_ceil
    have hcast : (((p - 1 : ℕ) : ℝ)) = ((p : ℤ) - 1 : ℤ) := by rw [Nat.cast_sub hp1]; simp
    rw [hcast] at hlt_ceil
    exact_mod_cast hlt_ceil
  have hle_ceil : ((N : ℝ) - a + 1) / (2 * a - 1) ≤ (p : ℝ) := by
    rw [hp_eq]
    exact Nat.le_ceil _
  have hle_int : (N : ℤ) - a + 1 ≤ (p : ℤ) * (2 * (a : ℤ) - 1) := by
    rw [div_le_iff₀ haR] at hle_ceil
    exact_mod_cast hle_ceil
  exact ⟨hp1, hlt_int, hle_int⟩

/-- Clamped starting coordinate $x_r = \min(a + r(2a - 1),\ N - a + 1)$ used to construct the
optimal upper-bound rectangular grid packing. -/
def rectGridStart (N a r : ℕ) : ℤ :=
  min ((a : ℤ) + (r : ℤ) * (2 * (a : ℤ) - 1)) ((N : ℤ) - a + 1)

/-- Definitional unfolding of `rectGridStart`. -/
lemma rectGridStart_def (N a r : ℕ) :
    rectGridStart N a r = min ((a : ℤ) + (r : ℤ) * (2 * (a : ℤ) - 1)) ((N : ℤ) - a + 1) := rfl

private def rectTestStart (a r : ℕ) : ℤ :=
  1 + (r : ℤ) * (2 * (a : ℤ) - 1)

private lemma rectGridStart_bounds {N a : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) (r : ℕ) :
    1 ≤ rectGridStart N a r ∧ rectGridStart N a r ≤ (N : ℤ) - a + 1 := by
  dsimp [rectGridStart]
  have hmul : (0 : ℤ) ≤ (r : ℤ) * (2 * (a : ℤ) - 1) :=
    mul_nonneg (Int.natCast_nonneg r) (by omega)
  exact ⟨le_min (by omega) (by omega), min_le_right _ _⟩

private lemma rectGridStart_step_lt {N a r r' : ℕ} (ha : 1 ≤ a) (hN : a ≤ N)
    (hrr' : r < r') (hr' : r' < (N + a - 1) / (2 * a - 1)) :
    rectGridStart N a r + a ≤ rectGridStart N a r' := by
  set p := (N + a - 1) / (2 * a - 1)
  obtain ⟨_, hlt_int, _⟩ := ceil_rect_spec N a ha hN
  have hr_le : (r : ℤ) ≤ (p : ℤ) - 2 := by omega
  have hpos : (0 : ℤ) ≤ 2 * (a : ℤ) - 1 := by omega
  have h1 : rectGridStart N a r ≤ (a : ℤ) + (r : ℤ) * (2 * (a : ℤ) - 1) := min_le_left _ _
  have h2 : (a : ℤ) + (r : ℤ) * (2 * (a : ℤ) - 1) + a ≤
      (a : ℤ) + ((p : ℤ) - 2) * (2 * (a : ℤ) - 1) + a := by nlinarith
  have h3 : (a : ℤ) + ((p : ℤ) - 2) * (2 * (a : ℤ) - 1) + a =
      ((p : ℤ) - 1) * (2 * (a : ℤ) - 1) + 1 := by ring
  have h4 : (r : ℤ) + 1 ≤ (r' : ℤ) := by omega
  have h5 : (a : ℤ) + (r : ℤ) * (2 * (a : ℤ) - 1) + a ≤
      (a : ℤ) + ((r : ℤ) + 1) * (2 * (a : ℤ) - 1) := by nlinarith
  have h6 : (a : ℤ) + ((r : ℤ) + 1) * (2 * (a : ℤ) - 1) ≤
      (a : ℤ) + (r' : ℤ) * (2 * (a : ℤ) - 1) := by nlinarith
  exact le_min (by linarith) (by linarith)

private lemma rectGridStart_cover {N a : ℕ} (ha : 1 ≤ a) (hN : a ≤ N) {x : ℤ}
    (hx1 : 1 ≤ x) (hxN : x ≤ (N : ℤ) - a + 1) :
    ∃ r < (N + a - 1) / (2 * a - 1),
      ¬ Disjoint (Finset.Icc x (x + a - 1))
        (Finset.Icc (rectGridStart N a r) (rectGridStart N a r + a - 1)) := by
  set p := (N + a - 1) / (2 * a - 1)
  have hspec := ceil_rect_spec N a ha hN
  change 1 ≤ p ∧ ((p : ℤ) - 1) * (2 * (a : ℤ) - 1) < (N : ℤ) - a + 1 ∧
    (N : ℤ) - a + 1 ≤ (p : ℤ) * (2 * (a : ℤ) - 1) at hspec
  obtain ⟨hp1, hlt_int, hle_int⟩ := hspec
  by_contra hnone
  push Not at hnone
  have hsplit : ∀ r < p, rectGridStart N a r + a - 1 < x ∨ x + a - 1 < rectGridStart N a r := by
    intro r hr
    have hdisj := hnone r hr
    by_contra hboth
    push Not at hboth
    have hw : max x (rectGridStart N a r) ∈
        Finset.Icc x (x + a - 1) ∩
          Finset.Icc (rectGridStart N a r) (rectGridStart N a r + a - 1) := by
      rw [Finset.mem_inter, Finset.mem_Icc, Finset.mem_Icc]
      omega
    exact Finset.notMem_empty _ (Finset.disjoint_iff_inter_eq_empty.mp hdisj ▸ hw)
  have h0 : rectGridStart N a 0 + a - 1 < x := by
    rcases hsplit 0 hp1 with h | h
    · exact h
    · exfalso
      have hmin := min_le_left (a : ℤ) ((N : ℤ) - a + 1)
      dsimp [rectGridStart] at h
      omega
  have hp_last : x + a - 1 < rectGridStart N a (p - 1) := by
    rcases hsplit (p - 1) (by omega) with h | h
    · exfalso
      have hlast : (N : ℤ) - a + 1 ≤ rectGridStart N a (p - 1) + a - 1 := by
        dsimp [rectGridStart]
        have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        rw [hcast]
        rcases le_total ((a : ℤ) + ((p : ℤ) - 1) * (2 * (a : ℤ) - 1)) ((N : ℤ) - a + 1) with
            hle | hge
        · rw [min_eq_left hle]; nlinarith
        · rw [min_eq_right hge]; omega
      omega
    · exact h
  let S := (Finset.range p).filter fun r ↦ rectGridStart N a r + a - 1 < x
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp1, h0⟩⟩
  let r := S.max' hSne
  have hr_mem : r ∈ S := Finset.max'_mem S hSne
  have hr_lt : r < p := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
  have hr_left : rectGridStart N a r + a - 1 < x := (Finset.mem_filter.mp hr_mem).2
  have hr_ne : r ≠ p - 1 := fun heq ↦ by rw [heq] at hr_left; omega
  have hr1_lt : r + 1 < p := by omega
  have hr1_not : r + 1 ∉ S := fun hm ↦ by have := Finset.le_max' S (r + 1) hm; omega
  have hr1_right : x + a - 1 < rectGridStart N a (r + 1) := by
    rcases hsplit (r + 1) hr1_lt with h | h
    · exact False.elim (hr1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1_lt, h⟩))
    · exact h
  have hxr_eq : rectGridStart N a r = (a : ℤ) + (r : ℤ) * (2 * (a : ℤ) - 1) := by
    dsimp [rectGridStart]
    apply min_eq_left
    have hr_le : (r : ℤ) ≤ (p : ℤ) - 2 := by omega
    have hpos : (0 : ℤ) ≤ 2 * (a : ℤ) - 1 := by omega
    have h1 : (a : ℤ) + (r : ℤ) * (2 * (a : ℤ) - 1) ≤
        (a : ℤ) + ((p : ℤ) - 2) * (2 * (a : ℤ) - 1) := by nlinarith
    have h2 : (a : ℤ) + ((p : ℤ) - 2) * (2 * (a : ℤ) - 1) =
        ((p : ℤ) - 1) * (2 * (a : ℤ) - 1) - (a : ℤ) + 1 := by ring
    omega
  have hgap : rectGridStart N a (r + 1) - rectGridStart N a r ≤ 2 * (a : ℤ) - 1 := by
    rw [hxr_eq]
    dsimp [rectGridStart]
    have hle := min_le_left ((a : ℤ) + ((r + 1 : ℕ) : ℤ) * (2 * (a : ℤ) - 1)) ((N : ℤ) - a + 1)
    have hcast : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
    rw [hcast] at hle
    linarith
  omega

private lemma rectTestStart_bounds {N a r : ℕ} (ha : 1 ≤ a) (hN : a ≤ N)
    (hr : r < (N + a - 1) / (2 * a - 1)) :
    1 ≤ rectTestStart a r ∧ rectTestStart a r ≤ (N : ℤ) - a + 1 := by
  set p := (N + a - 1) / (2 * a - 1)
  have hspec := ceil_rect_spec N a ha hN
  change 1 ≤ p ∧ ((p : ℤ) - 1) * (2 * (a : ℤ) - 1) < (N : ℤ) - a + 1 ∧
    (N : ℤ) - a + 1 ≤ (p : ℤ) * (2 * (a : ℤ) - 1) at hspec
  obtain ⟨_, hlt_int, _⟩ := hspec
  dsimp [rectTestStart]
  have hpos : (0 : ℤ) ≤ 2 * (a : ℤ) - 1 := by omega
  have hr_le : (r : ℤ) ≤ (p : ℤ) - 1 := by omega
  have hmul : (r : ℤ) * (2 * (a : ℤ) - 1) ≤ ((p : ℤ) - 1) * (2 * (a : ℤ) - 1) := by nlinarith
  have hmul0 : (0 : ℤ) ≤ (r : ℤ) * (2 * (a : ℤ) - 1) :=
    mul_nonneg (Int.natCast_nonneg r) hpos
  exact ⟨by omega, by omega⟩

private lemma rectTestStart_unique {a r r' : ℕ} (ha : 1 ≤ a) {x : ℤ}
    (h1 : ¬ Disjoint (Finset.Icc (rectTestStart a r) (rectTestStart a r + a - 1))
      (Finset.Icc x (x + a - 1)))
    (h2 : ¬ Disjoint (Finset.Icc (rectTestStart a r') (rectTestStart a r' + a - 1))
      (Finset.Icc x (x + a - 1))) :
    r = r' := by
  by_contra hne
  wlog hlt : r < r' with H
  · exact H ha h2 h1 (Ne.symm hne) (by omega)
  rw [Finset.not_disjoint_iff] at h1 h2
  obtain ⟨z₁, hz₁1, hz₁2⟩ := h1
  obtain ⟨z₂, hz₂1, hz₂2⟩ := h2
  rw [Finset.mem_Icc] at hz₁1 hz₁2 hz₂1 hz₂2
  dsimp [rectTestStart] at hz₁1 hz₂1
  have hpos : (0 : ℤ) ≤ 2 * (a : ℤ) - 1 := by omega
  have hrr' : (r : ℤ) + 1 ≤ (r' : ℤ) := by omega
  have hstep : ((r : ℤ) + 1) * (2 * (a : ℤ) - 1) ≤ (r' : ℤ) * (2 * (a : ℤ) - 1) := by
    nlinarith
  have hlin : (r : ℤ) * (2 * (a : ℤ) - 1) + 2 * (a : ℤ) - 1 ≤
      (r' : ℤ) * (2 * (a : ℤ) - 1) := by linarith
  omega

/-- The explicit upper-bound fixed packing of $R_{a,b}$ on the $(ab) \times (ab)$ board
achieving size $\lceil (ab - a + 1)/(2a - 1)\rceil \lceil (ab - b + 1)/(2b - 1)\rceil$. -/
def rectFixedPacking (a b : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  let N := a * b
  let p := (N + a - 1) / (2 * a - 1)
  let q := (N + b - 1) / (2 * b - 1)
  (Finset.range p ×ˢ Finset.range q).image fun rs ↦
    shiftPolyomino (rectPoly a b) (rectGridStart N a rs.1 - 1) (rectGridStart N b rs.2 - 1)

/-- Definitional unfolding of `rectFixedPacking`. -/
lemma rectFixedPacking_def (a b : ℕ) :
    rectFixedPacking a b =
      (Finset.range ((a * b + a - 1) / (2 * a - 1)) ×ˢ
          Finset.range ((a * b + b - 1) / (2 * b - 1))).image fun rs ↦
        shiftPolyomino (rectPoly a b)
          (rectGridStart (a * b) a rs.1 - 1) (rectGridStart (a * b) b rs.2 - 1) := rfl

/-- Cardinality of `rectFixedPacking a b` for $a, b \ge 2$. -/
lemma card_rectFixedPacking {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (rectFixedPacking a b).card =
      ((a * b + a - 1) / (2 * a - 1)) * ((a * b + b - 1) / (2 * b - 1)) := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hNa : a ≤ a * b := Nat.le_mul_of_pos_right a hb1
  have hNb : b ≤ a * b := Nat.le_mul_of_pos_left b ha1
  dsimp [rectFixedPacking]
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_range, Finset.card_range]
  · intro rs₁ hrs₁ rs₂ hrs₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrs₁ hrs₂
    have hmem1 : (rectGridStart (a * b) a rs₁.1, rectGridStart (a * b) b rs₁.2) ∈
        shiftPolyomino (rectPoly a b)
          (rectGridStart (a * b) a rs₁.1 - 1) (rectGridStart (a * b) b rs₁.2 - 1) := by
      rw [mem_shiftPolyomino_rectPoly]; omega
    dsimp only at heq
    rw [heq, mem_shiftPolyomino_rectPoly] at hmem1
    have hmem2 : (rectGridStart (a * b) a rs₂.1, rectGridStart (a * b) b rs₂.2) ∈
        shiftPolyomino (rectPoly a b)
          (rectGridStart (a * b) a rs₂.1 - 1) (rectGridStart (a * b) b rs₂.2 - 1) := by
      rw [mem_shiftPolyomino_rectPoly]; omega
    rw [← heq, mem_shiftPolyomino_rectPoly] at hmem2
    have hxeq : rectGridStart (a * b) a rs₁.1 = rectGridStart (a * b) a rs₂.1 := by omega
    have hyeq : rectGridStart (a * b) b rs₁.2 = rectGridStart (a * b) b rs₂.2 := by omega
    have hr1 : rs₁.1 = rs₂.1 := by
      rcases lt_trichotomy rs₁.1 rs₂.1 with hlt | heqr | hgt
      · have hs := rectGridStart_step_lt ha1 hNa hlt hrs₂.1; omega
      · exact heqr
      · have hs := rectGridStart_step_lt ha1 hNa hgt hrs₁.1; omega
    have hr2 : rs₁.2 = rs₂.2 := by
      rcases lt_trichotomy rs₁.2 rs₂.2 with hlt | heqr | hgt
      · have hs := rectGridStart_step_lt hb1 hNb hlt hrs₂.2; omega
      · exact heqr
      · have hs := rectGridStart_step_lt hb1 hNb hgt hrs₁.2; omega
    exact Prod.ext hr1 hr2

/-- `rectFixedPacking a b` is a valid fixed packing of `rectPoly a b` on
`squareBoardFinset (a * b)` for all $a, b \ge 2$. -/
lemma isFixedPacking_rectFixedPacking {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsFixedPacking (squareBoardFinset (a * b)) (rectPoly a b) (rectFixedPacking a b) := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hNa : a ≤ a * b := Nat.le_mul_of_pos_right a hb1
  have hNb : b ≤ a * b := Nat.le_mul_of_pos_left b ha1
  rw [isFixedPacking_iff_of_nonempty (rectPoly_nonempty ha1 hb1)]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro Q hQ
    dsimp [rectFixedPacking] at hQ
    obtain ⟨rs, _, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨rectGridStart (a * b) a rs.1 - 1, rectGridStart (a * b) b rs.2 - 1, rfl⟩
  · intro Q hQ v hv
    dsimp [rectFixedPacking] at hQ
    obtain ⟨rs, _, rfl⟩ := Finset.mem_image.mp hQ
    rw [mem_shiftPolyomino_rectPoly] at hv
    rw [mem_squareBoardFinset]
    have hbx := rectGridStart_bounds ha1 hNa rs.1
    have hby := rectGridStart_bounds hb1 hNb rs.2
    push_cast [Nat.cast_mul]
    omega
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    dsimp [rectFixedPacking] at hQ₁ hQ₂
    obtain ⟨rs₁, hrs₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
    obtain ⟨rs₂, hrs₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrs₁ hrs₂
    have hrs_ne : rs₁ ≠ rs₂ := fun h ↦ hne (congrArg (fun rs : ℕ × ℕ ↦
      shiftPolyomino (rectPoly a b)
        (rectGridStart (a * b) a rs.1 - 1) (rectGridStart (a * b) b rs.2 - 1)) h)
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_shiftPolyomino_rectPoly] at hv₁ hv₂
    have h1 : rs₁.1 ≠ rs₂.1 ∨ rs₁.2 ≠ rs₂.2 := by
      rcases eq_or_ne rs₁.1 rs₂.1 with h1 | h1
      · exact Or.inr fun h2 ↦ hrs_ne (Prod.ext h1 h2)
      · exact Or.inl h1
    rcases h1 with hne1 | hne2
    · rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have hs := rectGridStart_step_lt ha1 hNa hlt hrs₂.1; omega
      · have hs := rectGridStart_step_lt ha1 hNa hgt hrs₁.1; omega
    · rcases lt_or_gt_of_ne hne2 with hlt | hgt
      · have hs := rectGridStart_step_lt hb1 hNb hlt hrs₂.2; omega
      · have hs := rectGridStart_step_lt hb1 hNb hgt hrs₁.2; omega
  · intro Q hPQ hQB
    obtain ⟨x₀, y₀, rfl⟩ := fixedEquiv_rectPoly_iff.mp hPQ
    have hcb := rect_corner_bounds ha1 hb1 hQB
    obtain ⟨r, hr, hrx⟩ := rectGridStart_cover ha1 hNa hcb.1 (by omega)
    obtain ⟨s, hs, hry⟩ := rectGridStart_cover hb1 hNb hcb.2.2.1 (by omega)
    obtain ⟨vx, hvx1, hvx2⟩ := Finset.not_disjoint_iff.mp hrx
    obtain ⟨vy, hvy1, hvy2⟩ := Finset.not_disjoint_iff.mp hry
    rw [Finset.mem_Icc] at hvx1 hvx2 hvy1 hvy2
    refine ⟨shiftPolyomino (rectPoly a b) (rectGridStart (a * b) a r - 1)
        (rectGridStart (a * b) b s - 1), ?_, Finset.not_disjoint_iff.mpr ⟨(vx, vy), ?_, ?_⟩⟩
    · dsimp [rectFixedPacking]
      exact Finset.mem_image.mpr ⟨(r, s), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hr, Finset.mem_range.mpr hs⟩, rfl⟩
    · rw [mem_shiftPolyomino_rectPoly]; omega
    · rw [mem_shiftPolyomino_rectPoly]; omega

/-- Pure natural-number division form of the clumsy fixed packing number for $a, b \ge 2$:
$cp^{fix}(R_{a,b}) = \lfloor (ab + a - 1) / (2a - 1) \rfloor
\lfloor (ab + b - 1) / (2b - 1) \rfloor$. -/
theorem cpFixed_rectPoly_nat_div {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    cpFixed (rectPoly a b) =
      ((a * b + a - 1) / (2 * a - 1)) * ((a * b + b - 1) / (2 * b - 1)) := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hNa : a ≤ a * b := Nat.le_mul_of_pos_right a hb1
  have hNb : b ≤ a * b := Nat.le_mul_of_pos_left b ha1
  rw [cpFixed_def, card_rectPoly]
  refine le_antisymm ?_ ?_
  · calc cpFixedOn (squareBoardFinset (a * b)) (rectPoly a b)
        ≤ (rectFixedPacking a b).card :=
          cpFixedOn_le_of_isFixedPacking (isFixedPacking_rectFixedPacking ha hb)
      _ = ((a * b + a - 1) / (2 * a - 1)) * ((a * b + b - 1) / (2 * b - 1)) :=
          card_rectFixedPacking ha hb
  · refine le_cpFixedOn_of_forall fun ℙ hℙ ↦ ?_
    classical
    have hcov := (isFixedPacking_iff_of_nonempty (rectPoly_nonempty ha1 hb1) ℙ).mp hℙ
    set p := (a * b + a - 1) / (2 * a - 1)
    set q := (a * b + b - 1) / (2 * b - 1)
    let R : Fin p × Fin q → Finset (ℤ × ℤ) := fun rs ↦
      shiftPolyomino (rectPoly a b) (rectTestStart a rs.1 - 1) (rectTestStart b rs.2 - 1)
    have hR_fit : ∀ rs : Fin p × Fin q,
        FixedEquiv (rectPoly a b) (R rs) ∧ R rs ⊆ squareBoardFinset (a * b) := fun rs ↦
      ⟨⟨rectTestStart a rs.1 - 1, rectTestStart b rs.2 - 1, rfl⟩, fun v hv ↦ by
        rw [mem_shiftPolyomino_rectPoly] at hv
        rw [mem_squareBoardFinset]
        have hx := rectTestStart_bounds ha1 hNa rs.1.isLt
        have hy := rectTestStart_bounds hb1 hNb rs.2.isLt
        push_cast [Nat.cast_mul]; omega⟩
    have hchoose : ∀ rs : Fin p × Fin q, ∃ Q ∈ ℙ, ¬ Disjoint (R rs) Q :=
      fun rs ↦ hcov.2.2 (R rs) (hR_fit rs).1 (hR_fit rs).2
    let f : Fin p × Fin q → ℙ := fun rs ↦ ⟨(hchoose rs).choose, (hchoose rs).choose_spec.1⟩
    have hf_inj : Function.Injective f := by
      intro rs₁ rs₂ hfeq
      have hQeq : (hchoose rs₁).choose = (hchoose rs₂).choose := congrArg Subtype.val hfeq
      set Q := (hchoose rs₁).choose
      obtain ⟨x₀, y₀, hQ_eq⟩ := fixedEquiv_rectPoly_iff.mp (hℙ.1 Q (hchoose rs₁).choose_spec.1)
      have hnd1 : ¬ Disjoint (R rs₁) Q := (hchoose rs₁).choose_spec.2
      have hnd2 : ¬ Disjoint (R rs₂) Q := hQeq ▸ (hchoose rs₂).choose_spec.2
      rw [hQ_eq, Finset.not_disjoint_iff] at hnd1 hnd2
      obtain ⟨v₁, hv₁R, hv₁Q⟩ := hnd1
      obtain ⟨v₂, hv₂R, hv₂Q⟩ := hnd2
      rw [mem_shiftPolyomino_rectPoly] at hv₁R hv₁Q hv₂R hv₂Q
      have mkIcc : ∀ (u x : ℤ) (n : ℕ) (z : ℤ),
          u ≤ z → z ≤ u + n - 1 → x ≤ z → z ≤ x + n - 1 →
          ¬ Disjoint (Finset.Icc u (u + n - 1)) (Finset.Icc x (x + n - 1)) :=
        fun _ _ _ z h1 h2 h3 h4 ↦ Finset.not_disjoint_iff.mpr
          ⟨z, Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨h3, h4⟩⟩
      exact Prod.ext
        (Fin.ext (rectTestStart_unique ha1
          (mkIcc (rectTestStart a rs₁.1) x₀ a v₁.1 (by omega) (by omega) (by omega) (by omega))
          (mkIcc (rectTestStart a rs₂.1) x₀ a v₂.1 (by omega) (by omega) (by omega) (by omega))))
        (Fin.ext (rectTestStart_unique hb1
          (mkIcc (rectTestStart b rs₁.2) y₀ b v₁.2 (by omega) (by omega) (by omega) (by omega))
          (mkIcc (rectTestStart b rs₂.2) y₀ b v₂.2 (by omega) (by omega) (by omega) (by omega))))
    calc p * q = Fintype.card (Fin p × Fin q) := by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      _ ≤ Fintype.card ℙ := Fintype.card_le_of_injective f hf_inj
      _ = ℙ.card := Fintype.card_coe ℙ

/-- **Clumsy Fixed Packing of Rectangular Polyominoes ($a, b \ge 2$)**:
$cp^{fix}(R_{a,b}) = \left\lceil \frac{ab - a + 1}{2a - 1} \right\rceil
\left\lceil \frac{ab - b + 1}{2b - 1} \right\rceil$. -/
theorem cpFixed_rectPoly {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    cpFixed (rectPoly a b) =
      ⌈((a * b : ℝ) - a + 1) / (2 * a - 1)⌉₊ *
        ⌈((a * b : ℝ) - b + 1) / (2 * b - 1)⌉₊ := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hpa := ceil_rect_eq (a * b) a ha1 (Nat.le_mul_of_pos_right a hb1)
  have hpb := ceil_rect_eq (a * b) b hb1 (Nat.le_mul_of_pos_left b ha1)
  rw [Nat.cast_mul] at hpa hpb
  rw [cpFixed_rectPoly_nat_div ha hb, hpa, hpb]

end FixedRectangular

/-! ### Verified bounds for free rectangular polyominoes ($R_{3,6}$ and $R_{3,9}$) -/

section FreeRectangularBounds

/-- The clumsy fixed packing number of $R_{3,6}$ is $8$. -/
theorem cpFixed_rectPoly_three_six : cpFixed (rectPoly 3 6) = 8 := by
  rw [cpFixed_rectPoly_nat_div (by decide) (by decide)]

/-- Explicit $8$-piece horizontal free packing of $R_{3,6}$ on the $18 \times 18$ board,
with column starts $\{3, 8, 13, 16\}$ and row starts $\{3, 11\}$. -/
def rectThreeSixFreePacking : Finset (Finset (ℤ × ℤ)) :=
  (({(2 : ℤ), 7, 12, 15} : Finset ℤ) ×ˢ ({(2 : ℤ), 10} : Finset ℤ)).image fun cd ↦
    shiftPolyomino (rectPoly 3 6) cd.1 cd.2

/-- Definitional unfolding of `rectThreeSixFreePacking`. -/
lemma rectThreeSixFreePacking_def :
    rectThreeSixFreePacking =
      (({(2 : ℤ), 7, 12, 15} : Finset ℤ) ×ˢ ({(2 : ℤ), 10} : Finset ℤ)).image fun cd ↦
        shiftPolyomino (rectPoly 3 6) cd.1 cd.2 := rfl

/-- `rectThreeSixFreePacking` has cardinality $8$. -/
lemma card_rectThreeSixFreePacking : rectThreeSixFreePacking.card = 8 := by
  dsimp [rectThreeSixFreePacking]
  rw [Finset.card_image_of_injOn]
  · decide
  · intro p₁ _ p₂ _ heq
    have hm1 : (p₁.1 + 1, p₁.2 + 1) ∈ shiftPolyomino (rectPoly 3 6) p₁.1 p₁.2 := by
      rw [mem_shiftPolyomino_rectPoly]; omega
    have hm2 : (p₂.1 + 1, p₂.2 + 1) ∈ shiftPolyomino (rectPoly 3 6) p₂.1 p₂.2 := by
      rw [mem_shiftPolyomino_rectPoly]; omega
    dsimp only at heq
    rw [heq, mem_shiftPolyomino_rectPoly] at hm1
    rw [← heq, mem_shiftPolyomino_rectPoly] at hm2
    exact Prod.ext (by omega) (by omega)

private lemma hits_threeSix_x {x₀ : ℤ} (hx : 1 ≤ x₀) (hx2 : x₀ + 2 ≤ 18) :
    ∃ x : ℤ, x₀ ≤ x ∧ x ≤ x₀ + 2 ∧
      ∃ c ∈ ({(2 : ℤ), 7, 12, 15} : Finset ℤ), c + 1 ≤ x ∧ x ≤ c + 3 := by
  by_cases ha : x₀ ≤ 5
  · exact ⟨max x₀ 3, le_max_left _ _, by omega, 2, by simp, by omega⟩
  · by_cases hb : x₀ ≤ 10
    · exact ⟨max x₀ 8, le_max_left _ _, by omega, 7, by simp, by omega⟩
    · by_cases hc : x₀ ≤ 15
      · exact ⟨max x₀ 13, le_max_left _ _, by omega, 12, by simp, by omega⟩
      · exact ⟨max x₀ 16, le_max_left _ _, by omega, 15, by simp, by omega⟩

private lemma hits_threeSix_y {y₀ : ℤ} (hy : 1 ≤ y₀) (hy2 : y₀ + 2 ≤ 18) :
    ∃ y : ℤ, y₀ ≤ y ∧ y ≤ y₀ + 2 ∧
      ∃ d ∈ ({(2 : ℤ), 10} : Finset ℤ), d + 1 ≤ y ∧ y ≤ d + 6 := by
  by_cases ha : y₀ ≤ 8
  · exact ⟨max y₀ 3, le_max_left _ _, by omega, 2, by simp, by omega⟩
  · exact ⟨max y₀ 11, le_max_left _ _, by omega, 10, by simp, by omega⟩

private lemma hit_threeSix_rect {w h : ℕ} (hw : 3 ≤ w) (hh : 3 ≤ h) {x₀ y₀ : ℤ}
    (hsub : shiftPolyomino (rectPoly w h) (x₀ - 1) (y₀ - 1) ⊆ squareBoardFinset 18) :
    ∃ R ∈ rectThreeSixFreePacking,
      ¬ Disjoint (shiftPolyomino (rectPoly w h) (x₀ - 1) (y₀ - 1)) R := by
  have hcb := rect_corner_bounds (by omega : 1 ≤ w) (by omega : 1 ≤ h) hsub
  obtain ⟨x, _, _, c, hc, _, _⟩ := hits_threeSix_x hcb.1 (by omega)
  obtain ⟨y, _, _, d, hd, _, _⟩ := hits_threeSix_y hcb.2.2.1 (by omega)
  refine ⟨shiftPolyomino (rectPoly 3 6) c d, ?_, Finset.not_disjoint_iff.mpr ⟨(x, y), ?_, ?_⟩⟩
  · dsimp [rectThreeSixFreePacking]
    exact Finset.mem_image.mpr ⟨(c, d), Finset.mem_product.mpr ⟨hc, hd⟩, rfl⟩
  · rw [mem_shiftPolyomino_rectPoly]; omega
  · rw [mem_shiftPolyomino_rectPoly]; omega

/-- `rectThreeSixFreePacking` is a free packing of $R_{3,6}$ on the $18 \times 18$ board. -/
lemma isFreePacking_rectThreeSixFreePacking :
    IsFreePacking (squareBoardFinset 18) (rectPoly 3 6) rectThreeSixFreePacking := by
  rw [isFreePacking_iff_of_nonempty (rectPoly_nonempty (by decide) (by decide))]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro Q hQ
    dsimp [rectThreeSixFreePacking] at hQ
    obtain ⟨cd, _, rfl⟩ := Finset.mem_image.mp hQ
    exact FixedEquiv.freeEquiv ⟨cd.1, cd.2, rfl⟩
  · intro Q hQ v hv
    dsimp [rectThreeSixFreePacking] at hQ
    obtain ⟨cd, hcd, rfl⟩ := Finset.mem_image.mp hQ
    rw [mem_shiftPolyomino_rectPoly] at hv
    rw [Finset.mem_product] at hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcd
    rw [mem_squareBoardFinset]; omega
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    dsimp [rectThreeSixFreePacking] at hQ₁ hQ₂
    obtain ⟨⟨c₁, d₁⟩, hcd₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
    obtain ⟨⟨c₂, d₂⟩, hcd₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
    rw [Finset.mem_product] at hcd₁ hcd₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcd₁ hcd₂
    have hcd_ne : (c₁, d₁) ≠ (c₂, d₂) := fun h ↦ hne (congrArg (fun p : ℤ × ℤ ↦
      shiftPolyomino (rectPoly 3 6) p.1 p.2) h)
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_shiftPolyomino_rectPoly] at hv₁ hv₂
    rcases hcd₁ with ⟨hc₁, hd₁⟩
    rcases hcd₂ with ⟨hc₂, hd₂⟩
    rcases hc₁ with rfl | rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl | rfl <;>
      rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl <;>
      first | exact hcd_ne rfl | omega
  · intro Q hPQ hQB
    rcases freeEquiv_rectPoly_iff.mp hPQ with hfix | hfix <;>
      obtain ⟨x₀, y₀, rfl⟩ := fixedEquiv_rectPoly_iff.mp hfix
    · exact hit_threeSix_rect (by decide) (by decide) hQB
    · exact hit_threeSix_rect (by decide) (by decide) hQB

/-- Verified upper bound for $R_{3,6}$: $cp^{free}(R_{3,6}) \le 8$. -/
theorem cpFree_rectPoly_three_six_le : cpFree (rectPoly 3 6) ≤ 8 := by
  rw [cpFree_def, card_rectPoly]
  calc cpFreeOn (squareBoardFinset 18) (rectPoly 3 6)
      ≤ rectThreeSixFreePacking.card :=
        cpFreeOn_le_of_isFreePacking isFreePacking_rectThreeSixFreePacking
    _ = 8 := card_rectThreeSixFreePacking

/-- The clumsy fixed packing number of $R_{3,9}$ is $10$. -/
theorem cpFixed_rectPoly_three_nine : cpFixed (rectPoly 3 9) = 10 := by
  rw [cpFixed_rectPoly_nat_div (by decide) (by decide)]

/-- Specification `(x₁, y₁, width, height)` for the $9$ pieces of the $R_{3,9}$ free packing. -/
def rectThreeNineData : Fin 9 → ℤ × ℤ × ℕ × ℕ := fun
  | ⟨0, _⟩ => (8, 3, 3, 9)
  | ⟨1, _⟩ => (17, 8, 9, 3)
  | ⟨2, _⟩ => (18, 17, 3, 9)
  | ⟨3, _⟩ => (3, 18, 9, 3)
  | ⟨4, _⟩ => (3, 9, 3, 9)
  | ⟨5, _⟩ => (11, 3, 9, 3)
  | ⟨6, _⟩ => (23, 11, 3, 9)
  | ⟨7, _⟩ => (9, 23, 9, 3)
  | ⟨8, _⟩ => (13, 10, 3, 9)

/-- Definitional unfolding of `rectThreeNineData`. -/
lemma rectThreeNineData_def (i : Fin 9) :
    rectThreeNineData i = match i with
      | ⟨0, _⟩ => (8, 3, 3, 9)
      | ⟨1, _⟩ => (17, 8, 9, 3)
      | ⟨2, _⟩ => (18, 17, 3, 9)
      | ⟨3, _⟩ => (3, 18, 9, 3)
      | ⟨4, _⟩ => (3, 9, 3, 9)
      | ⟨5, _⟩ => (11, 3, 9, 3)
      | ⟨6, _⟩ => (23, 11, 3, 9)
      | ⟨7, _⟩ => (9, 23, 9, 3)
      | ⟨8, _⟩ => (13, 10, 3, 9) := by
  fin_cases i <;> rfl

/-- The $i$-th lattice piece in the $9$-piece free packing of $R_{3,9}$. -/
def rectThreeNinePiece (i : Fin 9) : Finset (ℤ × ℤ) :=
  let t := rectThreeNineData i
  shiftPolyomino (rectPoly t.2.2.1 t.2.2.2) (t.1 - 1) (t.2.1 - 1)

/-- Definitional unfolding of `rectThreeNinePiece`. -/
lemma rectThreeNinePiece_def (i : Fin 9) :
    rectThreeNinePiece i =
      shiftPolyomino (rectPoly (rectThreeNineData i).2.2.1 (rectThreeNineData i).2.2.2)
        ((rectThreeNineData i).1 - 1) ((rectThreeNineData i).2.1 - 1) := rfl

/-- Explicit $9$-piece free packing of $R_{3,9}$ on the $27 \times 27$ board keeping $7 \times 8$
rectangular regions empty in all four corners. -/
def rectThreeNineFreePacking : Finset (Finset (ℤ × ℤ)) :=
  Finset.univ.image rectThreeNinePiece

/-- Definitional unfolding of `rectThreeNineFreePacking`. -/
lemma rectThreeNineFreePacking_def :
    rectThreeNineFreePacking = Finset.univ.image rectThreeNinePiece := rfl

private lemma rect39_disjoint_bool :
    ∀ i j : Fin 9, i ≠ j →
      (let a := rectThreeNineData i
       let b := rectThreeNineData j
       decide (a.1 + a.2.2.1 ≤ b.1 ∨ b.1 + b.2.2.1 ≤ a.1 ∨
         a.2.1 + a.2.2.2 ≤ b.2.1 ∨ b.2.1 + b.2.2.2 ≤ a.2.1)) = true := by
  decide

private lemma rect39_piece_disjoint {i j : Fin 9} (hne : i ≠ j) :
    Disjoint (rectThreeNinePiece i) (rectThreeNinePiece j) := by
  have h := decide_eq_true_eq.mp (rect39_disjoint_bool i j hne)
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  dsimp [rectThreeNinePiece] at hv1 hv2
  rw [mem_shiftPolyomino_rectPoly] at hv1 hv2
  omega

private lemma rect39_piece_nonempty (i : Fin 9) : (rectThreeNinePiece i).Nonempty := by
  have h : (rectThreeNineData i).2.2.1 ≥ 1 ∧ (rectThreeNineData i).2.2.2 ≥ 1 := by
    revert i; decide
  exact shiftPolyomino_nonempty.mpr (rectPoly_nonempty h.1 h.2)

/-- `rectThreeNineFreePacking` has cardinality $9$. -/
lemma card_rectThreeNineFreePacking : rectThreeNineFreePacking.card = 9 := by
  dsimp [rectThreeNineFreePacking]
  rw [Finset.card_image_of_injOn]
  · simp
  · intro i _ j _ heq
    by_contra hne
    have hdisj := rect39_piece_disjoint hne
    rw [heq, Finset.disjoint_self_iff_empty] at hdisj
    exact (rect39_piece_nonempty j).ne_empty hdisj

private lemma rect39_board_bool :
    ∀ i : Fin 9,
      decide (1 ≤ (rectThreeNineData i).1 ∧
        (rectThreeNineData i).1 + (rectThreeNineData i).2.2.1 - 1 ≤ 27 ∧
        1 ≤ (rectThreeNineData i).2.1 ∧
        (rectThreeNineData i).2.1 + (rectThreeNineData i).2.2.2 - 1 ≤ 27) = true := by
  decide

private lemma rect39_orient_bool :
    ∀ i : Fin 9,
      decide (((rectThreeNineData i).2.2.1 = 3 ∧ (rectThreeNineData i).2.2.2 = 9) ∨
        ((rectThreeNineData i).2.2.1 = 9 ∧ (rectThreeNineData i).2.2.2 = 3)) = true := by
  decide

private def rect39Covers (x₀ y₀ w h : ℕ) : Bool :=
  (List.finRange 9).any fun i ↦
    let t := rectThreeNineData i
    let x1 : ℤ := (x₀ : ℤ) + 1
    let y1 : ℤ := (y₀ : ℤ) + 1
    decide (max x1 t.1 ≤ min (x1 + w - 1) (t.1 + t.2.2.1 - 1) ∧
      max y1 t.2.1 ≤ min (y1 + h - 1) (t.2.1 + t.2.2.2 - 1))

private lemma rect39Covers_vert (x₀ : Fin 25) (y₀ : Fin 19) :
    rect39Covers x₀.1 y₀.1 3 9 = true := by
  by_cases h : x₀.1 < 13
  · exact (by decide : ∀ a : Fin 13, ∀ b : Fin 19, rect39Covers a.1 b.1 3 9 = true)
      ⟨x₀.1, h⟩ y₀
  · have hhi : ∀ a : Fin 12, ∀ b : Fin 19, rect39Covers (a.1 + 13) b.1 3 9 = true := by decide
    simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h)] using hhi ⟨x₀.1 - 13, by omega⟩ y₀

private lemma rect39Covers_horiz (x₀ : Fin 19) (y₀ : Fin 25) :
    rect39Covers x₀.1 y₀.1 9 3 = true := by
  by_cases h : y₀.1 < 13
  · exact (by decide : ∀ a : Fin 19, ∀ b : Fin 13, rect39Covers a.1 b.1 9 3 = true)
      x₀ ⟨y₀.1, h⟩
  · have hhi : ∀ a : Fin 19, ∀ b : Fin 12, rect39Covers a.1 (b.1 + 13) 9 3 = true := by decide
    simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h)] using hhi x₀ ⟨y₀.1 - 13, by omega⟩

private lemma exists_piece_not_disjoint_39 {x y : ℤ} {w h : ℕ}
    (hcov : rect39Covers (x - 1).toNat (y - 1).toNat w h = true)
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) :
    ∃ R ∈ rectThreeNineFreePacking,
      ¬ Disjoint (shiftPolyomino (rectPoly w h) (x - 1) (y - 1)) R := by
  dsimp [rect39Covers] at hcov
  rw [List.any_eq_true] at hcov
  obtain ⟨i, _, hi⟩ := hcov
  rw [decide_eq_true_eq] at hi
  have hx_eq : (((x - 1).toNat : ℤ) + 1) = x := by omega
  have hy_eq : (((y - 1).toNat : ℤ) + 1) = y := by omega
  rw [hx_eq, hy_eq] at hi
  refine ⟨rectThreeNinePiece i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
  rw [Finset.not_disjoint_iff]
  refine ⟨(max x (rectThreeNineData i).1, max y (rectThreeNineData i).2.1), ?_, ?_⟩
  · rw [mem_shiftPolyomino_rectPoly]; omega
  · dsimp [rectThreeNinePiece]; rw [mem_shiftPolyomino_rectPoly]; omega

/-- `rectThreeNineFreePacking` is a free packing of $R_{3,9}$ on the $27 \times 27$ board. -/
lemma isFreePacking_rectThreeNineFreePacking :
    IsFreePacking (squareBoardFinset 27) (rectPoly 3 9) rectThreeNineFreePacking := by
  rw [isFreePacking_iff_of_nonempty (rectPoly_nonempty (by decide) (by decide))]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro Q hQ
    dsimp [rectThreeNineFreePacking] at hQ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
    have hor := decide_eq_true_eq.mp (rect39_orient_bool i)
    rw [freeEquiv_rectPoly_iff]
    dsimp [rectThreeNinePiece]
    rcases hor with ⟨hw, hh⟩ | ⟨hw, hh⟩
    · rw [hw, hh]; exact Or.inl ⟨(rectThreeNineData i).1 - 1, (rectThreeNineData i).2.1 - 1, rfl⟩
    · rw [hw, hh]; exact Or.inr ⟨(rectThreeNineData i).1 - 1, (rectThreeNineData i).2.1 - 1, rfl⟩
  · intro Q hQ v hv
    dsimp [rectThreeNineFreePacking] at hQ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
    have hbd := decide_eq_true_eq.mp (rect39_board_bool i)
    dsimp [rectThreeNinePiece] at hv
    rw [mem_shiftPolyomino_rectPoly] at hv
    rw [mem_squareBoardFinset]; omega
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    dsimp [rectThreeNineFreePacking] at hQ₁ hQ₂
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
    exact rect39_piece_disjoint fun h ↦ hne (congrArg rectThreeNinePiece h)
  · intro Q hPQ hQB
    rcases freeEquiv_rectPoly_iff.mp hPQ with hfix | hfix <;>
      obtain ⟨x₀, y₀, rfl⟩ := fixedEquiv_rectPoly_iff.mp hfix
    · have hcb := rect_corner_bounds (by decide) (by decide) hQB
      exact exists_piece_not_disjoint_39
        (rect39Covers_vert ⟨(x₀ - 1).toNat, by omega⟩ ⟨(y₀ - 1).toNat, by omega⟩)
        hcb.1 hcb.2.2.1
    · have hcb := rect_corner_bounds (by decide) (by decide) hQB
      exact exists_piece_not_disjoint_39
        (rect39Covers_horiz ⟨(x₀ - 1).toNat, by omega⟩ ⟨(y₀ - 1).toNat, by omega⟩)
        hcb.1 hcb.2.2.1

private lemma rect39_corners_bool :
    ∀ i : Fin 9,
      let t := rectThreeNineData i
      decide ((t.1 + t.2.2.1 - 1 < 1 ∨ 7 < t.1 ∨ t.2.1 + t.2.2.2 - 1 < 1 ∨ 8 < t.2.1) ∧
        (t.1 + t.2.2.1 - 1 < 20 ∨ 27 < t.1 ∨ t.2.1 + t.2.2.2 - 1 < 1 ∨ 7 < t.2.1) ∧
        (t.1 + t.2.2.1 - 1 < 21 ∨ 27 < t.1 ∨ t.2.1 + t.2.2.2 - 1 < 20 ∨ 27 < t.2.1) ∧
        (t.1 + t.2.2.1 - 1 < 1 ∨ 8 < t.1 ∨ t.2.1 + t.2.2.2 - 1 < 21 ∨ 27 < t.2.1)) = true := by
  decide

/-- `rectThreeNineFreePacking` keeps $7 \times 8$ rectangular regions empty in all four corners of
the $27 \times 27$ board. -/
lemma rectThreeNineFreePacking_empty_corners :
    ∀ Q ∈ rectThreeNineFreePacking,
      Disjoint Q (Finset.Icc (1 : ℤ) 7 ×ˢ Finset.Icc (1 : ℤ) 8) ∧
      Disjoint Q (Finset.Icc (20 : ℤ) 27 ×ˢ Finset.Icc (1 : ℤ) 7) ∧
      Disjoint Q (Finset.Icc (21 : ℤ) 27 ×ˢ Finset.Icc (20 : ℤ) 27) ∧
      Disjoint Q (Finset.Icc (1 : ℤ) 8 ×ˢ Finset.Icc (21 : ℤ) 27) := by
  intro Q hQ
  dsimp [rectThreeNineFreePacking] at hQ
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
  have hc := decide_eq_true_eq.mp (rect39_corners_bool i)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro v hv hvc <;>
    dsimp [rectThreeNinePiece] at hv <;>
    rw [mem_shiftPolyomino_rectPoly] at hv <;>
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hvc <;>
    omega

/-- Verified upper bound for $R_{3,9}$: $cp^{free}(R_{3,9}) \le 9$. -/
theorem cpFree_rectPoly_three_nine_le : cpFree (rectPoly 3 9) ≤ 9 := by
  rw [cpFree_def, card_rectPoly]
  calc cpFreeOn (squareBoardFinset 27) (rectPoly 3 9)
      ≤ rectThreeNineFreePacking.card :=
        cpFreeOn_le_of_isFreePacking isFreePacking_rectThreeNineFreePacking
    _ = 9 := card_rectThreeNineFreePacking

end FreeRectangularBounds

end Papers.arxiv_2203_06675
