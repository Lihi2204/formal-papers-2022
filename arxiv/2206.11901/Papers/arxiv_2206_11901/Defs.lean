module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shoan, "Enumeration of Tableaux of
   Unusual Shapes", arXiv:2206.11901, https://arxiv.org/abs/2206.11901. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.FunLike.Fintype
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Skew
public import PaperLib.Analysis.SpecialFunctions.Racah
public import PaperLib.Order.Extension.LinearExtension
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy

/-!
# Definitions and Background for Tableaux of Battery Shapes

This module formalizes the foundational definitions and background results of Amir Shoan,
*Enumeration of Tableaux of Unusual Shapes* (`arXiv:2206.11901`,
`main.tex`, Sections 1, 2, 3, and 5.1):

1. **Battery shapes and truncated shapes**: `batteryCells` constructs the cell diagram
   $[\lambda, a, k]$ obtained by placing a column of length $a$ above the $k$-th column of a Young
   diagram $\lambda$; `IsLineConvex`, `IsTruncatedShape`, `IsTruncatedSkewShape`, and
   `isTruncatedSkewShape_batteryCells` formalize line-convex truncated shapes and verify that
   battery shapes are special truncated skew shapes.
2. **Standard Young tableaux and the Hook-Length Formula**: `CellSYT` and `BatterySYT` define
   standard Young tableaux on arbitrary finite cell diagrams and battery shapes, with canonical
   equivalences to `TauCeti.StandardYoungTableau`, `TauCeti.SkewStandardYoungTableau`, and
   poset linear extensions (`Order.linearExtensionCount`), together with the Frame–Robinson–Thrall
   Hook-Length Formula (`hook_length_formula`).
3. **Pochhammer symbols and multiple hypergeometric functions**: `pochhammer_eq_prod_range`
   relates rising factorials to `ascPochhammer`; `termMultipleHypergeom` and `multipleHypergeom`
   formalize the nested multiple hypergeometric function ${}_{[x_0,\ldots,x_r]}F_{[y_0,\ldots,y_r]}$
   with parameter dependence on outer summation indices, together with its terminating polynomial
   form and reduction to `Hypergeometric.generalized` in the one-row case.

## Main declarations

- `IsLineConvex`, `IsTruncatedShape`, `IsTruncatedSkewShape`, `batteryCells`,
  `isTruncatedSkewShape_batteryCells`: line-convex truncated shapes and battery cell diagrams.
- `CellSYT`, `BatterySYT`, `cellSYTCount`, `batteryCount`, `rectBatteryCount`: standard Young
  tableaux on cell diagrams and battery shapes and their enumerative counts.
- `hook_length_formula`, `hook_length_formula_field`: Frame–Robinson–Thrall Hook-Length Formula.
- `termMultipleHypergeom`, `multipleHypergeom`, `multipleHypergeom_eq_termMultipleHypergeom`,
  `multipleHypergeom_one_row`: nested multiple hypergeometric functions and their specializations.

## Source correspondence

- `main.tex:153-159` (Definition 1.1): `batteryCells`, `card_batteryCells`.
- `main.tex:160-166` (Definition 1.2): `CellSYT`, `BatterySYT`,
  `CellSYT.labelingOneBased`.
- `main.tex:238-250` (Definition 2.1): `CellSYT.equivStandardYoungTableau`,
  `cellSYTCount_cells_eq_standardCount`.
- `main.tex:253-260` (Proposition 2.2, `\cite[Theorem 3.10.2]{Sa}`): `hook_length_formula`,
  `hook_length_formula_field`, `hook_length_formula_partition`.
- `main.tex:292-298` (Definition 2.4): `CellSYT.equivSkewStandardYoungTableau`.
- `main.tex:314-317` (Definition 2.6): `IsLineConvex`, `IsTruncatedShape`, `IsTruncatedSkewShape`.
- `main.tex:350-354` (Subsection 2.5): `isTruncatedSkewShape_batteryCells`.
- `main.tex:368-396` (Definitions 3.1–3.2): `pochhammer_eq_prod_range`,
  `pochhammer_eq_choose_mul_factorial`.
- `main.tex:1881-1910` (Definition 5.1, Remarks 5.2–5.3): `termMultipleHypergeom`,
  `multipleHypergeom`, `multipleHypergeom_eq_termMultipleHypergeom`, `multipleHypergeom_one_row`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_11901

open Finset Nat

/-! ### 1. Line-Convex Truncated Shapes and Battery Shapes -/

section Shapes

/-- A finite set of grid cells `D : Finset (ℕ × ℕ)` is *line-convex* if whenever two cells of `D`
lie in the same row or the same column, every intermediate cell in that row or column also lies
in `D`. -/
def IsLineConvex (D : Finset (ℕ × ℕ)) : Prop :=
  (∀ i j₁ j₂ : ℕ, (i, j₁) ∈ D → (i, j₂) ∈ D → ∀ j : ℕ, j₁ ≤ j → j ≤ j₂ → (i, j) ∈ D) ∧
    (∀ j i₁ i₂ : ℕ, (i₁, j) ∈ D → (i₂, j) ∈ D → ∀ i : ℕ, i₁ ≤ i → i ≤ i₂ → (i, j) ∈ D)

/-- Definitional unfolding of `IsLineConvex`. -/
theorem isLineConvex_def (D : Finset (ℕ × ℕ)) :
    IsLineConvex D =
      ((∀ i j₁ j₂ : ℕ, (i, j₁) ∈ D → (i, j₂) ∈ D → ∀ j : ℕ, j₁ ≤ j → j ≤ j₂ → (i, j) ∈ D) ∧
        (∀ j i₁ i₂ : ℕ, (i₁, j) ∈ D → (i₂, j) ∈ D → ∀ i : ℕ, i₁ ≤ i → i ≤ i₂ → (i, j) ∈ D)) := by
  rfl

/-- Characterization of `IsLineConvex`. -/
@[simp, grind =]
theorem isLineConvex_iff (D : Finset (ℕ × ℕ)) :
    IsLineConvex D ↔
      (∀ i j₁ j₂ : ℕ, (i, j₁) ∈ D → (i, j₂) ∈ D → ∀ j : ℕ, j₁ ≤ j → j ≤ j₂ → (i, j) ∈ D) ∧
        (∀ j i₁ i₂ : ℕ, (i₁, j) ∈ D → (i₂, j) ∈ D → ∀ i : ℕ, i₁ ≤ i → i ≤ i₂ → (i, j) ∈ D) := by
  rfl

/-- Every Young diagram is line-convex. -/
theorem isLineConvex_youngDiagram (μ : YoungDiagram) : IsLineConvex μ.cells := by
  refine ⟨fun i _ j₂ _ hj₂ j _ hjj₂ ↦ ?_, fun j _ i₂ _ hi₂ i _ hii₂ ↦ ?_⟩
  · rw [YoungDiagram.mem_cells] at hj₂ ⊢
    exact μ.up_left_mem le_rfl hjj₂ hj₂
  · rw [YoungDiagram.mem_cells] at hi₂ ⊢
    exact μ.up_left_mem hii₂ le_rfl hi₂

/-- Every skew Young diagram `outer / inner` is line-convex. -/
theorem isLineConvex_skewDiagram (inner outer : YoungDiagram) :
    IsLineConvex (outer.cells \ inner.cells) := by
  refine ⟨fun i j₁ j₂ hj₁ hj₂ j hj₁j hjj₂ ↦ ?_, fun j i₁ i₂ hi₁ hi₂ i hi₁i hii₂ ↦ ?_⟩
  · rw [mem_sdiff] at hj₁ hj₂ ⊢
    exact ⟨(isLineConvex_youngDiagram outer).1 i j₁ j₂ hj₁.1 hj₂.1 j hj₁j hjj₂,
      fun hmem ↦ hj₁.2 (inner.up_left_mem le_rfl hj₁j ((YoungDiagram.mem_cells _).mp hmem))⟩
  · rw [mem_sdiff] at hi₁ hi₂ ⊢
    exact ⟨(isLineConvex_youngDiagram outer).2 j i₁ i₂ hi₁.1 hi₂.1 i hi₁i hii₂,
      fun hmem ↦ hi₁.2 (inner.up_left_mem hi₁i le_rfl ((YoungDiagram.mem_cells _).mp hmem))⟩

/-- A *truncated ordinary shape* is a line-convex cell diagram obtained from a Young diagram `μ`
by deleting an upper-right (northeastern) corner subset `μ.cells \ D` (closed under moving north
`d.1 ≤ c.1` and east `c.2 ≤ d.2` within `μ.cells`). -/
def IsTruncatedShape (D : Finset (ℕ × ℕ)) : Prop :=
  ∃ μ : YoungDiagram, D ⊆ μ.cells ∧ IsLineConvex D ∧
    ∀ c ∈ μ.cells \ D, ∀ d ∈ μ.cells, d.1 ≤ c.1 → c.2 ≤ d.2 → d ∈ μ.cells \ D

/-- Definitional unfolding of `IsTruncatedShape`. -/
theorem isTruncatedShape_def (D : Finset (ℕ × ℕ)) :
    IsTruncatedShape D =
      (∃ μ : YoungDiagram, D ⊆ μ.cells ∧ IsLineConvex D ∧
        ∀ c ∈ μ.cells \ D, ∀ d ∈ μ.cells, d.1 ≤ c.1 → c.2 ≤ d.2 → d ∈ μ.cells \ D) := by
  rfl

/-- A *truncated skew shape* is a line-convex cell diagram obtained from a skew Young diagram
`outer \ inner` by deleting an upper-right (northeastern) corner subset (closed under moving north
`d.1 ≤ c.1` and east `c.2 ≤ d.2` within `outer.cells \ inner.cells`). -/
def IsTruncatedSkewShape (D : Finset (ℕ × ℕ)) : Prop :=
  ∃ inner outer : YoungDiagram, inner ≤ outer ∧ D ⊆ outer.cells \ inner.cells ∧
    IsLineConvex D ∧
    ∀ c ∈ (outer.cells \ inner.cells) \ D, ∀ d ∈ outer.cells \ inner.cells,
      d.1 ≤ c.1 → c.2 ≤ d.2 → d ∈ (outer.cells \ inner.cells) \ D

/-- Definitional unfolding of `IsTruncatedSkewShape`. -/
theorem isTruncatedSkewShape_def (D : Finset (ℕ × ℕ)) :
    IsTruncatedSkewShape D =
      (∃ inner outer : YoungDiagram, inner ≤ outer ∧ D ⊆ outer.cells \ inner.cells ∧
        IsLineConvex D ∧
        ∀ c ∈ (outer.cells \ inner.cells) \ D, ∀ d ∈ outer.cells \ inner.cells,
          d.1 ≤ c.1 → c.2 ≤ d.2 → d ∈ (outer.cells \ inner.cells) \ D) := by
  rfl

/-- Every truncated ordinary shape is a truncated skew shape with empty inner diagram `⊥`. -/
theorem IsTruncatedShape.isTruncatedSkewShape {D : Finset (ℕ × ℕ)} (h : IsTruncatedShape D) :
    IsTruncatedSkewShape D := by
  obtain ⟨μ, hsub, hconv, hne⟩ := h
  refine ⟨⊥, μ, bot_le, ?_, hconv, ?_⟩
  · simpa using hsub
  · simpa using hne

/-- The cell diagram of the **battery shape** `[μ, a, k]`, obtained from a Young diagram `μ` by
placing a column of `a` cells above the upper cell of the `k`-th column (`1 ≤ k ≤ μ.rowLen 0`,
corresponding to 0-based column index `k - 1`). -/
def batteryCells (μ : YoungDiagram) (a k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.univ.map ⟨fun i : Fin a ↦ (i.1, k - 1), fun _ _ h ↦ Fin.ext (Prod.mk.inj h).1⟩) ∪
    (μ.cells.map ⟨fun c : ℕ × ℕ ↦ (c.1 + a, c.2),
      fun _ _ h ↦ Prod.ext (Nat.add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩)

/-- Membership characterization for `batteryCells μ a k`. -/
@[simp, grind =]
theorem mem_batteryCells_iff {μ : YoungDiagram} {a k : ℕ} {c : ℕ × ℕ} :
    c ∈ batteryCells μ a k ↔
      (c.1 < a ∧ c.2 = k - 1) ∨ (a ≤ c.1 ∧ (c.1 - a, c.2) ∈ μ) := by
  change c ∈ (Finset.univ.map _) ∪ (μ.cells.map _) ↔ _
  simp only [mem_union, mem_map, mem_univ, true_and, YoungDiagram.mem_cells]
  constructor
  · rintro (⟨i, hi⟩ | ⟨⟨r, s⟩, hrs, hrs_eq⟩)
    · change (i.1, k - 1) = c at hi
      subst hi
      exact Or.inl ⟨i.2, rfl⟩
    · change (r + a, s) = c at hrs_eq
      subst hrs_eq
      exact Or.inr ⟨Nat.le_add_left a r, by simpa using hrs⟩
  · rintro (⟨hi, hc2⟩ | ⟨ha, hmem⟩)
    · exact Or.inl ⟨⟨c.1, hi⟩, Prod.ext rfl hc2.symm⟩
    · exact Or.inr ⟨(c.1 - a, c.2), hmem, Prod.ext (Nat.sub_add_cancel ha) rfl⟩

/-- The battery shape `[μ, a, k]` has size `μ.card + a`. -/
@[simp, grind =]
theorem card_batteryCells (μ : YoungDiagram) (a k : ℕ) :
    (batteryCells μ a k).card = μ.card + a := by
  have hdisj : Disjoint
      (Finset.univ.map ⟨fun i : Fin a ↦ (i.1, k - 1), fun _ _ h ↦ Fin.ext (Prod.mk.inj h).1⟩)
      (μ.cells.map ⟨fun c : ℕ × ℕ ↦ (c.1 + a, c.2),
        fun _ _ h ↦ Prod.ext (Nat.add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩) := by
    rw [disjoint_left]
    intro c hc₁ hc₂
    obtain ⟨i, _, rfl⟩ := mem_map.mp hc₁
    obtain ⟨d, _, hd⟩ := mem_map.mp hc₂
    have h1 : d.1 + a = i.1 := (Prod.mk.inj hd).1
    omega
  change ((Finset.univ.map _) ∪ (μ.cells.map _)).card = μ.card + a
  rw [card_union_of_disjoint hdisj, card_map, card_map, Finset.card_fin, add_comm]

/-- Adding a column of length `0` leaves `μ.cells` unchanged. -/
@[simp, grind =]
theorem batteryCells_zero (μ : YoungDiagram) (k : ℕ) :
    batteryCells μ 0 k = μ.cells := by
  ext ⟨i, j⟩
  simp

/-- Every battery shape `[μ, a, k]` with `1 ≤ k` and `k ≤ μ.rowLen 0` is line-convex. -/
theorem isLineConvex_batteryCells {μ : YoungDiagram} {a k : ℕ} (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ μ.rowLen 0) : IsLineConvex (batteryCells μ a k) := by
  have htop : (0, k - 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  refine ⟨fun i j₁ j₂ hj₁ hj₂ j hj₁j hjj₂ ↦ ?_, fun j i₁ i₂ hi₁ hi₂ i hi₁i hii₂ ↦ ?_⟩
  · rw [mem_batteryCells_iff] at hj₁ hj₂ ⊢
    rcases hj₁ with ⟨hi, rfl⟩ | ⟨ha, _⟩
    · rcases hj₂ with ⟨_, hj₂eq⟩ | ⟨ha, _⟩
      · exact Or.inl ⟨hi, by omega⟩
      · omega
    · rcases hj₂ with ⟨hi, _⟩ | ⟨_, hmem₂⟩
      · omega
      · exact Or.inr ⟨ha, μ.up_left_mem le_rfl hjj₂ hmem₂⟩
  · rw [mem_batteryCells_iff] at hi₁ hi₂ ⊢
    rcases hi₁ with ⟨_, rfl⟩ | ⟨ha₁, hmem₁⟩
    · rcases hi₂ with ⟨hi₂, _⟩ | ⟨ha₂, hmem₂⟩
      · exact Or.inl ⟨lt_of_le_of_lt hii₂ hi₂, rfl⟩
      · by_cases hia : i < a
        · exact Or.inl ⟨hia, rfl⟩
        · push Not at hia
          exact Or.inr ⟨hia, μ.up_left_mem (Nat.sub_le_sub_right hii₂ a) le_rfl hmem₂⟩
    · rcases hi₂ with ⟨hi₂, _⟩ | ⟨_, hmem₂⟩
      · omega
      · exact Or.inr ⟨le_trans ha₁ hi₁i, μ.up_left_mem (Nat.sub_le_sub_right hii₂ a) le_rfl hmem₂⟩

/-- Every battery shape `[μ, a, k]` satisfies the rectangle-corner inclusion property: comparable
cells `c₁ ≤ c₂` have either `(c₁.1, c₂.2)` or `(c₂.1, c₁.2)` in the battery shape. -/
theorem batteryCells_rect_property {μ : YoungDiagram} {a k : ℕ} {c₁ c₂ : ℕ × ℕ}
    (hc₁ : c₁ ∈ batteryCells μ a k) (hc₂ : c₂ ∈ batteryCells μ a k) (hle : c₁ ≤ c₂) :
    (c₁.1, c₂.2) ∈ batteryCells μ a k ∨ (c₂.1, c₁.2) ∈ batteryCells μ a k := by
  obtain ⟨hrow, hcol⟩ := Prod.le_def.mp hle
  rw [mem_batteryCells_iff] at hc₁ hc₂
  rcases hc₁ with ⟨hi₁, hj₁⟩ | ⟨ha₁, hm₁⟩
  · rcases hc₂ with ⟨hi₂, hj₂⟩ | ⟨ha₂, hm₂⟩
    · left
      rw [mem_batteryCells_iff]
      exact Or.inl ⟨hi₁, hj₂⟩
    · right
      rw [mem_batteryCells_iff]
      exact Or.inr ⟨ha₂, μ.up_left_mem le_rfl (hj₁ ▸ hcol) hm₂⟩
  · rcases hc₂ with ⟨hi₂, _⟩ | ⟨ha₂, hm₂⟩
    · omega
    · left
      rw [mem_batteryCells_iff]
      exact Or.inr ⟨ha₁, μ.up_left_mem (Nat.sub_le_sub_right hrow a) le_rfl hm₂⟩

private def batteryOuterDiagram (μ : YoungDiagram) (a : ℕ) : YoungDiagram where
  cells := (Finset.range a ×ˢ Finset.range (μ.rowLen 0)) ∪
    (μ.cells.map ⟨fun c : ℕ × ℕ ↦ (c.1 + a, c.2),
      fun _ _ h ↦ Prod.ext (Nat.add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩)
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ hle hmem
    obtain ⟨hrow, hcol⟩ := Prod.le_def.mp hle
    simp only [Finset.coe_union, Set.mem_union, Finset.coe_product, Set.mem_prod,
      Finset.coe_range, Set.mem_Iio, Finset.coe_map] at hmem ⊢
    rcases hmem with ⟨hi₂, hj₂⟩ | ⟨⟨r, s⟩, hrs, heq⟩
    · exact Or.inl ⟨lt_of_le_of_lt hrow hi₂, lt_of_le_of_lt hcol hj₂⟩
    · change (r + a, s) = (i₂, j₂) at heq
      obtain ⟨hr_eq, hs_eq⟩ := Prod.mk.inj heq
      by_cases hi₁ : i₁ < a
      · refine Or.inl ⟨hi₁, lt_of_le_of_lt hcol ?_⟩
        rw [← hs_eq]
        exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hrs) (μ.rowLen_anti 0 r r.zero_le)
      · push Not at hi₁
        refine Or.inr ⟨(i₁ - a, j₁), ?_, ?_⟩
        · rw [← hr_eq] at hrow
          rw [← hs_eq] at hcol
          exact μ.up_left_mem (by omega) hcol hrs
        · exact Prod.ext (show (i₁ - a) + a = i₁ by omega) rfl

private theorem mem_batteryOuterDiagram_iff {μ : YoungDiagram} {a : ℕ} {c : ℕ × ℕ} :
    c ∈ batteryOuterDiagram μ a ↔
      (c.1 < a ∧ c.2 < μ.rowLen 0) ∨ (a ≤ c.1 ∧ (c.1 - a, c.2) ∈ μ) := by
  change c ∈ (Finset.range a ×ˢ Finset.range (μ.rowLen 0)) ∪ (μ.cells.map _) ↔ _
  simp only [mem_union, mem_product, mem_range, mem_map, YoungDiagram.mem_cells]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨⟨r, s⟩, hrs, heq⟩)
    · exact Or.inl ⟨h1, h2⟩
    · change (r + a, s) = c at heq
      subst heq
      exact Or.inr ⟨Nat.le_add_left a r, by simpa using hrs⟩
  · rintro (⟨h1, h2⟩ | ⟨ha, hmem⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨(c.1 - a, c.2), hmem, Prod.ext (Nat.sub_add_cancel ha) rfl⟩

/-- Every battery shape `[μ, a, k]` (`1 ≤ k ≤ μ.rowLen 0`) is a special truncated skew shape,
obtained from the skew shape `batteryOuterDiagram μ a / YoungDiagram.rectangle a (k - 1)` by
deleting its northeastern `a × (μ.rowLen 0 - k)` corner block. -/
theorem isTruncatedSkewShape_batteryCells {μ : YoungDiagram} {a k : ℕ} (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ μ.rowLen 0) : IsTruncatedSkewShape (batteryCells μ a k) := by
  let inner := YoungDiagram.rectangle a (k - 1)
  let outer := batteryOuterDiagram μ a
  have hle : inner ≤ outer := by
    intro ⟨i, j⟩ hc
    obtain ⟨hi, hj⟩ := YoungDiagram.mem_rectangle_iff.mp hc
    exact mem_batteryOuterDiagram_iff.mpr (Or.inl ⟨hi, by omega⟩)
  have hsub : batteryCells μ a k ⊆ outer.cells \ inner.cells := by
    intro c hc
    rw [mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_batteryOuterDiagram_iff,
      YoungDiagram.mem_rectangle_iff]
    rw [mem_batteryCells_iff] at hc
    rcases hc with ⟨hi, hj⟩ | ⟨ha, hm⟩
    · exact ⟨Or.inl ⟨hi, by omega⟩, fun h ↦ by omega⟩
    · exact ⟨Or.inr ⟨ha, hm⟩, fun h ↦ by omega⟩
  refine ⟨inner, outer, hle, hsub, isLineConvex_batteryCells hk₁ hk₂, ?_⟩
  intro c hc d hd hnorth heast
  simp only [mem_sdiff] at hc hd ⊢
  obtain ⟨⟨hc_out, hc_not_in⟩, hc_not_bat⟩ := hc
  obtain ⟨hd_out, hd_not_in⟩ := hd
  refine ⟨⟨hd_out, hd_not_in⟩, fun hd_bat ↦ ?_⟩
  rw [YoungDiagram.mem_cells, mem_batteryOuterDiagram_iff] at hc_out hd_out
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_rectangle_iff] at hc_not_in
  rw [mem_batteryCells_iff] at hc_not_bat hd_bat
  rcases hc_out with ⟨hci, hcj⟩ | ⟨hca, hcm⟩
  · have hck : k ≤ c.2 := by omega
    rcases hd_bat with ⟨_, hdj⟩ | ⟨hda, _⟩
    · omega
    · omega
  · exact hc_not_bat (Or.inr ⟨hca, hcm⟩)

end Shapes

/-! ### 2. Standard Young Tableaux and Hook-Length Formula -/

section Tableaux

/-- A **standard Young tableau** on an arbitrary finite grid cell diagram `D : Finset (ℕ × ℕ)` is
a bijection `labeling : ↥D ≃ Fin D.card` whose entries strictly increase from left to right along
every row and strictly increase from top to bottom down every column. -/
structure CellSYT (D : Finset (ℕ × ℕ)) where
  /-- The underlying bijective labeling of cells by `Fin D.card`. -/
  labeling : ↥D ≃ Fin D.card
  /-- Entries strictly increase from left to right along each row. -/
  row_strict' : ∀ {c₁ c₂ : ↥D}, c₁.1.1 = c₂.1.1 → c₁.1.2 < c₂.1.2 → labeling c₁ < labeling c₂
  /-- Entries strictly increase from top to bottom down each column. -/
  col_strict' : ∀ {c₁ c₂ : ↥D}, c₁.1.2 = c₂.1.2 → c₁.1.1 < c₂.1.1 → labeling c₁ < labeling c₂

namespace CellSYT

instance instFunLike (D : Finset (ℕ × ℕ)) : FunLike (CellSYT D) ↥D (Fin D.card) where
  coe T := T.labeling
  coe_injective T U h := by
    cases T with
    | mk e _ _ =>
      cases U with
      | mk e' _ _ =>
        congr
        exact Equiv.ext fun c ↦ congrFun h c

/-- Evaluating `T.labeling` agrees with evaluating `T` as a function. -/
@[simp, grind =]
theorem labeling_apply {D : Finset (ℕ × ℕ)} (T : CellSYT D) (c : ↥D) :
    T.labeling c = T c :=
  rfl

/-- Two standard Young tableaux on `D` are equal if they agree on every cell. -/
@[ext]
theorem ext {D : Finset (ℕ × ℕ)} {T U : CellSYT D} (h : ∀ c, T c = U c) : T = U :=
  DFunLike.ext T U h

/-- The underlying labeling of a `CellSYT D` is bijective. -/
theorem bijective {D : Finset (ℕ × ℕ)} (T : CellSYT D) : Function.Bijective T :=
  T.labeling.bijective

/-- Entries of a `CellSYT D` strictly increase from left to right along rows. -/
theorem row_strict {D : Finset (ℕ × ℕ)} (T : CellSYT D) {c₁ c₂ : ↥D}
    (hr : c₁.1.1 = c₂.1.1) (hc : c₁.1.2 < c₂.1.2) : T c₁ < T c₂ :=
  T.row_strict' hr hc

/-- Entries of a `CellSYT D` strictly increase from top to bottom down columns. -/
theorem col_strict {D : Finset (ℕ × ℕ)} (T : CellSYT D) {c₁ c₂ : ↥D}
    (hc : c₁.1.2 = c₂.1.2) (hr : c₁.1.1 < c₂.1.1) : T c₁ < T c₂ :=
  T.col_strict' hc hr

/-- Standard Young tableaux on a fixed cell diagram `D` form a finite type. -/
noncomputable instance instFintype (D : Finset (ℕ × ℕ)) : Fintype (CellSYT D) :=
  FunLike.fintype (CellSYT D)

/-- The 1-based labeling `↥D ≃ Finset.Icc 1 D.card` corresponding to `T : CellSYT D` (matching
the convention `[n] := {1, 2, …, n}`). -/
def labelingOneBased {D : Finset (ℕ × ℕ)} (T : CellSYT D) : ↥D ≃ Finset.Icc 1 D.card :=
  T.labeling.trans
    { toFun := fun i ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.2⟩⟩
      invFun := fun j ↦ ⟨j.1 - 1, by
        have hj := Finset.mem_Icc.mp j.2
        omega⟩
      left_inv := fun i ↦ Fin.ext (by simp)
      right_inv := fun j ↦ Subtype.ext (by
        have hj := Finset.mem_Icc.mp j.2
        dsimp
        omega) }

/-- Canonical equivalence between `CellSYT μ.cells` and `TauCeti.StandardYoungTableau μ`. -/
def equivStandardYoungTableau (μ : YoungDiagram) :
    CellSYT μ.cells ≃ TauCeti.StandardYoungTableau μ where
  toFun T :=
    { toTableau := T.labeling
      row_strict' := fun {i j₁ j₂} hj hcell ↦
        T.row_strict (c₁ := ⟨(i, j₁), μ.up_left_mem le_rfl hj.le hcell⟩)
          (c₂ := ⟨(i, j₂), hcell⟩) rfl hj
      col_strict' := fun {i₁ i₂ j} hi hcell ↦
        T.col_strict (c₁ := ⟨(i₁, j), μ.up_left_mem hi.le le_rfl hcell⟩)
          (c₂ := ⟨(i₂, j), hcell⟩) rfl hi }
  invFun T :=
    { labeling := T.toTableau
      row_strict' := fun {c₁ c₂} hr hc ↦ by
        rcases c₁ with ⟨⟨i₁, j₁⟩, h₁⟩
        rcases c₂ with ⟨⟨i₂, j₂⟩, h₂⟩
        dsimp at hr hc
        subst hr
        exact T.row_strict hc h₂
      col_strict' := fun {c₁ c₂} hc hr ↦ by
        rcases c₁ with ⟨⟨i₁, j₁⟩, h₁⟩
        rcases c₂ with ⟨⟨i₂, j₂⟩, h₂⟩
        dsimp at hc hr
        subst hc
        exact T.col_strict hr h₂ }
  left_inv T := by ext c; rfl
  right_inv T := by ext c; rfl

/-- Canonical equivalence between `CellSYT (outer.cells \ inner.cells)` and
`TauCeti.SkewStandardYoungTableau inner outer` when `inner ≤ outer`. -/
def equivSkewStandardYoungTableau {inner outer : YoungDiagram} (hle : inner ≤ outer) :
    CellSYT (outer.cells \ inner.cells) ≃ TauCeti.SkewStandardYoungTableau inner outer where
  toFun T :=
    { le := hle
      labeling := T.labeling.trans (finCongr (Finset.card_sdiff_of_subset
        (YoungDiagram.cells_subset_iff.mpr hle)))
      row_strict' := fun a b hr hc ↦ Fin.lt_def.mpr (T.row_strict hr hc)
      col_strict' := fun a b hc hr ↦ Fin.lt_def.mpr (T.col_strict hc hr) }
  invFun T :=
    { labeling := T.labeling.trans (finCongr (Finset.card_sdiff_of_subset
        (YoungDiagram.cells_subset_iff.mpr hle)).symm)
      row_strict' := fun {a b} hr hc ↦ Fin.lt_def.mpr (T.row_strict a b hr hc)
      col_strict' := fun {a b} hc hr ↦ Fin.lt_def.mpr (T.col_strict a b hc hr) }
  left_inv T := by ext c; rfl
  right_inv T := by ext c; rfl

/-- When `D` satisfies the rectangle-corner property, `CellSYT D` is canonically equivalent to the
set of linear extensions of the coordinatewise subposet `↥D`. -/
def equivLinearExtension {D : Finset (ℕ × ℕ)}
    (hrect : ∀ c₁ ∈ D, ∀ c₂ ∈ D, c₁ ≤ c₂ → (c₁.1, c₂.2) ∈ D ∨ (c₂.1, c₁.2) ∈ D) :
    CellSYT D ≃ {e : Fin (Fintype.card ↥D) ≃ ↥D // e.IsLinearExtension} where
  toFun T :=
    ⟨(T.labeling.trans (finCongr (Fintype.card_coe D).symm)).symm,
      Equiv.isLinearExtension_iff_strictMono_symm.mpr fun a b hab ↦ by
        rw [Equiv.symm_symm]
        change T a < T b
        obtain ⟨hrow, hcol⟩ := Prod.le_def.mp hab.le
        have hne : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hab.ne
        rcases eq_or_lt_of_le hrow with hr | hr
        · have hc : a.1.2 < b.1.2 := lt_of_le_of_ne hcol fun hc ↦ hne (Prod.ext hr hc)
          exact T.row_strict hr hc
        · rcases eq_or_lt_of_le hcol with hc | hc
          · exact T.col_strict hc hr
          · rcases hrect a.1 a.2 b.1 b.2 hab.le with hmid | hmid
            · exact lt_trans (T.row_strict (c₁ := a) (c₂ := ⟨(a.1.1, b.1.2), hmid⟩) rfl hc)
                (T.col_strict (c₁ := ⟨(a.1.1, b.1.2), hmid⟩) (c₂ := b) rfl hr)
            · exact lt_trans (T.col_strict (c₁ := a) (c₂ := ⟨(b.1.1, a.1.2), hmid⟩) rfl hr)
                (T.row_strict (c₁ := ⟨(b.1.1, a.1.2), hmid⟩) (c₂ := b) rfl hc)⟩
  invFun e :=
    { labeling := e.1.symm.trans (finCongr (Fintype.card_coe D))
      row_strict' := fun {c₁ c₂} hr hc ↦ by
        have hlt : c₁ < c₂ := lt_of_le_of_ne (Prod.le_def.mpr ⟨hr.le, hc.le⟩)
          (fun h ↦ hc.ne (congrArg (fun x : ↥D ↦ x.1.2) h))
        exact Fin.lt_def.mpr (Equiv.isLinearExtension_iff_strictMono_symm.mp e.2 hlt)
      col_strict' := fun {c₁ c₂} hc hr ↦ by
        have hlt : c₁ < c₂ := lt_of_le_of_ne (Prod.le_def.mpr ⟨hr.le, hc.le⟩)
          (fun h ↦ hr.ne (congrArg (fun x : ↥D ↦ x.1.1) h))
        exact Fin.lt_def.mpr (Equiv.isLinearExtension_iff_strictMono_symm.mp e.2 hlt) }
  left_inv T := by ext c; rfl
  right_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact Subtype.ext rfl

end CellSYT

/-- The number of standard Young tableaux on a finite cell diagram `D`. -/
noncomputable def cellSYTCount (D : Finset (ℕ × ℕ)) : ℕ :=
  Fintype.card (CellSYT D)

/-- Definitional unfolding of `cellSYTCount`. -/
theorem cellSYTCount_def (D : Finset (ℕ × ℕ)) :
    cellSYTCount D = Fintype.card (CellSYT D) := by
  rfl

/-- For a Young diagram `μ`, `cellSYTCount μ.cells` equals `TauCeti.standardCount μ`. -/
@[simp, grind =]
theorem cellSYTCount_cells_eq_standardCount (μ : YoungDiagram) :
    cellSYTCount μ.cells = TauCeti.standardCount μ := by
  rw [cellSYTCount_def, TauCeti.standardCount_def]
  exact Fintype.card_congr (CellSYT.equivStandardYoungTableau μ)

/-- Under the rectangle-corner property, `cellSYTCount D` equals `Order.linearExtensionCount ↥D`. -/
theorem cellSYTCount_eq_linearExtensionCount {D : Finset (ℕ × ℕ)}
    (hrect : ∀ c₁ ∈ D, ∀ c₂ ∈ D, c₁ ≤ c₂ → (c₁.1, c₂.2) ∈ D ∨ (c₂.1, c₁.2) ∈ D) :
    cellSYTCount D = Order.linearExtensionCount ↥D := by
  classical
  have _ : Fintype {e : Fin (Fintype.card ↥D) ≃ ↥D // e.IsLinearExtension} := Fintype.ofFinite _
  rw [cellSYTCount_def, Order.linearExtensionCount_eq_card]
  exact Fintype.card_congr (CellSYT.equivLinearExtension hrect)

/-- A **standard Young tableau of battery shape** `[μ, a, k]`. -/
abbrev BatterySYT (μ : YoungDiagram) (a k : ℕ) : Type :=
  CellSYT (batteryCells μ a k)

/-- The number of standard Young tableaux of battery shape `[μ, a, k]`. -/
noncomputable def batteryCount (μ : YoungDiagram) (a k : ℕ) : ℕ :=
  cellSYTCount (batteryCells μ a k)

/-- Definitional unfolding of `batteryCount`. -/
theorem batteryCount_def (μ : YoungDiagram) (a k : ℕ) :
    batteryCount μ a k = cellSYTCount (batteryCells μ a k) := by
  rfl

/-- The number of standard Young tableaux of rectangular battery shape `[(m^n), a, k]` (`n` rows
of length `m`, with a column of length `a` above the `k`-th column). -/
noncomputable def rectBatteryCount (m n a k : ℕ) : ℕ :=
  batteryCount (YoungDiagram.rectangle n m) a k

/-- Definitional unfolding of `rectBatteryCount`. -/
theorem rectBatteryCount_def (m n a k : ℕ) :
    rectBatteryCount m n a k = batteryCount (YoungDiagram.rectangle n m) a k := by
  rfl

/-- **Frame–Robinson–Thrall Hook-Length Formula** (multiplicative form over `ℕ`):
$f^\lambda \prod_{c \in [\lambda]} h_c = |\lambda|!$. -/
theorem hook_length_formula (μ : YoungDiagram) :
    TauCeti.standardCount μ * ∏ c ∈ μ.cells, μ.hookLength c = μ.card ! :=
  TauCeti.standardCount_mul_prod_hookLength μ

/-- **Frame–Robinson–Thrall Hook-Length Formula** (quotient form over any characteristic-zero
semifield `K`): $f^\lambda = |\lambda|! / \prod_{c \in [\lambda]} h_c$. -/
theorem hook_length_formula_field {K : Type*} [Semifield K] [CharZero K] (μ : YoungDiagram) :
    (TauCeti.standardCount μ : K) = (μ.card ! : K) / ∏ c ∈ μ.cells, (μ.hookLength c : K) :=
  TauCeti.cast_standardCount_eq_factorial_div_prod_hookLength μ

/-- **Frame–Robinson–Thrall Hook-Length Formula** for a partition `λ : n.Partition`:
$f^\lambda = n! / \prod_{c \in [\lambda]} h_c$. -/
theorem hook_length_formula_partition {K : Type*} [Semifield K] [CharZero K] {n : ℕ}
    (lam : n.Partition) :
    (TauCeti.standardCount (YoungDiagram.ofPartition lam) : K) =
      (n ! : K) / ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
        ((YoungDiagram.ofPartition lam).hookLength c : K) := by
  rw [hook_length_formula_field, YoungDiagram.card_ofPartition]

end Tableaux

/-! ### 3. Pochhammer Symbols and Multiple Hypergeometric Functions -/

section Hypergeometric

/-- Rising Pochhammer evaluation `(a)_n = ∏ j < n, (a + j)` over any commutative semiring `R`. -/
theorem pochhammer_eq_prod_range {R : Type*} [CommSemiring R] (a : R) (n : ℕ) :
    (ascPochhammer R n).eval a = ∏ j ∈ Finset.range n, (a + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

/-- For a positive integer `a ≥ 1`, `(a)_n = binom(a + n - 1, n) * n!` over any commutative
semiring `R`. -/
theorem pochhammer_eq_choose_mul_factorial {R : Type*} [CommSemiring R] {a : ℕ} (ha : 1 ≤ a)
    (n : ℕ) :
    (ascPochhammer R n).eval (a : R) = ((a + n - 1).choose n : R) * (n ! : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : a + (n + 1) - 1 = (a + n - 1) + 1 := by omega
    have hchoose : ((a + n - 1) + 1).choose (n + 1) * (n + 1) =
        (a + n - 1).choose n * (a + n) := by
      have h := Nat.add_one_mul_choose_eq (a + n - 1) n
      have hsum : (a + n - 1) + 1 = a + n := by omega
      rw [hsum] at h ⊢
      linarith
    rw [ascPochhammer_succ_eval, ih, h1, Nat.factorial_succ]
    have hcast : (((a + n - 1) + 1).choose (n + 1) : R) * ((n + 1 : ℕ) : R) =
        ((a + n - 1).choose n : R) * ((a + n : ℕ) : R) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hchoose]
    calc
      ((a + n - 1).choose n : R) * (n ! : R) * ((a : R) + (n : R))
        = ((a + n - 1).choose n : R) * ((a + n : ℕ) : R) * (n ! : R) := by push_cast; ring
      _ = (((a + n - 1) + 1).choose (n + 1) : R) * ((n + 1 : ℕ) : R) * (n ! : R) := by rw [hcast]
      _ = (((a + n - 1) + 1).choose (n + 1) : R) * (((n + 1) * n !) : ℕ) := by
          rw [Nat.cast_mul, mul_assoc]

/-- Helper lifting a single parameter tuple `a : Fin p → K` to a one-row multiple hypergeometric
parameter array. -/
def singleRowParams {K : Type*} {p : ℕ} (a : Fin p → K) :
    (i : Fin 1) → (Fin i → ℕ) → Fin (![p] i) → K :=
  fun i _ ↦ a ∘ Fin.cast (by fin_cases i; rfl)

/-- Evaluation of `singleRowParams` at row `0`. -/
@[simp, grind =]
theorem singleRowParams_zero {K : Type*} {p : ℕ} (a : Fin p → K) (ms : Fin 0 → ℕ) :
    singleRowParams a 0 ms = a := by
  rfl

/-- The terminating nested **multiple hypergeometric function**
${}_{[x_0, \ldots, x_{r-1}]}F_{[y_0, \ldots, y_{r-1}]}$ with outer summation limit `M : ℕ`, where
level `i` sums `m_i` from `0` to `m_{i-1}` (with `m_{-1} = M`) and its parameters may depend on
`(m_0, …, m_{i-1})`. -/
noncomputable def termMultipleHypergeom {K : Type*} [Field K] :
    {r : ℕ} → (M : ℕ) → (x y : Fin r → ℕ) →
      ((i : Fin r) → (Fin i → ℕ) → Fin (x i) → K) →
      ((i : Fin r) → (Fin i → ℕ) → Fin (y i) → K) →
      (Fin r → K) → K
  | 0, _, _, _, _, _, _ => 1
  | _ + 1, M, x, y, a, b, z =>
      ∑ m₀ ∈ Finset.range (M + 1),
        Hypergeometric.generalizedCoeff (a 0 Fin.elim0) (b 0 Fin.elim0) (z 0) m₀ *
          termMultipleHypergeom m₀ (Fin.tail x) (Fin.tail y)
            (fun j ms ↦ a j.succ (Fin.cons m₀ ms))
            (fun j ms ↦ b j.succ (Fin.cons m₀ ms))
            (Fin.tail z)

/-- Unfolding of `termMultipleHypergeom` for `0` rows. -/
@[simp, grind =]
theorem termMultipleHypergeom_zero {K : Type*} [Field K] (M : ℕ) (x y : Fin 0 → ℕ)
    (a : (i : Fin 0) → (Fin i → ℕ) → Fin (x i) → K)
    (b : (i : Fin 0) → (Fin i → ℕ) → Fin (y i) → K) (z : Fin 0 → K) :
    termMultipleHypergeom M x y a b z = 1 := by
  rfl

/-- Unfolding of `termMultipleHypergeom` for `r + 1` rows. -/
theorem termMultipleHypergeom_succ {K : Type*} [Field K] {r : ℕ} (M : ℕ)
    (x y : Fin (r + 1) → ℕ)
    (a : (i : Fin (r + 1)) → (Fin i → ℕ) → Fin (x i) → K)
    (b : (i : Fin (r + 1)) → (Fin i → ℕ) → Fin (y i) → K) (z : Fin (r + 1) → K) :
    termMultipleHypergeom M x y a b z =
      ∑ m₀ ∈ Finset.range (M + 1),
        Hypergeometric.generalizedCoeff (a 0 Fin.elim0) (b 0 Fin.elim0) (z 0) m₀ *
          termMultipleHypergeom m₀ (Fin.tail x) (Fin.tail y)
            (fun j ms ↦ a j.succ (Fin.cons m₀ ms))
            (fun j ms ↦ b j.succ (Fin.cons m₀ ms))
            (Fin.tail z) := by
  rfl

/-- For a single row (`r = 1`), `termMultipleHypergeom` reduces to
`Hypergeometric.terminatingGeneralized`. -/
theorem termMultipleHypergeom_one_row {K : Type*} [Field K] (M p q : ℕ)
    (a : Fin p → K) (b : Fin q → K) (z : K) :
    termMultipleHypergeom M ![p] ![q] (singleRowParams a) (singleRowParams b) ![z] =
      Hypergeometric.terminatingGeneralized M a b z := by
  rw [termMultipleHypergeom_succ, Hypergeometric.terminatingGeneralized_def]
  refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
  change Hypergeometric.generalizedCoeff (singleRowParams a 0 Fin.elim0)
      (singleRowParams b 0 Fin.elim0) (![z] 0) m₀ * 1 =
    Hypergeometric.generalizedCoeff a b z m₀
  simp

/-- The infinite-series **multiple hypergeometric function**
${}_{[x_0, \ldots, x_r]}F_{[y_0, \ldots, y_r]}$ over a topological field `K`, summing `m_0` from
`0` to `∞` and each inner index `m_i` from `0` to `m_{i-1}`. -/
noncomputable def multipleHypergeom {K : Type*} [Field K] [TopologicalSpace K] {r : ℕ}
    (x y : Fin (r + 1) → ℕ)
    (a : (i : Fin (r + 1)) → (Fin i → ℕ) → Fin (x i) → K)
    (b : (i : Fin (r + 1)) → (Fin i → ℕ) → Fin (y i) → K)
    (z : Fin (r + 1) → K) : K :=
  ∑' m₀ : ℕ,
    Hypergeometric.generalizedCoeff (a 0 Fin.elim0) (b 0 Fin.elim0) (z 0) m₀ *
      termMultipleHypergeom m₀ (Fin.tail x) (Fin.tail y)
        (fun j ms ↦ a j.succ (Fin.cons m₀ ms))
        (fun j ms ↦ b j.succ (Fin.cons m₀ ms))
        (Fin.tail z)

/-- Definitional unfolding of `multipleHypergeom`. -/
theorem multipleHypergeom_def {K : Type*} [Field K] [TopologicalSpace K] {r : ℕ}
    (x y : Fin (r + 1) → ℕ)
    (a : (i : Fin (r + 1)) → (Fin i → ℕ) → Fin (x i) → K)
    (b : (i : Fin (r + 1)) → (Fin i → ℕ) → Fin (y i) → K)
    (z : Fin (r + 1) → K) :
    multipleHypergeom x y a b z =
      ∑' m₀ : ℕ,
        Hypergeometric.generalizedCoeff (a 0 Fin.elim0) (b 0 Fin.elim0) (z 0) m₀ *
          termMultipleHypergeom m₀ (Fin.tail x) (Fin.tail y)
            (fun j ms ↦ a j.succ (Fin.cons m₀ ms))
            (fun j ms ↦ b j.succ (Fin.cons m₀ ms))
            (Fin.tail z) := by
  rfl

/-- When an upper parameter in the first row equals `-(M : K)`, the outer infinite series
terminates at `M` and `multipleHypergeom` equals `termMultipleHypergeom M`. -/
theorem multipleHypergeom_eq_termMultipleHypergeom {K : Type*} [Field K] [TopologicalSpace K]
    {r M : ℕ} (x y : Fin (r + 1) → ℕ)
    (a : (i : Fin (r + 1)) → (Fin i → ℕ) → Fin (x i) → K)
    (b : (i : Fin (r + 1)) → (Fin i → ℕ) → Fin (y i) → K)
    (z : Fin (r + 1) → K) {i₀ : Fin (x 0)} (ha : a 0 Fin.elim0 i₀ = -(M : K)) :
    multipleHypergeom x y a b z = termMultipleHypergeom M x y a b z := by
  rw [multipleHypergeom_def, termMultipleHypergeom_succ]
  refine tsum_eq_sum fun m₀ hm₀ ↦ ?_
  have hlt : M < m₀ := Nat.lt_of_not_ge fun hle ↦ hm₀ (mem_range.mpr (Nat.lt_succ_of_le hle))
  rw [Hypergeometric.generalizedCoeff_neg_natCast_eq_zero_of_lt _ _ ha hlt, zero_mul]

/-- For a single row (`r = 0`, i.e., `1` row), `multipleHypergeom` reduces to
`Hypergeometric.generalized`. -/
theorem multipleHypergeom_one_row {K : Type*} [Field K] [TopologicalSpace K] (p q : ℕ)
    (a : Fin p → K) (b : Fin q → K) (z : K) :
    multipleHypergeom ![p] ![q] (singleRowParams a) (singleRowParams b) ![z] =
      Hypergeometric.generalized a b z := by
  rw [multipleHypergeom_def, Hypergeometric.generalized_def]
  refine tsum_congr fun m₀ ↦ ?_
  change Hypergeometric.generalizedCoeff (singleRowParams a 0 Fin.elim0)
      (singleRowParams b 0 Fin.elim0) (![z] 0) m₀ * 1 =
    Hypergeometric.generalizedCoeff a b z m₀
  simp

end Hypergeometric

end Papers.arxiv_2206_11901
