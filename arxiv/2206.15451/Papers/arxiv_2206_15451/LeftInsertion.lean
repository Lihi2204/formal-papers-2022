module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nohra Hage, "A super
   Robinson-Schensted-Knuth correspondence with symmetry and the super Littlewood-Richardson
   rule", arXiv:2206.15451, https://arxiv.org/abs/2206.15451v3, DOI:
   https://doi.org/10.1007/s10801-026-01524-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15451.JeuDeTaquin
public import Papers.arxiv_2206_15451.MatrixBall

import Mathlib.Data.Fin.Rev
import Mathlib.Order.Sum.Order

/-!
# Super-RSK / Jeu de Taquin Compatibility, Left Insertion, and Opposite-Word Invariance

Formalization of Section 3.3 (`SSS:SuperRSKSuperJeuDeTaquin`) and the super-evacuation and
left-insertion results of Section 3.4 (`SS:DualRSKCorrespondence`) of Nohra Hage, "A super
Robinson-Schensted-Knuth correspondence with symmetry and the super Littlewood-Richardson rule"
(`arXiv:2206.15451`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Super-RSK and jeu de taquin compatibility (`rskSkewInsertT`, `rskSkewInsertS`,
   `superRSKSuperJeuDeTaquin`)**: inserting the bottom row of a signed two-rowed array `w`
   into any super tableau `t` while placing the top row into the added boxes yields a super skew
   tableau `S` whose rectification equals `Q(w)` (`P:SuperRSKSuperJeuDeTaquin`), together with
   verification of `Ex:SuperRSKSuperJeuDetaquin`.
2. **Left (column) insertion, reversal duality, and commutation (`leftInsert`, `superColBump`,
   `superColInsert`, `toCols`, `superPlacticRel_reverse_iff`,
   `superPlacticRel_transpose_colReading`, `commutationProperty`, `foldrLeftInsert_eq_ofWord`,
   `wordShape_flipParity_reverse`)**: formalizes `A:LeftInsertion` both via transpose duality and
   explicit column bumping, proves word-reversal super-plactic duality and the commutation
   property (`P:CommutationProperty`), and deduces transpose shape behavior on reversed words.
3. **Opposite words and shape invariance (`oppositeWord`, `superEvacuationPlactic1`,
   `wordShape_oppositeWord`)**: proves `Eq:P:SuperEvacuationPlactic1` for the opposite word
   $w^\ast$ over $(\Sigma^{\mathrm{op}}, \varepsilon^\ast)$ and establishes shape invariance
   $\mathrm{sh}(P(w^\ast)) = \mathrm{sh}(P(w))$.

## Main declarations

- `Papers.arxiv_2206_15451.rskSkewInsertRows`,
  `Papers.arxiv_2206_15451.rskSkewInsertShape`, `Papers.arxiv_2206_15451.rskSkewInsertT`,
  `Papers.arxiv_2206_15451.rskSkewInsertS`,
  `Papers.arxiv_2206_15451.superRSKSuperJeuDeTaquin`
- `Papers.arxiv_2206_15451.leftInsertCell`, `Papers.arxiv_2206_15451.leftInsert`,
  `Papers.arxiv_2206_15451.superColBump`, `Papers.arxiv_2206_15451.superColInsert`,
  `Papers.arxiv_2206_15451.toCols`, `Papers.arxiv_2206_15451.toCols_leftInsert`,
  `Papers.arxiv_2206_15451.leftInsert_colWord_bump`,
  `Papers.arxiv_2206_15451.toRows_leftInsert`,
  `Papers.arxiv_2206_15451.superPlacticRel_reverse_iff`,
  `Papers.arxiv_2206_15451.superPlacticRel_transpose_colReading`,
  `Papers.arxiv_2206_15451.superPlacticRel_leftInsert_colReading`,
  `Papers.arxiv_2206_15451.commutationProperty`,
  `Papers.arxiv_2206_15451.foldrLeftInsert`,
  `Papers.arxiv_2206_15451.foldrLeftInsert_eq_ofWord`,
  `Papers.arxiv_2206_15451.wordShape_flipParity_reverse`
- `Papers.arxiv_2206_15451.oppositeWord`,
  `Papers.arxiv_2206_15451.superEvacuationPlactic1`,
  `Papers.arxiv_2206_15451.wordShape_oppositeWord`

## Source correspondence

- `SuperRSK.tex`: Section 3.3 `SSS:SuperRSKSuperJeuDeTaquin`
  (`P:SuperRSKSuperJeuDeTaquin`, `Ex:SuperRSKSuperJeuDetaquin`), Section 3.4.1
  `Eq:P:SuperEvacuationPlactic1`, and Section 3.4.2 (`A:LeftInsertion`,
  `P:CommutationProperty`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_15451

open SuperPlactic TauCeti List

section LocalHelpers

private theorem appendToRow_map {γ δ : Type*} (f : γ → δ) (a : γ) (k : ℕ)
    (rows : List (List γ)) :
    (appendToRow a k rows).map (List.map f) = appendToRow (f a) k (rows.map (List.map f)) := by
  induction rows generalizing k with
  | nil => simp
  | cons _ _ ih => cases k <;> simp [ih]

private theorem appendToRow_eq_modify {γ : Type*} (a : γ) (k : ℕ) (rows : List (List γ)) :
    appendToRow a k rows =
      if k < rows.length then rows.modify k (· ++ [a]) else rows ++ [[a]] := by
  induction rows generalizing k with
  | nil => rw [appendToRow_nil]; simp
  | cons _ _ ih =>
    cases k with
    | zero => rw [appendToRow_zero_cons]; simp
    | succ k => rw [appendToRow_succ_cons, ih]; simp; split_ifs <;> rfl

private theorem signedProdParity_eq {β₁ β₂ : Type*} (ε₁ : β₁ → ZMod 2) (ε₂ : β₂ → ZMod 2)
    (p : β₁ × β₂) : signedProdParity ε₁ ε₂ p = ε₁ p.1 + ε₂ p.2 := (rfl)

private theorem list_map_injective {γ δ : Type*} {f : γ → δ} (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro u v h; induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [map_cons, cons.injEq] at h; exact congrArg₂ (· :: ·) (hf h.1) (ih h.2)

private theorem superRowRel_map_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (ε : β → ZMod 2) (x y : α) :
    superRowRel (ε ∘ f) x y ↔ superRowRel ε (f x) (f y) := by
  rw [superRowRel_def, superRowRel_def]
  simp only [Function.comp_apply, f.lt_iff_lt, f.injective.eq_iff]

private theorem superColRel_map_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (ε : β → ZMod 2) (x y : α) :
    superColRel (ε ∘ f) x y ↔ superColRel ε (f x) (f y) := by
  rw [superColRel_def, superColRel_def]
  simp only [Function.comp_apply, f.lt_iff_lt, f.injective.eq_iff]

private theorem superRowBump_map_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (ε : β → ZMod 2) (x : α) (row : List α) :
    (superRowBump (ε ∘ f) x row).1.map f = (superRowBump ε (f x) (row.map f)).1 ∧
      (superRowBump (ε ∘ f) x row).2.map f = (superRowBump ε (f x) (row.map f)).2 := by
  induction row with
  | nil => simp
  | cons y row ih =>
    by_cases h : superColRel (ε ∘ f) x y
    · simp [superRowBump_cons_of_colRel, h, (superColRel_map_orderEmbedding f ε x y).mp h]
    · have hr := (not_superColRel_iff (ε ∘ f) y x).mp h
      simp [superRowBump_cons_of_rowRel, hr, (superRowRel_map_orderEmbedding f ε y x).mp hr, ih]

private theorem superRowInsert_map_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (ε : β → ZMod 2) (x : α) (rows : List (List α)) :
    (superRowInsert (ε ∘ f) x rows).map (List.map f) =
        superRowInsert ε (f x) (rows.map (List.map f)) ∧
      superRowInsertIndex (ε ∘ f) x rows =
        superRowInsertIndex ε (f x) (rows.map (List.map f)) := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    have hb := superRowBump_map_orderEmbedding f ε x row
    cases h : (superRowBump (ε ∘ f) x row).2 with
    | none =>
      have h' : (superRowBump ε (f x) (row.map f)).2 = none := by simpa [h] using hb.2.symm
      simp [superRowInsert_cons_of_eq_none, superRowInsertIndex_cons_of_eq_none, h, h', hb.1]
    | some y =>
      have h' : (superRowBump ε (f x) (row.map f)).2 = some (f y) := by
        simpa [h] using hb.2.symm
      obtain ⟨ih₁, ih₂⟩ := ih y
      simp [superRowInsert_cons_of_eq_some, superRowInsertIndex_cons_of_eq_some, h, h', hb.1,
        ih₁, ih₂]

private theorem superRS_map_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (ε : β → ZMod 2) (w : List α) :
    (superRS (ε ∘ f) w).1.map (List.map f) = (superRS ε (w.map f)).1 ∧
      (superRS (ε ∘ f) w).2 = (superRS ε (w.map f)).2 := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    have hins := superRowInsert_map_orderEmbedding f ε x (superRS (ε ∘ f) w).1
    rw [map_append, map_singleton, superRS_append_singleton, superRS_append_singleton,
      ← ih.1, ← ih.2]
    exact ⟨hins.1, by simp [hins.2]⟩

private theorem superPlacticRel_map_orderEmbedding_iff {α β : Type*}
    [LinearOrder α] [LinearOrder β] (f : α ↪o β) (ε : β → ZMod 2) (u v : List α) :
    SuperPlacticRel ε (u.map f) (v.map f) ↔ SuperPlacticRel (ε ∘ f) u v := by
  rw [crossSectionProperty_rows, crossSectionProperty_rows,
    ← (superRS_map_orderEmbedding f ε u).1, ← (superRS_map_orderEmbedding f ε v).1]
  exact (list_map_injective (list_map_injective f.injective)).eq_iff

private theorem superRowBump_eq_of_notMem {α : Type*} [LinearOrder α] (ε₁ ε₂ : α → ZMod 2)
    {x : α} {row : List α} (hx : x ∉ row) :
    superRowBump ε₁ x row = superRowBump ε₂ x row := by
  induction row with
  | nil => rfl
  | cons y row ih =>
    have hxy : x ≠ y := fun h ↦ hx (h ▸ mem_cons_self)
    have hc : superColRel ε₁ x y ↔ superColRel ε₂ x y := by
      rw [superColRel_def, superColRel_def]; simp [hxy]
    by_cases h : superColRel ε₁ x y
    · simp [superRowBump_cons_of_colRel, h, hc.mp h]
    · simp [superRowBump_cons_of_rowRel, (not_superColRel_iff ε₁ y x).mp h,
        (not_superColRel_iff ε₂ y x).mp (hc.not.mp h), ih fun h' ↦ hx (mem_cons_of_mem _ h')]

private theorem superRowInsert_eq_of_nodup {α : Type*} [LinearOrder α] (ε₁ ε₂ : α → ZMod 2)
    {x : α} {rows : List (List α)} (hnd : rows.flatten.Nodup) (hx : x ∉ rows.flatten) :
    superRowInsert ε₁ x rows = superRowInsert ε₂ x rows ∧
      superRowInsertIndex ε₁ x rows = superRowInsertIndex ε₂ x rows := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    rw [flatten_cons, nodup_append] at hnd; rw [flatten_cons, mem_append, not_or] at hx
    have hb := superRowBump_eq_of_notMem ε₁ ε₂ hx.1
    cases h : (superRowBump ε₁ x row).2 with
    | none =>
      have h₂ : (superRowBump ε₂ x row).2 = none := by rw [← hb, h]
      simp [superRowInsert_cons_of_eq_none, superRowInsertIndex_cons_of_eq_none, h₂, hb]
    | some y =>
      have h₂ : (superRowBump ε₂ x row).2 = some y := by rw [← hb, h]
      obtain ⟨ih₁, ih₂⟩ := ih hnd.2.1
        fun hy ↦ hnd.2.2 y (mem_of_superRowBump_snd_eq_some h) y hy rfl
      simp [superRowInsert_cons_of_eq_some, superRowInsertIndex_cons_of_eq_some, h₂, hb, ih₁, ih₂]

private theorem superRS_eq_of_nodup {α : Type*} [LinearOrder α] (ε₁ ε₂ : α → ZMod 2)
    {w : List α} (hw : w.Nodup) : superRS ε₁ w = superRS ε₂ w := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [nodup_append] at hw; have ih' := ih hw.1; have hperm := flatten_superRS_fst_perm ε₁ w
    obtain ⟨hins, hidx⟩ := superRowInsert_eq_of_nodup ε₁ ε₂ (hperm.nodup_iff.mpr hw.1)
      fun hx' ↦ hw.2.2 x (hperm.subset hx') x mem_cons_self rfl
    rw [superRS_append_singleton, superRS_append_singleton, ← ih', hins, hidx]

private theorem wordShape_eq_of_nodup {α : Type*} [LinearOrder α] (ε₁ ε₂ : α → ZMod 2)
    {w : List α} (hw : w.Nodup) :
    SuperTableau.wordShape ε₁ w = SuperTableau.wordShape ε₂ w := by
  apply YoungDiagram.rowLen_injective; ext i
  rw [SuperTableau.rowLen_wordShape, SuperTableau.rowLen_wordShape, superRS_eq_of_nodup ε₁ ε₂ hw]

end LocalHelpers

/-! ### Section 3.3: Super-RSK Correspondence and Jeu de Taquin Compatibility -/

section RSKSkewInsert

variable {α₁ α₂ : Type*} [LinearOrder α₂]

/-- Iteratively insert the bottom letters of `w` into `tRows` via `superRowInsert`, recording the
top letters as `some x` in newly created boxes alongside `none` on the original boxes. -/
def rskSkewInsertRows (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) (tRows : List (List α₂)) :
    List (List α₂) × List (List (Option α₁)) :=
  w.foldl (fun p xy ↦ (superRowInsert ε₂ xy.2 p.1,
      appendToRow (some xy.1) (superRowInsertIndex ε₂ xy.2 p.1) p.2))
    (tRows, tRows.map (List.map fun _ ↦ none))

/-- Explicit unfolding of `rskSkewInsertRows`. -/
theorem rskSkewInsertRows_def (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (tRows : List (List α₂)) : rskSkewInsertRows ε₂ w tRows = w.foldl (fun p xy ↦
      (superRowInsert ε₂ xy.2 p.1,
        appendToRow (some xy.1) (superRowInsertIndex ε₂ xy.2 p.1) p.2))
      (tRows, tRows.map (List.map fun _ ↦ none)) := (rfl)

@[simp]
theorem rskSkewInsertRows_nil (ε₂ : α₂ → ZMod 2) (tRows : List (List α₂)) :
    rskSkewInsertRows (α₁ := α₁) ε₂ [] tRows = (tRows, tRows.map (List.map fun _ ↦ none)) :=
  (rfl)

@[simp]
theorem rskSkewInsertRows_append_singleton (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (xy : α₁ × α₂) (tRows : List (List α₂)) :
    rskSkewInsertRows ε₂ (w ++ [xy]) tRows =
      (superRowInsert ε₂ xy.2 (rskSkewInsertRows ε₂ w tRows).1,
        appendToRow (some xy.1)
          (superRowInsertIndex ε₂ xy.2 (rskSkewInsertRows ε₂ w tRows).1)
          (rskSkewInsertRows ε₂ w tRows).2) := by
  simp [rskSkewInsertRows_def]

/-- Row-list insertion preserves `IsSuperTableauRows ε₂` at every step of `rskSkewInsertRows`. -/
theorem isSuperTableauRows_rskSkewInsertRows_fst (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    {tRows : List (List α₂)} (ht : tRows.IsSuperTableauRows ε₂) :
    (rskSkewInsertRows ε₂ w tRows).1.IsSuperTableauRows ε₂ := by
  induction w using reverseRecOn with
  | nil => simpa using ht
  | append_singleton w xy ih =>
    simpa [rskSkewInsertRows_append_singleton] using isSuperTableauRows_superRowInsert ε₂ ih xy.2

/-- The outer Young diagram obtained by inserting the bottom row of `w` into `t`. -/
def rskSkewInsertShape (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) {μ : YoungDiagram}
    (t : SuperTableau ε₂ μ) : YoungDiagram :=
  (isSuperTableauRows_rskSkewInsertRows_fst ε₂ w t.isSuperTableauRows_toRows).shape

/-- Explicit unfolding of `rskSkewInsertShape`. -/
theorem rskSkewInsertShape_def (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) {μ : YoungDiagram}
    (t : SuperTableau ε₂ μ) :
    rskSkewInsertShape ε₂ w t =
      (isSuperTableauRows_rskSkewInsertRows_fst ε₂ w t.isSuperTableauRows_toRows).shape :=
  (rfl)

@[simp] theorem rowLens_rskSkewInsertShape (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    {μ : YoungDiagram} (t : SuperTableau ε₂ μ) :
    (rskSkewInsertShape ε₂ w t).rowLens = (rskSkewInsertRows ε₂ w t.toRows).1.map List.length :=
  IsSuperTableauRows.rowLens_shape _

@[simp] theorem rowLen_rskSkewInsertShape (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    {μ : YoungDiagram} (t : SuperTableau ε₂ μ) (i : ℕ) :
    (rskSkewInsertShape ε₂ w t).rowLen i =
      ((rskSkewInsertRows ε₂ w t.toRows).1.getD i []).length := by
  rw [← YoungDiagram.getD_rowLens, rowLens_rskSkewInsertShape, getD_eq_getElem?_getD,
    getD_eq_getElem?_getD, getElem?_map]
  cases (rskSkewInsertRows ε₂ w t.toRows).1[i]? <;> simp

/-- The straight super tableau `((...(t ← y₁) ← ...) ← y_k)` obtained by inserting the bottom row
of `w` into `t`. -/
def rskSkewInsertT (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) {μ : YoungDiagram}
    (t : SuperTableau ε₂ μ) : SuperTableau ε₂ (rskSkewInsertShape ε₂ w t) :=
  SuperTableau.ofRows
    (isSuperTableauRows_rskSkewInsertRows_fst ε₂ w t.isSuperTableauRows_toRows)
    (rowLens_rskSkewInsertShape ε₂ w t).symm

@[simp]
theorem rskSkewInsertT_apply (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) {μ : YoungDiagram}
    (t : SuperTableau ε₂ μ) (i j : ℕ) :
    rskSkewInsertT ε₂ w t i j = (rskSkewInsertRows ε₂ w t.toRows).1[i]?.bind (·[j]?) :=
  SuperTableau.ofRows_apply _ _ i j

@[simp]
theorem toRows_rskSkewInsertT (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) {μ : YoungDiagram}
    (t : SuperTableau ε₂ μ) :
    (rskSkewInsertT ε₂ w t).toRows = (rskSkewInsertRows ε₂ w t.toRows).1 :=
  SuperTableau.toRows_ofRows _ _

private theorem rskSkewInsertRows_shape_and_cells (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    {μ : YoungDiagram} (t : SuperTableau ε₂ μ) :
    (rskSkewInsertRows ε₂ w t.toRows).2.length = (rskSkewInsertRows ε₂ w t.toRows).1.length ∧
      (∀ i, ((rskSkewInsertRows ε₂ w t.toRows).2.getD i []).length =
        ((rskSkewInsertRows ε₂ w t.toRows).1.getD i []).length) ∧
      (∀ i j, (i, j) ∈ μ → ((rskSkewInsertRows ε₂ w t.toRows).2.getD i [])[j]? = some none) ∧
      (∀ i j, (i, j) ∉ μ → j < ((rskSkewInsertRows ε₂ w t.toRows).2.getD i []).length →
        ∃ a, ((rskSkewInsertRows ε₂ w t.toRows).2.getD i [])[j]? = some (some a)) := by
  induction w using reverseRecOn with
  | nil =>
    refine ⟨by simp, fun i ↦ by
        rw [rskSkewInsertRows_nil, getD_eq_getElem?_getD, getD_eq_getElem?_getD, getElem?_map]
        cases t.toRows[i]? <;> simp,
      fun i j hij ↦ ?_, fun i j hnot hlt ↦ ?_⟩
    · have hj : j < (t.toRows.getD i []).length :=
        (length_getD_toRows t i).symm ▸ YoungDiagram.mem_iff_lt_rowLen.mp hij
      rw [rskSkewInsertRows_nil, getD_eq_getElem?_getD, getElem?_map]
      cases hrow : t.toRows[i]? <;> simp_all [getD_eq_getElem?_getD]
    · rw [rskSkewInsertRows_nil, getD_eq_getElem?_getD, getElem?_map] at hlt
      have hj : j < (t.toRows.getD i []).length := by
        cases hrow : t.toRows[i]? <;> simp_all [getD_eq_getElem?_getD]
      exact absurd (YoungDiagram.mem_iff_lt_rowLen.mpr (length_getD_toRows t i ▸ hj)) hnot
  | append_singleton w xy ih =>
    obtain ⟨hlen, hrowlen, hinner, houter⟩ := ih
    set p := rskSkewInsertRows ε₂ w t.toRows
    have hk₂ : superRowInsertIndex ε₂ xy.2 p.1 ≤ p.2.length :=
      hlen ▸ superRowInsertIndex_le_length ε₂ xy.2 p.1
    rw [rskSkewInsertRows_append_singleton]
    refine ⟨by rw [length_appendToRow _ hk₂, length_superRowInsert, hlen], fun i ↦ ?_,
      fun i j hij ↦ ?_, fun i j hnot hlt ↦ ?_⟩
    · rw [getD_appendToRow _ hk₂, length_getD_superRowInsert]
      split_ifs with hik
      · subst hik; rw [length_append, length_singleton, hrowlen _]
      · exact hrowlen i
    · rw [getD_appendToRow _ hk₂]
      have h0 := hinner i j hij
      split_ifs with hik
      · subst hik; rwa [getElem?_append_left (List.getElem?_eq_some_iff.mp h0).1]
      · exact h0
    · rw [getD_appendToRow _ hk₂] at hlt ⊢
      split_ifs at hlt ⊢ with hik
      · subst hik; rw [length_append, length_singleton] at hlt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hjlt | rfl
        · rw [getElem?_append_left hjlt]; exact houter _ _ hnot hjlt
        · exact ⟨xy.1, by simp⟩
      · exact houter i j hnot hlt

/-- On an empty initial tableau `emptyTableau ε₂`, `rskSkewInsertRows` produces the exact rows of
`superRSKRows` (with `some` wrapping the recording tableau entries). -/
theorem rskSkewInsertRows_empty (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (rskSkewInsertRows ε₂ w (emptyTableau ε₂).toRows).1 = (superRSKRows ε₂ w).1 ∧
      (rskSkewInsertRows ε₂ w (emptyTableau ε₂).toRows).2 =
        (superRSKRows ε₂ w).2.map (List.map some) := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w xy ih =>
    rw [rskSkewInsertRows_append_singleton, superRSKRows_append_singleton, ih.1, ih.2]
    exact ⟨rfl, (appendToRow_map some xy.1 _ _).symm⟩

@[simp] theorem rskSkewInsertShape_empty (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    rskSkewInsertShape ε₂ w (emptyTableau ε₂) = superRSKShape ε₂ w := by
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_rskSkewInsertShape, rowLen_superRSKShape, (rskSkewInsertRows_empty ε₂ w).1]

/-- On `emptyTableau ε₂`, `rskSkewInsertT` agrees entrywise with `superRSK_T ε₂ w`. -/
theorem rskSkewInsertT_empty_apply (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) (i j : ℕ) :
    rskSkewInsertT ε₂ w (emptyTableau ε₂) i j = superRSK_T ε₂ w i j := by
  rw [rskSkewInsertT_apply, superRSK_T_apply, (rskSkewInsertRows_empty ε₂ w).1]

/-- On `emptyTableau ε₂`, `rskSkewInsertT` recovers `superRSK_T ε₂ w` on `Σ μ, SuperTableau ε₂ μ`.
-/
theorem rskSkewInsertT_empty (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (⟨rskSkewInsertShape ε₂ w (emptyTableau ε₂),
        rskSkewInsertT ε₂ w (emptyTableau ε₂)⟩ : Σ μ, SuperTableau ε₂ μ) =
      ⟨superRSKShape ε₂ w, superRSK_T ε₂ w⟩ :=
  sigma_superTableau_eq_iff_toRows.mpr
    (by rw [toRows_rskSkewInsertT, toRows_superRSK_T, (rskSkewInsertRows_empty ε₂ w).1])

end RSKSkewInsert

section SkewProofHelpers

variable {α₁ α₂ : Type*} [LinearOrder α₂]

private def rowIndexTableau (μ : YoungDiagram) : SuperTableau (fun _ : ℕ ↦ (0 : ZMod 2)) μ where
  entry i j := if (i, j) ∈ μ then some i else none
  isSome' h := by simp [h]
  zeros' h := by simp [h]
  row_rel' {i j₁ j₂ x y} hj h₂ hx hy := by
    rw [ite_eq_left (μ.up_left_mem le_rfl hj.le h₂)] at hx; rw [ite_eq_left h₂] at hy
    cases hx; cases hy; exact (superRowRel_refl_iff _ _).mpr rfl
  col_rel' {i₁ i₂ j x y} hi h₂ hx hy := by
    rw [ite_eq_left (μ.up_left_mem hi.le le_rfl h₂)] at hx; rw [ite_eq_left h₂] at hy
    cases hx; cases hy; exact superColRel_of_lt hi

private def sumLexParity (ε₁ : α₁ → ZMod 2) : ℕ ⊕ₗ α₁ → ZMod 2
  | Sum.inlₗ _ => 0
  | Sum.inrₗ x => ε₁ x

private def inlLexEmb [LinearOrder α₁] : ℕ ↪o (ℕ ⊕ₗ α₁) where
  toFun := Sum.inlₗ
  inj' _ _ h := by cases h; rfl
  map_rel_iff' := Sum.Lex.inl_le_inl_iff

private def inrLexEmb [LinearOrder α₁] : α₁ ↪o (ℕ ⊕ₗ α₁) where
  toFun := Sum.inrₗ
  inj' _ _ h := by cases h; rfl
  map_rel_iff' := Sum.Lex.inr_le_inr_iff

private def sumToOpt (x : ℕ ⊕ₗ α₁) : Option α₁ :=
  match ofLex x with | Sum.inl _ => none | Sum.inr a => some a

private def isInrSum (x : ℕ ⊕ₗ α₁) : Bool :=
  match ofLex x with | Sum.inl _ => false | Sum.inr _ => true

private theorem sumToOpt_inl (n : ℕ) : sumToOpt (α₁ := α₁) (Sum.inlₗ n) = none := rfl
private theorem sumToOpt_inr (a : α₁) : sumToOpt (Sum.inrₗ a) = some a := rfl
private theorem isInrSum_inl (n : ℕ) : isInrSum (α₁ := α₁) (Sum.inlₗ n) = false := rfl
private theorem isInrSum_inr (a : α₁) : isInrSum (Sum.inrₗ a) = true := rfl

private theorem isInrSum_eq_true_iff {x : ℕ ⊕ₗ α₁} :
    isInrSum x = true ↔ ∃ a, x = Sum.inrₗ a := by
  cases hx : ofLex x with
  | inl n => have h : x = Sum.inlₗ n := ofLex.injective hx; subst h; simp [isInrSum_inl]
  | inr a => have h : x = Sum.inrₗ a := ofLex.injective hx; subst h; simp [isInrSum_inr]

private theorem isSignedTwoRowed_map_prod_fst {β₁ γ₁ β₂ : Type*}
    [LinearOrder β₁] [LinearOrder γ₁] [LinearOrder β₂]
    (f : β₁ ↪o γ₁) (ε₁ : γ₁ → ZMod 2) (ε₂ : β₂ → ZMod 2) {u : List (β₁ × β₂)}
    (hu : IsSignedTwoRowed (ε₁ ∘ f) ε₂ u) :
    IsSignedTwoRowed ε₁ ε₂ (u.map (Prod.map f id)) := by
  rw [isSignedTwoRowed_def, pairwise_map]; refine hu.imp fun {p q} h ↦ ?_
  rcases p with ⟨_, _⟩; rcases q with ⟨_, _⟩
  rw [signedProdRowRel_def, signedProdLT_def, signedProdParity_eq] at h ⊢
  simpa [Prod.map, f.lt_iff_lt, f.injective.eq_iff] using h

private theorem isSignedTwoRowed_map_prod_snd {β₁ β₂ γ₂ : Type*}
    [LinearOrder β₁] [LinearOrder β₂] [LinearOrder γ₂]
    (f : β₂ ↪o γ₂) (ε₁ : β₁ → ZMod 2) (ε₂ : γ₂ → ZMod 2) {u : List (β₁ × β₂)}
    (hu : IsSignedTwoRowed ε₁ (ε₂ ∘ f) u) :
    IsSignedTwoRowed ε₁ ε₂ (u.map (Prod.map id f)) := by
  rw [isSignedTwoRowed_def, pairwise_map]; refine hu.imp fun {p q} h ↦ ?_
  rcases p with ⟨_, _⟩; rcases q with ⟨_, _⟩
  rw [signedProdRowRel_def, signedProdLT_def, signedProdParity_eq] at h ⊢
  simpa [Prod.map, f.lt_iff_lt, f.injective.eq_iff] using h

private theorem superRSKRows_map_prod_fst {γ₁ γ₂ δ : Type*} [LinearOrder δ]
    (f : γ₁ → γ₂) (ε₂ : δ → ZMod 2) (u : List (γ₁ × δ)) :
    (superRSKRows ε₂ (u.map (Prod.map f id))).1 = (superRSKRows ε₂ u).1 ∧
      (superRSKRows ε₂ (u.map (Prod.map f id))).2 = (superRSKRows ε₂ u).2.map (List.map f) := by
  induction u using reverseRecOn with
  | nil => simp
  | append_singleton u xy ih =>
    rw [map_append, map_singleton, superRSKRows_append_singleton, superRSKRows_append_singleton,
      ih.1, ih.2]
    exact ⟨rfl, (appendToRow_map f xy.1 _ _).symm⟩

private theorem superRSKRows_append {γ₁ γ₂ : Type*} [LinearOrder γ₂]
    (ε₂ : γ₂ → ZMod 2) (u v : List (γ₁ × γ₂)) :
    superRSKRows ε₂ (u ++ v) = v.foldl (fun p xy ↦
      (superRowInsert ε₂ xy.2 p.1, appendToRow xy.1 (superRowInsertIndex ε₂ xy.2 p.1) p.2))
      (superRSKRows ε₂ u) := by
  rw [superRSKRows_def, superRSKRows_def, foldl_append]

private theorem foldl_skew_eq_map_sumToOpt {ε₂ : α₂ → ZMod 2}
    (v : List (α₁ × α₂)) (t₀ : List (List α₂)) (q₀ : List (List (ℕ ⊕ₗ α₁))) :
    let stepSum := fun (p : List (List α₂) × List (List (ℕ ⊕ₗ α₁))) (xy : α₁ × α₂) ↦
      (superRowInsert ε₂ xy.2 p.1,
        appendToRow (Sum.inrₗ xy.1) (superRowInsertIndex ε₂ xy.2 p.1) p.2)
    let stepOpt := fun (p : List (List α₂) × List (List (Option α₁))) (xy : α₁ × α₂) ↦
      (superRowInsert ε₂ xy.2 p.1,
        appendToRow (some xy.1) (superRowInsertIndex ε₂ xy.2 p.1) p.2)
    (v.foldl stepOpt (t₀, q₀.map (List.map sumToOpt))).1 = (v.foldl stepSum (t₀, q₀)).1 ∧
      (v.foldl stepOpt (t₀, q₀.map (List.map sumToOpt))).2 =
        (v.foldl stepSum (t₀, q₀)).2.map (List.map sumToOpt) := by
  induction v using reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton v xy ih =>
    simp only [foldl_append, foldl_cons, foldl_nil]
    have hsum : (some xy.1 : Option α₁) = sumToOpt (Sum.inrₗ xy.1) := rfl
    rw [ih.1, ih.2, hsum, ← appendToRow_map (sumToOpt (α₁ := α₁)) (Sum.inrₗ xy.1)]
    exact ⟨rfl, rfl⟩

private theorem sigma_pair_toRows {β₁ β₂ : Type*} [LinearOrder β₁] [LinearOrder β₂]
    {δ₁ : β₁ → ZMod 2} {δ₂ : β₂ → ZMod 2} {μ₁ μ₂ : YoungDiagram}
    {T₁ : SuperTableau δ₂ μ₁} {Q₁ : SuperTableau δ₁ μ₁}
    {T₂ : SuperTableau δ₂ μ₂} {Q₂ : SuperTableau δ₁ μ₂}
    (h : (⟨μ₁, T₁, Q₁⟩ : Σ μ : YoungDiagram, SuperTableau δ₂ μ × SuperTableau δ₁ μ) =
      ⟨μ₂, T₂, Q₂⟩) :
    T₁.toRows = T₂.toRows ∧ Q₁.toRows = Q₂.toRows := by
  obtain ⟨hμ, hp⟩ := Sigma.ext_iff.mp h
  subst hμ; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hp); exact ⟨rfl, rfl⟩

private def skewPreArray (ε₂ : α₂ → ZMod 2) {μ : YoungDiagram} (t : SuperTableau ε₂ μ) :
    { w' : List (ℕ × α₂) // IsSignedTwoRowed (fun _ : ℕ ↦ (0 : ZMod 2)) ε₂ w' } :=
  (superRSKEquiv (fun _ : ℕ ↦ (0 : ZMod 2)) ε₂).symm ⟨μ, t, rowIndexTableau μ⟩

private theorem superRSKRows_skewPreArray (ε₂ : α₂ → ZMod 2) {μ : YoungDiagram}
    (t : SuperTableau ε₂ μ) :
    superRSKRows ε₂ (skewPreArray ε₂ t).1 = (t.toRows, (rowIndexTableau μ).toRows) := by
  have h := (superRSKEquiv (fun _ : ℕ ↦ (0 : ZMod 2)) ε₂).apply_symm_apply
    ⟨μ, t, rowIndexTableau μ⟩
  change superRSKEquiv (fun _ ↦ 0) ε₂ (skewPreArray ε₂ t) = ⟨μ, t, rowIndexTableau μ⟩ at h
  rw [superRSKEquiv_apply] at h; obtain ⟨hT, hQ⟩ := sigma_pair_toRows h
  rw [toRows_superRSK_T] at hT; rw [toRows_superRSK_Q] at hQ; exact Prod.ext hT hQ

private def skewCombinedWord (ε₂ : α₂ → ZMod 2) {μ : YoungDiagram} (t : SuperTableau ε₂ μ)
    (w : List (α₁ × α₂)) : List ((ℕ ⊕ₗ α₁) × α₂) :=
  (skewPreArray ε₂ t).1.map (Prod.map Sum.inlₗ id) ++ w.map (Prod.map Sum.inrₗ id)

private theorem isSignedTwoRowed_skewCombinedWord [LinearOrder α₁] {ε₁ : α₁ → ZMod 2}
    {ε₂ : α₂ → ZMod 2} {μ : YoungDiagram} (t : SuperTableau ε₂ μ) {w : List (α₁ × α₂)}
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    IsSignedTwoRowed (sumLexParity ε₁) ε₂ (skewCombinedWord ε₂ t w) := by
  rw [skewCombinedWord, isSignedTwoRowed_def, pairwise_append]
  refine ⟨isSignedTwoRowed_map_prod_fst (inlLexEmb (α₁ := α₁)) (sumLexParity ε₁) ε₂
      (skewPreArray ε₂ t).2,
    isSignedTwoRowed_map_prod_fst (inrLexEmb (α₁ := α₁)) (sumLexParity ε₁) ε₂ hw,
    fun p hp q hq ↦ ?_⟩
  obtain ⟨p', _, rfl⟩ := mem_map.mp hp; obtain ⟨q', _, rfl⟩ := mem_map.mp hq
  exact Or.inl (Or.inl (Sum.Lex.inl_lt_inr p'.1 q'.1))

private theorem superRSKRows_skewCombinedWord (ε₂ : α₂ → ZMod 2) {μ : YoungDiagram}
    (t : SuperTableau ε₂ μ) (w : List (α₁ × α₂)) :
    (superRSKRows ε₂ (skewCombinedWord ε₂ t w)).1 = (rskSkewInsertRows ε₂ w t.toRows).1 ∧
      (rskSkewInsertRows ε₂ w t.toRows).2 =
        (superRSKRows ε₂ (skewCombinedWord ε₂ t w)).2.map (List.map sumToOpt) := by
  have hpre := superRSKRows_map_prod_fst (Sum.inlₗ : ℕ → ℕ ⊕ₗ α₁) ε₂ (skewPreArray ε₂ t).1
  rw [superRSKRows_skewPreArray] at hpre; dsimp only at hpre
  have hfold := foldl_skew_eq_map_sumToOpt (ε₂ := ε₂) w t.toRows
    ((rowIndexTableau μ).toRows.map (List.map (Sum.inlₗ (β := α₁))))
  have hmap_none :
      ((rowIndexTableau μ).toRows.map (List.map (Sum.inlₗ (β := α₁)))).map
          (List.map (sumToOpt (α₁ := α₁))) =
        t.toRows.map (List.map fun _ ↦ (none : Option α₁)) := by
    rw [map_map]; refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
    exact List.ext_getElem (by simp) fun j _ _ ↦ by simp [sumToOpt_inl]
  have hpre' : superRSKRows ε₂ ((skewPreArray ε₂ t).1.map (Prod.map Sum.inlₗ id)) =
      (t.toRows, (rowIndexTableau μ).toRows.map (List.map (Sum.inlₗ (β := α₁)))) :=
    Prod.ext hpre.1 hpre.2
  have hcomb : superRSKRows ε₂ (skewCombinedWord ε₂ t w) =
      w.foldl (fun p xy ↦ (superRowInsert ε₂ xy.2 p.1,
        appendToRow (Sum.inrₗ xy.1) (superRowInsertIndex ε₂ xy.2 p.1) p.2))
        (t.toRows, (rowIndexTableau μ).toRows.map (List.map (Sum.inlₗ (β := α₁)))) := by
    rw [skewCombinedWord, superRSKRows_append, foldl_map, hpre']; rfl
  rw [rskSkewInsertRows_def, ← hmap_none, hcomb]; exact ⟨hfold.1.symm, hfold.2⟩

private theorem rskSkewInsertShape_eq_combined (ε₂ : α₂ → ZMod 2) {μ : YoungDiagram}
    (t : SuperTableau ε₂ μ) (w : List (α₁ × α₂)) :
    rskSkewInsertShape ε₂ w t = superRSKShape ε₂ (skewCombinedWord ε₂ t w) := by
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_rskSkewInsertShape, rowLen_superRSKShape, (superRSKRows_skewCombinedWord ε₂ t w).1]

private theorem rskSkewInsertS_entry_eq_bind [LinearOrder α₁] {ε₁ : α₁ → ZMod 2}
    {ε₂ : α₂ → ZMod 2} (w : List (α₁ × α₂)) {μ : YoungDiagram} (t : SuperTableau ε₂ μ)
    (hw : IsSignedTwoRowed ε₁ ε₂ w) (i j : ℕ) :
    Option.join ((rskSkewInsertRows ε₂ w t.toRows).2[i]?.bind (·[j]?)) =
      (superRSK_Q (sumLexParity ε₁) ε₂ (skewCombinedWord ε₂ t w)
        (isSignedTwoRowed_skewCombinedWord t hw) i j).bind sumToOpt := by
  rw [superRSK_Q_apply, (superRSKRows_skewCombinedWord ε₂ t w).2, getElem?_map]
  cases (superRSKRows ε₂ (skewCombinedWord ε₂ t w)).2[i]? with
  | none => rfl
  | some row => simp only [Option.map_some, Option.bind_some, getElem?_map]; cases row[j]? <;> rfl

private theorem rskSkewInsertS_entry_some_imp [LinearOrder α₁] (ε₁ : α₁ → ZMod 2)
    {ε₂ : α₂ → ZMod 2} {w : List (α₁ × α₂)} {μ : YoungDiagram} {t : SuperTableau ε₂ μ}
    (hw : IsSignedTwoRowed ε₁ ε₂ w) {i j : ℕ} {x : α₁}
    (hx : Option.join ((rskSkewInsertRows ε₂ w t.toRows).2[i]?.bind (·[j]?)) = some x) :
    superRSK_Q (sumLexParity ε₁) ε₂ (skewCombinedWord ε₂ t w)
      (isSignedTwoRowed_skewCombinedWord t hw) i j = some (Sum.inrₗ x) := by
  rw [rskSkewInsertS_entry_eq_bind w t hw i j] at hx
  cases h : superRSK_Q (sumLexParity ε₁) ε₂ (skewCombinedWord ε₂ t w)
      (isSignedTwoRowed_skewCombinedWord t hw) i j with
  | none => simp [h] at hx
  | some v =>
    rw [h, Option.bind_some] at hx
    cases hv : ofLex v with
    | inl n => have h' : v = Sum.inlₗ n := ofLex.injective hv; subst h'; simp [sumToOpt_inl] at hx
    | inr a =>
      have h' : v = Sum.inrₗ a := ofLex.injective hv; subst h'
      simp only [sumToOpt_inr, Option.some.injEq] at hx; subst hx; rfl

end SkewProofHelpers

section SkewInsertionTheorem

variable {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]

/-- The super skew tableau `S` of shape `rskSkewInsertShape ε₂ w t / μ` formed by successively
placing the top letters of `w` into the newly added boxes while row-inserting the bottom letters
of `w` into `t`. -/
def rskSkewInsertS (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    {μ : YoungDiagram} (t : SuperTableau ε₂ μ) (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    SuperSkewTableau ε₁ μ (rskSkewInsertShape ε₂ w t) where
  entry i j := Option.join ((rskSkewInsertRows ε₂ w t.toRows).2[i]?.bind (·[j]?))
  le {c} hc := by
    obtain ⟨_, hrowlen, hinner, _⟩ := rskSkewInsertRows_shape_and_cells ε₂ w t
    have hj := (List.getElem?_eq_some_iff.mp (hinner c.1 c.2 hc)).1
    rw [hrowlen c.1, ← rowLen_rskSkewInsertShape ε₂ w t c.1] at hj
    exact YoungDiagram.mem_iff_lt_rowLen.mpr hj
  isSome' {i j} hin hout := by
    obtain ⟨_, hrowlen, _, houter⟩ := rskSkewInsertRows_shape_and_cells ε₂ w t
    have hj : j < ((rskSkewInsertRows ε₂ w t.toRows).2.getD i []).length := by
      rw [hrowlen i, ← rowLen_rskSkewInsertShape ε₂ w t i]
      exact YoungDiagram.mem_iff_lt_rowLen.mp hout
    obtain ⟨a, ha⟩ := houter i j hin hj
    have hi : i < (rskSkewInsertRows ε₂ w t.toRows).2.length := by
      by_contra hge; rw [getD_eq_default _ _ (not_lt.mp hge)] at hj; simp at hj
    rw [getD_eq_getElem _ [] hi] at ha; rw [getElem?_eq_getElem hi, Option.bind_some, ha]; rfl
  none_inner' {i j} hin := by
    obtain ⟨_, _, hinner, _⟩ := rskSkewInsertRows_shape_and_cells ε₂ w t
    have h0 := hinner i j hin
    have hi : i < (rskSkewInsertRows ε₂ w t.toRows).2.length := by
      by_contra hge; rw [getD_eq_default _ _ (not_lt.mp hge)] at h0; simp at h0
    rw [getD_eq_getElem _ [] hi] at h0; rw [getElem?_eq_getElem hi, Option.bind_some, h0]; rfl
  none_outer' {i j} hout := by
    obtain ⟨_, hrowlen, _, _⟩ := rskSkewInsertRows_shape_and_cells ε₂ w t
    have hj : ((rskSkewInsertRows ε₂ w t.toRows).2.getD i []).length ≤ j := by
      rw [hrowlen i, ← rowLen_rskSkewInsertShape ε₂ w t i]
      exact not_lt.mp fun hlt ↦ hout (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
    by_cases hi : i < (rskSkewInsertRows ε₂ w t.toRows).2.length
    · rw [getD_eq_getElem _ [] hi] at hj
      rw [getElem?_eq_getElem hi, Option.bind_some, getElem?_eq_none hj]; rfl
    · rw [getElem?_eq_none (not_lt.mp hi)]; rfl
  row_rel' {i j₁ j₂ x y} hj _ _ hx hy := by
    let Q := superRSK_Q (sumLexParity ε₁) ε₂ (skewCombinedWord ε₂ t w)
      (isSignedTwoRowed_skewCombinedWord t hw)
    have hQ₂ : Q i j₂ = some (Sum.inrₗ y) := rskSkewInsertS_entry_some_imp ε₁ hw hy
    exact (superRowRel_map_orderEmbedding inrLexEmb (sumLexParity ε₁) x y).mpr
      (Q.row_rel' hj (Q.isSome_iff.mp (by simp [hQ₂])) (rskSkewInsertS_entry_some_imp ε₁ hw hx)
        hQ₂)
  col_rel' {i₁ i₂ j x y} hi _ _ hx hy := by
    let Q := superRSK_Q (sumLexParity ε₁) ε₂ (skewCombinedWord ε₂ t w)
      (isSignedTwoRowed_skewCombinedWord t hw)
    have hQ₂ : Q i₂ j = some (Sum.inrₗ y) := rskSkewInsertS_entry_some_imp ε₁ hw hy
    exact (superColRel_map_orderEmbedding inrLexEmb (sumLexParity ε₁) x y).mpr
      (Q.col_rel' hi (Q.isSome_iff.mp (by simp [hQ₂])) (rskSkewInsertS_entry_some_imp ε₁ hw hx)
        hQ₂)

@[simp] theorem rskSkewInsertS_apply (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    {μ : YoungDiagram} (t : SuperTableau ε₂ μ) (hw : IsSignedTwoRowed ε₁ ε₂ w) (i j : ℕ) :
    rskSkewInsertS ε₁ ε₂ w t hw i j =
      Option.join ((rskSkewInsertRows ε₂ w t.toRows).2[i]?.bind (·[j]?)) := (rfl)

/-- On `emptyTableau ε₂`, `rskSkewInsertS` agrees entrywise with `superRSK_Q ε₁ ε₂ w hw`. -/
theorem rskSkewInsertS_empty_apply (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (w : List (α₁ × α₂)) (hw : IsSignedTwoRowed ε₁ ε₂ w) (i j : ℕ) :
    rskSkewInsertS ε₁ ε₂ w (emptyTableau ε₂) hw i j = superRSK_Q ε₁ ε₂ w hw i j := by
  rw [rskSkewInsertS_apply, superRSK_Q_apply, (rskSkewInsertRows_empty ε₂ w).2, getElem?_map]
  cases (superRSKRows ε₂ w).2[i]? with
  | none => rfl
  | some row => simp only [Option.map_some, Option.bind_some, getElem?_map]; cases row[j]? <;> rfl

/-- Super-plactic form of `P:SuperRSKSuperJeuDeTaquin`: the column reading word of
`rskSkewInsertS ε₁ ε₂ w t hw` is super-plactic equivalent to `(superRSK_Q ε₁ ε₂ w hw).colReading`.
-/
theorem superRSKSuperJeuDeTaquin_plactic (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (w : List (α₁ × α₂)) {μ : YoungDiagram} (t : SuperTableau ε₂ μ)
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    SuperPlacticRel ε₁ (rskSkewInsertS ε₁ ε₂ w t hw).colReading
      (superRSK_Q ε₁ ε₂ w hw).colReading := by
  let W := skewCombinedWord ε₂ t w
  have hW : IsSignedTwoRowed (sumLexParity ε₁) ε₂ W := isSignedTwoRowed_skewCombinedWord t hw
  let Q_W := superRSK_Q (sumLexParity ε₁) ε₂ W hW
  let S := rskSkewInsertS ε₁ ε₂ w t hw
  have hsh : superRSKShape ε₂ W = rskSkewInsertShape ε₂ w t :=
    (rskSkewInsertShape_eq_combined ε₂ t w).symm
  have hS_entry : ∀ i j, S i j = (Q_W i j).bind sumToOpt := rskSkewInsertS_entry_eq_bind w t hw
  have hcol : Q_W.colReading.filter isInrSum = S.colReading.map Sum.inrₗ := by
    rw [SuperTableau.colReading_def, SuperSkewTableau.colReading_def,
      congrArg (·.rowLen 0) hsh, filter_flatMap, map_flatMap]
    refine flatMap_congr fun j _ ↦ ?_
    rw [SuperTableau.colWord_def, SuperSkewTableau.colWord_def, congrArg (·.colLen 0) hsh]
    induction (List.range ((rskSkewInsertShape ε₂ w t).colLen 0)).reverse with
    | nil => rfl
    | cons i is ih =>
      simp only [filterMap_cons, hS_entry i j]
      cases Q_W i j with
      | none => exact ih
      | some v =>
        cases hv : ofLex v with
        | inl n =>
          have hv' : v = Sum.inlₗ n := ofLex.injective hv; subst hv'
          rw [List.filter_cons_of_neg (by simp [isInrSum_inl]), Option.bind_some, sumToOpt_inl]
          exact ih
        | inr a =>
          have hv' : v = Sum.inrₗ a := ofLex.injective hv; subst hv'
          rw [List.filter_cons_of_pos (isInrSum_inr a), Option.bind_some, sumToOpt_inr]
          dsimp only; rw [List.map_cons, ih]
  have hsym_W := (hasRSKSymmetry_iff _ _ _).mp (symmetryRSK hW)
  have hrel_W : SuperPlacticRel (sumLexParity ε₁)
      ((signedTwoRowInv ε₂ W).map Prod.snd) Q_W.colReading := by
    rw [crossSectionProperty_rows, ← superRSKRows_fst_eq_superRS, (Prod.mk.inj hsym_W).1,
      ← toRows_superRSK_Q _ _ _ hW, SuperTableau.superRS_fst_colReading]
  have hconv : ∀ a b c : ℕ ⊕ₗ α₁, a ≤ b → b ≤ c → isInrSum a = true → isInrSum c = true →
      isInrSum b = true := by
    intro a b _ hab _ ha _; obtain ⟨_, rfl⟩ := isInrSum_eq_true_iff.mp ha
    cases hb : ofLex b with
    | inl y => exact absurd ((ofLex.injective hb : b = Sum.inlₗ y) ▸ hab) Sum.Lex.not_inr_le_inl
    | inr y => exact isInrSum_eq_true_iff.mpr ⟨y, ofLex.injective hb⟩
  have hinv_eq : (signedTwoRowInv ε₂ W).filter (fun p ↦ isInrSum p.2) =
      (signedTwoRowInv ε₂ w).map (Prod.map id Sum.inrₗ) := by
    refine eq_of_isSignedTwoRowed_of_perm ?_
      ((isSignedTwoRowed_signedTwoRowInv hW).sublist filter_sublist)
      (isSignedTwoRowed_map_prod_snd (inrLexEmb (α₁ := α₁)) ε₂ (sumLexParity ε₁)
        (isSignedTwoRowed_signedTwoRowInv hw))
    refine ((signedTwoRowInv_perm ε₂ W).filter _).trans (Perm.trans ?_
      ((signedTwoRowInv_perm ε₂ w).map (Prod.map id Sum.inrₗ)).symm)
    dsimp only [W]; rw [skewCombinedWord, map_append, filter_append, map_map, map_map]
    have h1 : ((skewPreArray ε₂ t).1.map (Prod.swap ∘ Prod.map (Sum.inlₗ (β := α₁)) id)).filter
        (fun p ↦ isInrSum p.2) = [] := by
      rw [filter_eq_nil_iff]; rintro p hp
      obtain ⟨_, _, rfl⟩ := mem_map.mp hp; simp [isInrSum_inl]
    have h2 : (w.map (Prod.swap ∘ Prod.map Sum.inrₗ id)).filter (fun p ↦ isInrSum p.2) =
        (w.map Prod.swap).map (Prod.map id Sum.inrₗ) := by
      rw [filter_map, map_map]
      have hall : w.filter ((fun p ↦ isInrSum p.2) ∘ Prod.swap ∘ Prod.map Sum.inrₗ id) = w :=
        filter_eq_self.mpr fun q _ ↦ by simp [isInrSum_inr]
      rw [hall]; rfl
    rw [h1, nil_append, h2]
  have hmap_W : (((signedTwoRowInv ε₂ W).map Prod.snd).filter isInrSum) =
      ((signedTwoRowInv ε₂ w).map Prod.snd).map Sum.inrₗ := by
    rw [filter_map]
    change ((signedTwoRowInv ε₂ W).filter (fun p ↦ isInrSum p.2)).map Prod.snd = _
    rw [hinv_eq, map_map, map_map]; rfl
  have hfilt_W := superPlacticRel_filter_of_orderConvex isInrSum hconv hrel_W
  rw [hmap_W, hcol] at hfilt_W
  have hrel_S := (superPlacticRel_map_orderEmbedding_iff (inrLexEmb (α₁ := α₁))
    (sumLexParity ε₁) _ _).mp hfilt_W
  have hsym_w := (hasRSKSymmetry_iff _ _ _).mp (symmetryRSK hw)
  have hrel_Q : SuperPlacticRel ε₁
      ((signedTwoRowInv ε₂ w).map Prod.snd) (superRSK_Q ε₁ ε₂ w hw).colReading := by
    rw [crossSectionProperty_rows, ← superRSKRows_fst_eq_superRS, (Prod.mk.inj hsym_w).1,
      ← toRows_superRSK_Q _ _ _ hw, SuperTableau.superRS_fst_colReading]
  exact hrel_S.symm.trans hrel_Q

/-- On `emptyTableau ε₂`, converting `rskSkewInsertS` via `SuperSkewTableau.botEquiv` recovers
`superRSK_Q ε₁ ε₂ w hw` on `Σ μ, SuperTableau ε₁ μ`. -/
theorem rskSkewInsert_empty_botEquiv (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (w : List (α₁ × α₂)) (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    (⟨rskSkewInsertShape ε₂ w (emptyTableau ε₂),
        SuperSkewTableau.botEquiv ε₁ _ (rskSkewInsertS ε₁ ε₂ w (emptyTableau ε₂) hw)⟩ :
        Σ μ, SuperTableau ε₁ μ) =
      ⟨superRSKShape ε₂ w, superRSK_Q ε₁ ε₂ w hw⟩ := by
  rw [sigma_superTableau_eq_iff_toRows, ← SuperTableau.superRS_fst_colReading,
    ← SuperTableau.superRS_fst_colReading, ← crossSectionProperty_rows,
    SuperSkewTableau.colReading_botEquiv]
  exact superRSKSuperJeuDeTaquin_plactic ε₁ ε₂ w (emptyTableau ε₂) hw

/-- **Proposition `P:SuperRSKSuperJeuDeTaquin` (`SuperRSK.tex:2633-2641`)**: for any valid signed
two-rowed array `w` and any super tableau `t`, inserting the bottom row of `w` into `t` while
placing the top row in the newly created boxes produces a super skew tableau `S` whose
rectification equals `Q(w)`. -/
theorem superRSKSuperJeuDeTaquin (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (w : List (α₁ × α₂)) {μ : YoungDiagram} (t : SuperTableau ε₂ μ)
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    rectify (rskSkewInsertS ε₁ ε₂ w t hw) = ⟨superRSKShape ε₂ w, superRSK_Q ε₁ ε₂ w hw⟩ := by
  rw [rectify_eq_ofWord,
    (crossSectionProperty ε₁ _ _).mp (superRSKSuperJeuDeTaquin_plactic ε₁ ε₂ w t hw)]
  exact sigma_superTableau_eq_iff_toRows.mpr
    (by rw [SuperTableau.toRows_ofWord, SuperTableau.superRS_fst_colReading])

end SkewInsertionTheorem

section SkewWorkedExample

/-- First-row parity on `ℕ` for `Ex:SuperRSKSuperJeuDetaquin`: even integers have parity `0` and
odd integers have parity `1`. -/
def exTaquinEps₁ (x : ℕ) : ZMod 2 := (x : ZMod 2)

/-- Second-row parity on `ℕ` for `Ex:SuperRSKSuperJeuDetaquin`: even integers have parity `1` and
odd integers have parity `0`. -/
def exTaquinEps₂ (y : ℕ) : ZMod 2 := ((y + 1 : ℕ) : ZMod 2)

/-- The signed two-rowed array `w` of `Ex:SuperRSKSuperJeuDetaquin` (`SuperRSK.tex:2664-2669`). -/
def exTaquinW : List (ℕ × ℕ) :=
  [(1, 3), (1, 2), (2, 1), (2, 2), (3, 4), (3, 3), (4, 1), (4, 2)]

/-- Row list of the initial super tableau `t = [[1, 1, 1], [2, 3], [4, 5], [4]]` in
`Ex:SuperRSKSuperJeuDetaquin` (`SuperRSK.tex:2696-2704`). -/
def exTaquinTabRows : List (List ℕ) := [[1, 1, 1], [2, 3], [4, 5], [4]]

theorem exTaquin_isSignedTwoRowed :
    IsSignedTwoRowed exTaquinEps₁ exTaquinEps₂ exTaquinW := by decide

theorem isSuperTableauRows_exTaquinTabRows :
    exTaquinTabRows.IsSuperTableauRows exTaquinEps₂ := by
  have h : (superRS exTaquinEps₂ [4, 4, 5, 2, 3, 1, 1, 1]).1 = exTaquinTabRows := by decide
  rw [← h]; exact isSuperTableauRows_superRS_fst _ _

/-- Concrete initial super tableau `t` of shape `(3, 2, 2, 1)` over `(ℕ, exTaquinEps₂)` for
`Ex:SuperRSKSuperJeuDetaquin`. -/
def exTaquinTab : SuperTableau exTaquinEps₂ isSuperTableauRows_exTaquinTabRows.shape :=
  SuperTableau.ofRows isSuperTableauRows_exTaquinTabRows
    isSuperTableauRows_exTaquinTabRows.rowLens_shape.symm

/-- Explicit row-by-row output `(T', S')` of inserting `exTaquinW` into `exTaquinTab`
(`SuperRSK.tex:2864-2885`). -/
theorem exTaquin_rskSkewInsertRows :
    rskSkewInsertRows exTaquinEps₂ exTaquinW exTaquinTabRows =
      ([[1, 1, 1, 1, 1, 2], [2, 3, 3, 3], [2, 4], [2, 5], [4], [4]],
        [[none, none, none, some 1, some 2, some 3], [none, none, some 1, some 3],
          [none, none], [none, some 4], [some 2], [some 4]]) := by
  rw [rskSkewInsertRows_def]; simp only [appendToRow_eq_modify]; decide

/-- Column reading word of the skew tableau produced in `Ex:SuperRSKSuperJeuDetaquin`, matching
`exSkewTableau.colReading = [4, 2, 4, 1, 3, 1, 2, 3]`. -/
theorem exTaquin_colReading :
    (rskSkewInsertS exTaquinEps₁ exTaquinEps₂ exTaquinW exTaquinTab
      exTaquin_isSignedTwoRowed).colReading = [4, 2, 4, 1, 3, 1, 2, 3] := by
  have htab : exTaquinTab.toRows = exTaquinTabRows := SuperTableau.toRows_ofRows _ _
  have hr := exTaquin_rskSkewInsertRows; rw [← htab] at hr
  have hrow : (rskSkewInsertShape exTaquinEps₂ exTaquinW exTaquinTab).rowLen 0 = 6 := by
    rw [rowLen_rskSkewInsertShape, hr]; decide
  have hcol : (rskSkewInsertShape exTaquinEps₂ exTaquinW exTaquinTab).colLen 0 = 6 := by
    have hc := (rskSkewInsertT exTaquinEps₂ exTaquinW exTaquinTab).length_toRows
    rw [toRows_rskSkewInsertT, hr] at hc; exact hc.symm.trans (by decide)
  rw [SuperSkewTableau.colReading_def, hrow, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SuperSkewTableau.colWord_def,
    hcol, rskSkewInsertS_apply, hr]; decide

/-- Verification of **`Ex:SuperRSKSuperJeuDetaquin`** (`SuperRSK.tex:2660-2887`): rectifying the
skew tableau `S` yields `Q(exTaquinW) = [[1, 2, 3], [1, 3], [2, 4], [4]]`, and the theorem
likewise holds for `ex2W`. -/
theorem exTaquin_rectify :
    rectify (rskSkewInsertS exTaquinEps₁ exTaquinEps₂ exTaquinW exTaquinTab
      exTaquin_isSignedTwoRowed) =
      ⟨superRSKShape exTaquinEps₂ exTaquinW,
        superRSK_Q exTaquinEps₁ exTaquinEps₂ exTaquinW exTaquin_isSignedTwoRowed⟩ ∧
      (superRSK_Q exTaquinEps₁ exTaquinEps₂ exTaquinW exTaquin_isSignedTwoRowed).toRows =
        [[1, 2, 3], [1, 3], [2, 4], [4]] := by
  refine ⟨superRSKSuperJeuDeTaquin exTaquinEps₁ exTaquinEps₂ exTaquinW exTaquinTab
    exTaquin_isSignedTwoRowed, ?_⟩
  rw [toRows_superRSK_Q, superRSKRows_def]; simp only [appendToRow_eq_modify]; decide

theorem ex2_rskSkewInsert_rectify {μ : YoungDiagram} (t : SuperTableau ex2Eps₂ μ) :
    rectify (rskSkewInsertS ex2Eps₁ ex2Eps₂ ex2W t ex2_isSignedTwoRowed) =
      ⟨superRSKShape ex2Eps₂ ex2W, superRSK_Q ex2Eps₁ ex2Eps₂ ex2W ex2_isSignedTwoRowed⟩ :=
  superRSKSuperJeuDeTaquin ex2Eps₁ ex2Eps₂ ex2W t ex2_isSignedTwoRowed

end SkewWorkedExample

/-! ### Section 3.4.2: Left (Column) Insertion and the Commutation Property -/

section LeftInsertion

variable {α : Type*} [LinearOrder α]

/-- The new cell added by left (column) insertion `x → T` (`A:LeftInsertion`). -/
def leftInsertCell {ε : α → ZMod 2} {μ : YoungDiagram} (x : α) (T : SuperTableau ε μ) :
    ℕ × ℕ := T.colInsertCell x

/-- Explicit unfolding of `leftInsertCell`. -/
theorem leftInsertCell_def {ε : α → ZMod 2} {μ : YoungDiagram} (x : α) (T : SuperTableau ε μ) :
    leftInsertCell x T = T.colInsertCell x := (rfl)

/-- **Left (column) insertion** `x → T := ((T^t) ←_{flipParity ε} x)^t` (`A:LeftInsertion`). -/
def leftInsert {ε : α → ZMod 2} {μ : YoungDiagram} (x : α) (T : SuperTableau ε μ) :
    SuperTableau ε (μ.addCell (T.colInsertCell x)) := T.colInsert x

/-- Explicit unfolding of `leftInsert`. -/
theorem leftInsert_def {ε : α → ZMod 2} {μ : YoungDiagram} (x : α) (T : SuperTableau ε μ) :
    leftInsert x T = T.colInsert x := (rfl)

@[simp]
theorem leftInsert_apply {ε : α → ZMod 2} {μ : YoungDiagram} (x : α) (T : SuperTableau ε μ)
    (i j : ℕ) : leftInsert x T i j = (T.transpose.rowInsert x) j i := (rfl)

/-- Forward column bump of `x` into a top-to-bottom column `col` (`A:LeftInsertion`): replaces the
topmost entry `y` with `superRowRel ε x y` (`y ≥ x` if `ε x = 0`, `y > x` if `ε x = 1`) and
returns `some y`, or appends `x` at the bottom and returns `none` if every entry satisfies
`superColRel ε z x`. -/
def superColBump (ε : α → ZMod 2) (x : α) : List α → List α × Option α
  | [] => ([x], none)
  | y :: col =>
    if superRowRel ε x y then (x :: col, some y)
    else let res := superColBump ε x col; (y :: res.1, res.2)

/-- Explicit unfolding of `superColBump`. -/
theorem superColBump_def (ε : α → ZMod 2) (x : α) (col : List α) :
    superColBump ε x col = match col with
      | [] => ([x], none)
      | y :: col =>
        if superRowRel ε x y then (x :: col, some y)
        else (y :: (superColBump ε x col).1, (superColBump ε x col).2) := by
  cases col <;> rfl

@[simp]
theorem superColBump_nil (ε : α → ZMod 2) (x : α) : superColBump ε x [] = ([x], none) := (rfl)

theorem superColBump_cons (ε : α → ZMod 2) (x y : α) (col : List α) :
    superColBump ε x (y :: col) =
      if superRowRel ε x y then (x :: col, some y)
      else (y :: (superColBump ε x col).1, (superColBump ε x col).2) := (rfl)

/-- Explicit column-by-column left insertion `x → cols` on top-to-bottom columns
(`A:LeftInsertion`). -/
def superColInsert (ε : α → ZMod 2) (x : α) : List (List α) → List (List α)
  | [] => [[x]]
  | col :: cols =>
    (superColBump ε x col).1 :: (superColBump ε x col).2.elim cols (superColInsert ε · cols)

/-- Explicit unfolding of `superColInsert`. -/
theorem superColInsert_def (ε : α → ZMod 2) (x : α) (cols : List (List α)) :
    superColInsert ε x cols = match cols with
      | [] => [[x]]
      | col :: cols =>
        (superColBump ε x col).1 ::
          (superColBump ε x col).2.elim cols (superColInsert ε · cols) := by
  cases cols <;> rfl

@[simp]
theorem superColInsert_nil (ε : α → ZMod 2) (x : α) : superColInsert ε x [] = [[x]] := (rfl)

theorem superColInsert_cons_of_eq_none (ε : α → ZMod 2) {x : α} {col : List α}
    (cols : List (List α)) (h : (superColBump ε x col).2 = none) :
    superColInsert ε x (col :: cols) = (superColBump ε x col).1 :: cols := by
  simp [superColInsert, h]

theorem superColInsert_cons_of_eq_some (ε : α → ZMod 2) {x y : α} {col : List α}
    (cols : List (List α)) (h : (superColBump ε x col).2 = some y) :
    superColInsert ε x (col :: cols) =
      (superColBump ε x col).1 :: superColInsert ε y cols := by
  simp [superColInsert, h]

/-- Top-to-bottom column list `T.transpose.toRows` of a super tableau `T`. -/
def toCols {ε : α → ZMod 2} {μ : YoungDiagram} (T : SuperTableau ε μ) : List (List α) :=
  T.transpose.toRows

/-- Explicit unfolding of `toCols`. -/
theorem toCols_def {ε : α → ZMod 2} {μ : YoungDiagram} (T : SuperTableau ε μ) :
    toCols T = T.transpose.toRows := (rfl)

theorem superColBump_eq_superRowBump_flipParity (ε : α → ZMod 2) (x : α) (col : List α) :
    superColBump ε x col = superRowBump (flipParity ε) x col := by
  induction col with
  | nil => rfl
  | cons y col ih =>
    simp only [superColBump_cons, superRowBump_cons, superColRel_flipParity_iff, ih]

theorem superColInsert_eq_superRowInsert_flipParity (ε : α → ZMod 2) (x : α)
    (cols : List (List α)) :
    superColInsert ε x cols = superRowInsert (flipParity ε) x cols := by
  induction cols generalizing x with
  | nil => rfl
  | cons col cols ih =>
    have hb := superColBump_eq_superRowBump_flipParity ε x col
    cases h : (superColBump ε x col).2 with
    | none =>
      rw [superColInsert_cons_of_eq_none ε cols h,
        superRowInsert_cons_of_eq_none _ cols (by rw [← hb, h]), hb]
    | some y =>
      rw [superColInsert_cons_of_eq_some ε cols h,
        superRowInsert_cons_of_eq_some _ cols (by rw [← hb, h]), hb, ih y]

private theorem reverse_colWord_eq_ofFn {ε : α → ZMod 2} {μ : YoungDiagram}
    (T : SuperTableau ε μ) (j : ℕ) :
    (T.colWord j).reverse = List.ofFn fun i : Fin (μ.colLen j) ↦
      T.get i j (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt) := by
  rw [SuperTableau.colWord_def, List.filterMap_reverse, List.reverse_reverse,
    ← Nat.add_sub_of_le (μ.colLen_anti 0 j (Nat.zero_le _)),
    List.range_add, List.filterMap_append]
  have hnone : ((List.range (μ.colLen 0 - μ.colLen j)).map (μ.colLen j + ·)).filterMap
      (fun i ↦ T i j) = [] := by
    rw [List.filterMap_eq_nil_iff]; rintro i hi; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    exact T.zeros (by rw [YoungDiagram.mem_iff_lt_colLen]; omega)
  rw [hnone, List.append_nil]
  have haux : ∀ n (hn : n ≤ μ.colLen j), (List.range n).filterMap (fun i ↦ T i j) =
      List.ofFn fun i : Fin n ↦
        T.get i j (YoungDiagram.mem_iff_lt_colLen.mpr (i.isLt.trans_le hn)) := by
    intro n hn; induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        T.eq_some_get (YoungDiagram.mem_iff_lt_colLen.mpr hn), ih (Nat.le_of_succ_le hn),
        List.ofFn_succ', List.concat_eq_append]; rfl
  exact haux _ le_rfl

/-- Expresses `toCols T` in terms of reversed column words `(T.colWord j).reverse`. -/
theorem toCols_eq_map_reverse_colWord {ε : α → ZMod 2} {μ : YoungDiagram}
    (T : SuperTableau ε μ) :
    toCols T = (List.range (μ.rowLen 0)).map fun j ↦ (T.colWord j).reverse := by
  rw [toCols_def]; refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
  rw [List.getElem_map, List.getElem_range, reverse_colWord_eq_ofFn,
    T.transpose.getElem_toRows j hj₁]
  exact List.ext_getElem (by simp) fun i _ _ ↦ by simp

theorem toCols_getD_eq_reverse_colWord {ε : α → ZMod 2} {μ : YoungDiagram}
    (T : SuperTableau ε μ) (j : ℕ) : (toCols T).getD j [] = (T.colWord j).reverse := by
  rw [toCols_eq_map_reverse_colWord]
  by_cases hj : j < μ.rowLen 0
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simpa using not_lt.mp hj),
      T.colWord_eq_nil_of_rowLen_le (not_lt.mp hj), List.reverse_nil]

private theorem toRows_eq_of_entry_eq {ε : α → ZMod 2} {μ₁ μ₂ : YoungDiagram}
    {T₁ : SuperTableau ε μ₁} {T₂ : SuperTableau ε μ₂}
    (hμ : μ₁ = μ₂) (h : ∀ i j, T₁ i j = T₂ i j) : T₁.toRows = T₂.toRows := by
  subst hμ; exact congrArg SuperTableau.toRows (SuperTableau.ext h)

theorem toRows_transpose_leftInsert {ε : α → ZMod 2} {μ : YoungDiagram}
    (x : α) (T : SuperTableau ε μ) :
    (leftInsert x T).transpose.toRows = superRowInsert (flipParity ε) x T.transpose.toRows := by
  have hswap : T.colInsertCell x = (T.transpose.rowInsertCell x).swap := (rfl)
  have hμ : (μ.addCell (T.colInsertCell x)).transpose =
      μ.transpose.addCell (T.transpose.rowInsertCell x) := by
    rw [hswap, YoungDiagram.addCell_transpose]
  rw [← SuperTableau.toRows_rowInsert x T.transpose]
  exact toRows_eq_of_entry_eq hμ fun i j ↦ by rw [SuperTableau.transpose_apply, leftInsert_apply]

/-- Diagram-level `leftInsert` agrees on columns with `superColInsert` (`A:LeftInsertion`). -/
theorem toCols_leftInsert {ε : α → ZMod 2} {μ : YoungDiagram}
    (x : α) (T : SuperTableau ε μ) : toCols (leftInsert x T) = superColInsert ε x (toCols T) := by
  rw [toCols_def, toRows_transpose_leftInsert, superColInsert_eq_superRowInsert_flipParity,
    toCols_def]

/-- Explicit column-bumping agreement for `leftInsert` on `T.colWord`. -/
theorem leftInsert_colWord_bump {ε : α → ZMod 2} {μ : YoungDiagram}
    (x : α) (T : SuperTableau ε μ) :
    toCols (leftInsert x T) =
        superColInsert ε x ((List.range (μ.rowLen 0)).map fun j ↦ (T.colWord j).reverse) ∧
      ((leftInsert x T).colWord 0).reverse = (superColBump ε x (T.colWord 0).reverse).1 := by
  refine ⟨by rw [toCols_leftInsert, toCols_eq_map_reverse_colWord], ?_⟩
  have hhead (l : List (List α)) : l.headD [] = l.getD 0 [] := by cases l <;> rfl
  have h0 : (toCols (leftInsert x T)).headD [] = (superColBump ε x ((toCols T).headD [])).1 := by
    rw [toCols_leftInsert, superColInsert_eq_superRowInsert_flipParity,
      superColBump_eq_superRowBump_flipParity, headD_superRowInsert]
  simpa only [hhead, toCols_getD_eq_reverse_colWord] using h0

private theorem superPlacticRel_reverse_of_rel {ε : α → ZMod 2} {u v : List α}
    (h : SuperPlacticRel ε u v) : SuperPlacticRel (flipParity ε) u.reverse v.reverse := by
  rw [superPlacticRel_def] at h
  induction h with
  | rel _ _ hs =>
    cases hs with
    | swap_xzy p q hxy hyz =>
      simpa [List.append_assoc] using (SuperPlacticRel.of_step
        (SuperKnuthStep.swap_yxz (ε := flipParity ε) q.reverse p.reverse
          ((superColRel_flipParity_iff ε _ _).mpr hxy)
          ((superRowRel_flipParity_iff ε _ _).mpr hyz))).symm
    | swap_yxz p q hxy hyz =>
      simpa [List.append_assoc] using (SuperPlacticRel.of_step
        (SuperKnuthStep.swap_xzy (ε := flipParity ε) q.reverse p.reverse
          ((superRowRel_flipParity_iff ε _ _).mpr hxy)
          ((superColRel_flipParity_iff ε _ _).mpr hyz))).symm
  | refl _ => exact SuperPlacticRel.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Word-reversal super-plactic duality**: reversing words flips the alphabet parity. -/
theorem superPlacticRel_reverse_iff (ε : α → ZMod 2) (u v : List α) :
    SuperPlacticRel ε u v ↔ SuperPlacticRel (flipParity ε) u.reverse v.reverse :=
  ⟨superPlacticRel_reverse_of_rel, fun h ↦ by
    simpa [flipParity_flipParity] using superPlacticRel_reverse_of_rel h⟩

private theorem flatten_map_reverse {γ : Type*} (L : List (List γ)) :
    (L.map List.reverse).flatten = L.reverse.flatten.reverse := by
  induction L with | nil => rfl | cons _ _ ih => simp [ih]

/-- The column reading word of `T.transpose` is super-plactic equivalent (under `flipParity ε`)
to `T.colReading.reverse`. -/
theorem superPlacticRel_transpose_colReading {ε : α → ZMod 2} {μ : YoungDiagram}
    (T : SuperTableau ε μ) :
    SuperPlacticRel (flipParity ε) T.transpose.colReading T.colReading.reverse := by
  have hmap_col : (List.range (μ.colLen 0)).map T.transpose.colWord =
      T.toRows.map List.reverse := by
    refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
    rw [List.getElem_map, List.getElem_range, List.getElem_map,
      T.getElem_toRows i (by simpa using hi₂)]
    apply List.reverse_injective; rw [List.reverse_reverse, reverse_colWord_eq_ofFn]
    exact List.ext_getElem (by simp) fun j _ _ ↦ by simp
  have hflat (l : List ℕ) (f : ℕ → List α) : l.flatMap f = (l.map f).flatten := by
    induction l <;> simp [*]
  have hcol : T.transpose.colReading = (T.toRows.reverse.flatten).reverse := by
    rw [SuperTableau.colReading_def, YoungDiagram.rowLen_transpose, hflat, hmap_col,
      flatten_map_reverse]
  have hrev := (superPlacticRel_reverse_iff ε _ _).mp (superPlacticRel_colReading_rowReading T)
  rw [← hcol] at hrev; exact hrev.symm

/-- Left insertion prepends `x` to the column reading word up to super-plactic equivalence. -/
theorem superPlacticRel_leftInsert_colReading {ε : α → ZMod 2} {μ : YoungDiagram}
    (x : α) (T : SuperTableau ε μ) :
    SuperPlacticRel ε (leftInsert x T).colReading (x :: T.colReading) := by
  rw [superPlacticRel_reverse_iff, List.reverse_cons]
  have h2 : SuperPlacticRel (flipParity ε) (leftInsert x T).transpose.colReading
      (T.transpose.rowInsert x).colReading := by
    rw [crossSectionProperty_rows, SuperTableau.superRS_fst_colReading,
      SuperTableau.superRS_fst_colReading, toRows_transpose_leftInsert,
      SuperTableau.toRows_rowInsert]
  exact (superPlacticRel_transpose_colReading (leftInsert x T)).symm.trans (h2.trans
    ((superPlacticRel_rowInsert_colReading T.transpose x).trans
      ((superPlacticRel_transpose_colReading T).append_right [x])))

/-- Row list of `leftInsert x T` equals `(superRS ε (x :: T.colReading)).1`. -/
theorem toRows_leftInsert {ε : α → ZMod 2} {μ : YoungDiagram} (x : α) (T : SuperTableau ε μ) :
    (leftInsert x T).toRows = (superRS ε (x :: T.colReading)).1 := by
  rw [← SuperTableau.superRS_fst_colReading (leftInsert x T)]
  exact (crossSectionProperty_rows ε _ _).mp (superPlacticRel_leftInsert_colReading x T)

/-- **Property `P:CommutationProperty` (`SuperRSK.tex:2995-3002`)**: left and right insertions
commute on `Σ μ, SuperTableau ε μ`. -/
theorem commutationProperty {ε : α → ZMod 2} {μ : YoungDiagram} (T : SuperTableau ε μ)
    (x y : α) :
    (⟨_, leftInsert y (T.rowInsert x)⟩ : Σ ν : YoungDiagram, SuperTableau ε ν) =
      ⟨_, (leftInsert y T).rowInsert x⟩ := by
  rw [sigma_superTableau_eq_iff_toRows, ← SuperTableau.superRS_fst_colReading,
    ← SuperTableau.superRS_fst_colReading, ← crossSectionProperty_rows]
  have hL := (superPlacticRel_leftInsert_colReading y (T.rowInsert x)).trans
    ((superPlacticRel_rowInsert_colReading T x).append_left [y])
  have hR := (superPlacticRel_rowInsert_colReading (leftInsert y T) x).trans
    ((superPlacticRel_leftInsert_colReading y T).append_right [x])
  simpa [List.cons_append] using hL.trans hR.symm

/-- Iterated right-to-left left-insertion of a word `w` starting from `emptyTableau ε`. -/
def foldrLeftInsert (ε : α → ZMod 2) (w : List α) : Σ μ : YoungDiagram, SuperTableau ε μ :=
  w.foldr (fun x p ↦ ⟨_, leftInsert x p.2⟩) ⟨⊥, emptyTableau ε⟩

/-- Explicit unfolding of `foldrLeftInsert`. -/
theorem foldrLeftInsert_def (ε : α → ZMod 2) (w : List α) :
    foldrLeftInsert ε w = w.foldr (fun x p ↦ ⟨_, leftInsert x p.2⟩) ⟨⊥, emptyTableau ε⟩ := (rfl)

@[simp]
theorem foldrLeftInsert_nil (ε : α → ZMod 2) : foldrLeftInsert ε [] = ⟨⊥, emptyTableau ε⟩ := (rfl)

@[simp]
theorem foldrLeftInsert_cons (ε : α → ZMod 2) (x : α) (w : List α) :
    foldrLeftInsert ε (x :: w) = ⟨_, leftInsert x (foldrLeftInsert ε w).2⟩ := (rfl)

/-- **Property `P:CommutationProperty` (`SuperRSK.tex:3003-3010`)**: right-to-left iterated left
insertion recovers `SuperTableau.ofWord ε w`. -/
theorem foldrLeftInsert_eq_ofWord (ε : α → ZMod 2) (w : List α) :
    foldrLeftInsert ε w = ⟨SuperTableau.wordShape ε w, SuperTableau.ofWord ε w⟩ := by
  have hrel : ∀ v : List α, SuperPlacticRel ε (foldrLeftInsert ε v).2.colReading v := by
    intro v; induction v with
    | nil => rw [foldrLeftInsert_nil, colReading_emptyTableau]
    | cons x v ih =>
      exact (superPlacticRel_leftInsert_colReading x (foldrLeftInsert ε v).2).trans
        (ih.append_left [x])
  have heq : foldrLeftInsert ε w = ⟨(foldrLeftInsert ε w).1, (foldrLeftInsert ε w).2⟩ := rfl
  rw [heq, sigma_superTableau_eq_iff_toRows, ← SuperTableau.superRS_fst_colReading,
    SuperTableau.toRows_ofWord, ← crossSectionProperty_rows]
  exact hrel w

/-- Reversing a word while flipping alphabet parity transposes its super-RSK insertion shape. -/
theorem wordShape_flipParity_reverse (ε : α → ZMod 2) (w : List α) :
    SuperTableau.wordShape (flipParity ε) w.reverse = (SuperTableau.wordShape ε w).transpose := by
  have hrel : SuperPlacticRel (flipParity ε) w.reverse
      (SuperTableau.ofWord ε w).transpose.colReading :=
    ((superPlacticRel_reverse_iff ε _ _).mp (superPlacticRel_self_colReading ε w)).trans
      (superPlacticRel_transpose_colReading (SuperTableau.ofWord ε w)).symm
  have hrows : (superRS (flipParity ε) w.reverse).1 =
      (SuperTableau.ofWord ε w).transpose.toRows := by
    rw [← SuperTableau.superRS_fst_colReading (SuperTableau.ofWord ε w).transpose]
    exact (crossSectionProperty_rows (flipParity ε) _ _).mp hrel
  apply YoungDiagram.rowLen_injective; ext i
  rw [← YoungDiagram.getD_rowLens, SuperTableau.rowLens_wordShape, hrows,
    (SuperTableau.ofWord ε w).transpose.map_length_toRows, YoungDiagram.getD_rowLens]

end LeftInsertion

/-! ### Section 3.4.1: Opposite Words, Super-Evacuation Plactic Duality, and Shape Invariance -/

section OppositeWordBasic

variable {α : Type*}

/-- The **opposite word** `w* = x_k* ... x_1*` over `αᵒᵈ` (`SuperRSK.tex:2904-2906`). -/
def oppositeWord (w : List α) : List αᵒᵈ := (w.map OrderDual.toDual).reverse

/-- Explicit unfolding of `oppositeWord`. -/
theorem oppositeWord_def (w : List α) : oppositeWord w = (w.map OrderDual.toDual).reverse := (rfl)

@[simp] theorem oppositeWord_nil : oppositeWord ([] : List α) = [] := (rfl)

@[simp]
theorem oppositeWord_cons (x : α) (w : List α) :
    oppositeWord (x :: w) = oppositeWord w ++ [OrderDual.toDual x] := by simp [oppositeWord_def]

@[simp]
theorem oppositeWord_append (u v : List α) :
    oppositeWord (u ++ v) = oppositeWord v ++ oppositeWord u := by simp [oppositeWord_def]

@[simp]
theorem length_oppositeWord (w : List α) : (oppositeWord w).length = w.length := by
  simp [oppositeWord_def]

@[simp]
theorem oppositeWord_involutive (w : List α) :
    (oppositeWord (oppositeWord w)).map (fun x ↦ OrderDual.ofDual (OrderDual.ofDual x)) = w := by
  simp [oppositeWord_def, List.map_reverse, Function.comp_def]

end OppositeWordBasic

section OppositeWords

variable {α : Type*} [LinearOrder α]

private def toDualDualEmb : α ↪o (αᵒᵈ)ᵒᵈ where
  toFun x := OrderDual.toDual (OrderDual.toDual x)
  inj' _ _ h := OrderDual.toDual.injective (OrderDual.toDual.injective h)
  map_rel_iff' := OrderDual.toDual_le_toDual.trans OrderDual.toDual_le_toDual

private theorem superKnuthStep_oppositeWord {β : Type*} [LinearOrder β] {δ : β → ZMod 2}
    {v w : List β} (h : SuperKnuthStep δ v w) :
    SuperKnuthStep (dualParity δ) (oppositeWord v) (oppositeWord w) := by
  cases h with
  | swap_xzy p q hxy hyz =>
    simpa [oppositeWord_append, oppositeWord_cons, List.append_assoc] using
      SuperKnuthStep.swap_yxz (ε := dualParity δ) (oppositeWord q) (oppositeWord p)
        ((superColRel_dualParity_iff δ _ _).mpr hyz) ((superRowRel_dualParity_iff δ _ _).mpr hxy)
  | swap_yxz p q hxy hyz =>
    simpa [oppositeWord_append, oppositeWord_cons, List.append_assoc] using
      SuperKnuthStep.swap_xzy (ε := dualParity δ) (oppositeWord q) (oppositeWord p)
        ((superRowRel_dualParity_iff δ _ _).mpr hyz) ((superColRel_dualParity_iff δ _ _).mpr hxy)

private theorem superPlacticRel_oppositeWord {β : Type*} [LinearOrder β] {δ : β → ZMod 2}
    {a b : List β} (h : SuperPlacticRel δ a b) :
    SuperPlacticRel (dualParity δ) (oppositeWord a) (oppositeWord b) := by
  rw [superPlacticRel_def] at h
  induction h with
  | rel _ _ hs => exact .of_step (superKnuthStep_oppositeWord hs)
  | refl _ => exact .refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Equation `Eq:P:SuperEvacuationPlactic1` (`SuperRSK.tex:2907-2910`)**: two words are
super-plactic equivalent over `(α, ε)` if and only if their opposite words are super-plactic
equivalent over `(αᵒᵈ, dualParity ε)`. -/
theorem superEvacuationPlactic1 (ε : α → ZMod 2) (v w : List α) :
    SuperPlacticRel ε v w ↔
      SuperPlacticRel (dualParity ε) (oppositeWord v) (oppositeWord w) := by
  refine ⟨superPlacticRel_oppositeWord, fun h ↦ ?_⟩
  have h2 := superPlacticRel_oppositeWord h
  have hmap (u : List α) : oppositeWord (oppositeWord u) = u.map (toDualDualEmb (α := α)) := by
    rw [oppositeWord_def, oppositeWord_def, List.map_reverse, List.reverse_reverse, List.map_map]
    rfl
  rw [hmap v, hmap w, superPlacticRel_map_orderEmbedding_iff (toDualDualEmb (α := α))] at h2
  have hcomp : dualParity (dualParity ε) ∘ toDualDualEmb (α := α) = ε := funext fun _ ↦ rfl
  rwa [hcomp] at h2

private theorem wordShape_eq_wordShape_stdWord (ε : α → ZMod 2) (w : List α) :
    SuperTableau.wordShape ε w =
      SuperTableau.wordShape (fun _ ↦ (0 : ZMod 2)) (stdWord ε w) := by
  apply YoungDiagram.rowLen_injective; ext i
  rw [← YoungDiagram.getD_rowLens, SuperTableau.rowLens_wordShape,
    ← YoungDiagram.getD_rowLens, SuperTableau.rowLens_wordShape, superRS_zero,
    ← robinsonSchensted_stdWord_fst ε w, List.map_map, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
  cases (robinsonSchensted (stdWord ε w)).1[i]? <;> simp [Function.comp_def]

private def sortedList {β : Type*} [LinearOrder β] (s : List β) : List β :=
  s.mergeSort fun a b ↦ decide (a ≤ b)

private theorem sortedList_perm {β : Type*} [LinearOrder β] (s : List β) :
    (sortedList s).Perm s := List.mergeSort_perm s _

private theorem sortedList_pairwise_le {β : Type*} [LinearOrder β] (s : List β) :
    (sortedList s).Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun a b : β ↦ decide (a ≤ b))
    (fun _ _ _ h₁ h₂ ↦ decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
    (fun a b ↦ by rcases le_total a b with h | h <;> simp [h]) s).imp of_decide_eq_true

private def sortedGet {β : Type*} [LinearOrder β] (s : List β) (k : Fin s.length) : β :=
  (sortedList s)[k.1]'(by rw [(sortedList_perm s).length_eq]; exact k.isLt)

private def sortedIdx {β : Type*} [LinearOrder β] (s : List β) (i : Fin s.length) :
    Fin s.length :=
  ⟨(sortedList s).idxOf s[i.1], (sortedList_perm s).length_eq ▸
    List.idxOf_lt_length_iff.mpr ((sortedList_perm s).mem_iff.mpr (List.getElem_mem i.isLt))⟩

private def unsortedIdx {β : Type*} [LinearOrder β] (s : List β) (k : Fin s.length) :
    Fin s.length :=
  ⟨s.idxOf (sortedGet s k), List.idxOf_lt_length_iff.mpr ((sortedList_perm s).subset
    (List.getElem_mem (by rw [(sortedList_perm s).length_eq]; exact k.isLt)))⟩

private theorem sortedGet_sortedIdx {β : Type*} [LinearOrder β] (s : List β) (i : Fin s.length) :
    sortedGet s (sortedIdx s i) = s[i.1] := List.getElem_idxOf _

private theorem getElem_unsortedIdx {β : Type*} [LinearOrder β] (s : List β) (k : Fin s.length) :
    s[(unsortedIdx s k).1] = sortedGet s k := List.getElem_idxOf _

private noncomputable def rankPermOfNodup {β : Type*} [LinearOrder β] {s : List β}
    (hs : s.Nodup) : Equiv.Perm (Fin s.length) where
  toFun := sortedIdx s
  invFun := unsortedIdx s
  left_inv i := Fin.ext <| (List.Nodup.getElem_inj_iff hs (hi := (unsortedIdx s _).isLt)
    (hj := i.isLt)).mp ((getElem_unsortedIdx s (sortedIdx s i)).trans (sortedGet_sortedIdx s i))
  right_inv k := Fin.ext <|
    (List.Nodup.getElem_inj_iff ((sortedList_perm s).nodup_iff.mpr hs)
      (hi := by rw [(sortedList_perm s).length_eq]; exact (sortedIdx s (unsortedIdx s k)).isLt)
      (hj := by rw [(sortedList_perm s).length_eq]; exact k.isLt)).mp
      ((sortedGet_sortedIdx s (unsortedIdx s k)).trans (getElem_unsortedIdx s k))

private def sortedEmbOfNodup {β : Type*} [LinearOrder β] {s : List β} (hs : s.Nodup) :
    Fin s.length ↪o β where
  toFun := sortedGet s
  inj' _ _ h := Fin.ext <|
    (List.Nodup.getElem_inj_iff ((sortedList_perm s).nodup_iff.mpr hs)).mp h
  map_rel_iff' {i j} := by
    have hpw := List.pairwise_iff_getElem.mp (sortedList_pairwise_le s)
    have hnd := (sortedList_perm s).nodup_iff.mpr hs
    have hlen := (sortedList_perm s).length_eq
    refine ⟨fun hle ↦ ?_, fun hij ↦ ?_⟩
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hlt.le
      · exact le_rfl
      · exact absurd (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (le_antisymm hle
          (hpw j.1 i.1 (hlen.symm ▸ j.isLt) (hlen.symm ▸ i.isLt) hgt)))) hgt.ne'
    · rcases hij.lt_or_eq with hlt | rfl
      · exact hpw i.1 j.1 (hlen.symm ▸ i.isLt) (hlen.symm ▸ j.isLt) hlt
      · exact le_rfl

private theorem list_ofFn_rankPerm_map_sortedEmb {β : Type*} [LinearOrder β] {s : List β}
    (hs : s.Nodup) : (List.ofFn (rankPermOfNodup hs)).map (sortedEmbOfNodup hs) = s := by
  refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
  rw [List.getElem_map, List.getElem_ofFn]; exact sortedGet_sortedIdx s ⟨i, hi₂⟩

private theorem rankPermOfNodup_lt_iff {β : Type*} [LinearOrder β] {s : List β}
    (hs : s.Nodup) (i j : Fin s.length) :
    rankPermOfNodup hs i < rankPermOfNodup hs j ↔ s[i.1] < s[j.1] := by
  have hget (k : Fin s.length) : sortedEmbOfNodup hs (rankPermOfNodup hs k) = s[k.1] :=
    sortedGet_sortedIdx s k
  rw [← hget i, ← hget j, (sortedEmbOfNodup hs).lt_iff_lt]

private def shapePerm {n : ℕ} (τ : Equiv.Perm (Fin n)) : YoungDiagram :=
  SuperTableau.wordShape (fun _ ↦ (0 : ZMod 2)) (List.ofFn τ)

private theorem wordShape_eq_shapePerm {β : Type*} [LinearOrder β] {s : List β} (hs : s.Nodup) :
    SuperTableau.wordShape (fun _ ↦ (0 : ZMod 2)) s = shapePerm (rankPermOfNodup hs) := by
  have hrs := (superRS_map_orderEmbedding (sortedEmbOfNodup hs) (fun _ : β ↦ (0 : ZMod 2))
    (List.ofFn (rankPermOfNodup hs))).1
  have hfun : (fun _ : β ↦ (0 : ZMod 2)) ∘ sortedEmbOfNodup hs = fun _ ↦ 0 := rfl
  rw [list_ofFn_rankPerm_map_sortedEmb hs, hfun] at hrs
  apply YoungDiagram.rowLen_injective; ext i
  rw [← YoungDiagram.getD_rowLens, SuperTableau.rowLens_wordShape,
    ← YoungDiagram.getD_rowLens, shapePerm, SuperTableau.rowLens_wordShape, ← hrs, List.map_map,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
  cases (superRS (fun _ ↦ (0 : ZMod 2)) (List.ofFn (rankPermOfNodup hs))).1[i]? <;>
    simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
      Function.comp_apply, List.length_map]

private theorem shapePerm_inv {n : ℕ} (τ : Equiv.Perm (Fin n)) : shapePerm τ⁻¹ = shapePerm τ := by
  let W : Equiv.Perm (Fin n) → List (Fin n × Fin n) := fun σ ↦ List.ofFn fun i ↦ (i, σ i)
  have hW_is : ∀ σ : Equiv.Perm (Fin n),
      IsSignedTwoRowed (fun _ ↦ (0 : ZMod 2)) (fun _ ↦ (0 : ZMod 2)) (W σ) := fun σ ↦ by
    rw [isSignedTwoRowed_def]; exact List.pairwise_ofFn.mpr fun i j hij ↦ Or.inl (Or.inl hij)
  have hperm : ((W τ).map Prod.swap).Perm (W τ⁻¹) := by
    have hnd₁ : ((W τ).map Prod.swap).Nodup := by
      have hmap : (W τ).map Prod.swap = List.ofFn fun i : Fin n ↦ (τ i, i) := by
        simp [W, List.map_ofFn, Function.comp_def]
      rw [hmap]; exact List.nodup_ofFn.mpr fun a b h ↦ (Prod.mk.inj h).2
    rw [List.perm_ext_iff_of_nodup hnd₁ (List.nodup_ofFn.mpr fun a b h ↦ (Prod.mk.inj h).1)]
    rintro ⟨a, b⟩
    simp only [W, List.mem_map, List.mem_ofFn, Prod.exists, Prod.swap, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, ⟨i, rfl, rfl⟩, rfl, rfl⟩; exact ⟨τ i, rfl, by simp⟩
    · rintro ⟨k, rfl, rfl⟩; exact ⟨τ⁻¹ k, k, ⟨τ⁻¹ k, rfl, by simp⟩, rfl, rfl⟩
  have hinv_eq : signedTwoRowInv (fun _ ↦ (0 : ZMod 2)) (W τ) = W τ⁻¹ :=
    eq_of_isSignedTwoRowed_of_perm ((signedTwoRowInv_perm _ (W τ)).trans hperm)
      (isSignedTwoRowed_signedTwoRowInv (hW_is τ)) (hW_is τ⁻¹)
  have hsh : ∀ σ : Equiv.Perm (Fin n),
      shapePerm σ = superRSKShape (fun _ ↦ (0 : ZMod 2)) (W σ) := fun σ ↦ by
    rw [superRSKShape_eq_wordShape]; simp [shapePerm, W, List.map_ofFn, Function.comp_def]
  rw [hsh τ⁻¹, hsh τ, ← hinv_eq, superRSKShape_signedTwoRowInv (hW_is τ)]

private theorem shapePerm_mul_revPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    shapePerm (τ * Fin.revPerm) = (shapePerm τ).transpose := by
  let w₀ : Equiv.Perm (Fin n) := Fin.revPerm
  have hrev : List.ofFn (⇑(τ * w₀)) = (List.ofFn τ).reverse := by
    refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    have hi : i < n := by simpa using hi₁
    rw [List.getElem_ofFn, List.getElem_reverse, List.getElem_ofFn]
    simp only [Equiv.Perm.mul_apply, w₀, Fin.revPerm_apply, List.length_ofFn]
    congr 1; exact Fin.ext (by simp [Fin.val_rev]; omega)
  rw [shapePerm, hrev, wordShape_eq_of_nodup (fun _ ↦ 0) (flipParity fun _ ↦ 0)
      (List.nodup_reverse.mpr (List.nodup_ofFn.mpr τ.injective)),
    wordShape_flipParity_reverse, ← shapePerm]

private theorem perm_eq_of_lt_iff {n : ℕ} {τ₁ τ₂ : Equiv.Perm (Fin n)}
    (h : ∀ i j : Fin n, τ₁ i < τ₁ j ↔ τ₂ i < τ₂ j) : τ₁ = τ₂ := by
  let g : Equiv.Perm (Fin n) := τ₂ * τ₁⁻¹
  have hg : StrictMono g := fun a b hab ↦ by
    simpa [g] using (h (τ₁⁻¹ a) (τ₁⁻¹ b)).mp (by simpa using hab)
  have hfix : ∀ k : ℕ, ∀ hk : k < n, g ⟨k, hk⟩ = ⟨k, hk⟩ := by
    intro k; induction k using Nat.strong_induction_on with | ind k ih =>
      intro hk; let x : Fin n := ⟨k, hk⟩
      have hle : x ≤ g x := not_lt.mp fun hlt ↦
        hlt.ne (g.injective (by simpa [Fin.eta] using ih (g x).val hlt (g x).isLt))
      have hle' : x ≤ g⁻¹ x := not_lt.mp fun hlt ↦ by
        have hgg : g (g⁻¹ x) = g⁻¹ x := by simpa [Fin.eta] using ih (g⁻¹ x).val hlt (g⁻¹ x).isLt
        exact hlt.ne' (by simpa using hgg)
      exact le_antisymm (by simpa using hg.monotone hle') hle
  have hgid : g = 1 := Equiv.ext fun x ↦ hfix x.val x.isLt
  simpa [g, mul_assoc] using (congrArg (· * τ₁) hgid).symm

private theorem exists_perm_of_nodup_len {β : Type*} [LinearOrder β] {s : List β}
    (hs : s.Nodup) {n : ℕ} (hlen : s.length = n) :
    ∃ τ : Equiv.Perm (Fin n),
      (∀ i j : Fin n, τ i < τ j ↔ s[i.1]'(hlen ▸ i.isLt) < s[j.1]'(hlen ▸ j.isLt)) ∧
      SuperTableau.wordShape (fun _ ↦ (0 : ZMod 2)) s = shapePerm τ := by
  subst hlen; exact ⟨rankPermOfNodup hs, rankPermOfNodup_lt_iff hs, wordShape_eq_shapePerm hs⟩

private theorem wordShape_eq_shapePerm_of_lt_iff {β : Type*} [LinearOrder β]
    {s : List β} (hs : s.Nodup) {n : ℕ} (hlen : s.length = n) (τ : Equiv.Perm (Fin n))
    (hlt : ∀ i j : Fin n, τ i < τ j ↔ s[i.1]'(hlen ▸ i.isLt) < s[j.1]'(hlen ▸ j.isLt)) :
    SuperTableau.wordShape (fun _ ↦ (0 : ZMod 2)) s = shapePerm τ := by
  subst hlen
  rw [wordShape_eq_shapePerm hs,
    perm_eq_of_lt_iff fun i j ↦ (rankPermOfNodup_lt_iff hs i j).trans (hlt i j).symm]

/-- **Shape invariance on opposite words (`wordShape_oppositeWord`)**: passing from `w` to
`oppositeWord w` over `(αᵒᵈ, dualParity ε)` preserves the super-RSK insertion shape
$\mathrm{sh}(P(w^\ast)) = \mathrm{sh}(P(w))$. -/
theorem wordShape_oppositeWord (ε : α → ZMod 2) (w : List α) :
    SuperTableau.wordShape (dualParity ε) (oppositeWord w) = SuperTableau.wordShape ε w := by
  have hlen : (stdWord ε w).length = w.length := length_stdWord ε w
  have hlen' : (stdWord (dualParity ε) (oppositeWord w)).length = w.length := by simp
  obtain ⟨σ, hσ_lt, hσ_sh⟩ := exists_perm_of_nodup_len (nodup_stdWord ε w) hlen
  let w₀ : Equiv.Perm (Fin w.length) := Fin.revPerm
  have hlt_case : ∀ {a b : Fin w.length}, a < b →
      ((stdWord (dualParity ε) (oppositeWord w))[a.1]'(hlen'.symm ▸ a.isLt) <
          (stdWord (dualParity ε) (oppositeWord w))[b.1]'(hlen'.symm ▸ b.isLt) ↔
        (stdWord ε w)[b.rev.1]'(hlen.symm ▸ b.rev.isLt) <
          (stdWord ε w)[a.rev.1]'(hlen.symm ▸ a.rev.isLt)) := by
    intro a b hab; have hrev : b.rev < a.rev := Fin.rev_lt_rev.mpr hab
    rw [stdTag_lt_iff_superRowRel (dualParity ε) (Fin.lt_def.mp hab) (by simp [b.isLt]),
      stdTag_lt_iff_superRowRel ε (Fin.lt_def.mp hrev) a.rev.isLt]
    have hopp (k : Fin w.length) : (oppositeWord w)[k.1]'(by simp [k.isLt]) =
        OrderDual.toDual (w[k.rev.1]'k.rev.isLt) := by
      simp only [oppositeWord_def, List.getElem_reverse, List.length_map, List.getElem_map]
      congr 2; simp only [Fin.val_rev]; omega
    rw [hopp a, hopp b, superRowRel_dualParity_iff]
  have h_opp_lt : ∀ i j : Fin w.length,
      (w₀ * σ * w₀) i < (w₀ * σ * w₀) j ↔
        (stdWord (dualParity ε) (oppositeWord w))[i.1]'(hlen'.symm ▸ i.isLt) <
          (stdWord (dualParity ε) (oppositeWord w))[j.1]'(hlen'.symm ▸ j.isLt) := by
    intro i j
    simp only [Equiv.Perm.mul_apply, w₀, Fin.revPerm_apply, Fin.rev_lt_rev, hσ_lt]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hlt_case hij).symm
    · simp
    · have hne' : (stdWord (dualParity ε) (oppositeWord w))[j.1]'(hlen'.symm ▸ j.isLt) ≠
          (stdWord (dualParity ε) (oppositeWord w))[i.1]'(hlen'.symm ▸ i.isLt) :=
        (List.Nodup.getElem_inj_iff (nodup_stdWord (dualParity ε) (oppositeWord w))).ne.mpr
          (Fin.val_ne_of_ne hji.ne)
      have hne : (stdWord ε w)[i.rev.1]'(hlen.symm ▸ i.rev.isLt) ≠
          (stdWord ε w)[j.rev.1]'(hlen.symm ▸ j.rev.isLt) :=
        (List.Nodup.getElem_inj_iff (nodup_stdWord ε w)).ne.mpr
          (Fin.val_ne_of_ne fun h ↦ hji.ne' (Fin.rev_injective h))
      exact ⟨fun hx ↦ (lt_or_gt_of_ne hne'.symm).resolve_right
          fun hy ↦ lt_asymm hx ((hlt_case hji).mp hy),
        fun hx ↦ (lt_or_gt_of_ne hne).resolve_left
          fun hy ↦ lt_asymm hx ((hlt_case hji).mpr hy)⟩
  have hsh' : SuperTableau.wordShape (fun _ ↦ (0 : ZMod 2))
      (stdWord (dualParity ε) (oppositeWord w)) = shapePerm (w₀ * σ * w₀) :=
    wordShape_eq_shapePerm_of_lt_iff (nodup_stdWord (dualParity ε) (oppositeWord w)) hlen'
      (w₀ * σ * w₀) h_opp_lt
  rw [wordShape_eq_wordShape_stdWord (dualParity ε), wordShape_eq_wordShape_stdWord ε,
    hsh', hσ_sh, shapePerm_mul_revPerm, ← shapePerm_inv (w₀ * σ), mul_inv_rev,
    show w₀⁻¹ = w₀ from Fin.revPerm_symm, shapePerm_mul_revPerm,
    YoungDiagram.transpose_transpose, shapePerm_inv]

end OppositeWords

end Papers.arxiv_2206_15451
end
