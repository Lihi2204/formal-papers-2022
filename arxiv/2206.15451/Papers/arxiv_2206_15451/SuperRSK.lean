module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nohra Hage, "A super
   Robinson-Schensted-Knuth correspondence with symmetry and the super Littlewood-Richardson
   rule", arXiv:2206.15451v3, https://arxiv.org/abs/2206.15451v3, DOI:
   https://doi.org/10.1007/s10801-026-01524-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.SuperPlactic.Correspondence
public import TauCeti.Combinatorics.Young.KnuthCorrespondence

/-!
# The Super Robinson--Schensted--Knuth Correspondence

This module formalizes the forward and reverse super Robinson--Schensted--Knuth (super-RSK)
algorithms and the resulting bijection between signed two-rowed arrays and pairs of same-shape
super Young tableaux under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Forward super-RSK algorithm (`superRSKRows`, `rskAlgo_correctness`, `superRSK_T`,
   `superRSK_Q`)**: iteratively inserts the bottom letters into `T` via `superRowInsert` and
   records the top letters into `Q` at the newly added cell via `appendToRow`. Using the super
   Row-Bumping Lemma (`superRowInsertIndex_le_iff`, `superRowInsert_column_lt_iff`), we show that
   `Q` is a valid super tableau of the same shape as `T`, preserving the contents of both rows.
2. **Reverse super-RSK algorithm (`reverseStepRow`, `reverseStepRows`, `reverseSuperRSKRows`,
   `reverseRSKalgo_correctness`)**: locates the rightmost (for even maximum) or leftmost outer
   corner (for odd maximum) occurrence of the largest entry in `Q`, applies `superRevRowInsert` to
   `T` at that corner, proves the recovered two-rowed array satisfies `IsSignedTwoRowed`, and
   proves that the forward and reverse maps are two-sided inverses.
3. **Bijection and specializations (`superRSKEquiv`, `superRSK_correspondence`,
   `bereleRemmelRSKEquiv`)**: establishes the diagram-level bijection `superRSKEquiv`, content and
   shape preservation, reduction to `TauCeti.robinsonSchenstedKnuth` when both alphabets are
   purely even, and specialization to Berele--Remmel `(m | n)`-super tableaux.
4. **Symmetry predicate and worked examples**: defines `HasRSKSymmetry` for the inverse array
   `signedTwoRowInv` and verifies the paper's worked examples on `Fin 6` and `ℕ`.
-/

public section

namespace Papers.arxiv_2206_15451

open SuperPlactic TauCeti List

section PrivateHelpers

private theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  rcases c with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hn)) (Nat.not_lt_zero _)

private theorem zmod2_ne_zero_iff {c : ZMod 2} : c ≠ 0 ↔ c = 1 := by
  rcases zmod2_cases c with rfl | rfl <;> decide

private theorem signedProdParity_eq {α₁ α₂ : Type*} (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (p : α₁ × α₂) : signedProdParity ε₁ ε₂ p = ε₁ p.1 + ε₂ p.2 :=
  (rfl)

private theorem length_getD_eq_getD_map_length {α : Type*} (L : List (List α)) (k : ℕ) :
    (L.getD k []).length = (L.map List.length).getD k 0 := by
  rw [getD_eq_getElem?_getD, getD_eq_getElem?_getD, getElem?_map]
  cases L[k]? <;> simp

private theorem length_getD_toRows {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ : YoungDiagram} (T : SuperTableau ε μ) (k : ℕ) :
    (T.toRows.getD k []).length = μ.rowLen k := by
  rw [← YoungDiagram.getD_rowLens, ← T.map_length_toRows, length_getD_eq_getD_map_length]

private theorem superTableau_pair_heq {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2} {μ ν : YoungDiagram} (h : μ = ν)
    {T₁ : SuperTableau ε₂ μ} {Q₁ : SuperTableau ε₁ μ}
    {T₂ : SuperTableau ε₂ ν} {Q₂ : SuperTableau ε₁ ν}
    (hT : T₁.toRows = T₂.toRows) (hQ : Q₁.toRows = Q₂.toRows) :
    HEq (T₁, Q₁) (T₂, Q₂) := by
  subst h
  rw [SuperTableau.toRows_injective hT, SuperTableau.toRows_injective hQ]

private theorem isSuperRow_append_singleton {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {row : List α} (hrow : row.IsSuperRow ε) {a : α}
    (ha : ∀ x ∈ row, superRowRel ε x a) : (row ++ [a]).IsSuperRow ε := by
  rw [isSuperRow_def, pairwise_append]
  exact ⟨hrow, pairwise_singleton _ _, fun x hx y hy ↦ (mem_singleton.mp hy) ▸ ha x hx⟩

private theorem isSuperTableauRows_appendToRow {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {rows : List (List α)} (h : rows.IsSuperTableauRows ε) {a : α} {k : ℕ}
    (hrow : ∀ x ∈ rows.getD k [], superRowRel ε x a)
    (habove : ∀ i, k = i + 1 →
      ∃ hlen : (rows.getD k []).length < (rows.getD i []).length,
        superColRel ε ((rows.getD i [])[(rows.getD k []).length]'hlen) a) :
    (appendToRow a k rows).IsSuperTableauRows ε := by
  have hk : k ≤ rows.length := by
    by_contra hlt
    obtain ⟨hlen, -⟩ := habove (k - 1) (by omega)
    rw [getD_eq_default _ _ (by omega), getD_eq_default _ _ (by omega)] at hlen
    simp at hlen
  induction rows generalizing k with
  | nil =>
    obtain rfl : k = 0 := by simpa using hk
    rw [appendToRow_nil, isSuperTableauRows_cons]
    exact ⟨by simp, isSuperRow_singleton ε a, isSuperRowAbove_nil ε [a], isSuperTableauRows_nil ε⟩
  | cons row rows ih =>
    obtain ⟨hne, hs, hab, hrows⟩ := isSuperTableauRows_cons.mp h
    cases k with
    | zero =>
      rw [appendToRow_zero_cons]
      refine isSuperTableauRows_cons.mpr ⟨by simp, ?_, hab.append_right [a], hrows⟩
      exact isSuperRow_append_singleton hs (fun x hx ↦ hrow x (by simpa using hx))
    | succ k =>
      rw [appendToRow_succ_cons]
      refine isSuperTableauRows_cons.mpr ⟨hne, hs, ?_, ih hrows (by simpa using hrow)
        (fun i hi ↦ by simpa using habove (i + 1) (by omega)) (by simpa using hk)⟩
      cases k with
      | zero =>
        obtain ⟨hlen, hcol⟩ := habove 0 rfl
        cases rows with
        | nil =>
          simpa using (isSuperRowAbove_nil ε row).append_singleton hlen hcol
        | cons lower rows =>
          simpa using hab.append_singleton hlen hcol
      | succ k =>
        cases rows with
        | nil => simp at hk
        | cons lower rows => simpa using hab

private theorem eq_nil_of_dropLast_eq_nil {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {row : List α} {rows : List (List α)} (h : (row :: rows).IsSuperTableauRows ε)
    (hk : (rows.getD 0 []).length < row.length) (hd : row.dropLast = []) : rows = [] := by
  obtain ⟨-, -, -, hrows⟩ := isSuperTableauRows_cons.mp h
  cases rows with
  | nil => rfl
  | cons lower _ =>
    have h1 := congrArg List.length hd
    rw [length_dropLast, length_nil] at h1
    have hpos := length_pos_iff.mpr (isSuperTableauRows_cons.mp hrows).1
    simp at hk
    omega

private theorem isSuperTableauRows_dropLastOfRow {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {k : ℕ} {rows : List (List α)} (h : rows.IsSuperTableauRows ε)
    (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    (dropLastOfRow k rows).IsSuperTableauRows ε := by
  induction rows generalizing k with
  | nil => simp at hk
  | cons row rows ih =>
    obtain ⟨hne, hs, hab, hrows⟩ := isSuperTableauRows_cons.mp h
    cases k with
    | zero =>
      by_cases hd : row.dropLast = []
      · simpa [dropLastOfRow_zero_cons, hd] using hrows
      · simp only [dropLastOfRow_zero_cons, hd, ite_false]
        have hk' : (rows.headD []).length ≤ row.dropLast.length := by
          cases rows with
          | nil => simp
          | cons lower _ => simp at hk ⊢; omega
        refine isSuperTableauRows_cons.mpr ⟨hd, hs.sublist (dropLast_sublist _),
          ⟨hk', fun j hu hl ↦ ?_⟩, hrows⟩
        rw [getElem_dropLast]
        exact hab.getElem_colRel j (by simp at hu; omega) hl
    | succ k =>
      rw [dropLastOfRow_succ_cons]
      refine isSuperTableauRows_cons.mpr ⟨hne, hs, ?_, ih hrows (by simpa using hk)⟩
      cases k with
      | zero =>
        cases rows with
        | nil => simp
        | cons lower rows =>
          by_cases hd : lower.dropLast = []
          · obtain rfl := eq_nil_of_dropLast_eq_nil hrows (by simpa using hk) hd
            simp [hd]
          · simp only [dropLastOfRow_zero_cons, hd, ite_false, headD_cons]
            refine ⟨by rw [length_dropLast]; exact (Nat.sub_le _ _).trans hab.length_le,
              fun j hu hl ↦ ?_⟩
            rw [getElem_dropLast]
            exact hab.getElem_colRel j hu _
      | succ k =>
        cases rows with
        | nil => simp
        | cons lower _ => simpa using hab

private theorem length_flatten_dropLastOfRow_lt {α : Type*} {k : ℕ} {rows : List (List α)}
    (hk : rows.getD k [] ≠ []) :
    (dropLastOfRow k rows).flatten.length < rows.flatten.length := by
  induction rows generalizing k with
  | nil => simp at hk
  | cons row rows ih =>
    cases k with
    | zero =>
      simp only [getD_cons_zero] at hk
      have hpos : 0 < row.length := length_pos_iff.mpr hk
      rw [dropLastOfRow_zero_cons]
      split_ifs <;> simp only [flatten_cons, length_append, length_dropLast] <;> omega
    | succ k =>
      simp only [getD_cons_succ] at hk
      rw [dropLastOfRow_succ_cons, flatten_cons, flatten_cons, length_append, length_append]
      exact Nat.add_lt_add_left (ih hk) _

private theorem appendToRow_eq_modify {α : Type*} (a : α) (k : ℕ) (rows : List (List α)) :
    appendToRow a k rows =
      if k < rows.length then rows.modify k (· ++ [a]) else rows ++ [[a]] := by
  induction rows generalizing k with
  | nil =>
    rw [appendToRow_nil]
    simp only [length_nil, Nat.not_lt_zero, ite_false, nil_append]
  | cons row rows ih =>
    cases k with
    | zero =>
      rw [appendToRow_zero_cons]
      simp only [length_cons, Nat.zero_lt_succ, ite_true]
      rfl
    | succ k =>
      rw [appendToRow_succ_cons, ih]
      simp only [length_cons, Nat.succ_lt_succ_iff]
      split_ifs <;> rfl

private theorem lastIdx_lt_length {β : Type*} {p : β → Bool} {L : List β}
    (h : ∃ x ∈ L, p x = true) : L.length - 1 - L.reverse.findIdx p < L.length := by
  have hlt : L.reverse.findIdx p < L.reverse.length :=
    findIdx_lt_length.mpr (by simpa using h)
  rw [length_reverse] at hlt
  omega

private theorem getElem_lastIdx {β : Type*} {p : β → Bool} {L : List β}
    (h : ∃ x ∈ L, p x = true) :
    p (L[L.length - 1 - L.reverse.findIdx p]'(lastIdx_lt_length h)) = true := by
  have hlt : L.reverse.findIdx p < L.reverse.length :=
    findIdx_lt_length.mpr (by simpa using h)
  have hp := findIdx_getElem (w := hlt)
  rw [getElem_reverse] at hp
  simpa using hp

private theorem not_getElem_of_lastIdx_lt {β : Type*} {p : β → Bool} {L : List β}
    {i : ℕ} (h : L.length - 1 - L.reverse.findIdx p < i) (hi : i < L.length) :
    p L[i] = false := by
  have hle : L.reverse.findIdx p ≤ L.length := by
    rw [← length_reverse (as := L)]
    exact findIdx_le_length
  have hjlt : L.length - 1 - i < L.reverse.findIdx p := by omega
  have hf := not_of_lt_findIdx hjlt (p := p)
  rw [getElem_reverse] at hf
  have hidx : L.length - 1 - (L.length - 1 - i) = i := by omega
  simpa [hidx] using hf

private theorem lastIdx_eq {β : Type*} {p : β → Bool} {L : List β} {i : ℕ}
    (hi : i < L.length) (hp : p L[i] = true)
    (hlast : ∀ j, i < j → (hj : j < L.length) → p L[j] = false) :
    L.length - 1 - L.reverse.findIdx p = i := by
  have hrev : L.reverse.findIdx p = L.length - 1 - i := by
    refine (findIdx_eq (by rw [length_reverse]; omega)).mpr ⟨?_, fun j hj ↦ ?_⟩
    · rw [getElem_reverse]
      have hidx : L.length - 1 - (L.length - 1 - i) = i := by omega
      simpa [hidx] using hp
    · rw [getElem_reverse]
      have hgt : i < L.length - 1 - j := by omega
      have hlt : L.length - 1 - j < L.length := by omega
      simpa using hlast _ hgt hlt
  omega

end PrivateHelpers

/-! ### Forward Super-RSK Algorithm -/

section ForwardSuperRSKBasic

variable {α₁ α₂ : Type*} [LinearOrder α₂]

/-- Forward super-RSK algorithm on row lists: inserts the second coordinates of `w` into the
insertion tableau via `superRowInsert` and appends the first coordinates to the corresponding row
of the recording tableau via `appendToRow`. -/
def superRSKRows (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    List (List α₂) × List (List α₁) :=
  w.foldl
    (fun p xy ↦
      (superRowInsert ε₂ xy.2 p.1, appendToRow xy.1 (superRowInsertIndex ε₂ xy.2 p.1) p.2))
    ([], [])

theorem superRSKRows_def (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    superRSKRows ε₂ w =
      w.foldl
        (fun p xy ↦
          (superRowInsert ε₂ xy.2 p.1,
            appendToRow xy.1 (superRowInsertIndex ε₂ xy.2 p.1) p.2))
        ([], []) :=
  (rfl)

@[simp]
theorem superRSKRows_nil (ε₂ : α₂ → ZMod 2) :
    superRSKRows (α₁ := α₁) ε₂ [] = ([], []) :=
  (rfl)

@[simp]
theorem superRSKRows_append_singleton (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (xy : α₁ × α₂) :
    superRSKRows ε₂ (w ++ [xy]) =
      (superRowInsert ε₂ xy.2 (superRSKRows ε₂ w).1,
        appendToRow xy.1 (superRowInsertIndex ε₂ xy.2 (superRSKRows ε₂ w).1)
          (superRSKRows ε₂ w).2) := by
  simp [superRSKRows_def]

/-- The insertion tableau produced by `superRSKRows` coincides with the word-level super
Robinson--Schensted tableau of the second row `w.map Prod.snd`. -/
theorem superRSKRows_fst_eq_superRS (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (superRSKRows ε₂ w).1 = (superRS ε₂ (w.map Prod.snd)).1 := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w xy ih =>
    simp [superRSKRows_append_singleton, ih]

/-- The insertion tableau of `superRSKRows` is always a valid super tableau. -/
theorem isSuperTableauRows_superRSKRows_fst (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (superRSKRows ε₂ w).1.IsSuperTableauRows ε₂ := by
  rw [superRSKRows_fst_eq_superRS]
  exact isSuperTableauRows_superRS_fst ε₂ (w.map Prod.snd)

/-- The insertion and recording tableaux of `superRSKRows` have the same number of rows. -/
theorem length_superRSKRows_snd (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (superRSKRows ε₂ w).2.length = (superRSKRows ε₂ w).1.length := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w xy ih =>
    rw [superRSKRows_append_singleton, length_superRowInsert,
      length_appendToRow _ (ih ▸ superRowInsertIndex_le_length ε₂ _ _), ih]

private theorem superRowInsertIndex_le_length_snd (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (y : α₂) :
    superRowInsertIndex ε₂ y (superRSKRows ε₂ w).1 ≤ (superRSKRows ε₂ w).2.length :=
  length_superRSKRows_snd ε₂ w ▸ superRowInsertIndex_le_length ε₂ y _

/-- The insertion and recording tableaux of `superRSKRows` have identical row lengths. -/
theorem length_getD_superRSKRows_eq (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) (i : ℕ) :
    ((superRSKRows ε₂ w).1.getD i []).length = ((superRSKRows ε₂ w).2.getD i []).length := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w xy ih =>
    rw [superRSKRows_append_singleton, length_getD_superRowInsert,
      getD_appendToRow _ (superRowInsertIndex_le_length_snd ε₂ w xy.2)]
    split_ifs with h
    · subst h
      rw [length_append, length_singleton, ih]
    · rw [Nat.add_zero, ih]

/-- The entries of the insertion tableau are a permutation of `w.map Prod.snd`. -/
theorem flatten_superRSKRows_fst_perm (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (superRSKRows ε₂ w).1.flatten.Perm (w.map Prod.snd) := by
  rw [superRSKRows_fst_eq_superRS]
  exact flatten_superRS_fst_perm ε₂ (w.map Prod.snd)

/-- The entries of the recording tableau are a permutation of `w.map Prod.fst`. -/
theorem flatten_superRSKRows_snd_perm (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (superRSKRows ε₂ w).2.flatten.Perm (w.map Prod.fst) := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w xy ih =>
    rw [superRSKRows_append_singleton, map_append, map_singleton]
    exact (flatten_appendToRow_perm _ _ _).trans (ih.append_right _)

/-- The Young diagram shape of the super-RSK insertion and recording tableaux of `w`. -/
def superRSKShape (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) : YoungDiagram :=
  (isSuperTableauRows_superRSKRows_fst ε₂ w).shape

theorem superRSKShape_def (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    superRSKShape ε₂ w = (isSuperTableauRows_superRSKRows_fst ε₂ w).shape :=
  (rfl)

theorem superRSKShape_eq_wordShape (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    superRSKShape ε₂ w = SuperTableau.wordShape ε₂ (w.map Prod.snd) := by
  apply YoungDiagram.rowLen_injective
  ext i
  rw [← YoungDiagram.getD_rowLens, superRSKShape_def, IsSuperTableauRows.rowLens_shape,
    superRSKRows_fst_eq_superRS, ← SuperTableau.rowLens_wordShape, YoungDiagram.getD_rowLens]

@[simp]
theorem rowLens_superRSKShape (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (superRSKShape ε₂ w).rowLens = (superRSKRows ε₂ w).1.map List.length := by
  rw [superRSKShape_def, IsSuperTableauRows.rowLens_shape]

@[simp]
theorem card_superRSKShape (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (superRSKShape ε₂ w).card = w.length := by
  rw [superRSKShape_def, IsSuperTableauRows.card_shape,
    (flatten_superRSKRows_fst_perm ε₂ w).length_eq, length_map]

@[simp]
theorem rowLen_superRSKShape (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) (i : ℕ) :
    (superRSKShape ε₂ w).rowLen i = ((superRSKRows ε₂ w).1.getD i []).length := by
  rw [← YoungDiagram.getD_rowLens, rowLens_superRSKShape, length_getD_eq_getD_map_length]

private theorem map_length_superRSKRows_snd (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (superRSKRows ε₂ w).2.map List.length = (superRSKShape ε₂ w).rowLens := by
  rw [rowLens_superRSKShape]
  refine List.ext_getElem (by simp [length_superRSKRows_snd]) fun i hi₁ hi₂ ↦ ?_
  simp only [length_map] at hi₁ hi₂
  rw [getElem_map, getElem_map, ← getD_eq_getElem (superRSKRows ε₂ w).2 [] hi₁,
    ← getD_eq_getElem (superRSKRows ε₂ w).1 [] hi₂, length_getD_superRSKRows_eq]

/-- The diagram-level insertion super tableau `T(w)` of `w`. -/
def superRSK_T (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    SuperTableau ε₂ (superRSKShape ε₂ w) :=
  SuperTableau.ofRows (isSuperTableauRows_superRSKRows_fst ε₂ w)
    (rowLens_superRSKShape ε₂ w).symm

@[simp]
theorem superRSK_T_apply (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) (i j : ℕ) :
    superRSK_T ε₂ w i j = (superRSKRows ε₂ w).1[i]?.bind (·[j]?) :=
  SuperTableau.ofRows_apply _ _ i j

@[simp]
theorem toRows_superRSK_T (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (superRSK_T ε₂ w).toRows = (superRSKRows ε₂ w).1 :=
  SuperTableau.toRows_ofRows _ _

@[simp]
theorem content_superRSK_T (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (superRSK_T ε₂ w).content = (w.map Prod.snd : Multiset α₂) := by
  rw [← SuperTableau.coe_colReading]
  exact Multiset.coe_eq_coe.mpr
    ((superRSK_T ε₂ w).colReading_perm_toRows_flatten.trans
      (by rw [toRows_superRSK_T]; exact flatten_superRSKRows_fst_perm ε₂ w))

end ForwardSuperRSKBasic

section ForwardSuperRSKCorrectness

variable {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]

private theorem le_of_mem_flatten_superRSKRows_snd {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {ws : List (α₁ × α₂)} {xy : α₁ × α₂} (h : IsSignedTwoRowed ε₁ ε₂ (ws ++ [xy]))
    {x : α₁} (hx : x ∈ (superRSKRows ε₂ ws).2.flatten) : x ≤ xy.1 := by
  obtain ⟨p, hp, rfl⟩ := mem_map.mp ((flatten_superRSKRows_snd_perm ε₂ ws).subset hx)
  rw [isSignedTwoRowed_def, pairwise_append] at h
  exact (h.2.2 p hp xy mem_cons_self).fst_le

private theorem le_of_mem_flatten_superRSKRows_snd_append {ε₁ : α₁ → ZMod 2}
    {ε₂ : α₂ → ZMod 2} {ws : List (α₁ × α₂)} {xy : α₁ × α₂}
    (h : IsSignedTwoRowed ε₁ ε₂ (ws ++ [xy])) {x : α₁}
    (hx : x ∈ (superRSKRows ε₂ (ws ++ [xy])).2.flatten) : x ≤ xy.1 := by
  rw [superRSKRows_append_singleton] at hx
  rcases mem_append.mp ((flatten_appendToRow_perm _ _ _).subset hx) with hx | hx
  · exact le_of_mem_flatten_superRSKRows_snd h hx
  · exact (mem_singleton.mp hx).le

private theorem col_lt_of_getElem?_getD_superRSKRows_snd {ε₁ : α₁ → ZMod 2}
    {ε₂ : α₂ → ZMod 2} (ws : List (α₁ × α₂)) (a : α₁) (b : α₂)
    (h : IsSignedTwoRowed ε₁ ε₂ (ws ++ [(a, b)])) (heven : ε₁ a = 0) {i j : ℕ}
    (ha : ((superRSKRows ε₂ ws).2.getD i [])[j]? = some a) :
    j < ((superRSKRows ε₂ ws).1.getD (superRowInsertIndex ε₂ b (superRSKRows ε₂ ws).1)
      []).length := by
  induction ws using reverseRecOn generalizing a b i j with
  | nil => simp at ha
  | append_singleton ws w ih =>
    have hws : IsSignedTwoRowed ε₁ ε₂ (ws ++ [w]) :=
      h.sublist (sublist_append_left _ _)
    have hwab : signedProdRowRel ε₁ ε₂ w (a, b) := by
      have hp := h
      rw [isSignedTwoRowed_def, pairwise_append] at hp
      exact hp.2.2 w (by simp) (a, b) mem_cons_self
    have hT := isSuperTableauRows_superRSKRows_fst ε₂ ws
    have hcol (hw : w.1 = a) :
        ((superRSKRows ε₂ ws).1.getD (superRowInsertIndex ε₂ w.2 (superRSKRows ε₂ ws).1)
          []).length <
        ((superRowInsert ε₂ w.2 (superRSKRows ε₂ ws).1).getD
          (superRowInsertIndex ε₂ b (superRowInsert ε₂ w.2 (superRSKRows ε₂ ws).1))
          []).length :=
      superRowInsert_column_lt_of_rowRel ε₂ hT
        (superRowRel_snd_of_signedProdRowRel_of_eq_zero hwab hw (hw ▸ heven))
    have hold (ha' : ((superRSKRows ε₂ ws).2.getD i [])[j]? = some a) :
        j < ((superRSKRows ε₂ (ws ++ [w])).1.getD
          (superRowInsertIndex ε₂ b (superRSKRows ε₂ (ws ++ [w])).1) []).length := by
      have hw : w.1 = a := le_antisymm hwab.fst_le
        (le_of_mem_flatten_superRSKRows_snd hws (mem_flatten_of_mem_getD (mem_of_getElem? ha')))
      rw [superRSKRows_append_singleton]
      exact (ih w.1 w.2 hws (hw ▸ heven) (hw ▸ ha')).trans (hcol hw)
    rw [superRSKRows_append_singleton] at ha
    rw [getD_appendToRow _ (superRowInsertIndex_le_length_snd ε₂ ws w.2)] at ha
    split_ifs at ha with hi
    · subst hi
      by_cases hj : j < ((superRSKRows ε₂ ws).2.getD
          (superRowInsertIndex ε₂ w.2 (superRSKRows ε₂ ws).1) []).length
      · rw [getElem?_append_left hj] at ha
        exact hold ha
      · rw [getElem?_append_right (not_lt.mp hj), getElem?_singleton] at ha
        split_ifs at ha with h0
        obtain rfl : w.1 = a := by simpa using ha
        obtain rfl : j = ((superRSKRows ε₂ ws).2.getD
            (superRowInsertIndex ε₂ w.2 (superRSKRows ε₂ ws).1) []).length := by omega
        rw [superRSKRows_append_singleton, ← length_getD_superRSKRows_eq]
        exact hcol rfl
    · exact hold ha

private theorem row_lt_of_mem_getD_superRSKRows_snd {ε₁ : α₁ → ZMod 2}
    {ε₂ : α₂ → ZMod 2} (ws : List (α₁ × α₂)) (a : α₁) (b : α₂)
    (h : IsSignedTwoRowed ε₁ ε₂ (ws ++ [(a, b)])) (hodd : ε₁ a = 1) {i : ℕ}
    (ha : a ∈ (superRSKRows ε₂ ws).2.getD i []) :
    i < superRowInsertIndex ε₂ b (superRSKRows ε₂ ws).1 := by
  induction ws using reverseRecOn generalizing a b i with
  | nil => simp at ha
  | append_singleton ws w ih =>
    have hws : IsSignedTwoRowed ε₁ ε₂ (ws ++ [w]) :=
      h.sublist (sublist_append_left _ _)
    have hwab : signedProdRowRel ε₁ ε₂ w (a, b) := by
      have hp := h
      rw [isSignedTwoRowed_def, pairwise_append] at hp
      exact hp.2.2 w (by simp) (a, b) mem_cons_self
    have hidx (hw : w.1 = a) :
        superRowInsertIndex ε₂ w.2 (superRSKRows ε₂ ws).1 <
        superRowInsertIndex ε₂ b (superRowInsert ε₂ w.2 (superRSKRows ε₂ ws).1) :=
      superRowInsertIndex_lt_of_colRel ε₂
        (superColRel_snd_swap_of_signedProdRowRel_of_eq_one hwab hw (hw ▸ hodd))
    rw [superRSKRows_append_singleton] at ha ⊢
    rw [getD_appendToRow _ (superRowInsertIndex_le_length_snd ε₂ ws w.2)] at ha
    split_ifs at ha with hi
    · subst hi
      rcases mem_append.mp ha with ha' | ha'
      · have hw : w.1 = a := le_antisymm hwab.fst_le
          (le_of_mem_flatten_superRSKRows_snd hws (mem_flatten_of_mem_getD ha'))
        exact (ih w.1 w.2 hws (hw ▸ hodd) (hw ▸ ha')).trans (hidx hw)
      · obtain rfl : a = w.1 := by simpa using ha'
        exact hidx rfl
    · have hw : w.1 = a := le_antisymm hwab.fst_le
        (le_of_mem_flatten_superRSKRows_snd hws (mem_flatten_of_mem_getD ha))
      exact (ih w.1 w.2 hws (hw ▸ hodd) (hw ▸ ha)).trans (hidx hw)

/-- **Correctness of the forward super-RSK algorithm**: whenever `w` is a signed two-rowed array,
the recording tableau `(superRSKRows ε₂ w).2` is a valid super tableau over `(α₁, ε₁)`. -/
theorem rskAlgo_correctness {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2} {w : List (α₁ × α₂)}
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    (superRSKRows ε₂ w).2.IsSuperTableauRows ε₁ := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton ws ab ih =>
    obtain ⟨a, b⟩ := ab
    have hws : IsSignedTwoRowed ε₁ ε₂ ws :=
      hw.sublist (sublist_append_left _ _)
    have hT := isSuperTableauRows_superRSKRows_fst ε₂ ws
    rw [superRSKRows_append_singleton]
    refine isSuperTableauRows_appendToRow (ih hws) (fun x hx ↦ ?_) (fun i hi ↦ ?_)
    · have hle : x ≤ a := le_of_mem_flatten_superRSKRows_snd hw (mem_flatten_of_mem_getD hx)
      rcases zmod2_cases (ε₁ a) with heven | hodd
      · rcases hle.lt_or_eq with hlt | rfl
        · exact superRowRel_of_lt hlt
        · exact (superRowRel_refl_iff ε₁ x).mpr heven
      · have hne : x ≠ a := by
          rintro rfl
          exact lt_irrefl _ (row_lt_of_mem_getD_superRSKRows_snd ws x b hw hodd hx)
        exact superRowRel_of_lt (lt_of_le_of_ne hle hne)
    · have hlen := length_getD_succ_lt_of_superRowInsertIndex_eq_succ hT hi
      rw [← hi, length_getD_superRSKRows_eq, length_getD_superRSKRows_eq] at hlen
      refine ⟨hlen, ?_⟩
      have hle : ((superRSKRows ε₂ ws).2.getD i [])[((superRSKRows ε₂ ws).2.getD
          (superRowInsertIndex ε₂ b (superRSKRows ε₂ ws).1) []).length] ≤ a :=
        le_of_mem_flatten_superRSKRows_snd hw (mem_flatten_of_mem_getD (getElem_mem _))
      rcases zmod2_cases (ε₁ a) with heven | hodd
      · refine superColRel_of_lt (lt_of_le_of_ne hle fun heq ↦ ?_)
        have hcol := col_lt_of_getElem?_getD_superRSKRows_snd ws a b hw heven
          (List.getElem?_eq_some_iff.mpr ⟨hlen, heq⟩)
        rw [length_getD_superRSKRows_eq] at hcol
        exact lt_irrefl _ hcol
      · rcases hle.lt_or_eq with hlt | heq
        · exact superColRel_of_lt hlt
        · rw [heq]
          exact (superColRel_refl_iff ε₁ a).mpr hodd

/-- The diagram-level recording super tableau `Q(w)` of a signed two-rowed array `w`. -/
def superRSK_Q (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) : SuperTableau ε₁ (superRSKShape ε₂ w) :=
  SuperTableau.ofRows (rskAlgo_correctness hw) (map_length_superRSKRows_snd ε₂ w)

@[simp]
theorem superRSK_Q_apply (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) (i j : ℕ) :
    superRSK_Q ε₁ ε₂ w hw i j = (superRSKRows ε₂ w).2[i]?.bind (·[j]?) :=
  SuperTableau.ofRows_apply _ _ i j

@[simp]
theorem toRows_superRSK_Q (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    (superRSK_Q ε₁ ε₂ w hw).toRows = (superRSKRows ε₂ w).2 :=
  SuperTableau.toRows_ofRows _ _

@[simp]
theorem content_superRSK_Q (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    (superRSK_Q ε₁ ε₂ w hw).content = (w.map Prod.fst : Multiset α₁) := by
  rw [← SuperTableau.coe_colReading]
  exact Multiset.coe_eq_coe.mpr
    ((superRSK_Q ε₁ ε₂ w hw).colReading_perm_toRows_flatten.trans
      (by rw [toRows_superRSK_Q]; exact flatten_superRSKRows_snd_perm ε₂ w))

end ForwardSuperRSKCorrectness

/-! ### Reverse Super-RSK Algorithm -/

private theorem length_getD_superRevRowInsert_fst {α₁ α₂ : Type*} [LinearOrder α₂]
    {ε₂ : α₂ → ZMod 2} {T : List (List α₂)} {Q : List (List α₁)} (hT : T.IsSuperTableauRows ε₂)
    (hshape : ∀ i, (T.getD i []).length = (Q.getD i []).length) {k : ℕ}
    (hk : (Q.getD (k + 1) []).length < (Q.getD k []).length) (i : ℕ) :
    ((superRevRowInsert ε₂ k T).1.getD i []).length = ((dropLastOfRow k Q).getD i []).length := by
  obtain ⟨b, -, hins, hidx⟩ := superRowInsert_superRevRowInsert ε₂ hT (by rwa [hshape, hshape])
  have h1 := length_getD_superRowInsert ε₂ b (superRevRowInsert ε₂ k T).1 i
  rw [hins, hidx, hshape] at h1
  have hz : (Q.getD k []).length = 1 → ∀ j, k < j → (Q.getD j []).length = 0 := fun h j hj ↦ by
    rw [← hshape]
    exact hT.length_getD_eq_zero_of_le (k := k + 1) (by rw [hshape]; omega) hj
  rw [getD_dropLastOfRow (Nat.zero_lt_of_lt hk) hz i]
  split_ifs at h1 ⊢ with hik
  · subst hik; rw [length_dropLast]; omega
  · omega

section ReverseSuperRSK

variable {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]

/-- Row index selected in one reverse super-RSK step from `Q`: let `a` be the largest entry of
`Q`; if `ε₁ a = 0`, pick the highest (smallest-index) row ending in `a` (the unique rightmost
occurrence of `a`); otherwise pick the lowest (largest-index) row ending in `a` (the unique
outer corner among the leftmost occurrences of `a`). -/
def reverseStepRow (ε₁ : α₁ → ZMod 2) (Q : List (List α₁)) : ℕ :=
  match Q.flatten.argmax id with
  | none => 0
  | some a =>
    let p : List α₁ → Bool := fun row ↦ decide (row.getLast? = some a)
    if ε₁ a = 0 then Q.findIdx p else Q.length - 1 - Q.reverse.findIdx p

theorem reverseStepRow_def (ε₁ : α₁ → ZMod 2) (Q : List (List α₁)) :
    reverseStepRow ε₁ Q =
      match Q.flatten.argmax id with
      | none => 0
      | some a =>
        let p : List α₁ → Bool := fun row ↦ decide (row.getLast? = some a)
        if ε₁ a = 0 then Q.findIdx p else Q.length - 1 - Q.reverse.findIdx p :=
  (rfl)

/-- One step of the reverse super-RSK algorithm on `(T, Q)`: extracts the top letter `a` from the
selected outer corner `k = reverseStepRow ε₁ Q` of `Q`, reverse-inserts from row `k` of `T` to
obtain the bottom letter `b` and updated `T'`, and drops that corner from `Q`. -/
def reverseStepRows (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (p : List (List α₂) × List (List α₁)) :
    Option ((α₁ × α₂) × (List (List α₂) × List (List α₁))) :=
  match p.2.flatten.argmax id with
  | none => none
  | some a =>
    let k := reverseStepRow ε₁ p.2
    let res := superRevRowInsert ε₂ k p.1
    match res.2 with
    | none => none
    | some b =>
      if (p.2.getD k []).getLast? = some a then
        some ((a, b), (res.1, dropLastOfRow k p.2))
      else none

theorem reverseStepRows_def (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (p : List (List α₂) × List (List α₁)) :
    reverseStepRows ε₁ ε₂ p =
      match p.2.flatten.argmax id with
      | none => none
      | some a =>
        let k := reverseStepRow ε₁ p.2
        let res := superRevRowInsert ε₂ k p.1
        match res.2 with
        | none => none
        | some b =>
          if (p.2.getD k []).getLast? = some a then
            some ((a, b), (res.1, dropLastOfRow k p.2))
          else none :=
  (rfl)

private theorem length_flatten_dropLastOfRow_of_reverseStepRows {ε₁ : α₁ → ZMod 2}
    {ε₂ : α₂ → ZMod 2} {p p' : List (List α₂) × List (List α₁)} {ab : α₁ × α₂}
    (h : reverseStepRows ε₁ ε₂ p = some (ab, p')) :
    p'.2.flatten.length < p.2.flatten.length := by
  rw [reverseStepRows_def] at h
  cases harg : p.2.flatten.argmax id with
  | none => simp [harg] at h
  | some a =>
    simp only [harg] at h
    cases hres : (superRevRowInsert ε₂ (reverseStepRow ε₁ p.2) p.1).2 with
    | none => simp [hres] at h
    | some b =>
      simp only [hres] at h
      split_ifs at h with hlast
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      have hne : p.2.getD (reverseStepRow ε₁ p.2) [] ≠ [] := by
        intro hemp
        rw [hemp] at hlast; simp at hlast
      rw [← h.2]
      exact length_flatten_dropLastOfRow_lt hne

/-- Reverse super-RSK algorithm iterating `reverseStepRows` until `Q` is empty. -/
def reverseSuperRSKRows (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (p : List (List α₂) × List (List α₁)) : List (α₁ × α₂) :=
  match h : reverseStepRows ε₁ ε₂ p with
  | none => []
  | some (ab, p') =>
    have : p'.2.flatten.length < p.2.flatten.length :=
      length_flatten_dropLastOfRow_of_reverseStepRows h
    reverseSuperRSKRows ε₁ ε₂ p' ++ [ab]
termination_by p.2.flatten.length
decreasing_by assumption

@[simp]
theorem reverseSuperRSKRows_nil (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (T : List (List α₂)) : reverseSuperRSKRows ε₁ ε₂ (T, []) = [] := by
  have hnone : reverseStepRows ε₁ ε₂ (T, []) = none := by simp [reverseStepRows_def]
  rw [reverseSuperRSKRows]
  split
  · rfl
  · next _ _ heq => rw [hnone] at heq; cases heq

private theorem reverseSuperRSKRows_of_reverseStepRows_eq_some {ε₁ : α₁ → ZMod 2}
    {ε₂ : α₂ → ZMod 2} {p p' : List (List α₂) × List (List α₁)} {ab : α₁ × α₂}
    (h : reverseStepRows ε₁ ε₂ p = some (ab, p')) :
    reverseSuperRSKRows ε₁ ε₂ p = reverseSuperRSKRows ε₁ ε₂ p' ++ [ab] := by
  rw [reverseSuperRSKRows]
  split
  next heq => rw [heq] at h; cases h
  next _ _ heq =>
    rw [heq, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl

private theorem getLast?_eq_some_of_mem_isSuperRow_max {ε₁ : α₁ → ZMod 2} {row : List α₁}
    (hrow : row.IsSuperRow ε₁) {a : α₁} (ha : a ∈ row) (hmax : ∀ x ∈ row, x ≤ a) :
    row.getLast? = some a := by
  obtain hnil | ⟨ys, z, hyz⟩ := row.eq_nil_or_concat'
  · simp [hnil] at ha
  have hle : ∀ x ∈ ys, x ≤ z := by
    have hs := hrow.sortedLE
    rw [hyz, sortedLE_iff_pairwise, pairwise_append] at hs
    exact fun x hx ↦ hs.2.2 x hx z mem_cons_self
  have hza : z = a := le_antisymm (hmax z (by simp [hyz])) (by
    rw [hyz, mem_append, mem_singleton] at ha
    exact ha.elim (hle a) (· ▸ le_rfl))
  simp [hyz, hza]

private theorem exists_argmax_isSuperTableauRows {ε₁ : α₁ → ZMod 2} {Q : List (List α₁)}
    (hQ : Q.IsSuperTableauRows ε₁) (hQnil : Q ≠ []) :
    ∃ a, Q.flatten.argmax id = some a ∧ a ∈ Q.flatten ∧ ∀ x ∈ Q.flatten, x ≤ a := by
  have hflat : Q.flatten ≠ [] := by
    obtain ⟨row, rows, rfl⟩ := exists_cons_of_ne_nil hQnil
    simp [(isSuperTableauRows_cons.mp hQ).1]
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (mt (argmax_eq_none (f := id)).mp hflat)
  exact ⟨a, ha, argmax_mem ha, fun x hx ↦ le_of_mem_argmax (f := id) hx ha⟩

private theorem length_getD_succ_lt_of_getLast?_eq_some_max {ε₁ : α₁ → ZMod 2}
    {Q : List (List α₁)} (hQ : Q.IsSuperTableauRows ε₁) {a : α₁}
    (hmax : ∀ x ∈ Q.flatten, x ≤ a) {k : ℕ} (hk : (Q.getD k []).getLast? = some a)
    (hzero : ε₁ a = 0) : (Q.getD (k + 1) []).length < (Q.getD k []).length := by
  obtain ⟨ys, hys⟩ := getLast?_eq_some_iff.mp hk
  by_contra hcon
  have hlen : ys.length < (Q.getD (k + 1) []).length := by
    rw [hys, length_append, length_singleton] at hcon; omega
  have hcol := (hQ.isSuperRowAbove_getD k).getElem_colRel ys.length (by rw [hys]; simp) hlen
  simp only [hys, getElem_append_right le_rfl, Nat.sub_self, getElem_singleton] at hcol
  exact absurd (((superColRel_iff_lt_of_eq_zero hzero).mp hcol).trans_le
    (hmax _ (mem_flatten_of_mem_getD (getElem_mem hlen)))) (lt_irrefl a)

private theorem reverseStepRow_spec {ε₁ : α₁ → ZMod 2} {Q : List (List α₁)}
    (hQ : Q.IsSuperTableauRows ε₁) (hQnil : Q ≠ []) :
    ∃ a, Q.flatten.argmax id = some a ∧
      (∀ x ∈ Q.flatten, x ≤ a) ∧
      (Q.getD (reverseStepRow ε₁ Q) []).getLast? = some a ∧
      (Q.getD (reverseStepRow ε₁ Q + 1) []).length < (Q.getD (reverseStepRow ε₁ Q) []).length ∧
      (ε₁ a = 0 → ∀ i < reverseStepRow ε₁ Q, (Q.getD i []).getLast? ≠ some a) ∧
      (ε₁ a = 1 → ∀ i, reverseStepRow ε₁ Q < i → a ∉ Q.getD i []) := by
  obtain ⟨a, harg, hamem, hmax⟩ := exists_argmax_isSuperTableauRows hQ hQnil
  obtain ⟨row, hrowQ, harow⟩ := mem_flatten.mp hamem
  let p : List α₁ → Bool := fun r ↦ decide (r.getLast? = some a)
  have hex : ∃ r ∈ Q, p r = true :=
    ⟨row, hrowQ, decide_eq_true (getLast?_eq_some_of_mem_isSuperRow_max
      (hQ.isSuperRow row hrowQ) harow fun x hx ↦ hmax x (mem_flatten_of_mem hrowQ hx))⟩
  refine ⟨a, harg, hmax, ?_⟩
  rw [reverseStepRow_def, harg]; dsimp only
  rcases zmod2_cases (ε₁ a) with heven | hodd
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h]
    have hlt : Q.findIdx p < Q.length := findIdx_lt_length.mpr hex
    have hlast : (Q.getD (Q.findIdx p) []).getLast? = some a := by
      rw [getD_eq_getElem Q [] hlt]; exact of_decide_eq_true (findIdx_getElem (w := hlt))
    refine ⟨hlast, length_getD_succ_lt_of_getLast?_eq_some_max hQ hmax hlast heven,
      fun _ i hi hbad ↦ ?_, fun hbad ↦ absurd (heven.symm.trans hbad) (by decide)⟩
    rw [getD_eq_getElem Q [] (hi.trans hlt)] at hbad
    have hf := not_of_lt_findIdx hi (p := p); simp [p, hbad] at hf
  · have hne : ε₁ a ≠ 0 := zmod2_ne_zero_iff.mpr hodd
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    set k := Q.length - 1 - Q.reverse.findIdx p
    have hklt : k < Q.length := lastIdx_lt_length hex
    have hlast : (Q.getD k []).getLast? = some a := by
      rw [getD_eq_getElem Q [] hklt]; exact of_decide_eq_true (getElem_lastIdx hex)
    have hnotmem : ∀ i, k < i → a ∉ Q.getD i [] := by
      intro i hi hai
      by_cases hilt : i < Q.length
      · rw [getD_eq_getElem Q [] hilt] at hai
        have hgi := getLast?_eq_some_of_mem_isSuperRow_max (hQ.isSuperRow _ (getElem_mem hilt))
          hai fun x hx ↦ hmax x (mem_flatten_of_mem (getElem_mem hilt) hx)
        have hf := not_getElem_of_lastIdx_lt hi hilt (p := p); simp [p, hgi] at hf
      · rw [getD_eq_default Q [] (not_lt.mp hilt)] at hai; simp at hai
    have hcorner : (Q.getD (k + 1) []).length < (Q.getD k []).length := by
      by_contra hcon
      obtain ⟨ys, hys⟩ := getLast?_eq_some_iff.mp hlast
      have hlen : ys.length < (Q.getD (k + 1) []).length := by
        rw [hys, length_append, length_singleton] at hcon; omega
      have hcol := (hQ.isSuperRowAbove_getD k).getElem_colRel ys.length (by rw [hys]; simp) hlen
      simp only [hys, getElem_append_right le_rfl, Nat.sub_self, getElem_singleton] at hcol
      have heq : (Q.getD (k + 1) [])[ys.length] = a :=
        le_antisymm (hmax _ (mem_flatten_of_mem_getD (getElem_mem hlen))) hcol.le
      exact hnotmem (k + 1) (Nat.lt_succ_self k) (heq ▸ getElem_mem hlen)
    exact ⟨hlast, hcorner, fun hbad ↦ absurd hbad hne, fun _ ↦ hnotmem⟩

/-- Uniqueness of the outer corner box `(reverseStepRow ε₁ Q, c)` selected by the reverse
super-RSK algorithm: if `ε₁ a = 0` it is the unique rightmost box containing `a`; if `ε₁ a = 1` it
is the unique outer corner among the leftmost boxes containing `a`. -/
theorem reverseStepRow_unique_box {ε₁ : α₁ → ZMod 2} {Q : List (List α₁)}
    (hQ : Q.IsSuperTableauRows ε₁) (hQnil : Q ≠ []) :
    ∃ a, Q.flatten.argmax id = some a ∧
      let k := reverseStepRow ε₁ Q
      let c := (Q.getD k []).length - 1
      (Q.getD k [])[c]? = some a ∧
      (ε₁ a = 0 → ∀ i j, (Q.getD i [])[j]? = some a → j < c ∨ (i = k ∧ j = c)) ∧
      (ε₁ a = 1 → ∀ i j, (Q.getD i [])[j]? = some a →
        c ≤ j ∧ i ≤ k ∧ (i < k → j = c → j < (Q.getD (i + 1) []).length)) := by
  obtain ⟨a, harg, hmax, hlast, -, heven_min, hodd_max⟩ := reverseStepRow_spec hQ hQnil
  obtain ⟨ys, hys⟩ := getLast?_eq_some_iff.mp hlast
  have hlen_k : (Q.getD (reverseStepRow ε₁ Q) []).length = ys.length + 1 := by rw [hys]; simp
  refine ⟨a, harg, by rw [hys]; simp, fun heven i j hij ↦ ?_, fun hodd i j hij ↦ ?_⟩
  · have hiQ : i < Q.length := by
      by_contra hge; rw [getD_eq_default Q [] (not_lt.mp hge)] at hij; simp at hij
    have hmem_i : a ∈ Q[i] := by rw [← getD_eq_getElem Q [] hiQ]; exact mem_of_getElem? hij
    have hlast_i : (Q.getD i []).getLast? = some a := by
      rw [getD_eq_getElem Q [] hiQ]
      exact getLast?_eq_some_of_mem_isSuperRow_max (hQ.isSuperRow _ (getElem_mem hiQ)) hmem_i
        fun x hx ↦ hmax x (mem_flatten_of_mem (getElem_mem hiQ) hx)
    have hki : reverseStepRow ε₁ Q ≤ i := not_lt.mp fun hlt ↦ heven_min heven i hlt hlast_i
    have hjlen : j < (Q.getD i []).length := (List.getElem?_eq_some_iff.mp hij).1
    rcases hki.lt_or_eq with hgt | rfl
    · left; by_contra hge
      have hkQ : reverseStepRow ε₁ Q < Q.length := by
        by_contra hge'; rw [getD_eq_default Q [] (not_lt.mp hge')] at hlast; simp at hlast
      have hq_k : Q[reverseStepRow ε₁ Q] = ys ++ [a] := by
        rw [← getD_eq_getElem Q [] hkQ, hys]
      have hlen_i' : Q[i].length = (Q.getD i []).length := by rw [← getD_eq_getElem Q [] hiQ]
      have hcol : superColRel ε₁ (Q[reverseStepRow ε₁ Q][ys.length]'(by simp [hq_k]))
          (Q[i][ys.length]'(by omega)) :=
        (List.pairwise_iff_getElem.mp hQ.isChain.pairwise) _ _ hkQ hiQ hgt |>.getElem_colRel
          ys.length (by simp [hq_k]) (by omega)
      have hval_k : Q[reverseStepRow ε₁ Q][ys.length]'(by simp [hq_k]) = a := by simp [hq_k]
      rw [hval_k] at hcol
      exact absurd (((superColRel_iff_lt_of_eq_zero heven).mp hcol).trans_le
        (hmax _ (mem_flatten_of_mem (getElem_mem hiQ) (getElem_mem (by omega))))) (lt_irrefl a)
    · rw [hlen_k, Nat.add_sub_cancel]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j < ys.length + 1)) with hlt | rfl
      · exact Or.inl hlt
      · exact Or.inr ⟨rfl, rfl⟩
  · have hiQ : i < Q.length := by
      by_contra hge; rw [getD_eq_default Q [] (not_lt.mp hge)] at hij; simp at hij
    have hik : i ≤ reverseStepRow ε₁ Q :=
      not_lt.mp fun hgt ↦ hodd_max hodd i hgt (mem_of_getElem? hij)
    rw [getD_eq_getElem Q [] hiQ] at hij
    obtain ⟨hjlen, hval⟩ := List.getElem?_eq_some_iff.mp hij
    have hj_last : j = (Q.getD i []).length - 1 := by
      by_contra hne
      rw [getD_eq_getElem Q [] hiQ] at hne
      have hj1 : j + 1 < Q[i].length := by omega
      have hpair := hQ.isSuperRow _ (getElem_mem hiQ)
      rw [isSuperRow_def, pairwise_iff_getElem] at hpair
      have hrel := hpair j (j + 1) hjlen hj1 (Nat.lt_succ_self j)
      rw [hval] at hrel
      exact absurd (((superRowRel_iff_lt_of_eq_one hodd).mp hrel).trans_le
        (hmax _ (mem_flatten_of_mem (getElem_mem hiQ) (getElem_mem hj1)))) (lt_irrefl a)
    have hanti : Antitone fun r ↦ (Q.getD r []).length :=
      antitone_nat_of_succ_le hQ.length_getD_succ_le
    have hlen_le := hanti hik; dsimp only at hlen_le
    refine ⟨by omega, hik, fun hlt hjc ↦ ?_⟩
    have hlen_le' := hanti (Nat.succ_le_of_lt hlt)
    dsimp only at hlen_le'; rw [Nat.succ_eq_add_one] at hlen_le'; omega

private theorem appendToRow_dropLastOfRow {ε : α₁ → ZMod 2} {k : ℕ} {Q : List (List α₁)}
    (hQ : Q.IsSuperTableauRows ε) (hk : (Q.getD (k + 1) []).length < (Q.getD k []).length)
    {a : α₁} (ha : (Q.getD k []).getLast? = some a) :
    appendToRow a k (dropLastOfRow k Q) = Q := by
  induction Q generalizing k with
  | nil => simp at ha
  | cons row Q ih =>
    cases k with
    | zero =>
      obtain ⟨ys, hrow⟩ := getLast?_eq_some_iff.mp (by simpa using ha)
      rw [hrow] at hQ hk ⊢
      by_cases hd : ys = []
      · subst hd; obtain rfl := eq_nil_of_dropLast_eq_nil hQ (by simpa using hk) (by simp)
        rw [dropLastOfRow_zero_cons]; simp
      · rw [dropLastOfRow_zero_cons]; simp [hd, appendToRow_zero_cons]
    | succ k =>
      rw [dropLastOfRow_succ_cons, appendToRow_succ_cons,
        ih hQ.tail (by simpa using hk) (by simpa using ha)]

private theorem getLast?_getD_superRSKRows_snd_even {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    (ws : List (α₁ × α₂)) (a : α₁) (b : α₂)
    (h : IsSignedTwoRowed ε₁ ε₂ (ws ++ [(a, b)])) (heven : ε₁ a = 0) :
    ((superRSKRows ε₂ (ws ++ [(a, b)])).2.getD
        (superRowInsertIndex ε₂ b (superRSKRows ε₂ ws).1) []).getLast? = some a ∧
      ∀ i < superRowInsertIndex ε₂ b (superRSKRows ε₂ ws).1,
        ((superRSKRows ε₂ (ws ++ [(a, b)])).2.getD i []).getLast? ≠ some a := by
  have hk := superRowInsertIndex_le_length_snd ε₂ ws b
  simp only [superRSKRows_append_singleton, getD_appendToRow _ hk, ite_true]
  refine ⟨by simp, fun i hi hlast ↦ ?_⟩
  simp only [hi.ne, ite_false] at hlast
  obtain ⟨ys, hys⟩ := getLast?_eq_some_iff.mp hlast
  have hcol := col_lt_of_getElem?_getD_superRSKRows_snd ws a b h heven (i := i) (j := ys.length)
    (by rw [hys]; simp)
  have hT := isSuperTableauRows_superRSKRows_fst ε₂ ws
  obtain ⟨m, hm⟩ : ∃ m, superRowInsertIndex ε₂ b (superRSKRows ε₂ ws).1 = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Nat.zero_le _ |>.trans_lt hi)).symm⟩
  have hlen := length_getD_succ_lt_of_superRowInsertIndex_eq_succ hT hm
  have hanti : Antitone fun n ↦ ((superRSKRows ε₂ ws).1.getD n []).length :=
    antitone_nat_of_succ_le hT.length_getD_succ_le
  have hanti_i := hanti (show i ≤ m by omega)
  dsimp only at hanti_i
  rw [length_getD_superRSKRows_eq ε₂ ws i, hys] at hanti_i
  simp only [length_append, length_singleton] at hanti_i
  rw [← hm] at hlen; omega

private theorem getLast?_getD_superRSKRows_snd_odd {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    (ws : List (α₁ × α₂)) (a : α₁) (b : α₂)
    (h : IsSignedTwoRowed ε₁ ε₂ (ws ++ [(a, b)])) (hodd : ε₁ a = 1) :
    ((superRSKRows ε₂ (ws ++ [(a, b)])).2.getD
        (superRowInsertIndex ε₂ b (superRSKRows ε₂ ws).1) []).getLast? = some a ∧
      ∀ i, superRowInsertIndex ε₂ b (superRSKRows ε₂ ws).1 < i →
        a ∉ (superRSKRows ε₂ (ws ++ [(a, b)])).2.getD i [] := by
  have hk := superRowInsertIndex_le_length_snd ε₂ ws b
  simp only [superRSKRows_append_singleton, getD_appendToRow _ hk, ite_true]
  refine ⟨by simp, fun i hi hmem ↦ ?_⟩
  simp only [hi.ne', ite_false] at hmem
  have hrow := row_lt_of_mem_getD_superRSKRows_snd ws a b h hodd hmem; omega

private theorem reverseRSK_correct_aux {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {T : List (List α₂)} {Q : List (List α₁)} (hT : T.IsSuperTableauRows ε₂)
    (hQ : Q.IsSuperTableauRows ε₁)
    (hshape : ∀ i, (T.getD i []).length = (Q.getD i []).length) :
    IsSignedTwoRowed ε₁ ε₂ (reverseSuperRSKRows ε₁ ε₂ (T, Q)) ∧
      superRSKRows ε₂ (reverseSuperRSKRows ε₁ ε₂ (T, Q)) = (T, Q) := by
  obtain ⟨n, hn⟩ : ∃ n, Q.flatten.length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing T Q with
  | _ n ih =>
    by_cases hQnil : Q = []
    · subst hQnil
      obtain rfl : T = [] := by
        cases T with
        | nil => rfl
        | cons row _ =>
          have := hshape 0
          simp only [getD_cons_zero, getD_nil, length_nil, length_eq_zero_iff] at this
          exact absurd this (isSuperTableauRows_cons.mp hT).1
      simp
    obtain ⟨a, harg, hmax, hlast, hcornerQ, heven_min, hodd_max⟩ := reverseStepRow_spec hQ hQnil
    set k := reverseStepRow ε₁ Q
    have hcornerT : (T.getD (k + 1) []).length < (T.getD k []).length := by rwa [hshape, hshape]
    obtain ⟨b, hb, hins, hidx⟩ := superRowInsert_superRevRowInsert ε₂ hT hcornerT
    have hstep : reverseStepRows ε₁ ε₂ (T, Q) =
        some ((a, b), ((superRevRowInsert ε₂ k T).1, dropLastOfRow k Q)) := by
      rw [reverseStepRows_def, harg]
      change (match (superRevRowInsert ε₂ k T).2 with | none => none | some b => _) = _
      rw [hb]; dsimp only
      split_ifs with hc
      · rfl
      · exact absurd hlast hc
    have hQeq : appendToRow a k (dropLastOfRow k Q) = Q :=
      appendToRow_dropLastOfRow hQ hcornerQ hlast
    have hperm := flatten_appendToRow_perm a k (dropLastOfRow k Q)
    rw [hQeq] at hperm
    have hlen' : (dropLastOfRow k Q).flatten.length < n := by
      rw [← hn, hperm.length_eq, length_append, length_singleton]; omega
    obtain ⟨hws, hrsk⟩ := ih _ hlen' (isSuperTableauRows_superRevRowInsert ε₂ hT hcornerT)
      (isSuperTableauRows_dropLastOfRow hQ hcornerQ)
      (length_getD_superRevRowInsert_fst hT hshape hcornerQ) rfl
    rw [reverseSuperRSKRows_of_reverseStepRows_eq_some hstep]
    refine ⟨?_, ?_⟩
    · rw [isSignedTwoRowed_def, pairwise_append]
      refine ⟨hws, pairwise_singleton _ _, fun p hp q hq ↦ ?_⟩
      obtain rfl := mem_singleton.mp hq
      rcases (reverseSuperRSKRows ε₁ ε₂
          ((superRevRowInsert ε₂ k T).1, dropLastOfRow k Q)).eq_nil_or_concat' with
        hnil | ⟨vs, v, hvs⟩
      · rw [hnil] at hp; simp at hp
      rw [hvs] at hp hws hrsk
      rw [isSignedTwoRowed_def, pairwise_append] at hws
      have hpv : signedProdRowRel ε₁ ε₂ p v ∨ p = v :=
        (mem_append.mp hp).elim (fun hp' ↦ Or.inl (hws.2.2 p hp' v mem_cons_self))
          (fun hp' ↦ Or.inr (mem_singleton.mp hp'))
      have hv_rel : signedProdRowRel ε₁ ε₂ v (a, b) := by
        obtain ⟨a', b'⟩ := v
        have ha'_mem : a' ∈ (dropLastOfRow k Q).flatten := by
          have := (flatten_superRSKRows_snd_perm ε₂ (vs ++ [(a', b')])).symm.subset
            (by simp : a' ∈ ((vs ++ [(a', b')]).map Prod.fst))
          rwa [hrsk] at this
        have ha'_le : a' ≤ a := hmax a' (hperm.symm.subset (mem_append_left [a] ha'_mem))
        rcases ha'_le.lt_or_eq with hlt | rfl
        · exact Or.inl (Or.inl hlt)
        · set k' := superRowInsertIndex ε₂ b' (superRSKRows ε₂ vs).1
          have hT'vs : (superRevRowInsert ε₂ k T).1 =
              superRowInsert ε₂ b' (superRSKRows ε₂ vs).1 := by
            have := congrArg Prod.fst hrsk
            simpa [superRSKRows_append_singleton] using this.symm
          have hQ'last : ((dropLastOfRow k Q).getD k' []).getLast? = some a' := by
            have := congrArg Prod.snd hrsk
            rw [superRSKRows_append_singleton] at this
            dsimp only at this
            rw [← this, getD_appendToRow _ (superRowInsertIndex_le_length_snd ε₂ vs b')]
            simp [k']
          have hz : (Q.getD k []).length = 1 → ∀ j, k < j → (Q.getD j []).length = 0 :=
            fun h j hj ↦ by
              rw [← hshape]
              exact hT.length_getD_eq_zero_of_le (k := k + 1) (by rw [hshape]; omega) hj
          rcases zmod2_cases (ε₁ a') with heven | hodd
          · have hk_le : k ≤ k' := by
              by_contra hlt
              have hk'lt : k' < k := not_le.mp hlt
              have hgetD := getD_dropLastOfRow (Nat.zero_lt_of_lt hcornerQ) hz k'
              rw [hgetD] at hQ'last
              split_ifs at hQ'last with heq
              · exact absurd heq hk'lt.ne
              · exact heven_min heven k' hk'lt hQ'last
            have hrel_b : superRowRel ε₂ b' b := by
              refine (superRowInsertIndex_le_iff ε₂
                (isSuperTableauRows_superRSKRows_fst ε₂ vs).isSuperRow b' b).mp ?_
              rwa [← hT'vs, hidx]
            rcases hrel_b with hlt | ⟨rfl, hb'0⟩
            · exact Or.inl (Or.inr ⟨rfl, Or.inl ⟨heven, hlt⟩⟩)
            · exact Or.inr ⟨rfl, by simp [signedProdParity_eq, heven, hb'0]⟩
          · have hk'_lt : k' < k := by
              by_contra hge
              rcases (not_lt.mp hge).lt_or_eq with hgt | heqk
              · have hgetD := getD_dropLastOfRow (Nat.zero_lt_of_lt hcornerQ) hz k'
                rw [hgetD] at hQ'last
                split_ifs at hQ'last with heq
                · exact absurd heq hgt.ne'
                · exact hodd_max hodd k' hgt (mem_of_getLast? hQ'last)
              · rw [← heqk] at hQ'last
                have hk_lt_len : k < Q.length := by
                  by_contra hnot
                  rw [getD_eq_default Q [] (not_lt.mp hnot)] at hlast; simp at hlast
                have hk_le_drop : k ≤ (dropLastOfRow k Q).length := by
                  by_contra hgt
                  rw [getD_eq_default (dropLastOfRow k Q) [] (by omega)] at hQ'last
                  simp at hQ'last
                have hrow_k : Q.getD k [] = (dropLastOfRow k Q).getD k [] ++ [a'] := by
                  have := congrArg (fun r ↦ r.getD k []) hQeq
                  rw [← this, getD_appendToRow a' hk_le_drop]; simp
                obtain ⟨ys', hys'⟩ := getLast?_eq_some_iff.mp hQ'last
                have hrow_eq : Q[k] = ys' ++ [a', a'] := by
                  rw [← getD_eq_getElem Q [] hk_lt_len, hrow_k, hys', append_assoc]; rfl
                have hpair := hQ.isSuperRow _ (getElem_mem hk_lt_len)
                rw [isSuperRow_def, hrow_eq, pairwise_append] at hpair
                have ha'_rel := (pairwise_cons.mp hpair.2.1).1 a' mem_cons_self
                rw [superRowRel_refl_iff, hodd] at ha'_rel
                exact absurd ha'_rel (by decide)
            have hrel_b : superColRel ε₂ b b' := by
              refine (superRowInsertIndex_lt_iff ε₂
                (isSuperTableauRows_superRSKRows_fst ε₂ vs).isSuperRow b' b).mp ?_
              rwa [← hT'vs, hidx]
            rcases hrel_b with hlt | ⟨rfl, hb1⟩
            · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨zmod2_ne_zero_iff.mpr hodd, hlt⟩⟩)
            · exact Or.inr ⟨rfl, by rw [signedProdParity_eq, hodd, hb1]; decide⟩
      exact hpv.elim (fun h ↦ h.trans hv_rel) (· ▸ hv_rel)
    · rw [superRSKRows_append_singleton, hrsk]
      simp only [hidx, hins, hQeq]

/-- **Correctness of the reverse super-RSK algorithm**: on any pair `(T, Q)` of valid same-shape
super tableaux, `reverseSuperRSKRows ε₁ ε₂ (T, Q)` outputs a valid signed two-rowed array. -/
theorem reverseRSKalgo_correctness {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {T : List (List α₂)} {Q : List (List α₁)} (hT : T.IsSuperTableauRows ε₂)
    (hQ : Q.IsSuperTableauRows ε₁)
    (hshape : ∀ i, (T.getD i []).length = (Q.getD i []).length) :
    IsSignedTwoRowed ε₁ ε₂ (reverseSuperRSKRows ε₁ ε₂ (T, Q)) :=
  (reverseRSK_correct_aux hT hQ hshape).1

/-- Applying forward super-RSK after reverse super-RSK recovers `(T, Q)`. -/
theorem superRSKRows_reverseSuperRSKRows {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {T : List (List α₂)} {Q : List (List α₁)} (hT : T.IsSuperTableauRows ε₂)
    (hQ : Q.IsSuperTableauRows ε₁)
    (hshape : ∀ i, (T.getD i []).length = (Q.getD i []).length) :
    superRSKRows ε₂ (reverseSuperRSKRows ε₁ ε₂ (T, Q)) = (T, Q) :=
  (reverseRSK_correct_aux hT hQ hshape).2

private theorem reverseStepRows_superRSKRows_append_singleton {ε₁ : α₁ → ZMod 2}
    {ε₂ : α₂ → ZMod 2} {ws : List (α₁ × α₂)} {a : α₁} {b : α₂}
    (hw : IsSignedTwoRowed ε₁ ε₂ (ws ++ [(a, b)])) :
    reverseStepRows ε₁ ε₂ (superRSKRows ε₂ (ws ++ [(a, b)])) =
      some ((a, b), superRSKRows ε₂ ws) := by
  have hws : IsSignedTwoRowed ε₁ ε₂ ws := hw.sublist (sublist_append_left _ _)
  have hT := isSuperTableauRows_superRSKRows_fst ε₂ ws
  have hQ := rskAlgo_correctness hws
  have hQ' := rskAlgo_correctness hw
  have hQ'nil : (superRSKRows ε₂ (ws ++ [(a, b)])).2 ≠ [] := by
    rw [superRSKRows_append_singleton, ← length_pos_iff_ne_nil,
      length_appendToRow _ (superRowInsertIndex_le_length_snd ε₂ ws b)]
    omega
  obtain ⟨a', harg, hmax', hlast, -⟩ := reverseStepRow_spec hQ' hQ'nil
  have ha'_eq : a' = a := by
    have ha_mem : a ∈ (superRSKRows ε₂ (ws ++ [(a, b)])).2.flatten :=
      (flatten_superRSKRows_snd_perm ε₂ (ws ++ [(a, b)])).symm.subset (by simp)
    exact le_antisymm (le_of_mem_flatten_superRSKRows_snd_append hw (argmax_mem harg))
      (hmax' a ha_mem)
  rw [ha'_eq] at harg hlast
  set k := superRowInsertIndex ε₂ b (superRSKRows ε₂ ws).1
  have hk_eq : reverseStepRow ε₁ (superRSKRows ε₂ (ws ++ [(a, b)])).2 = k := by
    rw [reverseStepRow_def, harg]; dsimp only
    have hk_len : k < (superRSKRows ε₂ (ws ++ [(a, b)])).2.length := by
      rw [superRSKRows_append_singleton,
        length_appendToRow _ (superRowInsertIndex_le_length_snd ε₂ ws b)]
      exact lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)
    rcases zmod2_cases (ε₁ a) with heven | hodd
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h]
      obtain ⟨hlast_k, hmin_k⟩ := getLast?_getD_superRSKRows_snd_even ws a b hw heven
      refine (findIdx_eq hk_len).mpr ⟨decide_eq_true ?_, fun j hj ↦ ?_⟩
      · rwa [← getD_eq_getElem _ [] hk_len]
      · rw [← getD_eq_getElem _ [] (hj.trans hk_len)]; exact decide_eq_false (hmin_k j hj)
    · have hne : ε₁ a ≠ 0 := zmod2_ne_zero_iff.mpr hodd
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      obtain ⟨hlast_k, hmax_k⟩ := getLast?_getD_superRSKRows_snd_odd ws a b hw hodd
      refine lastIdx_eq hk_len (decide_eq_true ?_) (fun j hkj hj ↦ ?_)
      · rwa [← getD_eq_getElem _ [] hk_len]
      · rw [← getD_eq_getElem _ [] hj]
        exact decide_eq_false fun hbad ↦ hmax_k j hkj (mem_of_getLast? hbad)
  have hrev_T : superRevRowInsert ε₂ k (superRSKRows ε₂ (ws ++ [(a, b)])).1 =
      ((superRSKRows ε₂ ws).1, some b) := by
    rw [superRSKRows_append_singleton]
    exact superRevRowInsert_superRowInsert ε₂ b hT.nil_notMem hT.isSuperRow
  have hdrop_Q : dropLastOfRow k (superRSKRows ε₂ (ws ++ [(a, b)])).2 =
      (superRSKRows ε₂ ws).2 := by
    rw [superRSKRows_append_singleton]
    exact dropLastOfRow_appendToRow a hQ.nil_notMem (superRowInsertIndex_le_length_snd ε₂ ws b)
  rw [reverseStepRows_def, harg]; dsimp only
  rw [hk_eq, hrev_T, hdrop_Q]
  split_ifs with hcond
  · rfl
  · exact absurd (by rw [← hk_eq]; exact hlast) hcond

/-- **Reverse super-RSK undoes forward super-RSK** on every signed two-rowed array. -/
theorem reverseSuperRSKRows_superRSKRows {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w : List (α₁ × α₂)} (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    reverseSuperRSKRows ε₁ ε₂ (superRSKRows ε₂ w) = w := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton ws ab ih =>
    obtain ⟨a, b⟩ := ab
    have hws : IsSignedTwoRowed ε₁ ε₂ ws := hw.sublist (sublist_append_left _ _)
    rw [reverseSuperRSKRows_of_reverseStepRows_eq_some
      (reverseStepRows_superRSKRows_append_singleton hw), ih hws]

/-- Forward super-RSK is injective on signed two-rowed arrays. -/
theorem superRSKRows_injOn (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) :
    Set.InjOn (superRSKRows (α₁ := α₁) ε₂) { w : List (α₁ × α₂) | IsSignedTwoRowed ε₁ ε₂ w } := by
  intro u hu v hv h
  calc
    u = reverseSuperRSKRows ε₁ ε₂ (superRSKRows ε₂ u) :=
      (reverseSuperRSKRows_superRSKRows hu).symm
    _ = reverseSuperRSKRows ε₁ ε₂ (superRSKRows ε₂ v) := by rw [h]
    _ = v := reverseSuperRSKRows_superRSKRows hv

/-- Image characterization of `superRSKRows` on signed two-rowed arrays. -/
theorem exists_superRSKRows_eq_iff (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    {p : List (List α₂) × List (List α₁)} :
    (∃ w : List (α₁ × α₂), IsSignedTwoRowed ε₁ ε₂ w ∧ superRSKRows ε₂ w = p) ↔
      p.1.IsSuperTableauRows ε₂ ∧ p.2.IsSuperTableauRows ε₁ ∧
        ∀ i, (p.1.getD i []).length = (p.2.getD i []).length := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨isSuperTableauRows_superRSKRows_fst ε₂ w, rskAlgo_correctness hw,
      length_getD_superRSKRows_eq ε₂ w⟩
  · rintro ⟨hT, hQ, hshape⟩
    exact ⟨reverseSuperRSKRows ε₁ ε₂ p, reverseRSKalgo_correctness hT hQ hshape,
      superRSKRows_reverseSuperRSKRows hT hQ hshape⟩

end ReverseSuperRSK

/-! ### Super-RSK Correspondence, Specializations, and Symmetry -/

section SuperRSKCorrespondence

variable {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]

/-- **Super-RSK correspondence**: explicit computable bijection between signed two-rowed arrays
on `(α₁, ε₁)` and `(α₂, ε₂)` and pairs of same-shape super tableaux `(T, Q)`. -/
def superRSKEquiv (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) :
    { w : List (α₁ × α₂) // IsSignedTwoRowed ε₁ ε₂ w } ≃
      Σ μ : YoungDiagram, SuperTableau ε₂ μ × SuperTableau ε₁ μ where
  toFun w := ⟨superRSKShape ε₂ w.1, superRSK_T ε₂ w.1, superRSK_Q ε₁ ε₂ w.1 w.2⟩
  invFun p :=
    ⟨reverseSuperRSKRows ε₁ ε₂ (p.2.1.toRows, p.2.2.toRows),
      reverseRSKalgo_correctness p.2.1.isSuperTableauRows_toRows
        p.2.2.isSuperTableauRows_toRows
        (fun i ↦ by rw [length_getD_toRows, length_getD_toRows])⟩
  left_inv w := Subtype.ext <| by
    simp only [toRows_superRSK_T, toRows_superRSK_Q]
    exact reverseSuperRSKRows_superRSKRows w.2
  right_inv p := by
    rcases p with ⟨μ, T, Q⟩
    dsimp only
    have hback : superRSKRows ε₂ (reverseSuperRSKRows ε₁ ε₂ (T.toRows, Q.toRows)) =
        (T.toRows, Q.toRows) :=
      superRSKRows_reverseSuperRSKRows T.isSuperTableauRows_toRows Q.isSuperTableauRows_toRows
        (fun i ↦ by rw [length_getD_toRows, length_getD_toRows])
    have hμ : superRSKShape ε₂ (reverseSuperRSKRows ε₁ ε₂ (T.toRows, Q.toRows)) = μ := by
      apply YoungDiagram.rowLen_injective; ext i
      rw [rowLen_superRSKShape, hback, length_getD_toRows]
    exact Sigma.ext hμ (superTableau_pair_heq hμ
      (by rw [toRows_superRSK_T, hback]) (by rw [toRows_superRSK_Q, hback]))

@[simp]
theorem superRSKEquiv_apply (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (w : { w : List (α₁ × α₂) // IsSignedTwoRowed ε₁ ε₂ w }) :
    superRSKEquiv ε₁ ε₂ w = ⟨superRSKShape ε₂ w.1, superRSK_T ε₂ w.1, superRSK_Q ε₁ ε₂ w.1 w.2⟩ :=
  (rfl)

@[simp]
theorem superRSKEquiv_symm_apply_coe (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (p : Σ μ : YoungDiagram, SuperTableau ε₂ μ × SuperTableau ε₁ μ) :
    ((superRSKEquiv ε₁ ε₂).symm p : List (α₁ × α₂)) =
      reverseSuperRSKRows ε₁ ε₂ (p.2.1.toRows, p.2.2.toRows) :=
  (rfl)

/-- **Theorem (Super-RSK correspondence)**: the map `w ↦ (T(w), Q(w))` is a bijection from
signed two-rowed arrays to pairs of same-shape super tableaux whose contents are the second and
first rows of `w`, respectively. -/
theorem superRSK_correspondence (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) :
    Function.Bijective (fun w : { w : List (α₁ × α₂) // IsSignedTwoRowed ε₁ ε₂ w } ↦
      (⟨superRSKShape ε₂ w.1, superRSK_T ε₂ w.1, superRSK_Q ε₁ ε₂ w.1 w.2⟩ :
        Σ μ : YoungDiagram, SuperTableau ε₂ μ × SuperTableau ε₁ μ)) ∧
      ∀ (w : List (α₁ × α₂)) (hw : IsSignedTwoRowed ε₁ ε₂ w),
        (superRSK_T ε₂ w).content = (w.map Prod.snd : Multiset α₂) ∧
          (superRSK_Q ε₁ ε₂ w hw).content = (w.map Prod.fst : Multiset α₁) :=
  ⟨(superRSKEquiv ε₁ ε₂).bijective,
    fun w hw ↦ ⟨content_superRSK_T ε₂ w, content_superRSK_Q ε₁ ε₂ w hw⟩⟩

end SuperRSKCorrespondence

/-! ### Classical RSK and Berele--Remmel Specializations -/

/-- On purely even alphabets (`ε₁ ≡ 0, ε₂ ≡ 0`), `superRSKRows` reduces to
`TauCeti.robinsonSchenstedKnuth`. -/
@[simp]
theorem superRSKRows_zero {α₁ α₂ : Type*} [LinearOrder α₂] (w : List (α₁ × α₂)) :
    superRSKRows (fun _ ↦ (0 : ZMod 2)) w = robinsonSchenstedKnuth w := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w xy ih =>
    simp [superRSKRows_append_singleton, robinsonSchenstedKnuth_append_singleton, ih]

section SpecializationsAndSymmetry

variable {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]

/-- On purely even alphabets (`ε₁ ≡ 0, ε₂ ≡ 0`), `IsSignedTwoRowed` reduces to the classical
lexicographic two-rowed array condition `(w.map toLex).SortedLE`. -/
theorem isSignedTwoRowed_zero_iff (w : List (α₁ × α₂)) :
    IsSignedTwoRowed (fun _ : α₁ ↦ (0 : ZMod 2)) (fun _ : α₂ ↦ (0 : ZMod 2)) w ↔
      (w.map toLex).SortedLE := by
  rw [isSignedTwoRowed_def, sortedLE_iff_pairwise, pairwise_map]
  have hrel (p q : α₁ × α₂) :
      signedProdRowRel (fun _ ↦ (0 : ZMod 2)) (fun _ ↦ (0 : ZMod 2)) p q ↔
        toLex p ≤ toLex q := by
    rw [signedProdRowRel_def, signedProdLT_def, Prod.Lex.toLex_le_toLex]
    simp only [signedProdParity_eq, zero_add, ne_eq, not_true_eq_false, false_and, or_false,
      true_and]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | ⟨rfl, _⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2.le⟩
      · exact Or.inr ⟨rfl, le_rfl⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · rcases h2.lt_or_eq with hlt | h2eq
        · exact Or.inl (Or.inr ⟨h1, hlt⟩)
        · exact Or.inr ⟨Prod.ext h1 h2eq, trivial⟩
  exact ⟨fun h ↦ h.imp fun {p q} hpq ↦ (hrel p q).mp hpq,
    fun h ↦ h.imp fun {p q} hpq ↦ (hrel p q).mpr hpq⟩

/-- On purely even alphabets (`ε₁ ≡ 0, ε₂ ≡ 0`), `superRSKEquiv` agrees row-by-row with
`TauCeti.robinsonSchenstedKnuthEquiv`. -/
theorem superRSKEquiv_zero_toRows {w : List (α₁ × α₂)}
    (hw : IsSignedTwoRowed (fun _ : α₁ ↦ (0 : ZMod 2)) (fun _ : α₂ ↦ (0 : ZMod 2)) w) :
    ((superRSKEquiv (fun _ : α₁ ↦ (0 : ZMod 2)) (fun _ : α₂ ↦ (0 : ZMod 2)) ⟨w, hw⟩).2.1.toRows,
      (superRSKEquiv (fun _ : α₁ ↦ (0 : ZMod 2)) (fun _ : α₂ ↦ (0 : ZMod 2))
        ⟨w, hw⟩).2.2.toRows) =
      (robinsonSchenstedKnuthEquiv ⟨w, (isSignedTwoRowed_zero_iff w).mp hw⟩ :
        List (List α₂) × List (List α₁)) := by
  rw [superRSKEquiv_apply]; dsimp only
  rw [toRows_superRSK_T, toRows_superRSK_Q, Prod.mk.eta, superRSKRows_zero,
    robinsonSchenstedKnuthEquiv_apply_coe]

/-- On `ℕ × ℕ` with `ε₁ ≡ 0, ε₂ ≡ 0`, `superRSKEquiv` identifies classical two-rowed arrays with
pairs of same-shape `SemistandardYoungTableau`s. -/
def classicalRSKDiagramEquiv :
    { w : List (ℕ × ℕ) // (w.map toLex).SortedLE } ≃
      Σ μ : YoungDiagram, SemistandardYoungTableau μ × SemistandardYoungTableau μ :=
  (Equiv.subtypeEquivRight (fun w ↦ (isSignedTwoRowed_zero_iff w).symm)).trans
    ((superRSKEquiv (fun _ : ℕ ↦ (0 : ZMod 2)) (fun _ : ℕ ↦ (0 : ZMod 2))).trans
      (Equiv.sigmaCongrRight fun μ ↦
        Equiv.prodCongr (SuperTableau.equivSemistandardYoungTableau μ)
          (SuperTableau.equivSemistandardYoungTableau μ)))

@[simp]
theorem classicalRSKDiagramEquiv_apply_fst (w : { w : List (ℕ × ℕ) // (w.map toLex).SortedLE }) :
    (classicalRSKDiagramEquiv w).1 = superRSKShape (fun _ : ℕ ↦ (0 : ZMod 2)) w.1 :=
  (rfl)

/-- In the `(m | n)`-hook grading `hookParity m n`, every even letter (`ε = 0`) is strictly
smaller than every odd letter (`ε = 1`), matching the Berele--Remmel convention. -/
theorem hookParity_lt_of_zero_one (m n : ℕ) {x y : Fin (m + n)}
    (hx : hookParity m n x = 0) (hy : hookParity m n y = 1) : x < y := by
  simp only [hookParity_apply] at hx hy
  have hx' : x.val < m := by
    split_ifs at hx with h
    · exact h
    · exact absurd hx (by decide)
  have hy' : ¬ y.val < m := by
    split_ifs at hy with h
    · exact absurd hy (by decide)
    · exact h
  exact Fin.lt_def.mpr (by omega)

/-- **Berele--Remmel super-RSK specialization**: when `Σ = (Fin (m₁ + n₁), hookParity m₁ n₁)` and
`Σ' = (Fin (m₂ + n₂), hookParity m₂ n₂)`, `superRSKEquiv` restricts via
`SuperTableau.equivSuperYoungTableau` to a bijection onto pairs of same-shape
`(m | n)`-super-semistandard Young tableaux. -/
def bereleRemmelRSKEquiv (m₁ n₁ m₂ n₂ : ℕ) :
    { w : List (Fin (m₁ + n₁) × Fin (m₂ + n₂)) //
        IsSignedTwoRowed (hookParity m₁ n₁) (hookParity m₂ n₂) w } ≃
      Σ μ : YoungDiagram, SuperYoungTableau m₂ n₂ μ × SuperYoungTableau m₁ n₁ μ :=
  (superRSKEquiv (hookParity m₁ n₁) (hookParity m₂ n₂)).trans
    (Equiv.sigmaCongrRight fun μ ↦
      Equiv.prodCongr (SuperTableau.equivSuperYoungTableau m₂ n₂ μ)
        (SuperTableau.equivSuperYoungTableau m₁ n₁ μ))

@[simp]
theorem bereleRemmelRSKEquiv_apply_fst (m₁ n₁ m₂ n₂ : ℕ)
    (w : { w : List (Fin (m₁ + n₁) × Fin (m₂ + n₂)) //
      IsSignedTwoRowed (hookParity m₁ n₁) (hookParity m₂ n₂) w }) :
    (bereleRemmelRSKEquiv m₁ n₁ m₂ n₂ w).1 = superRSKShape (hookParity m₂ n₂) w.1 :=
  (rfl)

/-- Every shape arising under `bereleRemmelRSKEquiv` satisfies both the `(m₂ | n₂)`-hook and the
`(m₁ | n₁)`-hook partition conditions. -/
theorem isHookPartition_of_bereleRemmelRSKEquiv (m₁ n₁ m₂ n₂ : ℕ)
    (w : { w : List (Fin (m₁ + n₁) × Fin (m₂ + n₂)) //
      IsSignedTwoRowed (hookParity m₁ n₁) (hookParity m₂ n₂) w }) :
    (bereleRemmelRSKEquiv m₁ n₁ m₂ n₂ w).1.IsHookPartition m₂ n₂ ∧
      (bereleRemmelRSKEquiv m₁ n₁ m₂ n₂ w).1.IsHookPartition m₁ n₁ :=
  ⟨(bereleRemmelRSKEquiv m₁ n₁ m₂ n₂ w).2.1.isHookPartition,
    (bereleRemmelRSKEquiv m₁ n₁ m₂ n₂ w).2.2.isHookPartition⟩

/-- Symmetry property of `w` with respect to the super-RSK correspondence:
`RSK(w^inv) = (Q(w), T(w))`. -/
def HasRSKSymmetry (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) : Prop :=
  superRSKRows ε₁ (signedTwoRowInv ε₂ w) = ((superRSKRows ε₂ w).2, (superRSKRows ε₂ w).1)

@[simp]
theorem hasRSKSymmetry_iff (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    HasRSKSymmetry ε₁ ε₂ w ↔
      superRSKRows ε₁ (signedTwoRowInv ε₂ w) = ((superRSKRows ε₂ w).2, (superRSKRows ε₂ w).1) :=
  Iff.rfl

end SpecializationsAndSymmetry

/-! ### Worked Examples from the Paper -/

section WorkedExamples

/-- Signature on `[6]` (`Fin 6`, where `i : Fin 6` represents `i.val + 1`) with even subset
`{1, 3, 4}` (indices `0, 2, 3`) and odd subset `{2, 5, 6}` (indices `1, 4, 5`). -/
def ex1Eps (x : Fin 6) : ZMod 2 := if x = 0 ∨ x = 2 ∨ x = 3 then 0 else 1

/-- The `2 × 16` signed two-rowed array of the first worked example
(`Fin 6` representing `[6]`). -/
def ex1W : List (Fin 6 × Fin 6) :=
  [(0, 1), (1, 3), (1, 1), (1, 0), (2, 3), (2, 4), (2, 5), (3, 2),
   (3, 4), (3, 5), (4, 3), (4, 2), (4, 0), (5, 4), (5, 3), (5, 0)]
/-- Explicit unfolding of `ex1W`. -/
theorem ex1W_def : ex1W = [(0, 1), (1, 3), (1, 1), (1, 0), (2, 3), (2, 4), (2, 5), (3, 2),
    (3, 4), (3, 5), (4, 3), (4, 2), (4, 0), (5, 4), (5, 3), (5, 0)] := by
  unfold ex1W; rfl

/-- Expected insertion tableau `T(w)` of the first worked example. -/
def ex1T : List (List (Fin 6)) :=
  [[0, 0, 0, 3, 3], [1, 2, 2, 4], [1, 3, 3], [4, 5], [4, 5]]

/-- Expected recording tableau `Q(w)` of the first worked example. -/
def ex1Q : List (List (Fin 6)) :=
  [[0, 1, 2, 2, 2], [1, 3, 3, 3], [1, 4, 5], [4, 5], [4, 5]]

/-- Expected inverse signed two-rowed array `w^inv` of the first worked example. -/
def ex1WInv : List (Fin 6 × Fin 6) :=
  [(0, 1), (0, 4), (0, 5), (1, 1), (1, 0), (2, 3), (2, 4), (3, 1),
   (3, 2), (3, 4), (3, 5), (4, 5), (4, 3), (4, 2), (5, 3), (5, 2)]

theorem ex1_isSignedTwoRowed : IsSignedTwoRowed ex1Eps ex1Eps ex1W := by decide

theorem ex1_superRSKRows : superRSKRows ex1Eps ex1W = (ex1T, ex1Q) := by
  rw [superRSKRows_def]; simp only [appendToRow_eq_modify]; decide

theorem ex1_reverseSuperRSKRows : reverseSuperRSKRows ex1Eps ex1Eps (ex1T, ex1Q) = ex1W := by
  rw [← ex1_superRSKRows]; exact reverseSuperRSKRows_superRSKRows ex1_isSignedTwoRowed

theorem ex1_signedTwoRowInv : signedTwoRowInv ex1Eps ex1W = ex1WInv := by
  refine eq_of_isSignedTwoRowed_of_perm
    ((signedTwoRowInv_perm ex1Eps ex1W).trans (List.isPerm_iff.mp (by decide)))
    (isSignedTwoRowed_signedTwoRowInv ex1_isSignedTwoRowed) (by decide)

theorem ex1_symmetry : HasRSKSymmetry ex1Eps ex1Eps ex1W := by
  rw [hasRSKSymmetry_iff, ex1_signedTwoRowInv, ex1_superRSKRows, superRSKRows_def]
  simp only [appendToRow_eq_modify]; decide

theorem ex1_diagram_toRows :
    (superRSK_T ex1Eps ex1W).toRows = ex1T ∧
      (superRSK_Q ex1Eps ex1Eps ex1W ex1_isSignedTwoRowed).toRows = ex1Q ∧
      (superRSKShape ex1Eps ex1W).rowLens = [5, 4, 3, 2, 2] := by
  simp [ex1_superRSKRows, ex1T]

/-- First-row parity on `ℤ_{>0}` (embedded in `ℕ`) for the second worked example: even numbers are
even (`ε₁ x = 0`) and odd numbers are odd (`ε₁ x = 1`). -/
def ex2Eps₁ (x : ℕ) : ZMod 2 := (x : ZMod 2)

/-- Second-row parity on `ℤ_{>0}` (embedded in `ℕ`) for the second worked example:
even numbers are odd (`ε₂ y = 1`) and odd numbers are even (`ε₂ y = 0`). -/
def ex2Eps₂ (y : ℕ) : ZMod 2 := ((y + 1 : ℕ) : ZMod 2)

/-- The `2 × 8` signed two-rowed array of the second worked example. -/
def ex2W : List (ℕ × ℕ) :=
  [(1, 3), (1, 2), (2, 1), (2, 2), (3, 4), (3, 3), (4, 1), (4, 2)]
/-- Explicit unfolding of `ex2W`. -/
theorem ex2W_def : ex2W = [(1, 3), (1, 2), (2, 1), (2, 2), (3, 4), (3, 3), (4, 1), (4, 2)] := by
  unfold ex2W; rfl

/-- Expected insertion tableau `T(w)` of the second worked example. -/
def ex2T : List (List ℕ) := [[1, 1, 2], [2, 3], [2, 4], [3]]

/-- Expected recording tableau `Q(w)` of the second worked example. -/
def ex2Q : List (List ℕ) := [[1, 2, 3], [1, 3], [2, 4], [4]]

/-- Expected inverse signed two-rowed array `w^inv` of the second worked example. -/
def ex2WInv : List (ℕ × ℕ) :=
  [(1, 2), (1, 4), (2, 4), (2, 2), (2, 1), (3, 1), (3, 3), (4, 3)]

theorem ex2_isSignedTwoRowed : IsSignedTwoRowed ex2Eps₁ ex2Eps₂ ex2W := by decide

theorem ex2_superRSKRows : superRSKRows ex2Eps₂ ex2W = (ex2T, ex2Q) := by
  rw [superRSKRows_def]; simp only [appendToRow_eq_modify]; decide

theorem ex2_reverseSuperRSKRows : reverseSuperRSKRows ex2Eps₁ ex2Eps₂ (ex2T, ex2Q) = ex2W := by
  rw [← ex2_superRSKRows]; exact reverseSuperRSKRows_superRSKRows ex2_isSignedTwoRowed

theorem ex2_signedTwoRowInv : signedTwoRowInv ex2Eps₂ ex2W = ex2WInv := by
  refine eq_of_isSignedTwoRowed_of_perm
    ((signedTwoRowInv_perm ex2Eps₂ ex2W).trans (List.isPerm_iff.mp (by decide)))
    (isSignedTwoRowed_signedTwoRowInv ex2_isSignedTwoRowed) (by decide)

theorem ex2_symmetry : HasRSKSymmetry ex2Eps₁ ex2Eps₂ ex2W := by
  rw [hasRSKSymmetry_iff, ex2_signedTwoRowInv, ex2_superRSKRows, superRSKRows_def]
  simp only [appendToRow_eq_modify]; decide

theorem ex2_diagram_toRows :
    (superRSK_T ex2Eps₂ ex2W).toRows = ex2T ∧
      (superRSK_Q ex2Eps₁ ex2Eps₂ ex2W ex2_isSignedTwoRowed).toRows = ex2Q ∧
      (superRSKShape ex2Eps₂ ex2W).rowLens = [3, 2, 2, 1] := by
  simp [ex2_superRSKRows, ex2T]

/-- Diagram-level super tableau `t` for the paper's tableau example (shape `(3, 2, 2, 1)` over
`(ℕ, ex2Eps₁)`), realized as `superRSK_Q` of the second worked example. -/
def exTab : SuperTableau ex2Eps₁ (superRSKShape ex2Eps₂ ex2W) :=
  superRSK_Q ex2Eps₁ ex2Eps₂ ex2W ex2_isSignedTwoRowed

theorem exTab_toRows : exTab.toRows = ex2Q := by rw [exTab, toRows_superRSK_Q, ex2_superRSKRows]

theorem exTab_colReading : exTab.colReading = [4, 2, 1, 1, 4, 3, 2, 3] := by
  have hcol : (superRSKShape ex2Eps₂ ex2W).colLen 0 = 4 := by
    have h := exTab.length_toRows; rw [exTab_toRows] at h; exact h.symm.trans (by decide)
  have hrow : (superRSKShape ex2Eps₂ ex2W).rowLen 0 = 3 := by
    rw [rowLen_superRSKShape, ex2_superRSKRows]; decide
  have hrange : List.range 3 = [0, 1, 2] := rfl
  rw [SuperTableau.colReading_def, hrow, hrange]
  simp only [flatMap_cons, flatMap_nil, append_nil, SuperTableau.colWord_def, hcol, exTab,
    superRSK_Q_apply, ex2_superRSKRows]
  decide

theorem exTab_superRS_colReading :
    (superRS ex2Eps₁ [4, 2, 1, 1, 4, 3, 2, 3]).1 = ex2Q := by decide

end WorkedExamples

end Papers.arxiv_2206_15451
