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

public import PaperLib.Combinatorics.Young.SuperPlactic.Correspondence
public import PaperLib.Combinatorics.Young.SuperPlactic.SkewTableau
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# The Super Robinson--Schensted Correspondence and Super Plactic Monoid

Formalization of Sections 2.2--2.3 of Nohra Hage, "A super Robinson-Schensted-Knuth
correspondence with symmetry and the super Littlewood-Richardson rule" (`arXiv:2206.15451`),
built on the canonical carriers of `PaperLib.Combinatorics.Young.SuperPlactic`:

1. **Super Robinson--Schensted correspondence (Section 2.2)**:
   `emptyTableau`, `rightInsert` (`A:RightInsertion`), `rowBumping_iff` (`L:RowBumpingLemma`),
   `rsAlgo` (`A:RSalgo`), `revRightInsert` (`A:ReverseRightInsertion`), `reverseRSAlgo`
   (`A:ReverseRSCorrespodence`), and `rsCorrespondence` (`P:RSCorrespondence`).
2. **The super plactic monoid of type A (Section 2.3)**:
   `SuperKnuthStep` (`Eq:SuperKnuthRelations`), `SuperPlacticRel`, `SuperPlacticMonoid`,
   $\mathbb{Z}/2\mathbb{Z}$-grading `wordParityHom`/`wordParityAddHom`, Knuth invariance
   (`superRS_fst_eq_of_superPlacticRel`), `crossSectionProperty` (`P:CrossSectionProperty`),
   `superRS_fst_rowReading`, `tableauMul`/`tableauStar` and `tableauMonoidEquiv`, order-convex
   filter invariance (`superPlacticRel_filter_of_orderConvex`), `largestSmallest_invariance`
   (`L:SuperplacticLargestSmallest`), and worked examples `Ex:tableauExample`,
   `Ex:SkewtableauExample`, `Eq:SuperplacticEquivalent`.
-/

public section

namespace Papers.arxiv_2206_15451

open SuperPlactic TauCeti List

section LocalHelpers

private theorem superRowRel_iff_le_and_eq {α : Type*} [LinearOrder α]
    {ε : α → ZMod 2} {x y : α} : superRowRel ε x y ↔ x ≤ y ∧ (x = y → ε y = 0) := by
  rw [superRowRel_def]; exact ⟨fun h ↦ h.elim (fun hlt ↦ ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩)
      (fun ⟨rfl, hx⟩ ↦ ⟨le_rfl, fun _ ↦ hx⟩),
    fun ⟨hle, heq⟩ ↦ hle.lt_or_eq.elim Or.inl fun h ↦ by subst h; exact Or.inr ⟨rfl, heq rfl⟩⟩

private theorem superColRel_iff_le_and_eq {α : Type*} [LinearOrder α]
    {ε : α → ZMod 2} {x y : α} : superColRel ε x y ↔ x ≤ y ∧ (x = y → ε y = 1) := by
  rw [superColRel_def]; exact ⟨fun h ↦ h.elim (fun hlt ↦ ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩)
      (fun ⟨rfl, hx⟩ ↦ ⟨le_rfl, fun _ ↦ hx⟩),
    fun ⟨hle, heq⟩ ↦ hle.lt_or_eq.elim Or.inl fun h ↦ by subst h; exact Or.inr ⟨rfl, heq rfl⟩⟩

/-- Length of row `k` of `T.toRows` equals `μ.rowLen k`. -/
theorem length_getD_toRows {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ : YoungDiagram} (T : SuperTableau ε μ) (k : ℕ) :
    (T.toRows.getD k []).length = μ.rowLen k := by
  rw [← YoungDiagram.getD_rowLens, ← T.map_length_toRows, getD_eq_getElem?_getD,
    getD_eq_getElem?_getD, getElem?_map]
  cases T.toRows[k]? <;> simp

private theorem rowInsertIndex_eq {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ : YoungDiagram} (T : SuperTableau ε μ) (x : α) :
    T.rowInsertIndex x = superRowInsertIndex ε x T.toRows := rfl
private theorem rowInsertCell_fst {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ : YoungDiagram} (T : SuperTableau ε μ) (x : α) :
    (T.rowInsertCell x).1 = superRowInsertIndex ε x T.toRows := rfl
private theorem rowInsertCell_snd {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ : YoungDiagram} (T : SuperTableau ε μ) (x : α) :
    (T.rowInsertCell x).2 = (T.toRows.getD (superRowInsertIndex ε x T.toRows) []).length := by
  change μ.rowLen (T.rowInsertIndex x) = _; rw [← length_getD_toRows T, rowInsertIndex_eq]

private theorem superRS_fst_append {α : Type*} [LinearOrder α] (ε : α → ZMod 2)
    (u v : List α) :
    (superRS ε (u ++ v)).1 = v.foldl (fun r x ↦ superRowInsert ε x r) (superRS ε u).1 := by
  induction v using reverseRecOn with
  | nil => simp
  | append_singleton v x ih =>
    rw [← append_assoc, superRS_append_singleton, foldl_append, foldl_cons, foldl_nil, ih]

private theorem superRS_fst_eq_foldl {α : Type*} [LinearOrder α] (ε : α → ZMod 2) (w : List α) :
    (superRS ε w).1 = w.foldl (fun r x ↦ superRowInsert ε x r) [] := by
  simpa using superRS_fst_append ε [] w

private theorem superRowBump_snd_isSome_iff {α : Type*} [LinearOrder α]
    (ε : α → ZMod 2) (x : α) (row : List α) :
    (superRowBump ε x row).2.isSome ↔ ∃ z ∈ row, superColRel ε x z := by
  rw [Option.isSome_iff_ne_none, ne_eq, superRowBump_snd_eq_none_iff]
  push Not; simp [not_superRowRel_iff]

private theorem take_succ_eq {α : Type*} {l : List α} {k : ℕ} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons _ _ ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [take_succ_cons, take_succ_cons, ih (Nat.succ_lt_succ_iff.mp hk), getElem_cons_succ,
        cons_append]

end LocalHelpers

/-! ### Section 2.2: Super Robinson--Schensted Correspondence -/

section SuperRSCorrespondence

variable {α : Type*} [LinearOrder α]

/-- The unique empty super tableau of shape `⊥` over `(α, ε)`. -/
def emptyTableau (ε : α → ZMod 2) : SuperTableau ε ⊥ where
  entry _ _ := none
  isSome' h := absurd h (YoungDiagram.notMem_bot _)
  zeros' _ := rfl
  row_rel' _ h₂ _ _ := absurd h₂ (YoungDiagram.notMem_bot _)
  col_rel' _ h₂ _ _ := absurd h₂ (YoungDiagram.notMem_bot _)

/-- Entries of `emptyTableau ε` are everywhere `none`. -/
theorem emptyTableau_apply (ε : α → ZMod 2) (i j : ℕ) :
    emptyTableau ε i j = none := by unfold emptyTableau; rfl
@[simp] theorem toRows_emptyTableau (ε : α → ZMod 2) : (emptyTableau ε).toRows = [] := by
  have h := (emptyTableau ε).length_toRows
  rw [YoungDiagram.colLen_bot, length_eq_zero_iff] at h; exact h
@[simp] theorem colReading_emptyTableau (ε : α → ZMod 2) :
    (emptyTableau ε).colReading = [] := by
  rw [← length_eq_zero_iff, SuperTableau.length_colReading]; simp
/-- Any super tableau of shape `⊥` is `emptyTableau ε`. -/
theorem eq_emptyTableau {ε : α → ZMod 2} (T : SuperTableau ε ⊥) : T = emptyTableau ε := by
  apply SuperTableau.ext; intro i j; rw [T.zeros (YoungDiagram.notMem_bot _), emptyTableau_apply]

/-- Right (row) insertion `t ← x` of a letter `x` into `t`. -/
def rightInsert {ε : α → ZMod 2} {μ : YoungDiagram} (T : SuperTableau ε μ) (x : α) :
    SuperTableau ε (μ.addCell (T.rowInsertCell x)) := T.rowInsert x
/-- Explicit unfolding of `rightInsert`. -/
theorem rightInsert_def {ε : α → ZMod 2} {μ : YoungDiagram} (T : SuperTableau ε μ) (x : α) :
    rightInsert T x = T.rowInsert x := by unfold rightInsert; rfl
@[simp] theorem rightInsert_apply {ε : α → ZMod 2} {μ : YoungDiagram} (T : SuperTableau ε μ)
    (x : α) (i j : ℕ) : rightInsert T x i j = T.rowInsert x i j := by rw [rightInsert_def]
@[simp] theorem toRows_rightInsert {ε : α → ZMod 2} {μ : YoungDiagram} (T : SuperTableau ε μ)
    (x : α) : (rightInsert T x).toRows = superRowInsert ε x T.toRows := by
  rw [rightInsert_def, T.toRows_rowInsert]
/-- Base step of right insertion: inserting `x` into `emptyTableau` yields `[[x]]`. -/
theorem toRows_rightInsert_empty (ε : α → ZMod 2) (x : α) :
    (rightInsert (emptyTableau ε) x).toRows = [[x]] := by
  rw [toRows_rightInsert, toRows_emptyTableau, superRowInsert_nil]
/-- Top-row step of right insertion: appends `x` when `superRowRel ε z x` holds on `row`. -/
theorem superRowInsert_step_append (ε : α → ZMod 2) {x : α} {row : List α}
    (rows : List (List α)) (h : ∀ z ∈ row, superRowRel ε z x) :
    superRowInsert ε x (row :: rows) = (row ++ [x]) :: rows := by
  rw [superRowInsert_cons_of_eq_none ε rows ((superRowBump_snd_eq_none_iff ε x row).mpr h),
    superRowBump_of_forall_rowRel ε x row h]
/-- Bumping step of right insertion: replaces leftmost `y` with `superColRel ε x y`. -/
theorem superRowInsert_step_bump (ε : α → ZMod 2) {x y : α} {before after : List α}
    (rows : List (List α)) (hpre : ∀ z ∈ before, superRowRel ε z x) (hxy : superColRel ε x y) :
    superRowInsert ε x ((before ++ y :: after) :: rows) =
      (before ++ x :: after) :: superRowInsert ε y rows := by
  have hb := (superRowBump_eq_some_iff ε x y (before ++ y :: after) (before ++ x :: after)).mpr
    ⟨before, after, rfl, rfl, hpre, hxy⟩
  rw [superRowInsert_cons_of_eq_some ε rows (congrArg Prod.snd hb), congrArg Prod.fst hb]
/-- **Row-bumping lemma** (row-list form) for valid super tableau rows. -/
theorem rowBumping_rows_iff (ε : α → ZMod 2) {rows : List (List α)}
    (hrows : rows.IsSuperTableauRows ε) (x x' : α) :
    superRowRel ε x x' ↔
      (rows.getD (superRowInsertIndex ε x rows) []).length <
          ((superRowInsert ε x rows).getD
            (superRowInsertIndex ε x' (superRowInsert ε x rows)) []).length ∧
        superRowInsertIndex ε x' (superRowInsert ε x rows) ≤ superRowInsertIndex ε x rows := by
  have hcol := superRowInsert_column_lt_iff ε hrows x x'
  simp only [← getD_eq_getElem?_getD] at hcol
  exact ⟨fun h ↦ ⟨hcol.mpr h, (superRowInsertIndex_le_iff ε hrows.isSuperRow x x').mpr h⟩,
    fun ⟨h1, _⟩ ↦ hcol.mp h1⟩
/-- **Row-bumping lemma** (diagram form): inserting `x` then `x'` adds boxes `(i, j)` and
`(i', j')` with `j < j' ∧ i' ≤ i` iff `superRowRel ε x x'`. -/
theorem rowBumping_iff {ε : α → ZMod 2} {μ : YoungDiagram} (T : SuperTableau ε μ) (x x' : α) :
    superRowRel ε x x' ↔
      (T.rowInsertCell x).2 < ((rightInsert T x).rowInsertCell x').2 ∧
        ((rightInsert T x).rowInsertCell x').1 ≤ (T.rowInsertCell x).1 := by
  simpa only [rowInsertCell_snd, rowInsertCell_fst, toRows_rightInsert] using
    rowBumping_rows_iff ε T.isSuperTableauRows_toRows x x'
/-- **Super Robinson--Schensted forward algorithm**: produces `(T(w), Q(w))`. -/
noncomputable def rsAlgo (ε : α → ZMod 2) (w : List α) :
    Σ μ : YoungDiagram, SuperTableau ε μ × StandardYoungTableau μ :=
  ⟨SuperTableau.wordShape ε w, SuperTableau.ofWord ε w, SuperTableau.recording ε w⟩
/-- Explicit unfolding of `rsAlgo`. -/
theorem rsAlgo_def (ε : α → ZMod 2) (w : List α) : rsAlgo ε w =
    ⟨SuperTableau.wordShape ε w, SuperTableau.ofWord ε w, SuperTableau.recording ε w⟩ := by
  unfold rsAlgo; rfl
@[simp] theorem rsAlgo_fst (ε : α → ZMod 2) (w : List α) :
    (rsAlgo ε w).1 = SuperTableau.wordShape ε w := by rw [rsAlgo_def]
@[simp] theorem rsAlgo_snd_fst_toRows (ε : α → ZMod 2) (w : List α) :
    (rsAlgo ε w).2.1.toRows = (superRS ε w).1 := by rw [rsAlgo_def, SuperTableau.toRows_ofWord]
@[simp] theorem rsAlgo_snd_snd_rowWord (ε : α → ZMod 2) (w : List α) :
    (rsAlgo ε w).2.2.rowWord = (superRS ε w).2 := by
  rw [rsAlgo_def, SuperTableau.rowWord_recording]
theorem rsAlgo_card (ε : α → ZMod 2) (w : List α) : (rsAlgo ε w).1.card = w.length := by
  rw [rsAlgo_fst, SuperTableau.card_wordShape]
/-- Step-by-step agreement of `rsAlgo` when appending a single letter `x` to `w`. -/
theorem rsAlgo_append_singleton_step (ε : α → ZMod 2) (w : List α) (x : α) :
    (rsAlgo ε (w ++ [x])).2.1.toRows = superRowInsert ε x (rsAlgo ε w).2.1.toRows ∧
      (rsAlgo ε (w ++ [x])).2.2.rowWord =
        (rsAlgo ε w).2.2.rowWord ++ [superRowInsertIndex ε x (rsAlgo ε w).2.1.toRows] := by
  rw [rsAlgo_snd_fst_toRows, rsAlgo_snd_fst_toRows, rsAlgo_snd_snd_rowWord,
    rsAlgo_snd_snd_rowWord, superRS_append_singleton]; exact ⟨rfl, rfl⟩
/-- **Reverse right insertion** at an outer corner in row `k`. -/
def revRightInsert {ε : α → ZMod 2} {μ : YoungDiagram} (T : SuperTableau ε μ) (k : ℕ)
    (hk : μ.rowLen (k + 1) < μ.rowLen k) : (Σ ν : YoungDiagram, SuperTableau ε ν) × α :=
  let hk' : (T.toRows.getD (k + 1) []).length < (T.toRows.getD k []).length := by
    rwa [length_getD_toRows, length_getD_toRows]
  let htab := isSuperTableauRows_superRevRowInsert ε T.isSuperTableauRows_toRows hk'
  let x := (superRevRowInsert ε k T.toRows).2.get (Option.isSome_iff_exists.mpr <| by
    obtain ⟨x, hx, _⟩ := superRowInsert_superRevRowInsert ε T.isSuperTableauRows_toRows hk'
    exact ⟨x, hx⟩)
  (⟨htab.shape, SuperTableau.ofRows htab htab.rowLens_shape.symm⟩, x)
@[simp] theorem toRows_revRightInsert_fst {ε : α → ZMod 2} {μ : YoungDiagram}
    (T : SuperTableau ε μ) (k : ℕ) (hk : μ.rowLen (k + 1) < μ.rowLen k) :
    (revRightInsert T k hk).1.2.toRows = (superRevRowInsert ε k T.toRows).1 := by
  unfold revRightInsert; simp [SuperTableau.toRows_ofRows]
@[simp] theorem revRightInsert_snd_some {ε : α → ZMod 2} {μ : YoungDiagram}
    (T : SuperTableau ε μ) (k : ℕ) (hk : μ.rowLen (k + 1) < μ.rowLen k) :
    some (revRightInsert T k hk).2 = (superRevRowInsert ε k T.toRows).2 := by
  unfold revRightInsert; simp
/-- Reverse right insertion undoes `rightInsert` at the inserted outer corner row. -/
theorem revRightInsert_rightInsert {ε : α → ZMod 2} {μ : YoungDiagram}
    (T : SuperTableau ε μ) (x : α) :
    have hk : (μ.addCell (T.rowInsertCell x)).rowLen (T.rowInsertIndex x + 1) <
        (μ.addCell (T.rowInsertCell x)).rowLen (T.rowInsertIndex x) := by
      have hlen := length_getD_succ_superRowInsertIndex_lt ε
        T.isSuperTableauRows_toRows.sortedGE_map_length x
      rwa [← T.toRows_rowInsert, ← rowInsertIndex_eq, length_getD_toRows (T.rowInsert x),
        length_getD_toRows (T.rowInsert x)] at hlen
    ((revRightInsert (rightInsert T x) (T.rowInsertIndex x) hk).1.2.toRows = T.toRows ∧
      (revRightInsert (rightInsert T x) (T.rowInsertIndex x) hk).2 = x) := by
  intro hk
  have hinv := superRevRowInsert_superRowInsert ε x T.isSuperTableauRows_toRows.nil_notMem
    T.isSuperTableauRows_toRows.isSuperRow
  refine ⟨by rw [toRows_revRightInsert_fst, toRows_rightInsert]; exact congrArg Prod.fst hinv,
    Option.some.inj ?_⟩
  rw [revRightInsert_snd_some, toRows_rightInsert]; exact congrArg Prod.snd hinv
/-- Forward right insertion of the letter ejected by `revRightInsert` recovers `T`. -/
theorem rightInsert_revRightInsert {ε : α → ZMod 2} {μ : YoungDiagram}
    (T : SuperTableau ε μ) (k : ℕ) (hk : μ.rowLen (k + 1) < μ.rowLen k) :
    (rightInsert (revRightInsert T k hk).1.2 (revRightInsert T k hk).2).toRows = T.toRows ∧
      ((revRightInsert T k hk).1.2.rowInsertIndex (revRightInsert T k hk).2 = k) := by
  have hk' : (T.toRows.getD (k + 1) []).length < (T.toRows.getD k []).length := by
    rwa [length_getD_toRows, length_getD_toRows]
  obtain ⟨x, hx, hins, hidx⟩ := superRowInsert_superRevRowInsert ε T.isSuperTableauRows_toRows hk'
  have hx_eq : (revRightInsert T k hk).2 = x :=
    Option.some.inj (by rw [revRightInsert_snd_some, hx])
  exact ⟨by rw [toRows_rightInsert, toRows_revRightInsert_fst, hx_eq, hins],
    by rw [rowInsertIndex_eq, toRows_revRightInsert_fst, hx_eq, hidx]⟩
/-- Helper loop for `reverseRSAlgo` extracting letters along the reversed recording word. -/
def reverseRSFromRev (ε : α → ZMod 2) : List (List α) → List ℕ → List α
  | _, [] => []
  | P, k :: rk => match (superRevRowInsert ε k P).2 with
    | some x => reverseRSFromRev ε (superRevRowInsert ε k P).1 rk ++ [x] | none => []
@[simp] theorem reverseRSFromRev_nil (ε : α → ZMod 2) (P : List (List α)) :
    reverseRSFromRev ε P [] = [] := by unfold reverseRSFromRev; rfl
theorem reverseRSFromRev_cons (ε : α → ZMod 2) (P : List (List α)) (k : ℕ) (rk : List ℕ) :
    reverseRSFromRev ε P (k :: rk) = match (superRevRowInsert ε k P).2 with
      | some x => reverseRSFromRev ε (superRevRowInsert ε k P).1 rk ++ [x] | none => [] := by
  conv_lhs => unfold reverseRSFromRev
  rfl
theorem reverseRSFromRev_superRS (ε : α → ZMod 2) (w : List α) :
    reverseRSFromRev ε (superRS ε w).1 (superRS ε w).2.reverse = w := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    have htab := isSuperTableauRows_superRS_fst ε w
    rw [superRS_append_singleton, reverse_append, reverse_singleton, singleton_append,
      reverseRSFromRev_cons, superRevRowInsert_superRowInsert ε x htab.nil_notMem htab.isSuperRow]
    simp [ih]
/-- **Reverse Robinson--Schensted algorithm**. -/
def reverseRSAlgo (ε : α → ZMod 2)
    (p : Σ μ : YoungDiagram, SuperTableau ε μ × StandardYoungTableau μ) : List α :=
  reverseRSFromRev ε p.2.1.toRows p.2.2.rowWord.reverse
/-- Explicit unfolding of `reverseRSAlgo`. -/
theorem reverseRSAlgo_def (ε : α → ZMod 2)
    (p : Σ μ : YoungDiagram, SuperTableau ε μ × StandardYoungTableau μ) :
    reverseRSAlgo ε p = reverseRSFromRev ε p.2.1.toRows p.2.2.rowWord.reverse := by
  unfold reverseRSAlgo; rfl
/-- One outer-corner reduction step of `reverseRSAlgo`. -/
theorem reverseRSAlgo_step_extend (ε : α → ZMod 2) {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : YoungDiagram.IsCorner μ c) (T : SuperTableau ε μ)
    (U : StandardYoungTableau (YoungDiagram.erase μ c)) (hk : μ.rowLen (c.1 + 1) < μ.rowLen c.1) :
    reverseRSAlgo ε ⟨μ, T, StandardYoungTableau.extend hc U⟩ =
      reverseRSFromRev ε (revRightInsert T c.1 hk).1.2.toRows U.rowWord.reverse ++
        [(revRightInsert T c.1 hk).2] := by
  rw [reverseRSAlgo_def, StandardYoungTableau.rowWord_extend hc U, reverse_append,
    reverse_singleton, singleton_append, reverseRSFromRev_cons,
    ← revRightInsert_snd_some T c.1 hk, toRows_revRightInsert_fst]
@[simp] theorem reverseRSAlgo_rsAlgo (ε : α → ZMod 2) (w : List α) :
    reverseRSAlgo ε (rsAlgo ε w) = w := by
  rw [reverseRSAlgo_def, rsAlgo_snd_fst_toRows, rsAlgo_snd_snd_rowWord, reverseRSFromRev_superRS]
/-- `reverseRSAlgo` agrees with `(SuperTableau.rsEquiv ε).symm`. -/
theorem reverseRSAlgo_eq_rsEquiv_symm (ε : α → ZMod 2)
    (p : Σ μ : YoungDiagram, SuperTableau ε μ × StandardYoungTableau μ) :
    reverseRSAlgo ε p = (SuperTableau.rsEquiv ε).symm p := by
  have hp : rsAlgo ε ((SuperTableau.rsEquiv ε).symm p) = p := by
    rw [rsAlgo_def]; exact (SuperTableau.rsEquiv ε).apply_symm_apply p
  rw [← reverseRSAlgo_rsAlgo ε ((SuperTableau.rsEquiv ε).symm p), hp]
@[simp] theorem rsAlgo_reverseRSAlgo (ε : α → ZMod 2)
    (p : Σ μ : YoungDiagram, SuperTableau ε μ × StandardYoungTableau μ) :
    rsAlgo ε (reverseRSAlgo ε p) = p := by
  rw [reverseRSAlgo_eq_rsEquiv_symm, rsAlgo_def]
  exact (SuperTableau.rsEquiv ε).apply_symm_apply p
/-- **Super Robinson--Schensted correspondence**. -/
noncomputable def rsCorrespondence (ε : α → ZMod 2) :
    List α ≃ Σ μ : YoungDiagram, SuperTableau ε μ × StandardYoungTableau μ where
  toFun := rsAlgo ε; invFun := reverseRSAlgo ε
  left_inv := reverseRSAlgo_rsAlgo ε; right_inv := rsAlgo_reverseRSAlgo ε
/-- Explicit unfolding of `rsCorrespondence`. -/
theorem rsCorrespondence_def (ε : α → ZMod 2) : rsCorrespondence ε =
    ⟨rsAlgo ε, reverseRSAlgo ε, reverseRSAlgo_rsAlgo ε, rsAlgo_reverseRSAlgo ε⟩ := by
  unfold rsCorrespondence; rfl
@[simp] theorem rsCorrespondence_apply (ε : α → ZMod 2) (w : List α) :
    rsCorrespondence ε w = rsAlgo ε w := by rw [rsCorrespondence_def]; rfl
@[simp] theorem rsCorrespondence_symm_apply (ε : α → ZMod 2)
    (p : Σ μ : YoungDiagram, SuperTableau ε μ × StandardYoungTableau μ) :
    (rsCorrespondence ε).symm p = reverseRSAlgo ε p := by rw [rsCorrespondence_def]; rfl
theorem rsCorrespondence_eq_rsEquiv (ε : α → ZMod 2) :
    rsCorrespondence ε = SuperTableau.rsEquiv ε := by
  apply Equiv.ext; intro w; rw [rsCorrespondence_apply, rsAlgo_def]; rfl
theorem rsCorrespondence_card (ε : α → ZMod 2) (w : List α) :
    (rsCorrespondence ε w).1.card = w.length := rsAlgo_card ε w

end SuperRSCorrespondence

/-! ### Section 2.3: Super Knuth Relations and the Super Plactic Monoid -/

section SuperKnuthRelations

variable {α : Type*} [LinearOrder α]

/-- Elementary **super Knuth relations** in context `u ++ [a, b, c] ++ v`. -/
inductive SuperKnuthStep (ε : α → ZMod 2) : List α → List α → Prop
  | swap_xzy (u v : List α) {x y z : α} (hxy : superRowRel ε x y) (hyz : superColRel ε y z) :
      SuperKnuthStep ε (u ++ [x, z, y] ++ v) (u ++ [z, x, y] ++ v)
  | swap_yxz (u v : List α) {x y z : α} (hxy : superColRel ε x y) (hyz : superRowRel ε y z) :
      SuperKnuthStep ε (u ++ [y, x, z] ++ v) (u ++ [y, z, x] ++ v)

/-- Explicit characterization of `SuperKnuthStep` via parity conditions on equalities. -/
theorem superKnuthStep_iff (ε : α → ZMod 2) (w₁ w₂ : List α) :
    SuperKnuthStep ε w₁ w₂ ↔
      (∃ u v : List α, ∃ x y z : α, x ≤ y ∧ y ≤ z ∧ (x = y → ε y = 0) ∧ (y = z → ε y = 1) ∧
        w₁ = u ++ [x, z, y] ++ v ∧ w₂ = u ++ [z, x, y] ++ v) ∨
      (∃ u v : List α, ∃ x y z : α, x ≤ y ∧ y ≤ z ∧ (x = y → ε y = 1) ∧ (y = z → ε y = 0) ∧
        w₁ = u ++ [y, x, z] ++ v ∧ w₂ = u ++ [y, z, x] ++ v) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | swap_xzy u v hxy hyz =>
      obtain ⟨hle1, heq1⟩ := superRowRel_iff_le_and_eq.mp hxy
      obtain ⟨hle2, heq2⟩ := superColRel_iff_le_and_eq.mp hyz
      exact Or.inl ⟨u, v, _, _, _, hle1, hle2, heq1, fun h ↦ h ▸ heq2 h, rfl, rfl⟩
    | swap_yxz u v hxy hyz =>
      obtain ⟨hle1, heq1⟩ := superColRel_iff_le_and_eq.mp hxy
      obtain ⟨hle2, heq2⟩ := superRowRel_iff_le_and_eq.mp hyz
      exact Or.inr ⟨u, v, _, _, _, hle1, hle2, heq1, fun h ↦ h ▸ heq2 h, rfl, rfl⟩
  · rintro (⟨u, v, x, y, z, hxy, hyz, hx, hz, rfl, rfl⟩ |
        ⟨u, v, x, y, z, hxy, hyz, hx, hz, rfl, rfl⟩)
    · exact .swap_xzy u v (superRowRel_iff_le_and_eq.mpr ⟨hxy, hx⟩)
        (superColRel_iff_le_and_eq.mpr ⟨hyz, fun h ↦ h ▸ hz h⟩)
    · exact .swap_yxz u v (superColRel_iff_le_and_eq.mpr ⟨hxy, hx⟩)
        (superRowRel_iff_le_and_eq.mpr ⟨hyz, fun h ↦ h ▸ hz h⟩)

theorem SuperKnuthStep.append_left {ε : α → ZMod 2} (w : List α) {u v : List α}
    (h : SuperKnuthStep ε u v) : SuperKnuthStep ε (w ++ u) (w ++ v) := by
  cases h with
  | swap_xzy p q hxy hyz => simpa [append_assoc] using SuperKnuthStep.swap_xzy (w ++ p) q hxy hyz
  | swap_yxz p q hxy hyz => simpa [append_assoc] using SuperKnuthStep.swap_yxz (w ++ p) q hxy hyz
theorem SuperKnuthStep.append_right {ε : α → ZMod 2} {u v : List α}
    (h : SuperKnuthStep ε u v) (w : List α) : SuperKnuthStep ε (u ++ w) (v ++ w) := by
  cases h with
  | swap_xzy p q hxy hyz => simpa [append_assoc] using SuperKnuthStep.swap_xzy p (q ++ w) hxy hyz
  | swap_yxz p q hxy hyz => simpa [append_assoc] using SuperKnuthStep.swap_yxz p (q ++ w) hxy hyz
theorem SuperKnuthStep.perm {ε : α → ZMod 2} {u v : List α} (h : SuperKnuthStep ε u v) :
    u.Perm v := by
  cases h with
  | swap_xzy p q _ _ => exact ((Perm.swap _ _ _).append_left p).append_right q
  | swap_yxz p q _ _ => exact (((Perm.swap _ _ _).cons _).append_left p).append_right q
theorem SuperKnuthStep.wordParity_eq {ε : α → ZMod 2} {u v : List α}
    (h : SuperKnuthStep ε u v) : wordParity ε u = wordParity ε v := wordParity_perm h.perm

/-- The **super plactic congruence** $\sim_{\mathbf{P}(\Sigma)}$. -/
def SuperPlacticRel (ε : α → ZMod 2) : List α → List α → Prop :=
  Relation.EqvGen (SuperKnuthStep ε)
/-- Explicit unfolding of `SuperPlacticRel`. -/
theorem superPlacticRel_def (ε : α → ZMod 2) (u v : List α) :
    SuperPlacticRel ε u v ↔ Relation.EqvGen (SuperKnuthStep ε) u v := by
  unfold SuperPlacticRel; rfl
@[refl] theorem SuperPlacticRel.refl (ε : α → ZMod 2) (w : List α) : SuperPlacticRel ε w w :=
  Relation.EqvGen.refl w
@[symm] theorem SuperPlacticRel.symm {ε : α → ZMod 2} {u v : List α}
    (h : SuperPlacticRel ε u v) : SuperPlacticRel ε v u := Relation.EqvGen.symm _ _ h
@[trans] theorem SuperPlacticRel.trans {ε : α → ZMod 2} {u v w : List α}
    (h₁ : SuperPlacticRel ε u v) (h₂ : SuperPlacticRel ε v w) : SuperPlacticRel ε u w :=
  Relation.EqvGen.trans _ _ _ h₁ h₂
theorem SuperPlacticRel.of_step {ε : α → ZMod 2} {u v : List α}
    (h : SuperKnuthStep ε u v) : SuperPlacticRel ε u v := Relation.EqvGen.rel _ _ h
theorem superPlacticRel_xzy_zxy {ε : α → ZMod 2} {x y z : α}
    (hxy : superRowRel ε x y) (hyz : superColRel ε y z) : SuperPlacticRel ε [x, z, y] [z, x, y] :=
  .of_step (by simpa using SuperKnuthStep.swap_xzy [] [] hxy hyz)
theorem superPlacticRel_zxy_xzy {ε : α → ZMod 2} {x y z : α}
    (hxy : superRowRel ε x y) (hyz : superColRel ε y z) : SuperPlacticRel ε [z, x, y] [x, z, y] :=
  (superPlacticRel_xzy_zxy hxy hyz).symm
theorem superPlacticRel_yxz_yzx {ε : α → ZMod 2} {x y z : α}
    (hxy : superColRel ε x y) (hyz : superRowRel ε y z) : SuperPlacticRel ε [y, x, z] [y, z, x] :=
  .of_step (by simpa using SuperKnuthStep.swap_yxz [] [] hxy hyz)
theorem superPlacticRel_yzx_yxz {ε : α → ZMod 2} {x y z : α}
    (hxy : superColRel ε x y) (hyz : superRowRel ε y z) : SuperPlacticRel ε [y, z, x] [y, x, z] :=
  (superPlacticRel_yxz_yzx hxy hyz).symm

theorem SuperPlacticRel.append_left {ε : α → ZMod 2} (w : List α) {u v : List α}
    (h : SuperPlacticRel ε u v) : SuperPlacticRel ε (w ++ u) (w ++ v) := by
  induction h with
  | rel _ _ hs => exact .of_step (hs.append_left w)
  | refl _ => exact .refl ε _ | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
theorem SuperPlacticRel.append_right {ε : α → ZMod 2} {u v : List α}
    (h : SuperPlacticRel ε u v) (w : List α) : SuperPlacticRel ε (u ++ w) (v ++ w) := by
  induction h with
  | rel _ _ hs => exact .of_step (hs.append_right w)
  | refl _ => exact .refl ε _ | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
theorem SuperPlacticRel.append {ε : α → ZMod 2} {u₁ u₂ v₁ v₂ : List α}
    (h₁ : SuperPlacticRel ε u₁ u₂) (h₂ : SuperPlacticRel ε v₁ v₂) :
    SuperPlacticRel ε (u₁ ++ v₁) (u₂ ++ v₂) := (h₁.append_right v₁).trans (h₂.append_left u₂)
theorem SuperPlacticRel.perm {ε : α → ZMod 2} {u v : List α} (h : SuperPlacticRel ε u v) :
    u.Perm v := by
  induction h with
  | rel _ _ hs => exact hs.perm
  | refl _ => exact Perm.refl _ | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
theorem SuperPlacticRel.wordParity_eq {ε : α → ZMod 2} {u v : List α}
    (h : SuperPlacticRel ε u v) : wordParity ε u = wordParity ε v := wordParity_perm h.perm
theorem SuperPlacticRel.length_eq {ε : α → ZMod 2} {u v : List α}
    (h : SuperPlacticRel ε u v) : u.length = v.length := h.perm.length_eq

/-- Setoid of the super plactic congruence on `List α`. -/
@[expose] def superPlacticSetoid (ε : α → ZMod 2) : Setoid (List α) where
  r := SuperPlacticRel ε
  iseqv := ⟨SuperPlacticRel.refl ε, SuperPlacticRel.symm, SuperPlacticRel.trans⟩
@[simp] theorem superPlacticSetoid_iff (ε : α → ZMod 2) (u v : List α) :
    (superPlacticSetoid ε).r u v ↔ SuperPlacticRel ε u v := Iff.rfl

/-- The **super plactic monoid** $\mathbf{P}(\Sigma)$. -/
@[expose] def SuperPlacticMonoid (ε : α → ZMod 2) : Type _ := Quotient (superPlacticSetoid ε)

namespace SuperPlacticMonoid

/-- Canonical projection from words `List α` into `SuperPlacticMonoid ε`. -/
def mk (ε : α → ZMod 2) (w : List α) : SuperPlacticMonoid ε :=
  Quotient.mk (superPlacticSetoid ε) w
/-- Explicit unfolding of `SuperPlacticMonoid.mk`. -/
theorem mk_def (ε : α → ZMod 2) (w : List α) :
    mk ε w = Quotient.mk (superPlacticSetoid ε) w := by unfold mk; rfl
theorem mk_surjective (ε : α → ZMod 2) : Function.Surjective (mk ε) := Quotient.exists_rep
@[elab_as_elim] theorem ind {ε : α → ZMod 2} {motive : SuperPlacticMonoid ε → Prop}
    (h : ∀ w, motive (mk ε w)) (x : SuperPlacticMonoid ε) : motive x := by
  unfold mk at h; exact Quotient.ind h x
theorem sound {ε : α → ZMod 2} {u v : List α} (h : SuperPlacticRel ε u v) :
    mk ε u = mk ε v := by unfold mk; exact Quotient.sound h
theorem exact {ε : α → ZMod 2} {u v : List α} (h : mk ε u = mk ε v) :
    SuperPlacticRel ε u v := by unfold mk at h; exact Quotient.exact h
@[simp] theorem mk_eq_mk {ε : α → ZMod 2} {u v : List α} :
    mk ε u = mk ε v ↔ SuperPlacticRel ε u v := ⟨exact, sound⟩

/-- Lift a `SuperPlacticRel`-invariant function to `SuperPlacticMonoid ε`. -/
def lift {β : Type*} {ε : α → ZMod 2} (f : List α → β)
    (hf : ∀ u v, SuperPlacticRel ε u v → f u = f v) (x : SuperPlacticMonoid ε) : β :=
  Quotient.lift f (fun _ _ h ↦ hf _ _ ((superPlacticSetoid_iff ε _ _).mp h)) x
@[simp] theorem lift_mk {β : Type*} {ε : α → ZMod 2} (f : List α → β)
    (hf : ∀ u v, SuperPlacticRel ε u v → f u = f v) (w : List α) :
    lift f hf (mk ε w) = f w := by unfold lift mk; rfl

instance instMonoid (ε : α → ZMod 2) : Monoid (SuperPlacticMonoid ε) where
  one := mk ε []
  mul := Quotient.lift₂ (fun u v ↦ mk ε (u ++ v)) fun _ _ _ _ hu hv ↦ sound (hu.append hv)
  mul_assoc := Quotient.ind fun u ↦ Quotient.ind fun v ↦ Quotient.ind fun w ↦ by
    change mk ε ((u ++ v) ++ w) = mk ε (u ++ (v ++ w)); rw [List.append_assoc]
  one_mul := Quotient.ind fun u ↦ by change mk ε ([] ++ u) = mk ε u; rw [List.nil_append]
  mul_one := Quotient.ind fun u ↦ by change mk ε (u ++ []) = mk ε u; rw [List.append_nil]

theorem one_def (ε : α → ZMod 2) : (1 : SuperPlacticMonoid ε) = mk ε [] := by
  change (instMonoid ε).one = mk ε []; unfold instMonoid; rfl
theorem mul_def (ε : α → ZMod 2) (u v : List α) : mk ε u * mk ε v = mk ε (u ++ v) := by
  change (instMonoid ε).mul (mk ε u) (mk ε v) = mk ε (u ++ v); unfold instMonoid mk; rfl
@[simp] theorem mk_nil (ε : α → ZMod 2) : mk ε ([] : List α) = 1 := (one_def ε).symm
@[simp] theorem mk_append (ε : α → ZMod 2) (u v : List α) :
    mk ε (u ++ v) = mk ε u * mk ε v := (mul_def ε u v).symm

end SuperPlacticMonoid

/-- The $\mathbb{Z}/2\mathbb{Z}$-grading map on `SuperPlacticMonoid ε`. -/
def wordParityVal (ε : α → ZMod 2) : SuperPlacticMonoid ε → ZMod 2 :=
  SuperPlacticMonoid.lift (wordParity ε) fun _ _ h ↦ h.wordParity_eq
/-- Explicit unfolding of `wordParityVal`. -/
theorem wordParityVal_def (ε : α → ZMod 2) : wordParityVal ε =
    SuperPlacticMonoid.lift (wordParity ε) fun _ _ h ↦ h.wordParity_eq := by
  unfold wordParityVal; rfl
@[simp] theorem wordParityVal_mk (ε : α → ZMod 2) (w : List α) :
    wordParityVal ε (SuperPlacticMonoid.mk ε w) = wordParity ε w := by
  rw [wordParityVal_def, SuperPlacticMonoid.lift_mk]
@[simp] theorem wordParityVal_one (ε : α → ZMod 2) :
    wordParityVal ε (1 : SuperPlacticMonoid ε) = 0 := by
  rw [SuperPlacticMonoid.one_def, wordParityVal_mk, wordParity_nil]
@[simp] theorem wordParityVal_mul (ε : α → ZMod 2) (x y : SuperPlacticMonoid ε) :
    wordParityVal ε (x * y) = wordParityVal ε x + wordParityVal ε y := by
  induction x using SuperPlacticMonoid.ind with | h u =>
  induction y using SuperPlacticMonoid.ind with | h v =>
  rw [SuperPlacticMonoid.mul_def, wordParityVal_mk, wordParityVal_mk, wordParityVal_mk,
    wordParity_append]

/-- $\mathbb{Z}/2\mathbb{Z}$-grading into `Multiplicative (ZMod 2)`. -/
def wordParityHom (ε : α → ZMod 2) : SuperPlacticMonoid ε →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (wordParityVal ε x)
  map_one' := by simp
  map_mul' _ _ := by simp
@[simp] theorem wordParityHom_apply (ε : α → ZMod 2) (x : SuperPlacticMonoid ε) :
    (wordParityHom ε x).toAdd = wordParityVal ε x := by unfold wordParityHom; rfl
/-- $\mathbb{Z}/2\mathbb{Z}$-grading `Additive (SuperPlacticMonoid ε) →+ ZMod 2`. -/
def wordParityAddHom (ε : α → ZMod 2) : Additive (SuperPlacticMonoid ε) →+ ZMod 2 where
  toFun x := wordParityVal ε x.toMul; map_zero' := wordParityVal_one ε
  map_add' x y := wordParityVal_mul ε x.toMul y.toMul
@[simp] theorem wordParityAddHom_apply (ε : α → ZMod 2) (x : Additive (SuperPlacticMonoid ε)) :
    wordParityAddHom ε x = wordParityVal ε x.toMul := by unfold wordParityAddHom; rfl

end SuperKnuthRelations

/-! ### Section 2.3 (cont.): Cross-Section Property and Row-Reading Recovery -/

section CrossSection

variable {α : Type*} [LinearOrder α]

private theorem superRowInsert_cons_of_eq {ε : α → ZMod 2} {x : α} {row row' : List α}
    (rows : List (List α)) (h : superRowBump ε x row = (row', none)) :
    superRowInsert ε x (row :: rows) = row' :: rows := by
  rw [superRowInsert_cons_of_eq_none ε rows (congrArg Prod.snd h), congrArg Prod.fst h]
private theorem superRowInsert_cons_of_some {ε : α → ZMod 2} {x y : α} {row row' : List α}
    (rows : List (List α)) (h : superRowBump ε x row = (row', some y)) :
    superRowInsert ε x (row :: rows) = row' :: superRowInsert ε y rows := by
  rw [superRowInsert_cons_of_eq_some ε rows (congrArg Prod.snd h), congrArg Prod.fst h]
private theorem superRowBump_split {ε : α → ZMod 2} {x y : α} {row : List α}
    (h : (superRowBump ε x row).2 = some y) :
    ∃ before after, row = before ++ y :: after ∧ (superRowBump ε x row).1 = before ++ x :: after ∧
      (∀ z ∈ before, superRowRel ε z x) ∧ superColRel ε x y :=
  (superRowBump_eq_some_iff ε x y row (superRowBump ε x row).1).mp (Prod.ext rfl h)
private theorem superRowBump_append_cons {ε : α → ZMod 2} {x y : α}
    (before after : List α) (hpre : ∀ z ∈ before, superRowRel ε z x) (hxy : superColRel ε x y) :
    superRowBump ε x (before ++ y :: after) = (before ++ x :: after, some y) := by
  rw [superRowBump_append ε x before _ hpre, superRowBump_cons_of_colRel _ hxy]
omit [LinearOrder α] in
private theorem forall_append_singleton {P : α → Prop} {l : List α} {a : α}
    (hl : ∀ z ∈ l, P z) (ha : P a) : ∀ z ∈ l ++ [a], P z := fun z hz ↦
  (mem_append.mp hz).elim (hl z) fun h ↦ (mem_singleton.mp h) ▸ ha
private theorem superRowBump_append_snoc_cons {ε : α → ZMod 2} {x y : α}
    (before : List α) (u : α) (after : List α) (hpre : ∀ w ∈ before, superRowRel ε w x)
    (hux : superRowRel ε u x) (hxy : superColRel ε x y) :
    superRowBump ε x (before ++ u :: y :: after) = (before ++ u :: x :: after, some y) := by
  rw [show before ++ u :: y :: after = (before ++ [u]) ++ y :: after by simp,
    superRowBump_append_cons _ _ (forall_append_singleton hpre hux) hxy]; simp

private theorem superRowInsert_append_of_forall {ε : α → ZMod 2} {z : α}
    (P after : List α) (rows : List (List α)) (hP : ∀ w ∈ P, superRowRel ε w z) :
    superRowInsert ε z ((P ++ after) :: rows) = match (superRowBump ε z after).2 with
      | none => (P ++ (superRowBump ε z after).1) :: rows
      | some c => (P ++ (superRowBump ε z after).1) :: superRowInsert ε c rows := by
  have hb := superRowBump_append ε z P after hP
  cases h : (superRowBump ε z after).2 with
  | none => rw [superRowInsert_cons_of_eq_none ε rows (by rw [hb, h]), hb]
  | some c => rw [superRowInsert_cons_of_eq_some ε rows (by rw [hb, h]), hb]

private theorem superRowInsert_comm_of_bump_none_some (ε : α → ZMod 2) {x z a : α}
    {row : List α} (rows : List (List α)) (hxz : x < z)
    (hz : (superRowBump ε z row).2 = none) (hx : (superRowBump ε x row).2 = some a) :
    superRowInsert ε z (superRowInsert ε x (row :: rows)) =
      superRowInsert ε x (superRowInsert ε z (row :: rows)) := by
  have hrelz := (superRowBump_snd_eq_none_iff ε z row).mp hz
  obtain ⟨before, after, hrow, hres, _, _⟩ := superRowBump_split hx
  have hrelz1 : ∀ w ∈ (superRowBump ε x row).1, superRowRel ε w z := by
    intro w hw; rw [hres] at hw; simp only [mem_append, mem_cons] at hw
    rcases hw with hw | rfl | hw
    · exact hrelz w (hrow ▸ mem_append_left _ hw)
    · exact superRowRel_of_lt hxz
    · exact hrelz w (hrow ▸ mem_append_right _ (mem_cons_of_mem _ hw))
  rw [superRowInsert_cons_of_eq_some ε rows hx,
    superRowInsert_cons_of_eq _ (superRowBump_of_forall_rowRel ε z _ hrelz1),
    superRowInsert_cons_of_eq _ (superRowBump_of_forall_rowRel ε z row hrelz),
    superRowInsert_cons_of_some _ (superRowBump_append_of_snd_eq_some hx [z])]

private theorem superRowInsert_knuth_base (ε : α → ZMod 2) :
    (∀ {x y z : α}, superRowRel ε x y → superColRel ε y z →
      superRowInsert ε y (superRowInsert ε z (superRowInsert ε x [])) =
        superRowInsert ε y (superRowInsert ε x (superRowInsert ε z []))) ∧
    (∀ {x y z : α}, superColRel ε x y → superRowRel ε y z →
      superRowInsert ε z (superRowInsert ε x (superRowInsert ε y [])) =
        superRowInsert ε x (superRowInsert ε z (superRowInsert ε y []))) := by
  refine ⟨fun {x y z} hxy hyz ↦ ?_, fun {x y z} hxy hyz ↦ ?_⟩
  · have hxz := lt_of_superRowRel_of_superColRel hxy hyz
    have hz1 : superRowBump ε z [x] = ([x, z], none) := by
      simpa using superRowBump_of_forall_rowRel ε z [x] (by simpa using superRowRel_of_lt hxz)
    have hy2 : superRowBump ε y [x, z] = ([x, y], some z) := by
      rw [superRowBump_cons_of_rowRel _ hxy, superRowBump_cons_of_colRel [] hyz]
    have hx3 := superRowBump_cons_of_colRel (ε := ε) [] (superColRel_of_lt hxz)
    have hy4 : superRowBump ε y [x] = ([x, y], none) := by
      simpa using superRowBump_of_forall_rowRel ε y [x] (by simpa using hxy)
    rw [superRowInsert_nil, superRowInsert_cons_of_eq _ hz1, superRowInsert_cons_of_some _ hy2,
      superRowInsert_nil, superRowInsert_cons_of_some _ hx3, superRowInsert_nil,
      superRowInsert_cons_of_eq _ hy4]
  · have hxz := lt_of_superColRel_of_superRowRel hxy hyz
    have hz2 : superRowBump ε z [x] = ([x, z], none) := by
      simpa using superRowBump_of_forall_rowRel ε z [x] (by simpa using superRowRel_of_lt hxz)
    have hz3 : superRowBump ε z [y] = ([y, z], none) := by
      simpa using superRowBump_of_forall_rowRel ε z [y] (by simpa using hyz)
    rw [superRowInsert_nil,
      superRowInsert_cons_of_some _ (superRowBump_cons_of_colRel (ε := ε) [] hxy),
      superRowInsert_nil, superRowInsert_cons_of_eq _ hz2, superRowInsert_cons_of_eq _ hz3,
      superRowInsert_cons_of_some _ (superRowBump_cons_of_colRel (ε := ε) [z] hxy),
      superRowInsert_nil]

private theorem superRowInsert_knuth_rule1 (ε : α → ZMod 2) {row : List α}
    (hrow : row.IsSuperRow ε) (rows : List (List α))
    (ih₁ : ∀ {x y z : α}, superRowRel ε x y → superColRel ε y z →
      superRowInsert ε y (superRowInsert ε z (superRowInsert ε x rows)) =
        superRowInsert ε y (superRowInsert ε x (superRowInsert ε z rows)))
    (ih₂ : ∀ {x y z : α}, superColRel ε x y → superRowRel ε y z →
      superRowInsert ε z (superRowInsert ε x (superRowInsert ε y rows)) =
        superRowInsert ε x (superRowInsert ε z (superRowInsert ε y rows)))
    {x y z : α} (hxy : superRowRel ε x y) (hyz : superColRel ε y z) :
    superRowInsert ε y (superRowInsert ε z (superRowInsert ε x (row :: rows))) =
      superRowInsert ε y (superRowInsert ε x (superRowInsert ε z (row :: rows))) := by
  have hxz := lt_of_superRowRel_of_superColRel hxy hyz
  cases hz : (superRowBump ε z row).2 with
  | none =>
    cases hx : (superRowBump ε x row).2 with
    | some a => rw [superRowInsert_comm_of_bump_none_some ε rows hxz hz hx]
    | none =>
      have hrelx := (superRowBump_snd_eq_none_iff ε x row).mp hx
      have hrelz := (superRowBump_snd_eq_none_iff ε z row).mp hz
      have hrely : ∀ w ∈ row, superRowRel ε w y := fun w hw ↦ (hrelx w hw).trans hxy
      have hy_xz : superRowBump ε y ((row ++ [x]) ++ [z]) = (row ++ [x, y], some z) := by
        simpa [append_assoc] using superRowBump_append_snoc_cons row x [] hrely hxy hyz
      rw [superRowInsert_cons_of_eq _ (superRowBump_of_forall_rowRel ε x row hrelx),
        superRowInsert_cons_of_eq _ (superRowBump_of_forall_rowRel ε z _
          (forall_append_singleton hrelz (superRowRel_of_lt hxz))),
        superRowInsert_cons_of_some _ hy_xz,
        superRowInsert_cons_of_eq _ (superRowBump_of_forall_rowRel ε z row hrelz),
        superRowInsert_cons_of_some _ (superRowBump_append_cons row [] hrelx
          (superColRel_of_lt hxz)),
        superRowInsert_cons_of_eq _ (superRowBump_of_forall_rowRel ε y (row ++ [x])
          (forall_append_singleton hrely hxy))]; simp [append_assoc]
  | some b =>
    obtain ⟨beforeZ, afterZ, hrowZ, hresZ, hpreZ, hzb⟩ := superRowBump_split hz
    have hz' : superRowBump ε z row = (beforeZ ++ z :: afterZ, some b) := Prod.ext hresZ hz
    cases hxZ : (superRowBump ε x beforeZ).2 with
    | none =>
      have hpreX := (superRowBump_snd_eq_none_iff ε x beforeZ).mp hxZ
      have hx_row : superRowBump ε x row = (beforeZ ++ x :: afterZ, some b) := by
        rw [hrowZ, superRowBump_append_cons beforeZ afterZ hpreX
          (superColRel_of_lt (lt_of_lt_of_le hxz hzb.le))]
      have hpreY : ∀ w ∈ beforeZ, superRowRel ε w y := fun w hw ↦ (hpreX w hw).trans hxy
      cases afterZ with
      | nil =>
        have hy_xz : superRowBump ε y ((beforeZ ++ [x]) ++ [z]) =
            (beforeZ ++ [x, y], some z) := by
          simpa [append_assoc] using superRowBump_append_snoc_cons beforeZ x [] hpreY hxy hyz
        rw [superRowInsert_cons_of_some _ hx_row,
          superRowInsert_cons_of_eq _ (superRowBump_of_forall_rowRel ε z (beforeZ ++ [x])
            (forall_append_singleton hpreZ (superRowRel_of_lt hxz))),
          superRowInsert_cons_of_some _ hy_xz, superRowInsert_cons_of_some _ hz',
          superRowInsert_cons_of_some _ (superRowBump_append_cons beforeZ [] hpreX
            (superColRel_of_lt hxz)),
          superRowInsert_cons_of_eq _ (superRowBump_of_forall_rowRel ε y (beforeZ ++ [x])
            (forall_append_singleton hpreY hxy))]; simp [append_assoc]
      | cons c afterZ' =>
        have hbc : superRowRel ε b c := by
          have hr := hrow; rw [hrowZ, isSuperRow_def, pairwise_append] at hr
          exact (isSuperRow_cons.mp hr.2.1).1 c mem_cons_self
        have hzc := superColRel_of_lt (ε := ε) (lt_of_superColRel_of_superRowRel hzb hbc)
        have hyc := superColRel_of_lt (ε := ε)
          (lt_of_le_of_lt hyz.le (lt_of_superColRel_of_superRowRel hzb hbc))
        rw [superRowInsert_cons_of_some _ hx_row,
          superRowInsert_cons_of_some _ (superRowBump_append_snoc_cons beforeZ x afterZ' hpreZ
            (superRowRel_of_lt hxz) hzc),
          superRowInsert_cons_of_some _ (superRowBump_append_snoc_cons beforeZ x afterZ' hpreY
            hxy hyz),
          superRowInsert_cons_of_some _ hz',
          superRowInsert_cons_of_some _ (superRowBump_append_cons beforeZ (c :: afterZ') hpreX
            (superColRel_of_lt hxz)),
          superRowInsert_cons_of_some _ (superRowBump_append_snoc_cons beforeZ x afterZ' hpreY
            hxy hyc)]
        exact congrArg (_ :: ·) (ih₂ hzb hbc).symm
    | some a =>
      obtain ⟨beforeX, mid, hbeforeZ, _, hpreX, hxa⟩ := superRowBump_split hxZ
      have hrow_sub : (a :: mid).IsSuperRow ε := by
        have hr := hrow
        rw [hrowZ, hbeforeZ, isSuperRow_def, pairwise_append, pairwise_append] at hr
        exact hr.1.2.1
      have hx_row : superRowBump ε x row = (beforeX ++ x :: (mid ++ b :: afterZ), some a) := by
        rw [hrowZ, hbeforeZ, append_assoc, cons_append,
          superRowBump_append_cons beforeX (mid ++ b :: afterZ) hpreX hxa]
      have hpre_xz : ∀ w ∈ beforeX ++ x :: mid, superRowRel ε w z := fun w hw ↦ by
        rcases mem_append.mp hw with hw | hw
        · exact hpreZ w (hbeforeZ ▸ mem_append_left _ hw)
        · rcases mem_cons.mp hw with rfl | hw
          · exact superRowRel_of_lt hxz
          · exact hpreZ w (hbeforeZ ▸ mem_append_right _ (mem_cons_of_mem _ hw))
      have hz_x : superRowBump ε z (beforeX ++ x :: (mid ++ b :: afterZ)) =
          (beforeX ++ x :: (mid ++ z :: afterZ), some b) := by
        rw [show beforeX ++ x :: (mid ++ b :: afterZ) = (beforeX ++ x :: mid) ++ b :: afterZ
          by simp, superRowBump_append_cons _ afterZ hpre_xz hzb]; simp [append_assoc]
      have hx_z : superRowBump ε x (beforeZ ++ z :: afterZ) =
          (beforeX ++ x :: (mid ++ z :: afterZ), some a) := by
        rw [hbeforeZ, append_assoc, cons_append,
          superRowBump_append_cons beforeX (mid ++ z :: afterZ) hpreX hxa]
      obtain ⟨c, hc0⟩ := Option.isSome_iff_exists.mp
        ((superRowBump_snd_isSome_iff ε y (mid ++ [z])).mpr ⟨z, by simp, hyz⟩)
      have hc_full : superRowBump ε y (mid ++ z :: afterZ) =
          ((superRowBump ε y (mid ++ [z])).1 ++ afterZ, some c) := by
        simpa using superRowBump_append_of_snd_eq_some hc0 afterZ
      have hc_mem := mem_of_superRowBump_snd_eq_some hc0
      have hac : superRowRel ε a c := (mem_append.mp hc_mem).elim
        ((isSuperRow_cons.mp hrow_sub).1 c)
        fun h ↦ (mem_singleton.mp h) ▸ hpreZ a (hbeforeZ ▸ mem_append_right _ mem_cons_self)
      have hcb : superColRel ε c b := (mem_append.mp hc_mem).elim
        (fun h ↦ superColRel_of_lt (lt_of_superRowRel_of_superColRel
          (hpreZ c (hbeforeZ ▸ mem_append_right _ (mem_cons_of_mem _ h))) hzb))
        fun h ↦ (mem_singleton.mp h) ▸ hzb
      have hy_tail : superRowBump ε y (beforeX ++ x :: (mid ++ z :: afterZ)) =
          ((beforeX ++ [x]) ++ ((superRowBump ε y (mid ++ [z])).1 ++ afterZ), some c) := by
        rw [show beforeX ++ x :: (mid ++ z :: afterZ) = (beforeX ++ [x]) ++ (mid ++ z :: afterZ)
          by simp, superRowBump_append _ y (beforeX ++ [x]) _
            (forall_append_singleton (fun w hw ↦ (hpreX w hw).trans hxy) hxy), hc_full]
      rw [superRowInsert_cons_of_some _ hx_row, superRowInsert_cons_of_some _ hz_x,
        superRowInsert_cons_of_some _ hy_tail, superRowInsert_cons_of_some _ hz',
        superRowInsert_cons_of_some _ hx_z, superRowInsert_cons_of_some _ hy_tail]
      exact congrArg (_ :: ·) (ih₁ hac hcb)

private theorem superRowInsert_knuth_rule2 (ε : α → ZMod 2) {row : List α}
    (hrow : row.IsSuperRow ε) (rows : List (List α))
    (ih₂ : ∀ {x y z : α}, superColRel ε x y → superRowRel ε y z →
      superRowInsert ε z (superRowInsert ε x (superRowInsert ε y rows)) =
        superRowInsert ε x (superRowInsert ε z (superRowInsert ε y rows)))
    {x y z : α} (hxy : superColRel ε x y) (hyz : superRowRel ε y z) :
    superRowInsert ε z (superRowInsert ε x (superRowInsert ε y (row :: rows))) =
      superRowInsert ε x (superRowInsert ε z (superRowInsert ε y (row :: rows))) := by
  have hxz := lt_of_superColRel_of_superRowRel hxy hyz
  cases hy : (superRowBump ε y row).2 with
  | none =>
    have hrely := (superRowBump_snd_eq_none_iff ε y row).mp hy
    have hz_y := superRowBump_of_forall_rowRel ε z (row ++ [y])
      (forall_append_singleton (fun w hw ↦ (hrely w hw).trans hyz) hyz)
    rw [superRowInsert_cons_of_eq _ (superRowBump_of_forall_rowRel ε y row hrely)]
    cases hx : (superRowBump ε x row).2 with
    | none =>
      have hrelx := (superRowBump_snd_eq_none_iff ε x row).mp hx
      have hx_yz : superRowBump ε x ((row ++ [y]) ++ [z]) = (row ++ [x, z], some y) := by
        simpa [append_assoc] using superRowBump_append_cons row [z] hrelx hxy
      rw [superRowInsert_cons_of_some _ (superRowBump_append_cons row [] hrelx hxy),
        superRowInsert_cons_of_eq _ (superRowBump_of_forall_rowRel ε z (row ++ [x])
          (forall_append_singleton (fun w hw ↦ (hrelx w hw).trans (superRowRel_of_lt hxz))
            (superRowRel_of_lt hxz))),
        superRowInsert_cons_of_eq _ hz_y, superRowInsert_cons_of_some _ hx_yz]
      simp [append_assoc]
    | some a =>
      obtain ⟨before, after, hrowA, hresA, _, _⟩ := superRowBump_split hx
      have hrelz' : ∀ w ∈ (superRowBump ε x row).1 ++ [y], superRowRel ε w z := fun w hw ↦ by
        rcases mem_append.mp hw with hw | hw
        · rw [hresA] at hw; simp only [mem_append, mem_cons] at hw
          rcases hw with hw | rfl | hw
          · exact (hrely w (hrowA ▸ mem_append_left _ hw)).trans hyz
          · exact superRowRel_of_lt hxz
          · exact (hrely w (hrowA ▸ mem_append_right _ (mem_cons_of_mem _ hw))).trans hyz
        · exact mem_singleton.mp hw ▸ hyz
      have hx_yz : superRowBump ε x ((row ++ [y]) ++ [z]) =
          ((superRowBump ε x row).1 ++ [y, z], some a) := by
        rw [append_assoc]; exact superRowBump_append_of_snd_eq_some hx [y, z]
      rw [superRowInsert_cons_of_some _ (superRowBump_append_of_snd_eq_some hx [y]),
        superRowInsert_cons_of_eq _ (superRowBump_of_forall_rowRel ε z _ hrelz'),
        superRowInsert_cons_of_eq _ hz_y, superRowInsert_cons_of_some _ hx_yz]
      simp [append_assoc]
  | some b =>
    obtain ⟨beforeY, afterY, hrowY, hresY, hpreY, hyb⟩ := superRowBump_split hy
    have hrow_sub : (b :: afterY).IsSuperRow ε := by
      have hr := hrow; rw [hrowY, isSuperRow_def, pairwise_append] at hr; exact hr.2.1
    have hpreZ_y := forall_append_singleton (fun w hw ↦ (hpreY w hw).trans hyz) hyz
    rw [superRowInsert_cons_of_some _ (Prod.ext hresY hy),
      show beforeY ++ y :: afterY = (beforeY ++ [y]) ++ afterY by simp,
      superRowInsert_append_of_forall _ afterY _ hpreZ_y]
    cases hxY : (superRowBump ε x beforeY).2 with
    | none =>
      have hpreX := (superRowBump_snd_eq_none_iff ε x beforeY).mp hxY
      have hpreZ_xy := forall_append_singleton (fun w hw ↦ (hpreY w hw).trans hyz)
        (superRowRel_of_lt hxz)
      rw [show (beforeY ++ [y]) ++ afterY = beforeY ++ y :: afterY by simp,
        superRowInsert_cons_of_some _ (superRowBump_append_cons beforeY afterY hpreX hxy),
        show beforeY ++ x :: afterY = (beforeY ++ [x]) ++ afterY by simp,
        superRowInsert_append_of_forall _ afterY _ hpreZ_xy]
      have hx_z := superRowBump_append_cons beforeY (superRowBump ε z afterY).1 hpreX hxy
      cases hzA : (superRowBump ε z afterY).2 with
      | none =>
        dsimp only; simp only [append_assoc, cons_append, nil_append] at hx_z ⊢
        rw [superRowInsert_cons_of_some _ hx_z]
      | some c =>
        dsimp only
        have hbc := (isSuperRow_cons.mp hrow_sub).1 c (mem_of_superRowBump_snd_eq_some hzA)
        simp only [append_assoc, cons_append, nil_append] at hx_z ⊢
        rw [superRowInsert_cons_of_some _ hx_z]; exact congrArg (_ :: ·) (ih₂ hyb hbc)
    | some a =>
      obtain ⟨beforeX, midX, hbeforeY, _, hpreX, hxa⟩ := superRowBump_split hxY
      have hay : superRowRel ε a y := hpreY a (hbeforeY ▸ mem_append_right _ mem_cons_self)
      have hab := superColRel_of_lt (ε := ε) (lt_of_superRowRel_of_superColRel hay hyb)
      have hpreZ_all : ∀ w ∈ beforeX ++ x :: (midX ++ [y]), superRowRel ε w z := by
        intro w hw; rw [mem_append, mem_cons, mem_append, mem_singleton] at hw
        rcases hw with hw | rfl | hw | rfl
        · exact (hpreY w (hbeforeY ▸ mem_append_left _ hw)).trans hyz
        · exact superRowRel_of_lt hxz
        · exact (hpreY w (hbeforeY ▸ mem_append_right _ (mem_cons_of_mem _ hw))).trans hyz
        · exact hyz
      have hx_2 : ∀ r, superRowBump ε x (beforeY ++ y :: r) =
          (beforeX ++ x :: (midX ++ y :: r), some a) := fun r ↦ by
        rw [hbeforeY, append_assoc, cons_append, superRowBump_append_cons beforeX _ hpreX hxa]
      rw [show (beforeY ++ [y]) ++ afterY = beforeY ++ y :: afterY by simp,
        superRowInsert_cons_of_some _ (hx_2 afterY),
        show beforeX ++ x :: (midX ++ y :: afterY) = (beforeX ++ x :: (midX ++ [y])) ++ afterY
          by simp, superRowInsert_append_of_forall _ afterY _ hpreZ_all]
      have hx2 := hx_2 (superRowBump ε z afterY).1
      cases hzA : (superRowBump ε z afterY).2 with
      | none =>
        dsimp only; simp only [append_assoc, cons_append, nil_append] at hx2 ⊢
        rw [superRowInsert_cons_of_some _ hx2]
      | some c =>
        dsimp only
        have hbc := (isSuperRow_cons.mp hrow_sub).1 c (mem_of_superRowBump_snd_eq_some hzA)
        simp only [append_assoc, cons_append, nil_append] at hx2 ⊢
        rw [superRowInsert_cons_of_some _ hx2]; exact congrArg (_ :: ·) (ih₂ hab hbc)

private theorem superRowInsert_knuth_pair (ε : α → ZMod 2) (rows : List (List α))
    (hrows : ∀ row ∈ rows, row.IsSuperRow ε) :
    (∀ {x y z : α}, superRowRel ε x y → superColRel ε y z →
      superRowInsert ε y (superRowInsert ε z (superRowInsert ε x rows)) =
        superRowInsert ε y (superRowInsert ε x (superRowInsert ε z rows))) ∧
    (∀ {x y z : α}, superColRel ε x y → superRowRel ε y z →
      superRowInsert ε z (superRowInsert ε x (superRowInsert ε y rows)) =
        superRowInsert ε x (superRowInsert ε z (superRowInsert ε y rows))) := by
  induction rows with
  | nil => exact superRowInsert_knuth_base ε
  | cons row rows ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (fun r hr ↦ hrows r (mem_cons_of_mem _ hr))
    exact ⟨fun hxy hyz ↦ superRowInsert_knuth_rule1 ε (hrows row mem_cons_self) rows ih₁ ih₂
      hxy hyz, fun hxy hyz ↦ superRowInsert_knuth_rule2 ε (hrows row mem_cons_self) rows ih₂
      hxy hyz⟩

/-- An elementary super Knuth step preserves the super insertion tableau `(superRS ε _).1`. -/
theorem superRS_fst_eq_of_superKnuthStep {ε : α → ZMod 2} {u v : List α}
    (h : SuperKnuthStep ε u v) : (superRS ε u).1 = (superRS ε v).1 := by
  cases h with
  | swap_xzy p q hxy hyz =>
    have hkn := (superRowInsert_knuth_pair ε (superRS ε p).1
      (isSuperTableauRows_superRS_fst ε p).isSuperRow).1 hxy hyz
    rw [superRS_fst_append, superRS_fst_append, superRS_fst_append, superRS_fst_append]
    simp only [foldl_cons, foldl_nil, hkn]
  | swap_yxz p q hxy hyz =>
    have hkn := (superRowInsert_knuth_pair ε (superRS ε p).1
      (isSuperTableauRows_superRS_fst ε p).isSuperRow).2 hxy hyz
    rw [superRS_fst_append, superRS_fst_append, superRS_fst_append, superRS_fst_append]
    simp only [foldl_cons, foldl_nil, hkn]

/-- Super plactic equivalence preserves `(superRS ε _).1`. -/
theorem superRS_fst_eq_of_superPlacticRel {ε : α → ZMod 2} {u v : List α}
    (h : SuperPlacticRel ε u v) : (superRS ε u).1 = (superRS ε v).1 := by
  induction h with
  | rel _ _ hs => exact superRS_fst_eq_of_superKnuthStep hs
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem superPlacticRel_suffix_move (ε : α → ZMod 2) {x y : α} (hxy : superColRel ε x y)
    (after : List α) (hrow : (y :: after).IsSuperRow ε) :
    SuperPlacticRel ε (y :: after ++ [x]) (y :: x :: after) := by
  induction after using reverseRecOn with
  | nil => exact .refl ε _
  | append_singleton after z ih =>
    have hrow' : (y :: after).IsSuperRow ε := hrow.sublist (by simp)
    have hne : y :: after ≠ [] := List.cons_ne_nil _ _
    set p := (y :: after).getLast hne
    have hlast : (y :: after).dropLast ++ [p] = y :: after := dropLast_concat_getLast hne
    have hpz : superRowRel ε p z := by
      have hr := hrow
      rw [show y :: (after ++ [z]) = (y :: after) ++ [z] by simp, isSuperRow_def,
        pairwise_append] at hr; exact hr.2.2 p (getLast_mem hne) z mem_cons_self
    have hxp : superColRel ε x p := (mem_cons.mp (getLast_mem hne)).elim
      (fun hpy ↦ by rw [show p = y from hpy]; exact hxy)
      fun hpa ↦ superColRel_of_lt
        (lt_of_superColRel_of_superRowRel hxy ((isSuperRow_cons.mp hrow').1 p hpa))
    have h1 : (y :: (after ++ [z])) ++ [x] = (y :: after).dropLast ++ [p, z, x] := by
      rw [← cons_append, ← hlast]; simp
    have h2 : (y :: after ++ [x]) ++ [z] = (y :: after).dropLast ++ [p, x, z] := by
      rw [← hlast]; simp
    refine (?_ : SuperPlacticRel ε _ ((y :: after ++ [x]) ++ [z])).trans
      (by simpa [append_assoc] using (ih hrow').append_right [z])
    rw [h1, h2]; exact (superPlacticRel_yxz_yzx hxp hpz).symm.append_left _

private theorem superPlacticRel_prefix_move (ε : α → ZMod 2) {x y : α} (hxy : superColRel ε x y)
    (before : List α) (hrow : before.IsSuperRow ε) (hpre : ∀ z ∈ before, superRowRel ε z x) :
    SuperPlacticRel ε (before ++ [y, x]) (y :: before ++ [x]) := by
  induction before with
  | nil => exact .refl ε _
  | cons b before ih =>
    refine ((ih (isSuperRow_cons.mp hrow).2
      fun z hz ↦ hpre z (mem_cons_of_mem _ hz)).append_left [b]).trans ?_
    cases before with
    | nil => exact superPlacticRel_xzy_zxy (hpre b mem_cons_self) hxy
    | cons c before' =>
      exact (superPlacticRel_xzy_zxy ((isSuperRow_cons.mp hrow).1 c mem_cons_self)
        (superColRel_of_lt (lt_of_superRowRel_of_superColRel
          (hpre c (mem_cons_of_mem _ mem_cons_self)) hxy))).append_right (before' ++ [x])
/-- Single-row bumping preserves super plactic equivalence. -/
theorem superPlacticRel_rowBump (ε : α → ZMod 2) {row : List α} (hrow : row.IsSuperRow ε)
    (x : α) :
    match (superRowBump ε x row).2 with
    | none => row ++ [x] = (superRowBump ε x row).1
    | some y => SuperPlacticRel ε (row ++ [x]) (y :: (superRowBump ε x row).1) := by
  cases hb : (superRowBump ε x row).2 with
  | none =>
    dsimp only; exact (congrArg Prod.fst (superRowBump_of_forall_rowRel ε x row
      ((superRowBump_snd_eq_none_iff ε x row).mp hb))).symm
  | some y =>
    dsimp only; obtain ⟨before, after, hrow_eq, hres, hpre, hxy⟩ := superRowBump_split hb
    have hr := hrow; rw [hrow_eq, isSuperRow_def, pairwise_append] at hr; rw [hres, hrow_eq]
    have h1 := (superPlacticRel_suffix_move ε hxy after hr.2.1).append_left before
    have h2 := (superPlacticRel_prefix_move ε hxy before hr.1 hpre).append_right after
    simp only [append_assoc, cons_append, nil_append] at h1 h2 ⊢; exact h1.trans h2
/-- Appending `x` to `rows.reverse.flatten` gives `(superRowInsert ε x rows).reverse.flatten`. -/
theorem superPlacticRel_rowReading_append_singleton (ε : α → ZMod 2) {rows : List (List α)}
    (hrows : ∀ row ∈ rows, row.IsSuperRow ε) (x : α) :
    SuperPlacticRel ε (rows.reverse.flatten ++ [x])
      (superRowInsert ε x rows).reverse.flatten := by
  induction rows generalizing x with
  | nil => simp [SuperPlacticRel.refl]
  | cons row rows ih =>
    have hsingle := superPlacticRel_rowBump ε (hrows row mem_cons_self) x
    cases hb : (superRowBump ε x row).2 with
    | none =>
      rw [hb] at hsingle; rw [superRowInsert_cons_of_eq_none ε rows hb]
      simp [append_assoc, hsingle, SuperPlacticRel.refl]
    | some y =>
      rw [hb] at hsingle; rw [superRowInsert_cons_of_eq_some ε rows hb]
      simp only [reverse_cons, flatten_append, flatten_singleton]
      have h1 : SuperPlacticRel ε (rows.reverse.flatten ++ row ++ [x])
          ((rows.reverse.flatten ++ [y]) ++ (superRowBump ε x row).1) := by
        simpa [append_assoc] using hsingle.append_left rows.reverse.flatten
      exact h1.trans ((ih (fun r hr ↦ hrows r (mem_cons_of_mem _ hr)) y).append_right _)
/-- Every word is super plactic equivalent to the row reading word of its insertion tableau. -/
theorem superPlacticRel_to_rowReading (ε : α → ZMod 2) (w : List α) :
    SuperPlacticRel ε w (superRS ε w).1.reverse.flatten := by
  induction w using reverseRecOn with
  | nil => simp [SuperPlacticRel.refl]
  | append_singleton w x ih =>
    rw [superRS_append_singleton]
    exact (ih.append_right [x]).trans (superPlacticRel_rowReading_append_singleton ε
      (isSuperTableauRows_superRS_fst ε w).isSuperRow x)
/-- **Cross-section property** (row-list form): two words are super plactic equivalent iff they
have the same super insertion tableau rows. -/
theorem crossSectionProperty_rows (ε : α → ZMod 2) (u v : List α) :
    SuperPlacticRel ε u v ↔ (superRS ε u).1 = (superRS ε v).1 := by
  refine ⟨superRS_fst_eq_of_superPlacticRel, fun h ↦ ?_⟩
  have hu := superPlacticRel_to_rowReading ε u; rw [h] at hu
  exact hu.trans (superPlacticRel_to_rowReading ε v).symm
/-- Criterion for equality in `Σ μ : YoungDiagram, SuperTableau ε μ` via row lists. -/
theorem sigma_superTableau_eq_iff_toRows {ε : α → ZMod 2} {μ₁ μ₂ : YoungDiagram}
    {t₁ : SuperTableau ε μ₁} {t₂ : SuperTableau ε μ₂} :
    (⟨μ₁, t₁⟩ : Σ μ : YoungDiagram, SuperTableau ε μ) = ⟨μ₂, t₂⟩ ↔ t₁.toRows = t₂.toRows := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨rfl, h'⟩ := Sigma.ext_iff.mp h; cases eq_of_heq h'; rfl
  · have hμ : μ₁ = μ₂ := YoungDiagram.rowLen_injective (funext fun i ↦ by
      rw [← length_getD_toRows t₁, ← length_getD_toRows t₂, h])
    subst hμ; exact congrArg (Sigma.mk _) (SuperTableau.toRows_injective h)
/-- **Cross-section property** (diagram-tableau form): two words are super plactic equivalent iff
they have the same super insertion tableau. -/
theorem crossSectionProperty (ε : α → ZMod 2) (u v : List α) :
    SuperPlacticRel ε u v ↔
      (⟨SuperTableau.wordShape ε u, SuperTableau.ofWord ε u⟩ :
        Σ μ : YoungDiagram, SuperTableau ε μ) =
        ⟨SuperTableau.wordShape ε v, SuperTableau.ofWord ε v⟩ := by
  rw [crossSectionProperty_rows, sigma_superTableau_eq_iff_toRows]; simp
private theorem foldl_superRowInsert_isSuperRow_append (ε : α → ZMod 2) {p q : List α}
    (hpq : (p ++ q).IsSuperRow ε) (tail : List (List α)) :
    q.foldl (fun R x ↦ superRowInsert ε x R) (p :: tail) = (p ++ q) :: tail := by
  induction q generalizing p with
  | nil => simp
  | cons x q ih =>
    have hpx : ∀ z ∈ p, superRowRel ε z x := by
      have hr := hpq; rw [isSuperRow_def, pairwise_append] at hr
      exact fun z hz ↦ hr.2.2 z hz x mem_cons_self
    rw [foldl_cons, superRowInsert_cons_of_eq_none ε tail
      ((superRowBump_snd_eq_none_iff ε x p).mpr hpx), superRowBump_of_forall_rowRel ε x p hpx]
    simpa [append_assoc] using ih (p := p ++ [x]) (by simpa [append_assoc] using hpq)
private theorem foldl_superRowInsert_take_of_above (ε : α → ZMod 2) {r₀ r₁ : List α}
    (hr₀ : r₀.IsSuperRow ε) (hab : r₀.IsSuperRowAbove ε r₁) (rest : List (List α))
    {k : ℕ} (hk : k ≤ r₁.length) :
    (r₀.take k).foldl (fun R x ↦ superRowInsert ε x R) (r₁ :: rest) =
      (r₀.take k ++ r₁.drop k) :: (r₁.take k).foldl (fun R x ↦ superRowInsert ε x R) rest := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < r₁.length := hk; have hk0_lt : k < r₀.length := hk_lt.trans_le hab.length_le
    have ht0 := take_succ_eq hk0_lt; have ht1 := take_succ_eq hk_lt
    have hpre : ∀ z ∈ r₀.take k, superRowRel ε z r₀[k] := by
      intro z hz; obtain ⟨j, hj, rfl⟩ := mem_iff_getElem.mp hz
      have hj_k : j < k := by simpa [hk0_lt.le] using hj
      simpa [getElem_take] using
        List.pairwise_iff_getElem.mp hr₀ j k (hj_k.trans hk0_lt) hk0_lt hj_k
    have hbump : superRowBump ε r₀[k] (r₀.take k ++ r₁.drop k) =
        (r₀.take (k + 1) ++ r₁.drop (k + 1), some r₁[k]) := by
      rw [drop_eq_getElem_cons hk_lt, superRowBump_append ε r₀[k] (r₀.take k) _ hpre,
        superRowBump_cons_of_colRel _ (hab.getElem_colRel k hk0_lt hk_lt), ht0]
      simp only [append_assoc, singleton_append]
    conv_lhs => rw [ht0]
    rw [foldl_append, foldl_cons, foldl_nil, ih (Nat.le_of_succ_le hk),
      superRowInsert_cons_of_eq_some _ _ (congrArg Prod.snd hbump), congrArg Prod.fst hbump,
      ht1, foldl_append, foldl_cons, foldl_nil]
private theorem foldl_superRowInsert_rowReading (ε : α → ZMod 2) :
    ∀ l : List (List α), l.IsSuperTableauRows ε →
      l.reverse.flatten.foldl (fun R x ↦ superRowInsert ε x R) [] = l
  | [], _ => by simp
  | [r₀], hl => by
    obtain ⟨hne, hr₀, _, _⟩ := isSuperTableauRows_cons.mp hl
    rcases exists_cons_of_ne_nil hne with ⟨a, r₀', rfl⟩
    have h := foldl_superRowInsert_isSuperRow_append ε (p := [a]) hr₀ []
    rw [singleton_append] at h; simpa [foldl_cons, superRowInsert_nil] using h
  | r₀ :: r₁ :: rest', hl => by
    obtain ⟨_, hr₀, hab, hrest⟩ := isSuperTableauRows_cons.mp hl
    dsimp only [headD_cons] at hab
    have ih1 := foldl_superRowInsert_rowReading ε (r₁ :: rest') hrest
    have ih2 := foldl_superRowInsert_rowReading ε rest' hrest.tail
    have hr₁ : r₁.foldl (fun R x ↦ superRowInsert ε x R) rest' = r₁ :: rest' := by
      simpa [reverse_cons, flatten_append, flatten_singleton, foldl_append, ih2] using ih1
    have htake : r₀ = r₀.take r₁.length ++ r₀.drop r₁.length := (take_append_drop _ _).symm
    rw [reverse_cons, flatten_append, flatten_singleton, foldl_append, ih1]
    conv_lhs => rw [htake, foldl_append]
    rw [foldl_superRowInsert_take_of_above ε hr₀ hab rest' le_rfl, drop_length, append_nil,
      take_length, hr₁, foldl_superRowInsert_isSuperRow_append ε (htake ▸ hr₀) (r₁ :: rest'),
      ← htake]
/-- **Row-reading recovery**: inserting `rows.reverse.flatten` reconstructs `rows`. -/
theorem superRS_fst_rowReading (ε : α → ZMod 2) {rows : List (List α)}
    (hrows : rows.IsSuperTableauRows ε) : (superRS ε rows.reverse.flatten).1 = rows := by
  rw [superRS_fst_eq_foldl]; exact foldl_superRowInsert_rowReading ε rows hrows
/-- Column reading word and row reading word of any super tableau are super plactic equivalent. -/
theorem superPlacticRel_colReading_rowReading {ε : α → ZMod 2} {μ : YoungDiagram}
    (T : SuperTableau ε μ) : SuperPlacticRel ε T.colReading T.toRows.reverse.flatten := by
  rw [crossSectionProperty_rows, T.superRS_fst_colReading,
    superRS_fst_rowReading ε T.isSuperTableauRows_toRows]
/-- Every word `w` is super plactic equivalent to `(ofWord ε w).colReading`. -/
theorem superPlacticRel_self_colReading (ε : α → ZMod 2) (w : List α) :
    SuperPlacticRel ε w (SuperTableau.ofWord ε w).colReading := by
  rw [crossSectionProperty_rows, SuperTableau.superRS_fst_colReading, SuperTableau.toRows_ofWord]
/-- `(T.rowInsert x).colReading` is super plactic equivalent to `T.colReading ++ [x]`. -/
theorem superPlacticRel_rowInsert_colReading {ε : α → ZMod 2} {μ : YoungDiagram}
    (T : SuperTableau ε μ) (x : α) :
    SuperPlacticRel ε (T.rowInsert x).colReading (T.colReading ++ [x]) := by
  rw [crossSectionProperty_rows, SuperTableau.superRS_fst_colReading, T.toRows_rowInsert,
    superRS_fst_append, SuperTableau.superRS_fst_colReading, foldl_cons, foldl_nil]
end CrossSection

/-! ### Section 2.3 (cont.): Internal Tableau Product and Monoid Isomorphism -/
section TableauProduct
variable {α : Type*} [LinearOrder α]
/-- Internal product $t_1 \star_{\mathbf{Yt}(\Sigma)} t_2 := (t_1 \leftarrow \mathbf{R}(t_2))$. -/
def tableauMul {ε : α → ZMod 2} {μ₁ μ₂ : YoungDiagram}
    (t₁ : SuperTableau ε μ₁) (t₂ : SuperTableau ε μ₂) :
    SuperTableau ε (SuperTableau.wordShape ε (t₁.colReading ++ t₂.colReading)) :=
  SuperTableau.ofWord ε (t₁.colReading ++ t₂.colReading)
/-- Explicit unfolding of `tableauMul`. -/
theorem tableauMul_def {ε : α → ZMod 2} {μ₁ μ₂ : YoungDiagram}
    (t₁ : SuperTableau ε μ₁) (t₂ : SuperTableau ε μ₂) :
    tableauMul t₁ t₂ = SuperTableau.ofWord ε (t₁.colReading ++ t₂.colReading) := by
  unfold tableauMul; rfl
@[simp] theorem toRows_tableauMul {ε : α → ZMod 2} {μ₁ μ₂ : YoungDiagram}
    (t₁ : SuperTableau ε μ₁) (t₂ : SuperTableau ε μ₂) :
    (tableauMul t₁ t₂).toRows = (superRS ε (t₁.colReading ++ t₂.colReading)).1 := by
  rw [tableauMul_def, SuperTableau.toRows_ofWord]
/-- `tableauMul t₁ t₂` agrees with iteratively row-inserting `t₂.colReading` into `t₁.toRows`. -/
theorem toRows_tableauMul_eq_foldl {ε : α → ZMod 2} {μ₁ μ₂ : YoungDiagram}
    (t₁ : SuperTableau ε μ₁) (t₂ : SuperTableau ε μ₂) :
    (tableauMul t₁ t₂).toRows =
      t₂.colReading.foldl (fun rows x ↦ superRowInsert ε x rows) t₁.toRows := by
  rw [toRows_tableauMul, superRS_fst_append, SuperTableau.superRS_fst_colReading]
/-- Internal product $\star_{\mathbf{Yt}(\Sigma)}$ on `Σ μ, SuperTableau ε μ`. -/
def tableauStar {ε : α → ZMod 2} (p q : Σ μ : YoungDiagram, SuperTableau ε μ) :
    Σ μ : YoungDiagram, SuperTableau ε μ :=
  ⟨SuperTableau.wordShape ε (p.2.colReading ++ q.2.colReading), tableauMul p.2 q.2⟩
/-- Explicit unfolding of `tableauStar`. -/
theorem tableauStar_def {ε : α → ZMod 2} (p q : Σ μ : YoungDiagram, SuperTableau ε μ) :
    tableauStar p q =
      ⟨SuperTableau.wordShape ε (p.2.colReading ++ q.2.colReading), tableauMul p.2 q.2⟩ := by
  unfold tableauStar; rfl
@[simp] theorem toRows_tableauStar {ε : α → ZMod 2}
    (p q : Σ μ : YoungDiagram, SuperTableau ε μ) :
    (tableauStar p q).2.toRows = (superRS ε (p.2.colReading ++ q.2.colReading)).1 := by
  rw [tableauStar_def, toRows_tableauMul]
theorem tableauStar_one_left {ε : α → ZMod 2} (p : Σ μ : YoungDiagram, SuperTableau ε μ) :
    tableauStar ⟨⊥, emptyTableau ε⟩ p = p := by
  rcases p with ⟨μ, t⟩
  rw [sigma_superTableau_eq_iff_toRows, toRows_tableauStar, colReading_emptyTableau, nil_append,
    SuperTableau.superRS_fst_colReading]
theorem tableauStar_one_right {ε : α → ZMod 2} (p : Σ μ : YoungDiagram, SuperTableau ε μ) :
    tableauStar p ⟨⊥, emptyTableau ε⟩ = p := by
  rcases p with ⟨μ, t⟩
  rw [sigma_superTableau_eq_iff_toRows, toRows_tableauStar, colReading_emptyTableau, append_nil,
    SuperTableau.superRS_fst_colReading]
theorem tableauStar_assoc {ε : α → ZMod 2} (p q r : Σ μ : YoungDiagram, SuperTableau ε μ) :
    tableauStar (tableauStar p q) r = tableauStar p (tableauStar q r) := by
  rw [sigma_superTableau_eq_iff_toRows, toRows_tableauStar, toRows_tableauStar,
    ← crossSectionProperty_rows]
  have h1 := (superPlacticRel_self_colReading ε
    (p.2.colReading ++ q.2.colReading)).symm.append_right r.2.colReading
  have h2 := (superPlacticRel_self_colReading ε
    (q.2.colReading ++ r.2.colReading)).symm.append_left p.2.colReading
  rw [← append_assoc] at h2; rw [tableauStar_def, tableauStar_def, tableauMul_def, tableauMul_def]
  exact h1.trans h2.symm
/-- Scoped `Monoid` instance on `Σ μ : YoungDiagram, SuperTableau ε μ` under `tableauStar`. -/
scoped instance instMonoidSigmaSuperTableau (ε : α → ZMod 2) :
    Monoid (Σ μ : YoungDiagram, SuperTableau ε μ) where
  one := ⟨⊥, emptyTableau ε⟩; mul := tableauStar
  mul_assoc := tableauStar_assoc; one_mul := tableauStar_one_left
  mul_one := tableauStar_one_right
theorem sigma_one_def (ε : α → ZMod 2) :
    (1 : Σ μ : YoungDiagram, SuperTableau ε μ) = ⟨⊥, emptyTableau ε⟩ := by
  change (instMonoidSigmaSuperTableau ε).one = ⟨⊥, emptyTableau ε⟩
  unfold instMonoidSigmaSuperTableau; rfl
theorem sigma_mul_def {ε : α → ZMod 2} (p q : Σ μ : YoungDiagram, SuperTableau ε μ) :
    p * q = tableauStar p q := by
  change (instMonoidSigmaSuperTableau ε).mul p q = tableauStar p q
  unfold instMonoidSigmaSuperTableau; rfl
/-- **Monoid isomorphism** $(\mathbf{Yt}(\Sigma), \star) \simeq^* \mathbf{P}(\Sigma)$ between
super tableaux under internal product and the super plactic monoid. -/
def tableauMonoidEquiv (ε : α → ZMod 2) :
    (Σ μ : YoungDiagram, SuperTableau ε μ) ≃* SuperPlacticMonoid ε where
  toFun p := SuperPlacticMonoid.mk ε p.2.colReading
  invFun := SuperPlacticMonoid.lift
    (fun w ↦ ⟨SuperTableau.wordShape ε w, SuperTableau.ofWord ε w⟩)
    fun _ _ h ↦ (crossSectionProperty ε _ _).mp h
  left_inv p := by
    rcases p with ⟨μ, t⟩; rw [SuperPlacticMonoid.lift_mk, sigma_superTableau_eq_iff_toRows]; simp
  right_inv x := by
    induction x using SuperPlacticMonoid.ind with | h w =>
    rw [SuperPlacticMonoid.lift_mk, SuperPlacticMonoid.mk_eq_mk]
    exact (superPlacticRel_self_colReading ε w).symm
  map_mul' p q := by
    rw [sigma_mul_def, tableauStar_def, tableauMul_def, SuperPlacticMonoid.mul_def,
      SuperPlacticMonoid.mk_eq_mk]
    exact (superPlacticRel_self_colReading ε (p.2.colReading ++ q.2.colReading)).symm
@[simp] theorem tableauMonoidEquiv_apply (ε : α → ZMod 2)
    (p : Σ μ : YoungDiagram, SuperTableau ε μ) :
    tableauMonoidEquiv ε p = SuperPlacticMonoid.mk ε p.2.colReading := by
  unfold tableauMonoidEquiv; rfl
@[simp] theorem tableauMonoidEquiv_symm_apply (ε : α → ZMod 2) (w : List α) :
    (tableauMonoidEquiv ε).symm (SuperPlacticMonoid.mk ε w) =
      ⟨SuperTableau.wordShape ε w, SuperTableau.ofWord ε w⟩ := by
  unfold tableauMonoidEquiv; simp
end TableauProduct

/-! ### Section 2.3 (cont.): Largest and Smallest Letter Removal Invariance -/
section LargestSmallest
variable {α : Type*} [LinearOrder α]

/-- Filtering by an order-convex predicate `p : α → Bool` preserves `SuperKnuthStep ε`. -/
theorem superKnuthStep_filter_of_orderConvex {ε : α → ZMod 2} (p : α → Bool)
    (hp : ∀ a b c : α, a ≤ b → b ≤ c → p a = true → p c = true → p b = true)
    {u v : List α} (h : SuperKnuthStep ε u v) : SuperPlacticRel ε (u.filter p) (v.filter p) := by
  cases h with
  | @swap_xzy l r x y z hxy hyz =>
    simp only [List.filter_append]
    by_cases hpx : p x = true <;> by_cases hpz : p z = true
    · simp only [List.filter_cons, hpx, hpz, hp x y z hxy.le hyz.le hpx hpz, List.filter_nil,
        ite_true]
      exact ((superPlacticRel_xzy_zxy hxy hyz).append_left _).append_right _
    all_goals simp [List.filter_cons, hpx, hpz, SuperPlacticRel.refl]
  | @swap_yxz l r x y z hxy hyz =>
    simp only [List.filter_append]
    by_cases hpx : p x = true <;> by_cases hpz : p z = true
    · simp only [List.filter_cons, hpx, hpz, hp x y z hxy.le hyz.le hpx hpz, List.filter_nil,
        ite_true]
      exact ((superPlacticRel_yxz_yzx hxy hyz).append_left _).append_right _
    all_goals simp [List.filter_cons, hpx, hpz, SuperPlacticRel.refl]

/-- Order-convex interval filtering preserves `SuperPlacticRel ε`. -/
theorem superPlacticRel_filter_of_orderConvex {ε : α → ZMod 2} (p : α → Bool)
    (hp : ∀ a b c : α, a ≤ b → b ≤ c → p a = true → p c = true → p b = true)
    {u v : List α} (h : SuperPlacticRel ε u v) : SuperPlacticRel ε (u.filter p) (v.filter p) := by
  induction h with
  | rel _ _ hs => exact superKnuthStep_filter_of_orderConvex p hp hs
  | refl _ => exact .refl ε _ | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Removing all letters `< c` preserves `SuperPlacticRel ε`. -/
theorem superPlacticRel_filter_ge {ε : α → ZMod 2} (c : α) {u v : List α}
    (h : SuperPlacticRel ε u v) :
    SuperPlacticRel ε (u.filter fun a ↦ decide (c ≤ a)) (v.filter fun a ↦ decide (c ≤ a)) :=
  superPlacticRel_filter_of_orderConvex _
    (fun _ _ _ hab _ ha _ ↦ decide_eq_true (le_trans (of_decide_eq_true ha) hab)) h
/-- Removing all letters `≤ c` preserves `SuperPlacticRel ε`. -/
theorem superPlacticRel_filter_gt {ε : α → ZMod 2} (c : α) {u v : List α}
    (h : SuperPlacticRel ε u v) :
    SuperPlacticRel ε (u.filter fun a ↦ decide (c < a)) (v.filter fun a ↦ decide (c < a)) :=
  superPlacticRel_filter_of_orderConvex _
    (fun _ _ _ hab _ ha _ ↦ decide_eq_true (lt_of_lt_of_le (of_decide_eq_true ha) hab)) h
/-- Removing all letters `> c` preserves `SuperPlacticRel ε`. -/
theorem superPlacticRel_filter_le {ε : α → ZMod 2} (c : α) {u v : List α}
    (h : SuperPlacticRel ε u v) :
    SuperPlacticRel ε (u.filter fun a ↦ decide (a ≤ c)) (v.filter fun a ↦ decide (a ≤ c)) :=
  superPlacticRel_filter_of_orderConvex _
    (fun _ _ _ _ hbc _ hc ↦ decide_eq_true (le_trans hbc (of_decide_eq_true hc))) h
/-- Removing all letters `≥ c` preserves `SuperPlacticRel ε`. -/
theorem superPlacticRel_filter_lt {ε : α → ZMod 2} (c : α) {u v : List α}
    (h : SuperPlacticRel ε u v) :
    SuperPlacticRel ε (u.filter fun a ↦ decide (a < c)) (v.filter fun a ↦ decide (a < c)) :=
  superPlacticRel_filter_of_orderConvex _
    (fun _ _ _ _ hbc _ hc ↦ decide_eq_true (lt_of_le_of_lt hbc (of_decide_eq_true hc))) h

/-- Remove all occurrences of the largest letter appearing in `w` (`[]` on `[]`). -/
def eraseMaxStep : List α → List α
  | [] => [] | a :: t => (a :: t).filter fun x ↦ decide (x ≠ t.foldl max a)
/-- Remove all occurrences of the smallest letter appearing in `w` (`[]` on `[]`). -/
def eraseMinStep : List α → List α
  | [] => [] | a :: t => (a :: t).filter fun x ↦ decide (x ≠ t.foldl min a)
/-- Explicit unfolding of `eraseMaxStep`. -/
theorem eraseMaxStep_def (w : List α) : eraseMaxStep w = match w with
    | [] => [] | a :: t => (a :: t).filter fun x ↦ decide (x ≠ t.foldl max a) := by
  unfold eraseMaxStep; rfl
/-- Explicit unfolding of `eraseMinStep`. -/
theorem eraseMinStep_def (w : List α) : eraseMinStep w = match w with
    | [] => [] | a :: t => (a :: t).filter fun x ↦ decide (x ≠ t.foldl min a) := by
  unfold eraseMinStep; rfl
@[simp] theorem eraseMaxStep_nil : eraseMaxStep ([] : List α) = [] := by unfold eraseMaxStep; rfl
@[simp] theorem eraseMinStep_nil : eraseMinStep ([] : List α) = [] := by unfold eraseMinStep; rfl

omit [LinearOrder α] in
private theorem foldl_op_mem {op : α → α → α} (hop : ∀ a b, op a b = a ∨ op a b = b)
    (a : α) (t : List α) : t.foldl op a ∈ a :: t := by
  induction t generalizing a with
  | nil => simp
  | cons b t ih =>
    rw [foldl_cons]; rcases mem_cons.mp (ih (op a b)) with h | h
    · rw [h]; rcases hop a b with h1 | h1 <;> simp [h1]
    · exact mem_cons_of_mem _ (mem_cons_of_mem _ h)

omit [LinearOrder α] in
private theorem rel_foldl_op {R : α → α → Prop} (hrefl : ∀ x, R x x)
    (htrans : ∀ {x y z}, R x y → R y z → R x z) {op : α → α → α}
    (hop : ∀ a b, R a (op a b) ∧ R b (op a b)) {a : α} {t : List α} {x : α}
    (hx : x ∈ a :: t) : R x (t.foldl op a) := by
  have hself : ∀ (y : α) (l : List α), R y (l.foldl op y) := fun y l ↦ by
    induction l generalizing y with
    | nil => exact hrefl y | cons c l ihl => exact htrans (hop y c).1 (ihl (op y c))
  induction t generalizing a with
  | nil => rw [mem_singleton] at hx; subst hx; exact hrefl _
  | cons b t ih =>
    rw [foldl_cons]; rcases mem_cons.mp hx with rfl | hx
    · exact htrans (hop _ b).1 (hself _ t)
    · exact (mem_cons.mp hx).elim (fun h ↦ h ▸ htrans (hop a _).2 (hself _ t))
        fun h ↦ ih (mem_cons_of_mem _ h)

private theorem foldl_max_mem (a : α) (t : List α) : t.foldl max a ∈ a :: t :=
  foldl_op_mem (fun x y ↦ (le_total x y).elim (fun h ↦ Or.inr (max_eq_right h))
    (fun h ↦ Or.inl (max_eq_left h))) a t
private theorem le_foldl_max {a : α} {t : List α} {x : α} (hx : x ∈ a :: t) :
    x ≤ t.foldl max a :=
  rel_foldl_op (fun _ ↦ le_rfl) le_trans (fun a b ↦ ⟨le_max_left a b, le_max_right a b⟩) hx
private theorem foldl_min_mem (a : α) (t : List α) : t.foldl min a ∈ a :: t :=
  foldl_op_mem (fun x y ↦ (le_total x y).elim (fun h ↦ Or.inl (min_eq_left h))
    (fun h ↦ Or.inr (min_eq_right h))) a t
private theorem foldl_min_le {a : α} {t : List α} {x : α} (hx : x ∈ a :: t) :
    t.foldl min a ≤ x :=
  rel_foldl_op (R := fun x y ↦ y ≤ x) (fun _ ↦ le_rfl) (fun h1 h2 ↦ h2.trans h1)
    (fun a b ↦ ⟨min_le_left a b, min_le_right a b⟩) hx

private theorem eraseMaxStep_eq_filter_lt (a : α) (t : List α) :
    eraseMaxStep (a :: t) = (a :: t).filter fun x ↦ decide (x < t.foldl max a) := by
  rw [eraseMaxStep_def]; exact List.filter_congr fun x hx ↦ by
    simp only [decide_eq_decide]; exact ⟨fun hne ↦ lt_of_le_of_ne (le_foldl_max hx) hne, ne_of_lt⟩
private theorem eraseMinStep_eq_filter_gt (a : α) (t : List α) :
    eraseMinStep (a :: t) = (a :: t).filter fun x ↦ decide (t.foldl min a < x) := by
  rw [eraseMinStep_def]; exact List.filter_congr fun x hx ↦ by
    simp only [decide_eq_decide]
    exact ⟨fun hne ↦ lt_of_le_of_ne (foldl_min_le hx) hne.symm, ne_of_gt⟩

/-- Removing all occurrences of the largest letter preserves `SuperPlacticRel ε`. -/
theorem superPlacticRel_eraseMaxStep {ε : α → ZMod 2} {u v : List α}
    (h : SuperPlacticRel ε u v) : SuperPlacticRel ε (eraseMaxStep u) (eraseMaxStep v) := by
  rcases u with _ | ⟨a, tu⟩
  · obtain rfl : v = [] := List.perm_nil.mp h.perm.symm; exact .refl ε []
  · rcases v with _ | ⟨b, tv⟩
    · exact absurd (List.perm_nil.mp h.perm) (List.cons_ne_nil _ _)
    · rw [eraseMaxStep_eq_filter_lt, eraseMaxStep_eq_filter_lt, le_antisymm
        (le_foldl_max (h.perm.subset (foldl_max_mem a tu)))
        (le_foldl_max (h.perm.symm.subset (foldl_max_mem b tv)))]
      exact superPlacticRel_filter_lt _ h
/-- Removing all occurrences of the smallest letter preserves `SuperPlacticRel ε`. -/
theorem superPlacticRel_eraseMinStep {ε : α → ZMod 2} {u v : List α}
    (h : SuperPlacticRel ε u v) : SuperPlacticRel ε (eraseMinStep u) (eraseMinStep v) := by
  rcases u with _ | ⟨a, tu⟩
  · obtain rfl : v = [] := List.perm_nil.mp h.perm.symm; exact .refl ε []
  · rcases v with _ | ⟨b, tv⟩
    · exact absurd (List.perm_nil.mp h.perm) (List.cons_ne_nil _ _)
    · rw [eraseMinStep_eq_filter_gt, eraseMinStep_eq_filter_gt, le_antisymm
        (foldl_min_le (h.perm.symm.subset (foldl_min_mem b tv)))
        (foldl_min_le (h.perm.subset (foldl_min_mem a tu)))]
      exact superPlacticRel_filter_gt _ h
/-- **Largest and smallest letter removal invariance**: iteratively removing the `i` largest
distinct letters and `j` smallest distinct letters preserves `SuperPlacticRel ε`. -/
theorem largestSmallest_invariance {ε : α → ZMod 2} (i j : ℕ) {u v : List α}
    (h : SuperPlacticRel ε u v) :
    SuperPlacticRel ε (eraseMaxStep^[i] (eraseMinStep^[j] u))
      (eraseMaxStep^[i] (eraseMinStep^[j] v)) := by
  have hj : SuperPlacticRel ε (eraseMinStep^[j] u) (eraseMinStep^[j] v) := by
    induction j with
    | zero => exact h
    | succ j ih => simpa only [Function.iterate_succ_apply'] using superPlacticRel_eraseMinStep ih
  induction i with
  | zero => exact hj
  | succ i ih => simpa only [Function.iterate_succ_apply'] using superPlacticRel_eraseMaxStep ih
/-- Commutativity of `eraseMaxStep` and `eraseMinStep`. -/
theorem eraseMaxStep_eraseMinStep_comm (w : List α) :
    eraseMaxStep (eraseMinStep w) = eraseMinStep (eraseMaxStep w) := by
  rcases w with _ | ⟨a, t⟩
  · simp
  · rcases (le_foldl_max (foldl_min_mem a t)).lt_or_eq with hlt | heq
    · have hmx_mem : t.foldl max a ∈ eraseMinStep (a :: t) := by
        rw [eraseMinStep_def]
        exact List.mem_filter.mpr ⟨foldl_max_mem a t, decide_eq_true hlt.ne'⟩
      rcases exists_cons_of_ne_nil (List.ne_nil_of_mem hmx_mem) with ⟨b, t', hbt'⟩
      have hmx' : t'.foldl max b = t.foldl max a := le_antisymm
        (by have h := foldl_max_mem b t'; rw [← hbt', eraseMinStep_def, List.mem_filter] at h
            exact le_foldl_max h.1) (le_foldl_max (hbt' ▸ hmx_mem))
      have hmn_mem : t.foldl min a ∈ eraseMaxStep (a :: t) := by
        rw [eraseMaxStep_def]
        exact List.mem_filter.mpr ⟨foldl_min_mem a t, decide_eq_true hlt.ne⟩
      rcases exists_cons_of_ne_nil (List.ne_nil_of_mem hmn_mem) with ⟨c, s', hcs'⟩
      have hmn' : s'.foldl min c = t.foldl min a := le_antisymm (foldl_min_le (hcs' ▸ hmn_mem))
        (by have h := foldl_min_mem c s'; rw [← hcs', eraseMaxStep_def, List.mem_filter] at h
            exact foldl_min_le h.1)
      rw [hbt', eraseMaxStep_eq_filter_lt, hmx', ← hbt', eraseMinStep_eq_filter_gt,
        hcs', eraseMinStep_eq_filter_gt, hmn', ← hcs', eraseMaxStep_eq_filter_lt,
        List.filter_filter, List.filter_filter]
      exact List.filter_congr fun x _ ↦ by simp [Bool.and_comm]
    · have hmin_nil : eraseMinStep (a :: t) = [] := by
        rw [eraseMinStep_def, List.filter_eq_nil_iff]; intro x hx
        simp [le_antisymm ((le_foldl_max hx).trans heq.symm.le) (foldl_min_le hx)]
      have hmax_nil : eraseMaxStep (a :: t) = [] := by
        rw [eraseMaxStep_def, List.filter_eq_nil_iff]; intro x hx
        simp [le_antisymm (le_foldl_max hx) (heq.symm.le.trans (foldl_min_le hx))]
      rw [hmin_nil, hmax_nil, eraseMaxStep_nil, eraseMinStep_nil]
end LargestSmallest

/-! ### Worked Examples and Sanity Checks -/
section Examples
/-- Standard parity on `ℕ`: even numbers are even (`0`) and odd numbers are odd (`1`). -/
def stdParity (k : ℕ) : ZMod 2 := (k : ZMod 2)
/-- Row list of a concrete super tableau of shape `(3, 2, 2, 1)` over `(ℕ, stdParity)`. -/
def exTabRows : List (List ℕ) := [[1, 2, 3], [1, 3], [2, 4], [4]]
theorem isSuperTableauRows_exTabRows : exTabRows.IsSuperTableauRows stdParity := by
  have h : (superRS stdParity [4, 2, 1, 1, 4, 3, 2, 3]).1 = exTabRows := by decide
  rw [← h]; exact isSuperTableauRows_superRS_fst stdParity [4, 2, 1, 1, 4, 3, 2, 3]
/-- Concrete super tableau `t` of shape `(3, 2, 2, 1)` over `(ℕ, stdParity)`. -/
def exTableau : SuperTableau stdParity isSuperTableauRows_exTabRows.shape :=
  SuperTableau.ofRows isSuperTableauRows_exTabRows isSuperTableauRows_exTabRows.rowLens_shape.symm
private def exSkewRows : List (List (Option ℕ)) :=
  [ [none, none, none, some 1, some 2, some 3], [none, none, some 1, some 3],
    [none, none], [none, some 4], [some 2], [some 4] ]
private def exSkewEntry (i j : ℕ) : Option ℕ := (exSkewRows.getD i []).getD j none
private theorem mem_exOuter {i j : ℕ}
    (h : (i, j) ∈ YoungDiagram.ofRowLens [6, 4, 2, 2, 1, 1] (by decide)) : i < 6 ∧ j < 6 := by
  rcases YoungDiagram.mem_ofRowLens.mp h with ⟨h1, h2⟩
  have h6 : ∀ k : Fin 6, [6, 4, 2, 2, 1, 1][k.1] ≤ 6 := by decide
  exact ⟨h1, lt_of_lt_of_le h2 (h6 ⟨i, h1⟩)⟩
/-- Concrete super skew tableau `S` of shape `(6, 4, 2, 2, 1, 1)/(3, 2, 2, 1)` over
`(ℕ, stdParity)`. -/
def exSkewTableau :
    SuperSkewTableau stdParity (YoungDiagram.ofRowLens [3, 2, 2, 1] (by decide))
      (YoungDiagram.ofRowLens [6, 4, 2, 2, 1, 1] (by decide)) where
  entry := exSkewEntry
  le := fun {c} hc ↦ by
    rcases YoungDiagram.mem_ofRowLens.mp hc with ⟨h1, h2⟩
    have h4 : c.1 < [6, 4, 2, 2, 1, 1].length := by simp at h1 ⊢; omega
    have hle : ∀ i : Fin 4, [3, 2, 2, 1][i.1] ≤ [6, 4, 2, 2, 1, 1][i.1] := by decide
    exact YoungDiagram.mem_ofRowLens.mpr ⟨h4, lt_of_lt_of_le h2 (hle ⟨c.1, h1⟩)⟩
  isSome' {i j} hin hout := by
    obtain ⟨h1, hj⟩ := mem_exOuter hout; rcases YoungDiagram.mem_ofRowLens.mp hout with ⟨_, h2⟩
    have hd : ∀ a b : Fin 6, (∃ h : a.1 < 6, b.1 < [6, 4, 2, 2, 1, 1][a.1]) →
        (¬ ∃ h : a.1 < 4, b.1 < [3, 2, 2, 1][a.1]) → (exSkewEntry a.1 b.1).isSome := by decide
    exact hd ⟨i, h1⟩ ⟨j, hj⟩ ⟨h1, h2⟩ fun h ↦ hin (YoungDiagram.mem_ofRowLens.mpr h)
  none_inner' {i j} hin := by
    rcases YoungDiagram.mem_ofRowLens.mp hin with ⟨h1, h2⟩
    have h3 : ∀ k : Fin 4, [3, 2, 2, 1][k.1] ≤ 3 := by decide
    have hd : ∀ (a : Fin 4) (b : Fin 3), b.1 < [3, 2, 2, 1][a.1] →
        exSkewEntry a.1 b.1 = none := by decide
    exact hd ⟨i, h1⟩ ⟨j, lt_of_lt_of_le h2 (h3 ⟨i, h1⟩)⟩ h2
  none_outer' {i j} hout := by
    by_cases h1 : i < 6
    · by_cases h2 : j < 6
      · have hd : ∀ a b : Fin 6, (¬ ∃ h : a.1 < 6, b.1 < [6, 4, 2, 2, 1, 1][a.1]) →
            exSkewEntry a.1 b.1 = none := by decide
        exact hd ⟨i, h1⟩ ⟨j, h2⟩ fun h ↦ hout (YoungDiagram.mem_ofRowLens.mpr h)
      · have hl : ∀ k : Fin 6, (exSkewRows.getD k.1 []).length ≤ 6 := by decide
        exact getD_eq_default _ _ (le_trans (hl ⟨i, h1⟩) (Nat.not_lt.mp h2))
    · have hl : exSkewRows.length ≤ i := by simp [exSkewRows]; omega
      rw [exSkewEntry, getD_eq_default _ _ hl]; rfl
  row_rel' {i j₁ j₂ x y} hj _ hout hx hy := by
    obtain ⟨h1, hj₂⟩ := mem_exOuter hout
    have hd : ∀ a b₁ b₂ : Fin 6, b₁.1 < b₂.1 → ∀ u ∈ exSkewEntry a.1 b₁.1,
        ∀ v ∈ exSkewEntry a.1 b₂.1, superRowRel stdParity u v := by decide
    exact hd ⟨i, h1⟩ ⟨j₁, hj.trans hj₂⟩ ⟨j₂, hj₂⟩ hj x hx y hy
  col_rel' {i₁ i₂ j x y} hi _ hout hx hy := by
    obtain ⟨h1, hj⟩ := mem_exOuter hout
    have hd : ∀ a₁ a₂ b : Fin 6, a₁.1 < a₂.1 → ∀ u ∈ exSkewEntry a₁.1 b.1,
        ∀ v ∈ exSkewEntry a₂.1 b.1, superColRel stdParity u v := by decide
    exact hd ⟨i₁, hi.trans h1⟩ ⟨i₂, h1⟩ ⟨j, hj⟩ hi x hx y hy
@[simp] private theorem exSkewTableau_apply (i j : ℕ) : exSkewTableau i j = exSkewEntry i j := rfl
/-- Column reading words of `exTableau` and `exSkewTableau`. -/
theorem exTableau_colReading :
    exTableau.colReading = [4, 2, 1, 1, 4, 3, 2, 3] ∧
      exSkewTableau.colReading = [4, 2, 4, 1, 3, 1, 2, 3] := by
  constructor
  · have hrow : isSuperTableauRows_exTabRows.shape.rowLen 0 = 3 := by
      rw [← YoungDiagram.getD_rowLens, isSuperTableauRows_exTabRows.rowLens_shape]; decide
    have hcol : isSuperTableauRows_exTabRows.shape.colLen 0 = 4 := by
      rw [← exTableau.length_toRows, exTableau, SuperTableau.toRows_ofRows]; decide
    rw [SuperTableau.colReading_def, hrow, show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SuperTableau.colWord_def,
      hcol, exTableau, SuperTableau.ofRows_apply]; decide
  · have hrow : (YoungDiagram.ofRowLens [6, 4, 2, 2, 1, 1] (by decide)).rowLen 0 = 6 :=
      YoungDiagram.rowLen_ofRowLens (w := [6, 4, 2, 2, 1, 1]) ⟨0, by decide⟩
    have h5 : 5 < (YoungDiagram.ofRowLens [6, 4, 2, 2, 1, 1] (by decide)).colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_ofRowLens.mpr ⟨by decide, by decide⟩)
    have h6 : ¬ (6 < (YoungDiagram.ofRowLens [6, 4, 2, 2, 1, 1] (by decide)).colLen 0) :=
      fun h ↦ absurd
        (YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)).1 (by decide)
    rw [SuperSkewTableau.colReading_def, hrow, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SuperSkewTableau.colWord_def,
      show (YoungDiagram.ofRowLens [6, 4, 2, 2, 1, 1] (by decide)).colLen 0 = 6 by omega,
      exSkewTableau_apply, exSkewEntry]; decide
/-- Super plactic equivalence of the column reading words of `exTableau` and `exSkewTableau`. -/
theorem superplacticEquivalent_example :
    SuperPlacticRel stdParity exTableau.colReading exSkewTableau.colReading := by
  rw [exTableau_colReading.1, exTableau_colReading.2]
  have s1 : SuperPlacticRel stdParity [4, 2, 1, 1, 4, 3, 2, 3] [4, 2, 1, 4, 1, 3, 2, 3] := by
    simpa [List.append_assoc] using
      ((superPlacticRel_yxz_yzx (ε := stdParity) (by decide) (by decide)).append_left
        [4, 2]).append_right [3, 2, 3]
  have s2 : SuperPlacticRel stdParity [4, 2, 1, 4, 1, 3, 2, 3] [4, 2, 4, 1, 1, 3, 2, 3] := by
    simpa [List.append_assoc] using
      ((superPlacticRel_yxz_yzx (ε := stdParity) (by decide) (by decide)).append_left
        [4]).append_right [1, 3, 2, 3]
  exact s1.trans (s2.trans (by
    simpa [List.append_assoc] using
      ((superPlacticRel_xzy_zxy (ε := stdParity) (by decide) (by decide)).append_left
        [4, 2, 4, 1]).append_right [3]))
/-- Concrete non-vacuity and separation check in `SuperPlacticMonoid stdParity`. -/
theorem superPlacticMonoid_nontrivial_example :
    (SuperPlacticMonoid.mk stdParity [1, 2] ≠ SuperPlacticMonoid.mk stdParity [2, 1]) ∧
      (SuperPlacticMonoid.mk stdParity [1, 1, 4] =
        SuperPlacticMonoid.mk stdParity [1, 4, 1]) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rw [SuperPlacticMonoid.mk_eq_mk, crossSectionProperty_rows] at heq
    have h12 : (superRS stdParity [1, 2]).1 = [[1, 2]] := by decide
    have h21 : (superRS stdParity [2, 1]).1 = [[1], [2]] := by decide
    rw [h12, h21] at heq; exact absurd heq (by decide)
  · rw [SuperPlacticMonoid.mk_eq_mk]; exact superPlacticRel_yxz_yzx (by decide) (by decide)
end Examples
end Papers.arxiv_2206_15451
end
