module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Fittouhi, Anthony Joseph, "The
   composition tableau and reconstruction of the canonical Weierstrass section for parabolic
   adjoint action in type A", arXiv:2211.06851, https://arxiv.org/abs/2211.06851, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Composition Diagrams, the $\preceq$ Order, and the Entry-by-Entry Composition Tableau

Combinatorial foundation of composition diagrams and Joseph's entry-by-entry algorithm for the
completed composition tableau $\mathscr{T}(\infty)$ on `c : Composition n`. Columns
`j : Fin c.length` have height `c.blocksFun j`, and $0$-indexed row `r : ℕ` corresponds to
$R_{r+1}$ in the paper.

## Main declarations

- **Diagrams, coordinates, adjacency, and line directions**: `colOf`, `rowOf`, `boxAt`,
  `heightSet`, `maxHeight`, `prefixMaxHeight`, `HasLeftNeighbour`, `AreAdjacent`,
  `IsRightUpGoing`, `IsRightDownGoing`, `IsLeftUpGoing`, `IsLeftDownGoing`, `HasNoRightAdjacent`.
- **The total order $\preceq$**: `PreceqLt`, `PreceqLe`, `preceqList`, `preceqRank`,
  `preceqLt_iff_preceqRank_lt`, `preceqLe_iff_preceqRank_le`.
- **Algorithm and column recurrence**: `PartialTableau`, `initTableau`, `propagateFrom`,
  `propagateEntry`, `compTableauStep`, `compTableauInf`, `compTableauRec`,
  `compTableauInf_eq_compTableauRec`.
- **Semistandardness, mirror image, structural API, and witnesses**: `IsPreceqSemiStandard`,
  `isPreceqSemiStandard_compTableauInf`, `mirrorTableau` and its monotonicity/no-gaps/sub-tableau
  theorems, full structural API on `compTableauInf`, and witnesses on $(1, 2, 1)$, $(2, 1)$, $(2)$.

## Source correspondence

Formalizes `arXiv:2211.06851` (`main.tex`):
- Section 2.1 (`\label{2.1}`, lines 193–230):
  `colOf`, `rowOf`, `boxAt`, `heightSet`, `maxHeight`, `prefixMaxHeight`, `HasLeftNeighbour`,
  `AreAdjacent`, `IsRightUpGoing`, `IsRightDownGoing`, `IsLeftUpGoing`, `IsLeftDownGoing`,
  `HasNoRightAdjacent`.
- Section 4.7 (`\label{4.7}`, lines 581–640):
  `PreceqLt`, `PreceqLe`, `preceqList`, `preceqRank`, `initTableau`, `propagateFrom`,
  `propagateEntry`, `compTableauStep`, `compTableauInf`, `compTableauInf_eq_compTableauRec`,
  `example121_compTableauInf`, `example21_compTableauInf`.
- Section 4.8 (`\label{4.8}`, lines 641–664):
  `IsPreceqSemiStandard`, `isPreceqSemiStandard_compTableauInf`, `mirrorTableau`,
  `mirrorTableau_compTableauInf_row_mono`, `mirrorTableau_compTableauInf_col_strictMono`,
  `mirrorTableau_compTableauInf_col_no_gaps`, `mirrorTableau_compTableauInf_row_no_gaps`,
  `mirrorTableau_compTableauInf_subtableau`.
-/

@[expose] public section

namespace Papers.arxiv_2211_06851

/-! ### Section 1: Diagrams, Box Coordinates, Adjacency, and Line Directions -/

section Diagrams

variable {n : ℕ}

/-- The $0$-indexed column containing box `x : Fin n` in the diagram of `c`. -/
def colOf (c : Composition n) (x : Fin n) : Fin c.length := c.index x
lemma colOf_def (c : Composition n) (x : Fin n) : colOf c x = c.index x := rfl

/-- The $0$-indexed row containing box `x : Fin n` in the diagram of `c`. -/
def rowOf (c : Composition n) (x : Fin n) : ℕ := (c.invEmbedding x).val
lemma rowOf_def (c : Composition n) (x : Fin n) : rowOf c x = (c.invEmbedding x).val := rfl

/-- The box in column `j` and $0$-indexed row `r` of the standard tableau of `c`, or `none` if
`r ≥ c.blocksFun j`. -/
def boxAt (c : Composition n) (j : Fin c.length) (r : ℕ) : Option (Fin n) :=
  if hr : r < c.blocksFun j then some (c.embedding j ⟨r, hr⟩) else none
lemma boxAt_def (c : Composition n) (j : Fin c.length) (r : ℕ) :
    boxAt c j r = if hr : r < c.blocksFun j then some (c.embedding j ⟨r, hr⟩) else none := rfl

/-- The finite set of column heights occurring in the diagram of `c`. -/
def heightSet (c : Composition n) : Finset ℕ := Finset.univ.image c.blocksFun
lemma heightSet_def (c : Composition n) : heightSet c = Finset.univ.image c.blocksFun := rfl

/-- The maximum column height in the diagram of `c` (equal to `0` when `n = 0`). -/
def maxHeight (c : Composition n) : ℕ := (heightSet c).sup id
lemma maxHeight_def (c : Composition n) : maxHeight c = (heightSet c).sup id := rfl

/-- The maximum height among columns with $0$-indexed position at most `j`. -/
def prefixMaxHeight (c : Composition n) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin c.length ↦ i.val ≤ j).sup c.blocksFun
lemma prefixMaxHeight_def (c : Composition n) (j : ℕ) :
    prefixMaxHeight c j =
      (Finset.univ.filter fun i : Fin c.length ↦ i.val ≤ j).sup c.blocksFun := rfl

/-- Column `j` has a left neighbour in `c` if some strictly earlier column has the same height. -/
def HasLeftNeighbour (c : Composition n) (j : Fin c.length) : Prop :=
  ∃ i : Fin c.length, i < j ∧ c.blocksFun i = c.blocksFun j
/-- Decidability of `HasLeftNeighbour`. -/
instance instDecidableHasLeftNeighbour (c : Composition n) (j : Fin c.length) :
    Decidable (HasLeftNeighbour c j) := Fintype.decidableExistsFintype
@[simp] lemma hasLeftNeighbour_iff (c : Composition n) (j : Fin c.length) :
    HasLeftNeighbour c j ↔ ∃ i : Fin c.length, i < j ∧ c.blocksFun i = c.blocksFun j := Iff.rfl

@[simp] lemma rowOf_lt_blocksFun (c : Composition n) (x : Fin n) :
    rowOf c x < c.blocksFun (colOf c x) := (c.invEmbedding x).isLt
@[simp] lemma colOf_embedding (c : Composition n) (j : Fin c.length) (r : Fin (c.blocksFun j)) :
    colOf c (c.embedding j r) = j := c.index_embedding j r
@[simp] lemma rowOf_embedding (c : Composition n) (j : Fin c.length) (r : Fin (c.blocksFun j)) :
    rowOf c (c.embedding j r) = r.val := c.invEmbedding_comp j r
@[simp] lemma boxAt_of_lt (c : Composition n) (j : Fin c.length) {r : ℕ}
    (hr : r < c.blocksFun j) : boxAt c j r = some (c.embedding j ⟨r, hr⟩) := by simp [boxAt, hr]
@[simp] lemma boxAt_of_ge (c : Composition n) (j : Fin c.length) {r : ℕ}
    (hr : c.blocksFun j ≤ r) : boxAt c j r = none := by simp [boxAt, not_lt.mpr hr]
lemma boxAt_colOf_rowOf (c : Composition n) (x : Fin n) :
    boxAt c (colOf c x) (rowOf c x) = some x := by
  rw [boxAt_of_lt c (colOf c x) (rowOf_lt_blocksFun c x)]
  exact congrArg some (c.embedding_comp_inv x)

lemma eq_of_colOf_eq_of_rowOf_eq (c : Composition n) {a b : Fin n}
    (hc : colOf c a = colOf c b) (hr : rowOf c a = rowOf c b) : a = b := by
  have ha := boxAt_colOf_rowOf c a; rw [hc, hr, boxAt_colOf_rowOf] at ha
  exact Option.some.inj ha.symm

@[simp] lemma boxAt_eq_some_iff (c : Composition n) (j : Fin c.length) (r : ℕ) (x : Fin n) :
    boxAt c j r = some x ↔ colOf c x = j ∧ rowOf c x = r := by
  refine ⟨fun hx ↦ ?_, fun ⟨hc, hr⟩ ↦ hc ▸ hr ▸ boxAt_colOf_rowOf c x⟩
  by_cases hr : r < c.blocksFun j
  · rw [boxAt_of_lt c j hr] at hx; cases Option.some.inj hx
    exact ⟨colOf_embedding c j ⟨r, hr⟩, rowOf_embedding c j ⟨r, hr⟩⟩
  · rw [boxAt_of_ge c j (le_of_not_gt hr)] at hx; exact absurd hx (by simp)

@[simp] lemma boxAt_isSome_iff (c : Composition n) (j : Fin c.length) (r : ℕ) :
    (boxAt c j r).isSome ↔ r < c.blocksFun j := by
  by_cases hr : r < c.blocksFun j <;> simp [hr, le_of_not_gt]

@[simp] lemma mem_heightSet_iff (c : Composition n) (h : ℕ) :
    h ∈ heightSet c ↔ ∃ j : Fin c.length, c.blocksFun j = h := by simp [heightSet]

@[simp] lemma blocksFun_le_maxHeight (c : Composition n) (j : Fin c.length) :
    c.blocksFun j ≤ maxHeight c := Finset.le_sup (f := id) ((mem_heightSet_iff c _).mpr ⟨j, rfl⟩)

@[simp] lemma maxHeight_eq_zero_iff (c : Composition n) : maxHeight c = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · by_contra hn
    have hpos : 0 < c.length := c.length_pos_of_pos (Nat.pos_of_ne_zero hn)
    have := blocksFun_le_maxHeight c ⟨0, hpos⟩; have := c.one_le_blocksFun ⟨0, hpos⟩; omega
  · have hlen : c.length = 0 := c.length_eq_zero.mpr hn
    have hempty : heightSet c = ∅ := by
      ext k; simp only [mem_heightSet_iff, Finset.notMem_empty, iff_false, not_exists]
      exact fun j ↦ absurd j.isLt (by omega)
    simp [maxHeight, hempty]

lemma blocksFun_le_prefixMaxHeight (c : Composition n) {i : Fin c.length} {j : ℕ}
    (hij : i.val ≤ j) : c.blocksFun i ≤ prefixMaxHeight c j :=
  Finset.le_sup (f := c.blocksFun) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩)

lemma prefixMaxHeight_mono (c : Composition n) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    prefixMaxHeight c j₁ ≤ prefixMaxHeight c j₂ :=
  Finset.sup_mono fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact le_trans hi h

@[simp] lemma prefixMaxHeight_zero (c : Composition n) (h0 : 0 < c.length) :
    prefixMaxHeight c 0 = c.blocksFun ⟨0, h0⟩ := by
  have hset : (Finset.univ.filter fun i : Fin c.length ↦ i.val ≤ 0) = {⟨0, h0⟩} := by
    ext i; simp [Fin.ext_iff]
  rw [prefixMaxHeight, hset, Finset.sup_singleton]

lemma prefixMaxHeight_succ (c : Composition n) {j : ℕ} (hj : j + 1 < c.length) :
    prefixMaxHeight c (j + 1) = max (prefixMaxHeight c j) (c.blocksFun ⟨j + 1, hj⟩) := by
  have hset : (Finset.univ.filter fun i : Fin c.length ↦ i.val ≤ j + 1) =
      insert ⟨j + 1, hj⟩ (Finset.univ.filter fun i : Fin c.length ↦ i.val ≤ j) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [prefixMaxHeight, hset, Finset.sup_insert, max_comm]; rfl

lemma prefixMaxHeight_le_maxHeight (c : Composition n) (j : ℕ) :
    prefixMaxHeight c j ≤ maxHeight c := Finset.sup_le fun i _ ↦ blocksFun_le_maxHeight c i

/-- Two boxes in the diagram of `c` are horizontally adjacent if they lie in the same row and no
column strictly between them reaches that row. -/
def AreAdjacent (c : Composition n) (a b : Fin n) : Prop :=
  rowOf c a = rowOf c b ∧
    ((colOf c a < colOf c b ∧
      ∀ j : Fin c.length, colOf c a < j → j < colOf c b → c.blocksFun j ≤ rowOf c a) ∨
     (colOf c b < colOf c a ∧
      ∀ j : Fin c.length, colOf c b < j → j < colOf c a → c.blocksFun j ≤ rowOf c a))
@[simp] lemma areAdjacent_iff (c : Composition n) (a b : Fin n) :
    AreAdjacent c a b ↔
      rowOf c a = rowOf c b ∧
        ((colOf c a < colOf c b ∧
          ∀ j : Fin c.length, colOf c a < j → j < colOf c b → c.blocksFun j ≤ rowOf c a) ∨
         (colOf c b < colOf c a ∧
          ∀ j : Fin c.length, colOf c b < j → j < colOf c a → c.blocksFun j ≤ rowOf c a)) :=
  Iff.rfl

lemma AreAdjacent.symm {c : Composition n} {a b : Fin n} (h : AreAdjacent c a b) :
    AreAdjacent c b a := by
  rcases h with ⟨hrow, hleft | hright⟩
  · exact ⟨hrow.symm, Or.inr ⟨hleft.1, fun j hj₁ hj₂ ↦ hrow ▸ hleft.2 j hj₁ hj₂⟩⟩
  · exact ⟨hrow.symm, Or.inl ⟨hright.1, fun j hj₁ hj₂ ↦ hrow ▸ hright.2 j hj₁ hj₂⟩⟩

lemma AreAdjacent.ne {c : Composition n} {a b : Fin n} (h : AreAdjacent c a b) : a ≠ b := by
  rintro rfl; rcases h.2 with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt

/-- A right-going line from `a` to `b` is up-going when `b` lies strictly right and at most as
low as `a`. -/
def IsRightUpGoing (c : Composition n) (a b : Fin n) : Prop :=
  colOf c a < colOf c b ∧ rowOf c b ≤ rowOf c a
@[simp] lemma isRightUpGoing_iff (c : Composition n) (a b : Fin n) :
    IsRightUpGoing c a b ↔ colOf c a < colOf c b ∧ rowOf c b ≤ rowOf c a := Iff.rfl

/-- A right-going line from `a` to `b` is down-going when `b` lies strictly right and at least as
low as `a`. -/
def IsRightDownGoing (c : Composition n) (a b : Fin n) : Prop :=
  colOf c a < colOf c b ∧ rowOf c a ≤ rowOf c b
@[simp] lemma isRightDownGoing_iff (c : Composition n) (a b : Fin n) :
    IsRightDownGoing c a b ↔ colOf c a < colOf c b ∧ rowOf c a ≤ rowOf c b := Iff.rfl

/-- A left-going line from `b` to `a` is up-going when the reverse right-going line is down-going.
-/
def IsLeftUpGoing (c : Composition n) (b a : Fin n) : Prop := IsRightDownGoing c a b
@[simp] lemma isLeftUpGoing_iff (c : Composition n) (b a : Fin n) :
    IsLeftUpGoing c b a ↔ colOf c a < colOf c b ∧ rowOf c a ≤ rowOf c b := Iff.rfl

/-- A left-going line from `b` to `a` is down-going when the reverse right-going line is up-going.
-/
def IsLeftDownGoing (c : Composition n) (b a : Fin n) : Prop := IsRightUpGoing c a b
@[simp] lemma isLeftDownGoing_iff (c : Composition n) (b a : Fin n) :
    IsLeftDownGoing c b a ↔ colOf c a < colOf c b ∧ rowOf c b ≤ rowOf c a := Iff.rfl

/-- Box `a` has no box to its right in the same row of the diagram of `c`. -/
def HasNoRightAdjacent (c : Composition n) (a : Fin n) : Prop :=
  ∀ j : Fin c.length, colOf c a < j → c.blocksFun j ≤ rowOf c a
@[simp] lemma hasNoRightAdjacent_iff (c : Composition n) (a : Fin n) :
    HasNoRightAdjacent c a ↔
      ∀ j : Fin c.length, colOf c a < j → c.blocksFun j ≤ rowOf c a := Iff.rfl

end Diagrams

/-! ### Section 2: The Total Order $\preceq$ -/

section PreceqOrder

variable {n : ℕ}

/-- Strict total order on boxes of `c` increasing down columns and then from right to left. -/
def PreceqLt (c : Composition n) (a b : Fin n) : Prop :=
  colOf c b < colOf c a ∨ (colOf c a = colOf c b ∧ rowOf c a < rowOf c b)
/-- Weak total order on boxes of `c` associated to `PreceqLt`. -/
def PreceqLe (c : Composition n) (a b : Fin n) : Prop := PreceqLt c a b ∨ a = b
@[simp] lemma preceqLt_iff (c : Composition n) (a b : Fin n) :
    PreceqLt c a b ↔
      colOf c b < colOf c a ∨ (colOf c a = colOf c b ∧ rowOf c a < rowOf c b) := Iff.rfl
@[simp] lemma preceqLe_iff (c : Composition n) (a b : Fin n) :
    PreceqLe c a b ↔ PreceqLt c a b ∨ a = b := Iff.rfl
/-- Decidability of `PreceqLt`. -/
instance instDecidableRelPreceqLt (c : Composition n) : DecidableRel (PreceqLt c) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∧ _))
/-- Decidability of `PreceqLe`. -/
instance instDecidableRelPreceqLe (c : Composition n) : DecidableRel (PreceqLe c) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

lemma PreceqLt.irrefl (c : Composition n) (a : Fin n) : ¬ PreceqLt c a a := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

lemma PreceqLt.trans {c : Composition n} {a b d : Fin n}
    (hab : PreceqLt c a b) (hbd : PreceqLt c b d) : PreceqLt c a d := by
  rcases hab with h₁ | ⟨hc₁, hr₁⟩ <;> rcases hbd with h₂ | ⟨hc₂, hr₂⟩
  · exact Or.inl (lt_trans h₂ h₁)
  · exact Or.inl (hc₂ ▸ h₁)
  · exact Or.inl (hc₁.symm ▸ h₂)
  · exact Or.inr ⟨hc₁.trans hc₂, lt_trans hr₁ hr₂⟩

lemma PreceqLt.asymm {c : Composition n} {a b : Fin n} (h : PreceqLt c a b) :
    ¬ PreceqLt c b a := fun hba ↦ PreceqLt.irrefl c a (h.trans hba)

lemma PreceqLt.ne {c : Composition n} {a b : Fin n} (h : PreceqLt c a b) : a ≠ b :=
  fun hab ↦ PreceqLt.irrefl c a (hab ▸ h)

lemma preceqLt_trichotomous (c : Composition n) (a b : Fin n) :
    PreceqLt c a b ∨ a = b ∨ PreceqLt c b a := by
  rcases lt_trichotomy (colOf c a) (colOf c b) with hlt | heq | hgt
  · exact Or.inr (Or.inr (Or.inl hlt))
  · rcases lt_trichotomy (rowOf c a) (rowOf c b) with hrlt | hreq | hrgt
    · exact Or.inl (Or.inr ⟨heq, hrlt⟩)
    · exact Or.inr (Or.inl (eq_of_colOf_eq_of_rowOf_eq c heq hreq))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hrgt⟩))
  · exact Or.inl (Or.inl hgt)

lemma PreceqLe.refl (c : Composition n) (a : Fin n) : PreceqLe c a a := Or.inr rfl
lemma PreceqLe.of_lt {c : Composition n} {a b : Fin n} (h : PreceqLt c a b) : PreceqLe c a b :=
  Or.inl h
lemma PreceqLe.trans {c : Composition n} {a b d : Fin n}
    (hab : PreceqLe c a b) (hbd : PreceqLe c b d) : PreceqLe c a d := by
  rcases hab with h₁ | rfl
  · rcases hbd with h₂ | rfl
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inl h₁
  · exact hbd
lemma PreceqLe.antisymm {c : Composition n} {a b : Fin n}
    (hab : PreceqLe c a b) (hba : PreceqLe c b a) : a = b := by
  rcases hab with h₁ | rfl
  · rcases hba with h₂ | rfl
    · exact absurd h₂ h₁.asymm
    · rfl
  · rfl
lemma preceqLe_total (c : Composition n) (a b : Fin n) : PreceqLe c a b ∨ PreceqLe c b a := by
  rcases preceqLt_trichotomous c a b with h | rfl | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (Or.inl h)

/-- Enumeration of all boxes of `c` in strictly increasing `PreceqLt` order (columns from right to
left, rows from top to bottom). -/
def preceqList (c : Composition n) : List (Fin n) :=
  (List.finRange c.length).reverse.flatMap fun j ↦
    (List.finRange (c.blocksFun j)).map (c.embedding j)
lemma preceqList_def (c : Composition n) :
    preceqList c = (List.finRange c.length).reverse.flatMap fun j ↦
      (List.finRange (c.blocksFun j)).map (c.embedding j) := rfl

@[simp] lemma preceqList_length (c : Composition n) : (preceqList c).length = n := by
  rw [preceqList_def, List.length_flatMap]
  simp only [List.length_map, List.length_finRange, List.map_reverse, List.sum_reverse]
  rw [← Fin.sum_univ_def]; exact c.sum_blocksFun

lemma mem_preceqList (c : Composition n) (x : Fin n) : x ∈ preceqList c := by
  rw [preceqList_def, List.mem_flatMap]
  refine ⟨c.index x, by simp, List.mem_map.mpr ⟨c.invEmbedding x, by simp, c.embedding_comp_inv x⟩⟩

lemma pairwise_preceqList (c : Composition n) : (preceqList c).Pairwise (PreceqLt c) := by
  rw [preceqList_def, List.pairwise_flatMap]
  refine ⟨fun j _ ↦ ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange (c.blocksFun j)).imp fun hr ↦
      Or.inr ⟨by simp, by simpa using hr⟩
  · have hrev : (List.finRange c.length).reverse.Pairwise (fun j₁ j₂ ↦ j₂ < j₁) := by
      rw [List.pairwise_reverse]; exact List.pairwise_lt_finRange c.length
    refine hrev.imp fun hlt x hx y hy ↦ ?_
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    exact Or.inl (by simpa using hlt)

lemma nodup_preceqList (c : Composition n) : (preceqList c).Nodup :=
  (pairwise_preceqList c).imp fun h ↦ h.ne

private lemma preceqRankVal_strictMono (c : Composition n) {a b : Fin n} (hab : PreceqLt c a b) :
    n - c.sizeUpTo ((colOf c a).val + 1) + rowOf c a <
      n - c.sizeUpTo ((colOf c b).val + 1) + rowOf c b := by
  rcases hab with hcol | ⟨hcol, hrow⟩
  · have := rowOf_lt_blocksFun c a; have := c.sizeUpTo_succ' (colOf c a)
    have := c.sizeUpTo_le ((colOf c a).val + 1)
    have := c.monotone_sizeUpTo (show (colOf c b).val + 1 ≤ (colOf c a).val from hcol); omega
  · rw [hcol]; omega

/-- Every index `k` of `preceqList c` has rank `k`. -/
lemma preceqList_rank_eq (c : Composition n) (k : Fin n) :
    n - c.sizeUpTo ((colOf c ((preceqList c)[k.val]'(by
      rw [preceqList_length]; exact k.isLt))).val + 1) +
    rowOf c ((preceqList c)[k.val]'(by rw [preceqList_length]; exact k.isLt)) = k.val := by
  have hid : ∀ {f : Fin n → Fin n}, StrictMono f → ∀ i : Fin n, i.val ≤ (f i).val := by
    intro f hf i
    suffices ∀ d, ∀ j : Fin n, j.val = d → d ≤ (f j).val from this i.val i rfl
    intro d; induction d with
    | zero => exact fun _ _ ↦ Nat.zero_le _
    | succ d ih =>
      intro j hj
      have hlt : (f ⟨d, by omega⟩).val < (f j).val := hf (by simp [Fin.lt_def, hj])
      have := ih ⟨d, by omega⟩ rfl; omega
  let g : Fin n → Fin n := fun i ↦
    ⟨n - c.sizeUpTo ((colOf c ((preceqList c)[i.val]'(by
        rw [preceqList_length]; exact i.isLt))).val + 1) +
      rowOf c ((preceqList c)[i.val]'(by rw [preceqList_length]; exact i.isLt)), by
      set x := (preceqList c)[i.val]'(by rw [preceqList_length]; exact i.isLt)
      have := rowOf_lt_blocksFun c x; have := c.sizeUpTo_succ' (colOf c x)
      have := c.sizeUpTo_le ((colOf c x).val + 1); omega⟩
  have hg : StrictMono g := fun i j hij ↦
    preceqRankVal_strictMono c (List.pairwise_iff_getElem.mp (pairwise_preceqList c) i.val j.val
      (by rw [preceqList_length]; exact i.isLt) (by rw [preceqList_length]; exact j.isLt) hij)
  have hrev : StrictMono (fun i : Fin n ↦ (g i.rev).rev) :=
    fun _ _ hij ↦ Fin.rev_lt_rev.mpr (hg (Fin.rev_lt_rev.mpr hij))
  have hge : k.val ≤ (g k).val := hid hg k
  have hle : (g k).val ≤ k.val := by
    have h1 : k.rev.val ≤ ((g k.rev.rev).rev).val := hid hrev k.rev
    simp only [Fin.rev_rev, Fin.val_rev] at h1; omega
  exact le_antisymm hle hge

/-- Order-preserving bijection identifying `Fin n` ordered by `PreceqLt` with `Fin n` under its
standard linear order. -/
def preceqRank (c : Composition n) : Fin n ≃ Fin n where
  toFun x := ⟨n - c.sizeUpTo ((colOf c x).val + 1) + rowOf c x, by
    have := rowOf_lt_blocksFun c x; have := c.sizeUpTo_succ' (colOf c x)
    have := c.sizeUpTo_le ((colOf c x).val + 1); omega⟩
  invFun k := (preceqList c)[k.val]'(by rw [preceqList_length]; exact k.isLt)
  left_inv x := by
    obtain ⟨idx, hidx, hx⟩ := List.getElem_of_mem (mem_preceqList c x)
    have hval := preceqList_rank_eq c ⟨idx, by rwa [preceqList_length] at hidx⟩
    simp only [hx] at hval; simp only [hval, hx]
  right_inv k := Fin.ext (preceqList_rank_eq c k)

lemma preceqRank_def (c : Composition n) (x : Fin n) :
    (preceqRank c x).val = n - c.sizeUpTo ((colOf c x).val + 1) + rowOf c x := rfl
@[simp] lemma preceqRank_symm_apply (c : Composition n) (k : Fin n) :
    (preceqRank c).symm k = (preceqList c)[k.val]'(by rw [preceqList_length]; exact k.isLt) := rfl
lemma preceqList_getElem (c : Composition n) (i : ℕ) (hi : i < (preceqList c).length) :
    (preceqList c)[i] = (preceqRank c).symm ⟨i, by rwa [preceqList_length] at hi⟩ := rfl

lemma preceqLt_iff_preceqRank_lt (c : Composition n) (a b : Fin n) :
    PreceqLt c a b ↔ preceqRank c a < preceqRank c b := by
  refine ⟨fun h ↦ preceqRankVal_strictMono c h, fun h ↦ ?_⟩
  rcases preceqLt_trichotomous c a b with hlt | rfl | hgt
  · exact hlt
  · exact absurd h (lt_irrefl _)
  · exact absurd (lt_trans h (preceqRankVal_strictMono c hgt)) (lt_irrefl _)

lemma preceqLe_iff_preceqRank_le (c : Composition n) (a b : Fin n) :
    PreceqLe c a b ↔ preceqRank c a ≤ preceqRank c b := by
  rw [preceqLe_iff, preceqLt_iff_preceqRank_lt, le_iff_lt_or_eq, Equiv.apply_eq_iff_eq]

end PreceqOrder

/-! ### Section 3: Entry-by-Entry Algorithm and Column Recurrence -/

section Algorithm

variable {n : ℕ}

/-- A partial tableau on `c`, assigning to each column and $0$-indexed row an optional entry. -/
abbrev PartialTableau (c : Composition n) : Type := Fin c.length → ℕ → Option (Fin n)

/-- The initial tableau $\mathscr{T}$, given by the standard filling `boxAt c`. -/
def initTableau (c : Composition n) : PartialTableau c := boxAt c

lemma initTableau_def (c : Composition n) : initTableau c = boxAt c := rfl

@[simp] lemma initTableau_apply (c : Composition n) (j : Fin c.length) (r : ℕ) :
    initTableau c j r = boxAt c j r := rfl

/-- Propagates entry `e` rightward from `(j, r)` across columns of `c` by rules (i)–(iv). -/
def propagateFrom (c : Composition n) (T : PartialTableau c) (e : Fin n)
    (j : Fin c.length) (r : ℕ) : PartialTableau c :=
  if hj : j.val + 1 < c.length then
    let j' : Fin c.length := ⟨j.val + 1, hj⟩
    let h := c.blocksFun j'
    if h < r + 1 then
      if (T j' r).isNone then
        propagateFrom c (fun k r' ↦ if k = j' ∧ r' = r then some e else T k r') e j' r
      else T
    else if h = r + 1 then
      if HasLeftNeighbour c j' ∧ (T j' (r + 1)).isNone then
        propagateFrom c (fun k r' ↦ if k = j' ∧ r' = r + 1 then some e else T k r') e j' (r + 1)
      else T
    else T
  else T
termination_by c.length - 1 - j.val
decreasing_by all_goals omega

/-- Propagates entry `e` starting from its initial box `(colOf c e, rowOf c e)`. -/
def propagateEntry (c : Composition n) (T : PartialTableau c) (e : Fin n) : PartialTableau c :=
  propagateFrom c T e (colOf c e) (rowOf c e)

lemma propagateEntry_def (c : Composition n) (T : PartialTableau c) (e : Fin n) :
    propagateEntry c T e = propagateFrom c T e (colOf c e) (rowOf c e) := rfl

/-- The partial tableau obtained after propagating the first `s` entries of `preceqList c`. -/
def compTableauStep (c : Composition n) (s : ℕ) : PartialTableau c :=
  ((preceqList c).take s).foldl (propagateEntry c) (initTableau c)

lemma compTableauStep_def (c : Composition n) (s : ℕ) :
    compTableauStep c s = ((preceqList c).take s).foldl (propagateEntry c) (initTableau c) := rfl

@[simp] lemma compTableauStep_zero (c : Composition n) : compTableauStep c 0 = initTableau c := rfl

lemma compTableauStep_succ (c : Composition n) {s : ℕ} (hs : s < n) :
    compTableauStep c (s + 1) =
      propagateEntry c (compTableauStep c s)
        ((preceqList c)[s]'(by rw [preceqList_length]; exact hs)) := by
  have hlen : s < (preceqList c).length := by rw [preceqList_length]; exact hs
  simp only [compTableauStep_def, List.take_add_one, List.getElem?_eq_getElem hlen,
    Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The completed composition tableau $\mathscr{T}(\infty)$ obtained after all `n` steps. -/
def compTableauInf (c : Composition n) : PartialTableau c := compTableauStep c n

lemma compTableauInf_def (c : Composition n) : compTableauInf c = compTableauStep c n := rfl

/-- Column-by-column recursive construction of the completed composition tableau. -/
def compTableauRec (c : Composition n) (j : Fin c.length) (r : ℕ) : Option (Fin n) :=
  match j with
  | ⟨0, h0⟩ => boxAt c ⟨0, h0⟩ r
  | ⟨k + 1, hk⟩ =>
    let j' : Fin c.length := ⟨k + 1, hk⟩
    let h := c.blocksFun j'
    if r < h then boxAt c j' r
    else if r = h then
      if HasLeftNeighbour c j' then compTableauRec c ⟨k, Nat.lt_of_succ_lt hk⟩ (h - 1)
      else compTableauRec c ⟨k, Nat.lt_of_succ_lt hk⟩ h
    else compTableauRec c ⟨k, Nat.lt_of_succ_lt hk⟩ r
termination_by j.val

lemma compTableauRec_zero (c : Composition n) (h0 : 0 < c.length) (r : ℕ) :
    compTableauRec c ⟨0, h0⟩ r = boxAt c ⟨0, h0⟩ r := by rw [compTableauRec]

lemma compTableauRec_succ (c : Composition n) {k : ℕ} (hk : k + 1 < c.length) (r : ℕ) :
    compTableauRec c ⟨k + 1, hk⟩ r =
      if r < c.blocksFun ⟨k + 1, hk⟩ then boxAt c ⟨k + 1, hk⟩ r
      else if r = c.blocksFun ⟨k + 1, hk⟩ then
        if HasLeftNeighbour c ⟨k + 1, hk⟩ then
          compTableauRec c ⟨k, Nat.lt_of_succ_lt hk⟩ (c.blocksFun ⟨k + 1, hk⟩ - 1)
        else compTableauRec c ⟨k, Nat.lt_of_succ_lt hk⟩ (c.blocksFun ⟨k + 1, hk⟩)
      else compTableauRec c ⟨k, Nat.lt_of_succ_lt hk⟩ r := by rw [compTableauRec]

private lemma compTableauRec_of_lt_blocksFun (c : Composition n) (j : Fin c.length) {r : ℕ}
    (hr : r < c.blocksFun j) : compTableauRec c j r = boxAt c j r := by
  rcases j with ⟨k | k, hk⟩
  · exact compTableauRec_zero c hk r
  · rw [compTableauRec_succ]; simp [hr]

private lemma compTableauRec_mem_implies_colOf_le (c : Composition n) :
    ∀ (k : ℕ) (hk : k < c.length) (r : ℕ) (e : Fin n),
      compTableauRec c ⟨k, hk⟩ r = some e → colOf c e ≤ ⟨k, hk⟩ ∧ rowOf c e ≤ r
  | 0, h0, r, e, he => by
    rw [compTableauRec_zero, boxAt_eq_some_iff] at he; exact ⟨le_of_eq he.1, le_of_eq he.2⟩
  | k + 1, hk, r, e, he => by
    rw [compTableauRec_succ] at he
    split_ifs at he with hlt heq hln
    · rw [boxAt_eq_some_iff] at he; exact ⟨le_of_eq he.1, le_of_eq he.2⟩
    all_goals
      have ih := compTableauRec_mem_implies_colOf_le c k (Nat.lt_of_succ_lt hk) _ e he
      exact ⟨le_trans ih.1 (by simp [Fin.le_def]), by omega⟩

private lemma compTableauRec_isSome_of_lt_prefixMaxHeight (c : Composition n) :
    ∀ (k : ℕ) (hk : k < c.length) (r : ℕ),
      r < prefixMaxHeight c k → (compTableauRec c ⟨k, hk⟩ r).isSome
  | 0, h0, r, hr => by
    rw [prefixMaxHeight_zero c h0] at hr; rw [compTableauRec_zero, boxAt_isSome_iff]; exact hr
  | k + 1, hk, r, hr => by
    rw [prefixMaxHeight_succ c hk] at hr; rw [compTableauRec_succ]
    split_ifs with hlt heq hln
    · exact (boxAt_isSome_iff c ⟨k + 1, hk⟩ r).mpr hlt
    all_goals
      exact compTableauRec_isSome_of_lt_prefixMaxHeight c k (Nat.lt_of_succ_lt hk) _ (by omega)

private lemma compTableauRec_isSome_pred_of_hasLeftNeighbour (c : Composition n)
    {k : ℕ} (hk : k + 1 < c.length) (hln : HasLeftNeighbour c ⟨k + 1, hk⟩) :
    (compTableauRec c ⟨k, Nat.lt_of_succ_lt hk⟩ (c.blocksFun ⟨k + 1, hk⟩ - 1)).isSome := by
  obtain ⟨i, hilt, hhi⟩ := hln
  have hpos := c.one_le_blocksFun ⟨k + 1, hk⟩
  have hle : c.blocksFun ⟨k + 1, hk⟩ ≤ prefixMaxHeight c k :=
    hhi ▸ blocksFun_le_prefixMaxHeight c (Nat.lt_succ_iff.mp hilt)
  exact compTableauRec_isSome_of_lt_prefixMaxHeight c k (Nat.lt_of_succ_lt hk) _ (by omega)

private lemma compTableauRec_col_strictMono (c : Composition n) :
    ∀ (k : ℕ) (hk : k < c.length) {r₁ r₂ : ℕ} {a b : Fin n},
      r₁ < r₂ → compTableauRec c ⟨k, hk⟩ r₁ = some a → compTableauRec c ⟨k, hk⟩ r₂ = some b →
        PreceqLt c a b
  | 0, h0, _, _, _, _, hr, ha, hb => by
    rw [compTableauRec_zero, boxAt_eq_some_iff] at ha hb
    exact Or.inr ⟨ha.1.trans hb.1.symm, by omega⟩
  | k + 1, hk, r₁, r₂, a, b, hr, ha, hb => by
    by_cases hr₁ : r₁ < c.blocksFun ⟨k + 1, hk⟩
    · rw [compTableauRec_of_lt_blocksFun c ⟨k + 1, hk⟩ hr₁, boxAt_eq_some_iff] at ha
      by_cases hr₂ : r₂ < c.blocksFun ⟨k + 1, hk⟩
      · rw [compTableauRec_of_lt_blocksFun c ⟨k + 1, hk⟩ hr₂, boxAt_eq_some_iff] at hb
        exact Or.inr ⟨ha.1.trans hb.1.symm, by omega⟩
      · rw [compTableauRec_succ] at hb; simp only [hr₂, ↓reduceIte] at hb
        have hcolb : colOf c b ≤ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
          split_ifs at hb with heq hln <;>
            exact (compTableauRec_mem_implies_colOf_le c k _ _ b hb).1
        exact Or.inl (ha.1 ▸ lt_of_le_of_lt hcolb (by simp [Fin.lt_def]))
    · have hr₂ : c.blocksFun ⟨k + 1, hk⟩ < r₂ := by omega
      rw [compTableauRec_succ] at ha hb
      simp only [not_lt.mpr (le_of_lt hr₂), ne_of_gt hr₂, ↓reduceIte] at hb
      simp only [hr₁, ↓reduceIte] at ha
      split_ifs at ha with heq hln <;>
        exact compTableauRec_col_strictMono c k (Nat.lt_of_succ_lt hk) (by omega) ha hb

private lemma compTableauRec_col_injective (c : Composition n) (j : Fin c.length) {r₁ r₂ : ℕ}
    {e : Fin n} (h₁ : compTableauRec c j r₁ = some e) (h₂ : compTableauRec c j r₂ = some e) :
    r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · exact absurd (compTableauRec_col_strictMono c j.val j.isLt hlt h₁ h₂) (PreceqLt.irrefl c e)
  · exact heq
  · exact absurd (compTableauRec_col_strictMono c j.val j.isLt hgt h₂ h₁) (PreceqLt.irrefl c e)

private def targetStep (c : Composition n) (s : ℕ) : PartialTableau c := fun j r ↦
  match compTableauRec c j r with
  | none => none
  | some e => if r < c.blocksFun j ∨ (preceqRank c e).val < s then some e else none

private lemma targetStep_zero (c : Composition n) : targetStep c 0 = initTableau c := by
  funext j r; simp only [targetStep, initTableau_apply]
  by_cases hr : r < c.blocksFun j
  · rw [compTableauRec_of_lt_blocksFun c j hr]; cases boxAt c j r <;> simp [hr]
  · rw [boxAt_of_ge c j (le_of_not_gt hr)]; cases compTableauRec c j r <;> simp [hr]

private lemma targetStep_full (c : Composition n) : targetStep c n = compTableauRec c := by
  funext j r; simp only [targetStep]
  cases h : compTableauRec c j r with
  | none => rfl
  | some e => simp [(preceqRank c e).isLt]

private lemma targetStep_eq_of_ne (c : Composition n) {s : ℕ} {e : Fin n}
    (hs : (preceqRank c e).val = s) {j : Fin c.length} {r : ℕ}
    (hne : compTableauRec c j r ≠ some e) :
    targetStep c s j r = targetStep c (s + 1) j r := by
  simp only [targetStep]
  cases h : compTableauRec c j r with
  | none => rfl
  | some x =>
    have hxne : x ≠ e := fun hxe ↦ hne (by rw [h, hxe])
    have hrne : (preceqRank c x).val ≠ s := fun hr ↦
      hxne ((preceqRank c).injective (Fin.ext (hr.trans hs.symm)))
    simp [show (preceqRank c x).val < s ↔ (preceqRank c x).val < s + 1 by omega]

private lemma compTableauRec_not_mem_of_not_mem_col (c : Composition n) {e : Fin n}
    {k : ℕ} (hk : k < c.length) (hcol : (colOf c e).val ≤ k)
    (hnot : ∀ r, compTableauRec c ⟨k, hk⟩ r ≠ some e)
    (m : ℕ) (hm : m < c.length) (hkm : k ≤ m) :
    ∀ r, compTableauRec c ⟨m, hm⟩ r ≠ some e := by
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => exact hnot
  | succ d ih =>
    intro r hr
    have hlt : k + d < c.length := Nat.lt_of_succ_lt hm
    change compTableauRec c ⟨k + d + 1, hm⟩ r = some e at hr
    rw [compTableauRec_succ] at hr
    split_ifs at hr with h1 h2 h3
    · rw [boxAt_eq_some_iff] at hr
      have hc : (colOf c e).val = k + d + 1 := congrArg Fin.val hr.1; omega
    all_goals exact ih hlt (by omega) _ hr

private lemma compTableauRec_succ_ne_some_of_stop (c : Composition n) {j : Fin c.length}
    (hj : j.val + 1 < c.length) {r : ℕ} {e : Fin n} (hrec : compTableauRec c j r = some e)
    (hstop : (c.blocksFun ⟨j.val + 1, hj⟩ = r ∧ HasLeftNeighbour c ⟨j.val + 1, hj⟩) ∨
      (c.blocksFun ⟨j.val + 1, hj⟩ = r + 1 ∧ ¬ HasLeftNeighbour c ⟨j.val + 1, hj⟩) ∨
      r + 1 < c.blocksFun ⟨j.val + 1, hj⟩) :
    ∀ r', compTableauRec c ⟨j.val + 1, hj⟩ r' ≠ some e := by
  have hcole : (colOf c e).val ≤ j.val :=
    (compTableauRec_mem_implies_colOf_le c j.val j.isLt r e hrec).1
  intro r' hr'
  rw [compTableauRec_succ] at hr'
  split_ifs at hr' with h1 h2 h3
  · rw [boxAt_eq_some_iff] at hr'
    have hc : (colOf c e).val = j.val + 1 := congrArg Fin.val hr'.1; omega
  · have hpos := c.one_le_blocksFun ⟨j.val + 1, hj⟩
    have heq := compTableauRec_col_injective c j hr' hrec
    rcases hstop with ⟨_, _⟩ | ⟨_, hn⟩ | _
    · omega
    · exact hn h3
    · omega
  · have heq := compTableauRec_col_injective c j hr' hrec
    rcases hstop with ⟨_, hl⟩ | ⟨_, _⟩ | _
    · exact h3 hl
    · omega
    · omega
  · have heq := compTableauRec_col_injective c j hr' hrec
    rcases hstop with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega

private lemma update_targetStep_invariants (c : Composition n) {s : ℕ} {e : Fin n}
    (hs : (preceqRank c e).val = s) {j : Fin c.length} (hj : j.val + 1 < c.length)
    {T : PartialTableau c} {r_next : ℕ}
    (hrec' : compTableauRec c ⟨j.val + 1, hj⟩ r_next = some e)
    (hleft : ∀ k ≤ j, ∀ r', T k r' = targetStep c (s + 1) k r')
    (hright : ∀ k, j < k → ∀ r', T k r' = targetStep c s k r') :
    let j' : Fin c.length := ⟨j.val + 1, hj⟩
    let T' : PartialTableau c := fun k r' ↦ if k = j' ∧ r' = r_next then some e else T k r'
    (∀ k ≤ j', ∀ r', T' k r' = targetStep c (s + 1) k r') ∧
    (∀ k, j' < k → ∀ r', T' k r' = targetStep c s k r') := by
  intro j' T'; refine ⟨?_, ?_⟩
  · intro k hk r'
    by_cases hkj' : k = j'
    · subst hkj'
      by_cases hrr' : r' = r_next
      · subst hrr'
        simp only [T', true_and, ↓reduceIte, targetStep]
        change some e = match compTableauRec c ⟨j.val + 1, hj⟩ r' with
          | none => none
          | some x => if r' < c.blocksFun ⟨j.val + 1, hj⟩ ∨ (preceqRank c x).val < s + 1
              then some x else none
        rw [hrec']; simp [show (preceqRank c e).val < s + 1 by omega]
      · simp only [T', hrr', and_false, ↓reduceIte]
        rw [hright j' (by simp [j', Fin.lt_def]) r']
        exact targetStep_eq_of_ne c hs fun hdup ↦
          hrr' (compTableauRec_col_injective c j' hdup hrec')
    · simp only [T', hkj', false_and, ↓reduceIte]
      have hne : k.val ≠ j.val + 1 := fun hv ↦ hkj' (Fin.ext hv)
      have hle : k.val ≤ j.val + 1 := hk
      exact hleft k (Nat.le_of_lt_succ (lt_of_le_of_ne hle hne)) r'
  · intro k hk r'
    simp only [T', ne_of_gt hk, false_and, ↓reduceIte]
    exact hright k (lt_trans (by simp [j', Fin.lt_def]) hk) r'

private lemma propagateFrom_targetStep (c : Composition n) {s : ℕ} {e : Fin n}
    (hs : (preceqRank c e).val = s) :
    ∀ (d : ℕ) (j : Fin c.length), c.length - 1 - j.val = d →
      ∀ (T : PartialTableau c) (r : ℕ),
        compTableauRec c j r = some e →
        (∀ k ≤ j, ∀ r', T k r' = targetStep c (s + 1) k r') →
        (∀ k, j < k → ∀ r', T k r' = targetStep c s k r') →
        propagateFrom c T e j r = targetStep c (s + 1)
  | d, j, hd, T, r, hrec, hleft, hright => by
    rw [propagateFrom]
    by_cases hj : j.val + 1 < c.length
    · simp only [hj, ↓reduceDIte]
      have hcole : (colOf c e).val ≤ j.val :=
        (compTableauRec_mem_implies_colOf_le c j.val j.isLt r e hrec).1
      have hT_j' : ∀ r', T ⟨j.val + 1, hj⟩ r' = targetStep c s ⟨j.val + 1, hj⟩ r' :=
        hright ⟨j.val + 1, hj⟩ (by simp [Fin.lt_def])
      have hfinish_stop :
          (∀ r', compTableauRec c ⟨j.val + 1, hj⟩ r' ≠ some e) → T = targetStep c (s + 1) := by
        intro hnot; funext k r'
        by_cases hk : k ≤ j
        · exact hleft k hk r'
        · have hgt : j < k := lt_of_not_ge hk
          rw [hright k hgt r']
          exact targetStep_eq_of_ne c hs (compTableauRec_not_mem_of_not_mem_col c hj (by omega)
            hnot k.val k.isLt (Nat.succ_le_of_lt hgt) r')
      by_cases hlt : c.blocksFun ⟨j.val + 1, hj⟩ < r + 1
      · simp only [hlt, ↓reduceIte]
        by_cases hstop : c.blocksFun ⟨j.val + 1, hj⟩ = r ∧ HasLeftNeighbour c ⟨j.val + 1, hj⟩
        · rcases hstop with ⟨heq, hln⟩
          have hpos := c.one_le_blocksFun ⟨j.val + 1, hj⟩
          obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp
            (compTableauRec_isSome_pred_of_hasLeftNeighbour c hj hln)
          have hrec_j' : compTableauRec c ⟨j.val + 1, hj⟩ r = some e' := by
            rw [compTableauRec_succ]; simp only [heq.symm, lt_irrefl, hln, ↓reduceIte]; exact he'
          have hrank : (preceqRank c e').val < s := hs ▸ (preceqLt_iff_preceqRank_lt c e' e).mp
            (compTableauRec_col_strictMono c j.val j.isLt (by omega) he' hrec)
          have hTj'r : T ⟨j.val + 1, hj⟩ r = some e' := by
            rw [hT_j' r, targetStep, hrec_j']; simp [hrank]
          simp only [hTj'r, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          exact hfinish_stop (compTableauRec_succ_ne_some_of_stop c hj hrec (Or.inl ⟨heq, hln⟩))
        · have hrec_j' : compTableauRec c ⟨j.val + 1, hj⟩ r = some e := by
            rw [compTableauRec_succ]
            simp only [show ¬ r < c.blocksFun ⟨j.val + 1, hj⟩ by omega, ↓reduceIte]
            by_cases heq : r = c.blocksFun ⟨j.val + 1, hj⟩
            · have hnln : ¬ HasLeftNeighbour c ⟨j.val + 1, hj⟩ := fun hln ↦ hstop ⟨heq.symm, hln⟩
              simp only [heq, hnln, ↓reduceIte]; rwa [← heq]
            · simp only [heq, ↓reduceIte]; exact hrec
          have hTj'r : T ⟨j.val + 1, hj⟩ r = none := by
            rw [hT_j' r, targetStep, hrec_j']
            simp [show ¬ r < c.blocksFun ⟨j.val + 1, hj⟩ by omega, hs]
          simp only [hTj'r, Option.isNone_none, ↓reduceIte]
          cases d with
          | zero => omega
          | succ d' =>
            obtain ⟨hl', hr'⟩ := update_targetStep_invariants c hs hj hrec_j' hleft hright
            exact propagateFrom_targetStep c hs d' ⟨j.val + 1, hj⟩ (by dsimp only; omega) _ r
              hrec_j' hl' hr'
      · simp only [hlt, ↓reduceIte]
        by_cases heq : c.blocksFun ⟨j.val + 1, hj⟩ = r + 1
        · simp only [heq, ↓reduceIte]
          by_cases hln : HasLeftNeighbour c ⟨j.val + 1, hj⟩
          · have hrec_j' : compTableauRec c ⟨j.val + 1, hj⟩ (r + 1) = some e := by
              rw [compTableauRec_succ]; simp only [heq.symm, lt_irrefl, hln, ↓reduceIte]
              rw [show c.blocksFun ⟨j.val + 1, hj⟩ - 1 = r by omega]; exact hrec
            have hTj'r : T ⟨j.val + 1, hj⟩ (r + 1) = none := by
              rw [hT_j' (r + 1), targetStep, hrec_j']
              simp [show ¬ r + 1 < c.blocksFun ⟨j.val + 1, hj⟩ by omega, hs]
            simp only [hln, hTj'r, Option.isNone_none, and_self, ↓reduceIte]
            cases d with
            | zero => omega
            | succ d' =>
              obtain ⟨hl', hr'⟩ := update_targetStep_invariants c hs hj hrec_j' hleft hright
              exact propagateFrom_targetStep c hs d' ⟨j.val + 1, hj⟩ (by dsimp only; omega)
                _ (r + 1) hrec_j' hl' hr'
          · simp only [hln, false_and, ↓reduceIte]
            exact hfinish_stop
              (compTableauRec_succ_ne_some_of_stop c hj hrec (Or.inr (Or.inl ⟨heq, hln⟩)))
        · simp only [heq, ↓reduceIte]
          exact hfinish_stop
            (compTableauRec_succ_ne_some_of_stop c hj hrec (Or.inr (Or.inr (by omega))))
    · simp only [hj, ↓reduceDIte]
      funext k r'; exact hleft k (by change k.val ≤ j.val; omega) r'

private lemma compTableauStep_eq_targetStep (c : Composition n) :
    ∀ s ≤ n, compTableauStep c s = targetStep c s
  | 0, _ => by rw [compTableauStep_zero, targetStep_zero]
  | s + 1, hs => by
    have hlt : s < n := Nat.lt_of_succ_le hs
    rw [compTableauStep_succ c hlt, compTableauStep_eq_targetStep c s (Nat.le_of_succ_le hs),
      propagateEntry_def]
    set e := (preceqList c)[s]'(by rw [preceqList_length]; exact hlt)
    have hrank : (preceqRank c e).val = s :=
      congrArg Fin.val ((preceqRank c).apply_symm_apply ⟨s, hlt⟩)
    have hrec : compTableauRec c (colOf c e) (rowOf c e) = some e := by
      rw [compTableauRec_of_lt_blocksFun c (colOf c e) (rowOf_lt_blocksFun c e)]
      exact boxAt_colOf_rowOf c e
    refine propagateFrom_targetStep c hrank (c.length - 1 - (colOf c e).val) (colOf c e) rfl
      (targetStep c s) (rowOf c e) hrec ?_ (fun _ _ _ ↦ rfl)
    intro k hk r'
    by_cases hke : k = colOf c e
    · subst hke
      by_cases hrr' : r' = rowOf c e
      · subst hrr'; simp only [targetStep, hrec, rowOf_lt_blocksFun c e, true_or, ↓reduceIte]
      · exact targetStep_eq_of_ne c hrank fun hdup ↦
          hrr' (compTableauRec_col_injective c (colOf c e) hdup hrec)
    · exact targetStep_eq_of_ne c hrank fun hdup ↦
        hke (le_antisymm hk (compTableauRec_mem_implies_colOf_le c k.val k.isLt r' e hdup).1)

/-- Master equivalence theorem: the entry-by-entry algorithm $\mathscr{T}(\infty)$ coincides with
the column-by-column recurrence `compTableauRec`. -/
theorem compTableauInf_eq_compTableauRec (c : Composition n) :
    compTableauInf c = compTableauRec c := by
  rw [compTableauInf_def, compTableauStep_eq_targetStep c n le_rfl, targetStep_full]

end Algorithm

/-! ### Section 4: Semistandardness, Mirror Image, Structural API, and Witnesses -/

section StructuralAPI

variable {n : ℕ}

lemma compTableauInf_zero_col (c : Composition n) (h0 : 0 < c.length) (r : ℕ) :
    compTableauInf c ⟨0, h0⟩ r = boxAt c ⟨0, h0⟩ r := by
  rw [compTableauInf_eq_compTableauRec, compTableauRec_zero]

lemma compTableauInf_succ_col (c : Composition n) {k : ℕ} (hk : k + 1 < c.length) (r : ℕ) :
    compTableauInf c ⟨k + 1, hk⟩ r =
      if r < c.blocksFun ⟨k + 1, hk⟩ then boxAt c ⟨k + 1, hk⟩ r
      else if r = c.blocksFun ⟨k + 1, hk⟩ then
        if HasLeftNeighbour c ⟨k + 1, hk⟩ then
          compTableauInf c ⟨k, Nat.lt_of_succ_lt hk⟩ (c.blocksFun ⟨k + 1, hk⟩ - 1)
        else compTableauInf c ⟨k, Nat.lt_of_succ_lt hk⟩ (c.blocksFun ⟨k + 1, hk⟩)
      else compTableauInf c ⟨k, Nat.lt_of_succ_lt hk⟩ r := by
  rw [compTableauInf_eq_compTableauRec, compTableauRec_succ]

lemma compTableauInf_subtableau (c : Composition n) (j : Fin c.length) {r : ℕ}
    (hr : r < c.blocksFun j) : compTableauInf c j r = boxAt c j r :=
  compTableauInf_eq_compTableauRec c ▸ compTableauRec_of_lt_blocksFun c j hr

@[simp] lemma compTableauInf_colOf_rowOf (c : Composition n) (e : Fin n) :
    compTableauInf c (colOf c e) (rowOf c e) = some e := by
  rw [compTableauInf_subtableau c (colOf c e) (rowOf_lt_blocksFun c e), boxAt_colOf_rowOf]

lemma compTableauInf_isSome_of_lt_prefixMaxHeight (c : Composition n) (j : Fin c.length) {r : ℕ}
    (hr : r < prefixMaxHeight c j.val) : (compTableauInf c j r).isSome :=
  compTableauInf_eq_compTableauRec c ▸
    compTableauRec_isSome_of_lt_prefixMaxHeight c j.val j.isLt r hr

lemma compTableauInf_col_strictMono_preceq (c : Composition n) (j : Fin c.length) {r₁ r₂ : ℕ}
    {a b : Fin n} (hr : r₁ < r₂) (ha : compTableauInf c j r₁ = some a)
    (hb : compTableauInf c j r₂ = some b) : PreceqLt c a b := by
  rw [compTableauInf_eq_compTableauRec] at ha hb
  exact compTableauRec_col_strictMono c j.val j.isLt hr ha hb

lemma compTableauInf_col_injective (c : Composition n) (j : Fin c.length) {r₁ r₂ : ℕ} {e : Fin n}
    (h₁ : compTableauInf c j r₁ = some e) (h₂ : compTableauInf c j r₂ = some e) : r₁ = r₂ := by
  rw [compTableauInf_eq_compTableauRec] at h₁ h₂
  exact compTableauRec_col_injective c j h₁ h₂

lemma compTableauInf_mem_implies_colOf_le (c : Composition n) {j : Fin c.length} {r : ℕ}
    {e : Fin n} (h : compTableauInf c j r = some e) : colOf c e ≤ j ∧ rowOf c e ≤ r := by
  rw [compTableauInf_eq_compTableauRec] at h
  exact compTableauRec_mem_implies_colOf_le c j.val j.isLt r e h

lemma compTableauInf_eq_none_of_prefixMaxHeight_lt (c : Composition n) (j : Fin c.length) {r : ℕ}
    (hr : prefixMaxHeight c j.val < r) : compTableauInf c j r = none := by
  rcases j with ⟨k, hk⟩
  induction k with
  | zero =>
    rw [prefixMaxHeight_zero c hk] at hr; rw [compTableauInf_zero_col]
    exact boxAt_of_ge c ⟨0, hk⟩ (le_of_lt hr)
  | succ k ih =>
    rw [prefixMaxHeight_succ c hk] at hr; rw [compTableauInf_succ_col]
    have hgt : c.blocksFun ⟨k + 1, hk⟩ < r := by omega
    simp only [not_lt.mpr (le_of_lt hgt), ne_of_gt hgt, ↓reduceIte]
    exact ih (Nat.lt_of_succ_lt hk) (by dsimp only; omega)

lemma compTableauInf_eq_none_of_prefixMaxHeight_add_one_lt (c : Composition n) (j : Fin c.length)
    {r : ℕ} (hr : prefixMaxHeight c j.val + 1 < r) : compTableauInf c j r = none :=
  compTableauInf_eq_none_of_prefixMaxHeight_lt c j (by omega)

lemma compTableauInf_no_gaps (c : Composition n) (j : Fin c.length) {r₁ r₂ : ℕ} (hr : r₁ < r₂)
    (hs : (compTableauInf c j r₂).isSome) : (compTableauInf c j r₁).isSome := by
  rcases j with ⟨k, hk⟩
  induction k generalizing r₁ r₂ with
  | zero => rw [compTableauInf_zero_col, boxAt_isSome_iff] at hs ⊢; omega
  | succ k ih =>
    rw [compTableauInf_succ_col]
    split_ifs with hlt heq hln
    · exact (boxAt_isSome_iff c ⟨k + 1, hk⟩ r₁).mpr hlt
    · rw [compTableauInf_eq_compTableauRec]
      exact compTableauRec_isSome_pred_of_hasLeftNeighbour c hk hln
    all_goals
      rw [compTableauInf_succ_col] at hs
      have hr₂ : c.blocksFun ⟨k + 1, hk⟩ < r₂ := by omega
      simp only [not_lt.mpr (le_of_lt hr₂), ne_of_gt hr₂, ↓reduceIte] at hs
      exact ih (hk := Nat.lt_of_succ_lt hk) (by omega) hs

lemma compTableauInf_isSome_mono (c : Composition n) {j₁ j₂ : Fin c.length} (hj : j₁ ≤ j₂)
    {r : ℕ} (hs : (compTableauInf c j₁ r).isSome) : (compTableauInf c j₂ r).isSome := by
  obtain ⟨d, hd⟩ : ∃ d, j₂.val = j₁.val + d := Nat.exists_eq_add_of_le hj
  induction d generalizing j₂ with
  | zero => exact (Fin.ext (by omega) : j₂ = j₁) ▸ hs
  | succ d ih =>
    have hj₂ : j₂ = ⟨j₁.val + d + 1, by omega⟩ := Fin.ext (by omega)
    have hprev := ih (j₂ := ⟨j₁.val + d, by omega⟩) (by simp [Fin.le_def]) rfl
    rw [hj₂, compTableauInf_succ_col]
    split_ifs with hlt heq hln
    · exact (boxAt_isSome_iff c _ r).mpr hlt
    · rw [compTableauInf_eq_compTableauRec]
      exact compTableauRec_isSome_pred_of_hasLeftNeighbour c (by omega) hln
    · rwa [← heq]
    · exact hprev

lemma compTableauInf_row_antitone_preceq (c : Composition n) {j₁ j₂ : Fin c.length} (hj : j₁ ≤ j₂)
    {r : ℕ} {a b : Fin n} (ha : compTableauInf c j₁ r = some a)
    (hb : compTableauInf c j₂ r = some b) : PreceqLe c b a := by
  obtain ⟨d, hd⟩ : ∃ d, j₂.val = j₁.val + d := Nat.exists_eq_add_of_le hj
  induction d generalizing j₂ b with
  | zero =>
    have heq : j₂ = j₁ := Fin.ext (by omega); subst heq
    rw [ha] at hb; exact Or.inr (Option.some.inj hb).symm
  | succ d ih =>
    have hlt : j₁.val + d < c.length := by omega
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp
      (compTableauInf_isSome_mono c (j₁ := j₁) (j₂ := ⟨j₁.val + d, hlt⟩) (r := r)
        (by simp [Fin.le_def]) (by simp [ha]))
    have hstep : PreceqLe c b m := by
      have hj₂ : j₂ = ⟨j₁.val + d + 1, by omega⟩ := Fin.ext (by omega)
      rw [hj₂, compTableauInf_succ_col] at hb
      split_ifs at hb with h1 h2 h3
      · rw [boxAt_eq_some_iff] at hb
        have hcm := (compTableauInf_mem_implies_colOf_le c hm).1
        exact Or.inl (Or.inl (hb.1 ▸ lt_of_le_of_lt hcm (by simp [Fin.lt_def])))
      · have hpos := c.one_le_blocksFun ⟨j₁.val + d + 1, by omega⟩; rw [h2] at hm
        exact Or.inl (compTableauInf_col_strictMono_preceq c ⟨j₁.val + d, hlt⟩ (by omega) hb hm)
      · rw [h2] at hm; rw [hm] at hb; exact Or.inr (Option.some.inj hb).symm
      · rw [hm] at hb; exact Or.inr (Option.some.inj hb).symm
    exact hstep.trans (ih (j₂ := ⟨j₁.val + d, hlt⟩) (by simp [Fin.le_def]) hm rfl)

lemma compTableauInf_mem_between (c : Composition n) {j : Fin c.length} {r : ℕ} {e : Fin n}
    (h : compTableauInf c j r = some e) {k : Fin c.length}
    (hk₁ : colOf c e ≤ k) (hk₂ : k ≤ j) :
    ∃ r', rowOf c e ≤ r' ∧ r' ≤ r ∧ compTableauInf c k r' = some e := by
  obtain ⟨d, hd⟩ : ∃ d, j.val = k.val + d := Nat.exists_eq_add_of_le hk₂
  induction d generalizing j r with
  | zero =>
    have heq : j = k := Fin.ext (by omega); subst heq
    exact ⟨r, (compTableauInf_mem_implies_colOf_le c h).2, le_rfl, h⟩
  | succ d ih =>
    have hj : j = ⟨k.val + d + 1, by omega⟩ := Fin.ext (by omega)
    rw [hj, compTableauInf_succ_col] at h
    split_ifs at h with h1 h2 h3
    · rw [boxAt_eq_some_iff] at h
      have hcol : (colOf c e).val = k.val + d + 1 := congrArg Fin.val h.1
      have hk1v : (colOf c e).val ≤ k.val := hk₁; omega
    all_goals
      obtain ⟨r', hr₁, hr₂, hr₃⟩ := ih h (by simp [Fin.le_def]) rfl
      exact ⟨r', hr₁, by omega, hr₃⟩

lemma compTableauInf_step_row (c : Composition n) {j : Fin c.length} (hj : j.val + 1 < c.length)
    {r r' : ℕ} {e : Fin n} (h₁ : compTableauInf c j r = some e)
    (h₂ : compTableauInf c ⟨j.val + 1, hj⟩ r' = some e) :
    (r' = r ∧ c.blocksFun ⟨j.val + 1, hj⟩ ≤ r ∧
      ¬ (c.blocksFun ⟨j.val + 1, hj⟩ = r ∧ HasLeftNeighbour c ⟨j.val + 1, hj⟩)) ∨
    (r' = r + 1 ∧ c.blocksFun ⟨j.val + 1, hj⟩ = r + 1 ∧ HasLeftNeighbour c ⟨j.val + 1, hj⟩) := by
  have hcol : (colOf c e).val ≤ j.val := (compTableauInf_mem_implies_colOf_le c h₁).1
  rw [compTableauInf_succ_col] at h₂
  split_ifs at h₂ with hlt heq hln
  · rw [boxAt_eq_some_iff] at h₂
    have hce : (colOf c e).val = j.val + 1 := congrArg Fin.val h₂.1; omega
  · have hpos := c.one_le_blocksFun ⟨j.val + 1, hj⟩
    have hr := compTableauInf_col_injective c j h₂ h₁
    exact Or.inr ⟨by omega, by omega, hln⟩
  · have hr := compTableauInf_col_injective c j h₂ h₁
    exact Or.inl ⟨by omega, by omega, fun hcontra ↦ hln hcontra.2⟩
  · have hr := compTableauInf_col_injective c j h₂ h₁
    exact Or.inl ⟨hr, by omega, fun hcontra ↦ by omega⟩

/-- A partial tableau on `c` is semistandard for $\preceq$ if it has no vertical gaps, strictly
increases down columns in `PreceqLt`, and weakly decreases left-to-right along rows in `PreceqLe`.
-/
def IsPreceqSemiStandard (c : Composition n) (T : PartialTableau c) : Prop :=
  (∀ j r₁ r₂, r₁ < r₂ → (T j r₂).isSome → (T j r₁).isSome) ∧
  (∀ j r₁ r₂ a b, r₁ < r₂ → T j r₁ = some a → T j r₂ = some b → PreceqLt c a b) ∧
  (∀ j₁ j₂ r a b, j₁ < j₂ → T j₁ r = some a → T j₂ r = some b → PreceqLe c b a)

@[simp] lemma isPreceqSemiStandard_iff (c : Composition n) (T : PartialTableau c) :
    IsPreceqSemiStandard c T ↔
      (∀ j r₁ r₂, r₁ < r₂ → (T j r₂).isSome → (T j r₁).isSome) ∧
      (∀ j r₁ r₂ a b, r₁ < r₂ → T j r₁ = some a → T j r₂ = some b → PreceqLt c a b) ∧
      (∀ j₁ j₂ r a b, j₁ < j₂ → T j₁ r = some a → T j₂ r = some b → PreceqLe c b a) := Iff.rfl

/-- The completed composition tableau $\mathscr{T}(\infty)$ is semistandard for $\preceq$. -/
theorem isPreceqSemiStandard_compTableauInf (c : Composition n) :
    IsPreceqSemiStandard c (compTableauInf c) :=
  ⟨fun j _ _ hr hs ↦ compTableauInf_no_gaps c j hr hs,
   fun j _ _ _ _ hr ha hb ↦ compTableauInf_col_strictMono_preceq c j hr ha hb,
   fun _ _ _ _ _ hj ha hb ↦ compTableauInf_row_antitone_preceq c (le_of_lt hj) ha hb⟩

/-- Left-right mirror image of a partial tableau `T`, relabelling each entry via `preceqRank c`. -/
def mirrorTableau (c : Composition n) (T : PartialTableau c) : PartialTableau c :=
  fun j r ↦ (T j.rev r).map (preceqRank c)

lemma mirrorTableau_def (c : Composition n) (T : PartialTableau c) :
    mirrorTableau c T = fun j r ↦ (T j.rev r).map (preceqRank c) := rfl

@[simp] lemma mirrorTableau_apply (c : Composition n) (T : PartialTableau c) (j : Fin c.length)
    (r : ℕ) : mirrorTableau c T j r = (T j.rev r).map (preceqRank c) := rfl

/-- The mirror image of $\mathscr{T}(\infty)$ weakly increases left-to-right along rows for `≤`. -/
theorem mirrorTableau_compTableauInf_row_mono (c : Composition n) {j₁ j₂ : Fin c.length}
    (hj : j₁ ≤ j₂) {r : ℕ} {x y : Fin n}
    (hx : mirrorTableau c (compTableauInf c) j₁ r = some x)
    (hy : mirrorTableau c (compTableauInf c) j₂ r = some y) : x ≤ y := by
  simp only [mirrorTableau_apply, Option.map_eq_some_iff] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  exact (preceqLe_iff_preceqRank_le c a b).mp
    (compTableauInf_row_antitone_preceq c (Fin.rev_le_rev.mpr hj) hb ha)

/-- The mirror image of $\mathscr{T}(\infty)$ strictly increases down columns for `<`. -/
theorem mirrorTableau_compTableauInf_col_strictMono (c : Composition n) (j : Fin c.length)
    {r₁ r₂ : ℕ} {x y : Fin n} (hr : r₁ < r₂)
    (hx : mirrorTableau c (compTableauInf c) j r₁ = some x)
    (hy : mirrorTableau c (compTableauInf c) j r₂ = some y) : x < y := by
  simp only [mirrorTableau_apply, Option.map_eq_some_iff] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  exact (preceqLt_iff_preceqRank_lt c a b).mp
    (compTableauInf_col_strictMono_preceq c j.rev hr ha hb)

/-- The mirror image of $\mathscr{T}(\infty)$ has no gaps down columns. -/
theorem mirrorTableau_compTableauInf_col_no_gaps (c : Composition n) (j : Fin c.length)
    {r₁ r₂ : ℕ} (hr : r₁ < r₂) (hs : (mirrorTableau c (compTableauInf c) j r₂).isSome) :
    (mirrorTableau c (compTableauInf c) j r₁).isSome := by
  simp only [mirrorTableau_apply, Option.isSome_map] at hs ⊢
  exact compTableauInf_no_gaps c j.rev hr hs

/-- The mirror image of $\mathscr{T}(\infty)$ has no gaps along rows (rows are left-aligned). -/
theorem mirrorTableau_compTableauInf_row_no_gaps (c : Composition n) {j₁ j₂ : Fin c.length}
    (hj : j₁ ≤ j₂) {r : ℕ} (hs : (mirrorTableau c (compTableauInf c) j₂ r).isSome) :
    (mirrorTableau c (compTableauInf c) j₁ r).isSome := by
  simp only [mirrorTableau_apply, Option.isSome_map] at hs ⊢
  exact compTableauInf_isSome_mono c (Fin.rev_le_rev.mpr hj) hs

/-- The mirror image of $\mathscr{T}(\infty)$ contains the mirror of $\mathscr{T}$ as a
sub-tableau. -/
theorem mirrorTableau_compTableauInf_subtableau (c : Composition n) (j : Fin c.length) {r : ℕ}
    (hr : r < c.blocksFun j.rev) :
    mirrorTableau c (compTableauInf c) j r = mirrorTableau c (initTableau c) j r := by
  simp only [mirrorTableau_apply, initTableau_apply, compTableauInf_subtableau c j.rev hr]

end StructuralAPI

/-! ### Concrete Witnesses -/

section Witnesses

/-- The composition $(1, 2, 1)$ of $4$. -/
def comp121 : Composition 4 := ⟨[1, 2, 1], by decide, by decide⟩

/-- The composition $(2, 1)$ of $3$. -/
def comp21 : Composition 3 := ⟨[2, 1], by decide, by decide⟩

private lemma comp121_coords :
    (colOf comp121 0 = ⟨0, by decide⟩ ∧ rowOf comp121 0 = 0) ∧
    (colOf comp121 1 = ⟨1, by decide⟩ ∧ rowOf comp121 1 = 0) ∧
    (colOf comp121 2 = ⟨1, by decide⟩ ∧ rowOf comp121 2 = 1) ∧
    (colOf comp121 3 = ⟨2, by decide⟩ ∧ rowOf comp121 3 = 0) :=
  ⟨(boxAt_eq_some_iff comp121 ⟨0, by decide⟩ 0 0).mp (by decide),
   (boxAt_eq_some_iff comp121 ⟨1, by decide⟩ 0 1).mp (by decide),
   (boxAt_eq_some_iff comp121 ⟨1, by decide⟩ 1 2).mp (by decide),
   (boxAt_eq_some_iff comp121 ⟨2, by decide⟩ 0 3).mp (by decide)⟩

/-- Positive witness on $(1, 2, 1)$: verifies $3 \prec 1 \prec 2 \prec 0$, left-neighbour status,
and the completed column $2$ entries `(some 3, some 1, none)`. -/
theorem example121_compTableauInf :
    PreceqLt comp121 3 1 ∧ PreceqLt comp121 1 2 ∧ PreceqLt comp121 2 0 ∧
      HasLeftNeighbour comp121 ⟨2, by decide⟩ ∧ ¬ HasLeftNeighbour comp121 ⟨1, by decide⟩ ∧
      compTableauInf comp121 ⟨2, by decide⟩ 0 = some 3 ∧
      compTableauInf comp121 ⟨2, by decide⟩ 1 = some 1 ∧
      compTableauInf comp121 ⟨2, by decide⟩ 2 = none := by
  obtain ⟨⟨hc0, hr0⟩, ⟨hc1, hr1⟩, ⟨hc2, hr2⟩, ⟨hc3, hr3⟩⟩ := comp121_coords
  have hln2 : HasLeftNeighbour comp121 ⟨2, by decide⟩ := ⟨⟨0, by decide⟩, by decide, by decide⟩
  have hnln1 : ¬ HasLeftNeighbour comp121 ⟨1, by decide⟩ := by decide
  refine ⟨Or.inl (by rw [hc1, hc3]; decide), Or.inr ⟨hc1.trans hc2.symm, by omega⟩,
          Or.inl (by rw [hc0, hc2]; decide), hln2, hnln1, ?_, ?_, ?_⟩
  · rw [compTableauInf_subtableau comp121 ⟨2, by decide⟩ (by decide)]; decide
  · rw [compTableauInf_succ_col comp121 (k := 1) (by decide) 1]
    simp only [show comp121.blocksFun ⟨2, by decide⟩ = 1 by decide, lt_irrefl, hln2, ↓reduceIte]
    rw [compTableauInf_subtableau comp121 ⟨1, by decide⟩ (by decide)]; decide
  · rw [compTableauInf_succ_col comp121 (k := 1) (by decide) 2]
    simp only [show comp121.blocksFun ⟨2, by decide⟩ = 1 by decide, show ¬ (2 : ℕ) < 1 by omega,
      show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, compTableauInf_succ_col comp121 (k := 0) (by decide) 2,
      show comp121.blocksFun ⟨1, by decide⟩ = 2 by decide, lt_irrefl, hnln1,
      compTableauInf_zero_col comp121 (by decide) 2]
    decide

/-- Positive witness on $(2, 1)$: with no left neighbour for column $1$, the completed column $1$
entries are `(some 2, some 1, none)`. -/
theorem example21_compTableauInf :
    ¬ HasLeftNeighbour comp21 ⟨1, by decide⟩ ∧
      compTableauInf comp21 ⟨1, by decide⟩ 0 = some 2 ∧
      compTableauInf comp21 ⟨1, by decide⟩ 1 = some 1 ∧
      compTableauInf comp21 ⟨1, by decide⟩ 2 = none := by
  have hnln1 : ¬ HasLeftNeighbour comp21 ⟨1, by decide⟩ := by decide
  refine ⟨hnln1, ?_, ?_, ?_⟩
  · rw [compTableauInf_subtableau comp21 ⟨1, by decide⟩ (by decide)]; decide
  · rw [compTableauInf_succ_col comp21 (k := 0) (by decide) 1]
    simp only [show comp21.blocksFun ⟨1, by decide⟩ = 1 by decide, lt_irrefl, hnln1, ↓reduceIte,
      compTableauInf_zero_col comp21 (by decide) 1]
    decide
  · rw [compTableauInf_succ_col comp21 (k := 0) (by decide) 2]
    simp only [show comp21.blocksFun ⟨1, by decide⟩ = 1 by decide, show ¬ (2 : ℕ) < 1 by omega,
      show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, compTableauInf_zero_col comp21 (by decide) 2]
    decide

/-- Positive and negative witnesses for adjacency, line directions, and `HasNoRightAdjacent` on
the nontrivial composition $(1, 2, 1)$. -/
theorem example121_geometry_witnesses :
    AreAdjacent comp121 0 1 ∧ ¬ AreAdjacent comp121 0 3 ∧
      IsRightUpGoing comp121 2 3 ∧ ¬ IsRightUpGoing comp121 1 2 ∧
      IsRightDownGoing comp121 0 2 ∧ ¬ IsRightDownGoing comp121 2 3 ∧
      HasNoRightAdjacent comp121 2 ∧ ¬ HasNoRightAdjacent comp121 0 := by
  obtain ⟨⟨hc0, hr0⟩, ⟨hc1, hr1⟩, ⟨hc2, hr2⟩, ⟨hc3, hr3⟩⟩ := comp121_coords
  refine ⟨?_, ?_, ⟨by rw [hc2, hc3]; decide, by omega⟩,
          fun ⟨hlt, _⟩ ↦ lt_irrefl _ (by rw [hc1, hc2] at hlt; exact hlt),
          ⟨by rw [hc0, hc2]; decide, by omega⟩, fun ⟨_, hle⟩ ↦ by omega, ?_, ?_⟩
  · refine ⟨by omega, Or.inl ⟨by rw [hc0, hc1]; decide, fun j hj₁ hj₂ ↦ ?_⟩⟩
    rw [hc0] at hj₁; rw [hc1] at hj₂
    have h1 : 0 < j.val := hj₁; have h2 : j.val < 1 := hj₂; omega
  · rintro ⟨_, ⟨_, hmid⟩ | ⟨hlt, _⟩⟩
    · have hle := hmid ⟨1, by decide⟩ (by rw [hc0]; decide) (by rw [hc3]; decide)
      have hb1 : comp121.blocksFun ⟨1, by decide⟩ = 2 := by decide
      omega
    · rw [hc0, hc3] at hlt; exact absurd hlt (by decide)
  · intro j hj; rw [hc2] at hj
    have hj2 : j = ⟨2, by decide⟩ := Fin.ext (show j.val = 2 by
      have h1 : 1 < j.val := hj
      have h2 : j.val < 3 := j.isLt
      omega)
    subst hj2
    have hb2 : comp121.blocksFun ⟨2, by decide⟩ = 1 := by decide
    omega
  · intro h
    have hle := h ⟨1, by decide⟩ (by rw [hc0]; decide)
    have hb1 : comp121.blocksFun ⟨1, by decide⟩ = 2 := by decide
    omega

/-- Negative witness for `IsPreceqSemiStandard`: swapping the two entries of $(2)$ yields a
non-semistandard partial tableau on the nontrivial type `Fin 2`. -/
theorem exists_not_isPreceqSemiStandard :
    ∃ T : PartialTableau (Composition.single 2 (by omega)),
      ¬ IsPreceqSemiStandard (Composition.single 2 (by omega)) T := by
  let c : Composition 2 := Composition.single 2 (by omega)
  let T : PartialTableau c := fun _ r ↦ if r = 0 then some 1 else if r = 1 then some 0 else none
  have h0 := (boxAt_eq_some_iff c ⟨0, by decide⟩ 0 0).mp (by decide)
  have h1 := (boxAt_eq_some_iff c ⟨0, by decide⟩ 1 1).mp (by decide)
  refine ⟨T, fun hss ↦ ?_⟩
  have hlt : PreceqLt c 1 0 := hss.2.1 ⟨0, by decide⟩ 0 1 1 0 (by omega) rfl rfl
  exact PreceqLt.asymm (Or.inr ⟨h0.1.trans h1.1.symm, by omega⟩) hlt

end Witnesses

end Papers.arxiv_2211_06851
