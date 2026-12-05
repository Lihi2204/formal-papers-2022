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

public import Papers.arxiv_2206_15451.LeftInsertion

/-!
# Super Evacuation and the Dual Super-RSK Correspondence

Formalization of Section 3.4 (`SSS:SuperEvacuation`, `A:RSkalgoDual`, `P:RSkalgoDual`, and
worked examples) of Nohra Hage, "A super Robinson-Schensted-Knuth correspondence with symmetry
and the super Littlewood-Richardson rule" (`arXiv:2206.15451`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Super evacuation on super tableaux (`evacuateGrid`, `oppositeTableau`, `oppositeTwoRowed`)**:
   implements recursive Schutzenberger super-evacuation by vacating `(0, 0)`, applying
   `forwardSlide`, and placing the dualized entry in the vacated outer corner. Without
   circularity, proves `superRSK_Q_oppositeTwoRowed_grid` by induction on `w` via
   `superRSKSuperJeuDeTaquin` and `wordShape_oppositeWord`, deduces validity of
   `oppositeTableau t`, proves `superRSK_oppositeTwoRowed` via `symmetryRSK`, establishes
   `superEvacuationPlactic2` (`Eq:P:SuperEvacuationPlactic2`), and proves
   `oppositeTableau_involutive`.
2. **Dual construction of super-RSK (`dualRSKStep`, `dualRSKAlgo`, `rskAlgoDual_eq`)**:
   formalizes Algorithm `A:RSkalgoDual` by iterating right-to-left using `leftInsert`,
   `reverseSlide`, and top-left placement, proves `rskAlgoDual_eq` (`P:RSkalgoDual`) via
   `commutationProperty`, `superRSKSuperJeuDeTaquin`, and `reverseSlide_forwardSlide` /
   `forwardSlide_reverseSlide`, and verifies the full step-by-step traces on `ex1W` and `ex2W`.

## Main declarations

- `Papers.arxiv_2206_15451.evacuateGrid`, `Papers.arxiv_2206_15451.oppositeTwoRowed`,
  `Papers.arxiv_2206_15451.oppositeTableau`,
  `Papers.arxiv_2206_15451.superRSK_Q_oppositeTwoRowed_grid`,
  `Papers.arxiv_2206_15451.superRSK_oppositeTwoRowed`,
  `Papers.arxiv_2206_15451.superEvacuationPlactic2`,
  `Papers.arxiv_2206_15451.oppositeTableau_involutive`
- `Papers.arxiv_2206_15451.dualRSKStepSkew`, `Papers.arxiv_2206_15451.dualRSKStep`,
  `Papers.arxiv_2206_15451.dualRSKAlgo`, `Papers.arxiv_2206_15451.rskAlgoDual_eq`,
  `Papers.arxiv_2206_15451.forwardSlide_dualRSKStep_eq`,
  `Papers.arxiv_2206_15451.ex1_dualRSKAlgo`, `Papers.arxiv_2206_15451.ex2_dualRSKAlgo`

## Source correspondence

- `SuperRSK.tex`: Section 3.4.1 `SSS:SuperEvacuation`
  (`Eq:P:SuperEvacuationPlactic2`) and Section 3.4.2 (`A:RSkalgoDual`, `P:RSkalgoDual`, and
  worked examples at lines 3047--3557).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_15451

open SuperPlactic TauCeti List

section TopLeftHelpers

/-- Single-cell Young diagram `{(0, 0)}` removed at the start of each evacuation step. -/
def topLeftDiagram : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)

@[simp]
theorem mem_topLeftDiagram_iff {c : ℕ × ℕ} : c ∈ topLeftDiagram ↔ c = (0, 0) := by
  rw [topLeftDiagram, YoungDiagram.mem_ofRowLens]
  rcases c with ⟨_ | i, j⟩ <;> simp [Prod.ext_iff]

private theorem youngDiagram_eq_bot_iff_card_zero (μ : YoungDiagram) : μ = ⊥ ↔ μ.card = 0 :=
  ⟨fun h ↦ h ▸ by simp [YoungDiagram.card], fun h ↦ SetLike.ext fun c ↦ by
    simp only [YoungDiagram.notMem_bot, iff_false]
    exact fun hc ↦ by have := Finset.card_pos.mpr ⟨c, hc⟩; change μ.cells.card = 0 at h; omega⟩

/-- Every nonempty Young diagram contains the top-left cell `(0, 0)`. -/
theorem mem_zero_zero_of_ne_bot {μ : YoungDiagram} (hμ : μ ≠ ⊥) : (0, 0) ∈ μ := by
  by_contra hnot
  exact hμ (SetLike.ext fun c ↦ by
    simp only [YoungDiagram.notMem_bot, iff_false]
    exact fun hc ↦ hnot (μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc))

private theorem topLeftDiagram_le_of_ne_bot {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    topLeftDiagram ≤ μ :=
  fun _ hc ↦ (mem_topLeftDiagram_iff.mp hc) ▸ mem_zero_zero_of_ne_bot hμ

/-- `(0, 0)` is an inner corner of `μ / topLeftDiagram` whenever `μ ≠ ⊥`. -/
theorem isInnerCorner_topLeftDiagram {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    IsInnerCorner topLeftDiagram μ (0, 0) := by
  rw [isInnerCorner_iff, YoungDiagram.isCorner_def]
  exact ⟨topLeftDiagram_le_of_ne_bot hμ, mem_topLeftDiagram_iff.mpr rfl, by simp, by simp⟩

private theorem eraseInnerCorner_topLeftDiagram :
    eraseInnerCorner topLeftDiagram (0, 0) = ⊥ := by
  have hc : topLeftDiagram.IsCorner (0, 0) := by
    rw [YoungDiagram.isCorner_def]; exact ⟨by simp, by simp, by simp⟩
  refine SetLike.ext fun c ↦ ?_
  rw [eraseInnerCorner_def, hc.mem_erase_iff, mem_topLeftDiagram_iff]
  simp [YoungDiagram.notMem_bot]

private theorem notMem_eraseInnerCorner_topLeftDiagram (c : ℕ × ℕ) :
    c ∉ eraseInnerCorner topLeftDiagram (0, 0) := by
  rw [eraseInnerCorner_topLeftDiagram]; exact YoungDiagram.notMem_bot c

/-- Vacate `(0, 0)` of a nonempty straight super tableau `t`, giving `t / topLeftDiagram`. -/
def skewEraseTopLeft {α : Type*} [LinearOrder α] {ε : α → ZMod 2} {μ : YoungDiagram}
    (t : SuperTableau ε μ) (hμ : μ ≠ ⊥) : SuperSkewTableau ε topLeftDiagram μ where
  entry i j := if (i, j) = (0, 0) then none else t i j
  le := topLeftDiagram_le_of_ne_bot hμ
  isSome' {i j} hin hout := by
    rw [ite_eq_right (fun h ↦ hin (mem_topLeftDiagram_iff.mpr h))]; exact t.isSome hout
  none_inner' hin := by rw [ite_eq_left (mem_topLeftDiagram_iff.mp hin)]
  none_outer' hout := by split_ifs <;> [rfl; exact t.zeros hout]
  row_rel' {i j₁ j₂ _ _} hj _ hout₂ hx hy := by
    have hne₂ : (i, j₂) ≠ (0, 0) := fun h ↦ by cases h; omega
    by_cases hne₁ : (i, j₁) = (0, 0)
    · rw [ite_eq_left hne₁] at hx; cases hx
    · rw [ite_eq_right hne₁] at hx; rw [ite_eq_right hne₂] at hy
      exact t.row_rel' hj hout₂ hx hy
  col_rel' {i₁ i₂ j _ _} hi _ hout₂ hx hy := by
    have hne₂ : (i₂, j) ≠ (0, 0) := fun h ↦ by cases h; omega
    by_cases hne₁ : (i₁, j) = (0, 0)
    · rw [ite_eq_left hne₁] at hx; cases hx
    · rw [ite_eq_right hne₁] at hx; rw [ite_eq_right hne₂] at hy
      exact t.col_rel' hi hout₂ hx hy

@[simp]
theorem skewEraseTopLeft_apply {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ : YoungDiagram} (t : SuperTableau ε μ) (hμ : μ ≠ ⊥) (i j : ℕ) :
    skewEraseTopLeft t hμ i j = if (i, j) = (0, 0) then none else t i j := (rfl)

/-- Reinterpret a skew tableau whose inner shape is `eraseInnerCorner topLeftDiagram (0, 0)`
as a straight super tableau. -/
def stripTopLeft {α : Type*} [LinearOrder α] {ε : α → ZMod 2} {μ : YoungDiagram}
    (S : SuperSkewTableau ε (eraseInnerCorner topLeftDiagram (0, 0)) μ) :
    SuperTableau ε μ where
  entry := S.entry
  isSome' {i j} h := S.isSome (notMem_eraseInnerCorner_topLeftDiagram (i, j)) h
  zeros' {_ _} h := S.none_of_notMem_outer h
  row_rel' {i j₁ _ _ _} hj h₂ hx hy :=
    S.row_rel' hj (notMem_eraseInnerCorner_topLeftDiagram (i, j₁)) h₂ hx hy
  col_rel' {i₁ _ j _ _} hi h₂ hx hy :=
    S.col_rel' hi (notMem_eraseInnerCorner_topLeftDiagram (i₁, j)) h₂ hx hy

@[simp]
theorem stripTopLeft_apply {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ : YoungDiagram} (S : SuperSkewTableau ε (eraseInnerCorner topLeftDiagram (0, 0)) μ)
    (i j : ℕ) : stripTopLeft S i j = S i j := (rfl)

/-- Fill the top-left hole `(0, 0)` of `S : SuperSkewTableau ε topLeftDiagram μ` with `x`
given row admissibility against `S 0 1` and column admissibility against `S 1 0`. -/
def placeTopLeft {α : Type*} [LinearOrder α] {ε : α → ZMod 2} {μ : YoungDiagram}
    (S : SuperSkewTableau ε topLeftDiagram μ) (x : α)
    (hrow : (S 0 1).elim True (superRowRel ε x))
    (hcol : (S 1 0).elim True (superColRel ε x)) : SuperTableau ε μ where
  entry i j := if (i, j) = (0, 0) then some x else S i j
  isSome' {i j} h := by
    by_cases hij : (i, j) = (0, 0)
    · simp [hij]
    · rw [ite_eq_right hij]; exact S.isSome (fun hm ↦ hij (mem_topLeftDiagram_iff.mp hm)) h
  zeros' {i j} h := by
    have hij : (i, j) ≠ (0, 0) := fun heq ↦ h (S.le (mem_topLeftDiagram_iff.mpr heq))
    rw [ite_eq_right hij]; exact S.none_of_notMem_outer h
  row_rel' {i j₁ j₂ _ _} hj h₂ ha hb := by
    have hne₂ : (i, j₂) ≠ (0, 0) := fun h ↦ by cases h; omega
    rw [ite_eq_right hne₂] at hb
    by_cases hne₁ : (i, j₁) = (0, 0)
    · rcases Prod.mk.inj hne₁ with ⟨rfl, rfl⟩
      rw [ite_eq_left rfl] at ha; cases ha
      have h01 : (0, 1) ∈ μ := μ.up_left_mem le_rfl hj h₂
      have h01' : (0, 1) ∉ topLeftDiagram := by simp
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (S.isSome h01' h01)
      have hxz : superRowRel ε x z := by simpa [hz] using hrow
      rcases (Nat.succ_le_of_lt hj).eq_or_lt with rfl | hjlt
      · rw [hz] at hb; cases hb; exact hxz
      · exact hxz.trans (S.row_rel' hjlt h01' h₂ hz hb)
    · rw [ite_eq_right hne₁] at ha
      exact S.row_rel' hj (fun hm ↦ hne₁ (mem_topLeftDiagram_iff.mp hm)) h₂ ha hb
  col_rel' {i₁ i₂ j _ _} hi h₂ ha hb := by
    have hne₂ : (i₂, j) ≠ (0, 0) := fun h ↦ by cases h; omega
    rw [ite_eq_right hne₂] at hb
    by_cases hne₁ : (i₁, j) = (0, 0)
    · rcases Prod.mk.inj hne₁ with ⟨rfl, rfl⟩
      rw [ite_eq_left rfl] at ha; cases ha
      have h10 : (1, 0) ∈ μ := μ.up_left_mem hi le_rfl h₂
      have h10' : (1, 0) ∉ topLeftDiagram := by simp
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (S.isSome h10' h10)
      have hxz : superColRel ε x z := by simpa [hz] using hcol
      rcases (Nat.succ_le_of_lt hi).eq_or_lt with rfl | hilt
      · rw [hz] at hb; cases hb; exact hxz
      · exact hxz.trans (S.col_rel' hilt h10' h₂ hz hb)
    · rw [ite_eq_right hne₁] at ha
      exact S.col_rel' hi (fun hm ↦ hne₁ (mem_topLeftDiagram_iff.mp hm)) h₂ ha hb

@[simp]
theorem placeTopLeft_apply {α : Type*} [LinearOrder α] {ε : α → ZMod 2} {μ : YoungDiagram}
    (S : SuperSkewTableau ε topLeftDiagram μ) (x : α)
    (hrow : (S 0 1).elim True (superRowRel ε x))
    (hcol : (S 1 0).elim True (superColRel ε x)) (i j : ℕ) :
    placeTopLeft S x hrow hcol i j = if (i, j) = (0, 0) then some x else S i j := (rfl)

private theorem rowLens_topLeftDiagram : topLeftDiagram.rowLens = [1] := by
  rw [topLeftDiagram, YoungDiagram.rowLens_ofRowLens_eq_self]
  intro x hx; simp only [List.mem_singleton] at hx; omega

private def singletonTableau {α : Type*} [LinearOrder α] (ε : α → ZMod 2) (y : α) :
    SuperTableau ε topLeftDiagram :=
  SuperTableau.ofRows
    (by
      have h1 : (superRS ε [y]).1 = [[y]] := by
        rw [← List.nil_append [y], superRS_append_singleton]; simp
      simpa [h1] using isSuperTableauRows_superRS_fst ε [y])
    (by simp [rowLens_topLeftDiagram])

private theorem toRows_singletonTableau {α : Type*} [LinearOrder α] (ε : α → ZMod 2) (y : α) :
    (singletonTableau ε y).toRows = [[y]] :=
  SuperTableau.toRows_ofRows _ _

private def rowIndexTableau (μ : YoungDiagram) :
    SuperTableau (fun _ : ℕ ↦ (0 : ZMod 2)) μ where
  entry i j := if (i, j) ∈ μ then some i else none
  isSome' h := by simp [h]
  zeros' h := by simp [h]
  row_rel' {i j₁ j₂ _ _} hj h₂ hx hy := by
    rw [ite_eq_left (μ.up_left_mem le_rfl hj.le h₂)] at hx; rw [ite_eq_left h₂] at hy
    cases hx; cases hy; exact (superRowRel_refl_iff _ _).mpr rfl
  col_rel' {i₁ i₂ j _ _} hi h₂ hx hy := by
    rw [ite_eq_left (μ.up_left_mem hi.le le_rfl h₂)] at hx; rw [ite_eq_left h₂] at hy
    cases hx; cases hy; exact superColRel_of_lt hi

private theorem eq_of_addCell_eq {μ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : μ.IsAddable c₁) (h₂ : μ.IsAddable c₂) (heq : μ.addCell c₁ = μ.addCell c₂) :
    c₁ = c₂ :=
  (h₂.mem_addCell_iff.mp (heq ▸ μ.mem_addCell_self c₁)).resolve_left h₁.notMem

private theorem sigma_superTableau_ext_entry {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ₁ μ₂ : YoungDiagram} {t₁ : SuperTableau ε μ₁} {t₂ : SuperTableau ε μ₂}
    (hμ : μ₁ = μ₂) (h : ∀ i j, t₁ i j = t₂ i j) :
    (⟨μ₁, t₁⟩ : Σ μ : YoungDiagram, SuperTableau ε μ) = ⟨μ₂, t₂⟩ := by
  subst hμ; exact congrArg (Sigma.mk _) (SuperTableau.ext h)

private theorem sigma_superTableau_entry_eq {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ₁ μ₂ : YoungDiagram} {T₁ : SuperTableau ε μ₁} {T₂ : SuperTableau ε μ₂}
    (h : (⟨μ₁, T₁⟩ : Σ μ : YoungDiagram, SuperTableau ε μ) = ⟨μ₂, T₂⟩) (i j : ℕ) :
    T₁ i j = T₂ i j := by
  obtain ⟨rfl, h'⟩ := Sigma.ext_iff.mp h; cases eq_of_heq h'; rfl

private theorem sigma_pair_toRows {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2} {μ₁ μ₂ : YoungDiagram}
    {T₁ : SuperTableau ε₂ μ₁} {Q₁ : SuperTableau ε₁ μ₁}
    {T₂ : SuperTableau ε₂ μ₂} {Q₂ : SuperTableau ε₁ μ₂}
    (h : (⟨μ₁, T₁, Q₁⟩ : Σ μ : YoungDiagram, SuperTableau ε₂ μ × SuperTableau ε₁ μ) =
      ⟨μ₂, T₂, Q₂⟩) :
    (⟨μ₁, T₁⟩ : Σ μ : YoungDiagram, SuperTableau ε₂ μ) = ⟨μ₂, T₂⟩ ∧
      (⟨μ₁, Q₁⟩ : Σ μ : YoungDiagram, SuperTableau ε₁ μ) = ⟨μ₂, Q₂⟩ := by
  obtain ⟨rfl, hp⟩ := Sigma.ext_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hp); exact ⟨rfl, rfl⟩

private theorem sigma_prod_heq {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2} {μ₁ μ₂ : YoungDiagram} (h : μ₁ = μ₂)
    {T₁ : SuperTableau ε₂ μ₁} {Q₁ : SuperTableau ε₁ μ₁}
    {T₂ : SuperTableau ε₂ μ₂} {Q₂ : SuperTableau ε₁ μ₂}
    (hT : (⟨μ₁, T₁⟩ : Σ μ : YoungDiagram, SuperTableau ε₂ μ) = ⟨μ₂, T₂⟩)
    (hQ : (⟨μ₁, Q₁⟩ : Σ μ : YoungDiagram, SuperTableau ε₁ μ) = ⟨μ₂, Q₂⟩) :
    HEq (T₁, Q₁) (T₂, Q₂) := by
  subst h; obtain ⟨_, h₁'⟩ := Sigma.ext_iff.mp hT; obtain ⟨_, h₂'⟩ := Sigma.ext_iff.mp hQ
  cases eq_of_heq h₁'; cases eq_of_heq h₂'; rfl

private theorem sigma_skew_entry_eq {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ₁ μ₂ ν₁ ν₂ : YoungDiagram} {A : SuperSkewTableau ε μ₁ ν₁} {B : SuperSkewTableau ε μ₂ ν₂}
    (h : (⟨μ₁, ν₁, A⟩ : Σ μ ν : YoungDiagram, SuperSkewTableau ε μ ν) = ⟨μ₂, ν₂, B⟩)
    (i j : ℕ) : A i j = B i j := by
  obtain ⟨rfl, hp₁⟩ := Sigma.ext_iff.mp h
  obtain ⟨rfl, hp₂⟩ := Sigma.ext_iff.mp (eq_of_heq hp₁); cases eq_of_heq hp₂; rfl

private theorem sigma_skew_outer_eq {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ₁ μ₂ ν₁ ν₂ : YoungDiagram} {A : SuperSkewTableau ε μ₁ ν₁} {B : SuperSkewTableau ε μ₂ ν₂}
    (h : (⟨μ₁, ν₁, A⟩ : Σ μ ν : YoungDiagram, SuperSkewTableau ε μ ν) = ⟨μ₂, ν₂, B⟩) :
    ν₁ = ν₂ := by
  obtain ⟨rfl, hp₁⟩ := Sigma.ext_iff.mp h; exact (Sigma.ext_iff.mp (eq_of_heq hp₁)).1

private theorem appendToRow_eq_modify {γ : Type*} (a : γ) (k : ℕ) (rows : List (List γ)) :
    appendToRow a k rows =
      if k < rows.length then rows.modify k (· ++ [a]) else rows ++ [[a]] := by
  induction rows generalizing k with
  | nil => rw [appendToRow_nil]; simp
  | cons _ _ ih => cases k with
    | zero => rw [appendToRow_zero_cons]; simp
    | succ k => rw [appendToRow_succ_cons, ih]; simp; split_ifs <;> rfl

private theorem appendToRow_map_opt {γ δ : Type*} (f : γ → δ) (a : γ) (k : ℕ)
    (rows : List (List γ)) :
    (appendToRow a k rows).map (List.map f) = appendToRow (f a) k (rows.map (List.map f)) := by
  induction rows generalizing k with | nil => simp | cons _ _ ih => cases k <;> simp [ih]

private theorem getElem?_bind_appendToRow {γ : Type*} (a : γ) {k : ℕ}
    (rows : List (List γ)) (hk : k ≤ rows.length) (i j : ℕ) :
    (appendToRow a k rows)[i]?.bind (·[j]?) =
      if (i, j) = (k, (rows.getD k []).length) then some a else rows[i]?.bind (·[j]?) := by
  induction rows generalizing k i with
  | nil =>
    obtain rfl : k = 0 := by simpa using hk
    cases i <;> cases j <;> simp [Prod.ext_iff]
  | cons row rows ih =>
    cases k with
    | zero =>
      cases i with
      | zero =>
        simp only [appendToRow_zero_cons, getElem?_cons_zero, Option.bind_some, getD_cons_zero,
          Prod.mk.injEq, true_and]
        rcases lt_trichotomy j row.length with hj | rfl | hj
        · rw [getElem?_append_left hj, ite_eq_right hj.ne]
        · simp
        · rw [getElem?_eq_none (by simp; omega), getElem?_eq_none hj.le, ite_eq_right hj.ne']
      | succ i => simp [Prod.ext_iff]
    | succ k =>
      cases i with
      | zero => simp [Prod.ext_iff]
      | succ i =>
        rw [appendToRow_succ_cons, getElem?_cons_succ, getElem?_cons_succ, getD_cons_succ]
        simpa [Prod.ext_iff] using ih (by simpa using hk) i

private theorem foldl_superRSK_vs_rskSkew {α₁ α₂ : Type*} [LinearOrder α₂]
    (ε₂ : α₂ → ZMod 2) (x₁ : α₁) (y₁ : α₂) (w' : List (α₁ × α₂)) :
    let pR := w'.foldl (fun (p : List (List α₂) × List (List α₁)) xy ↦
      (superRowInsert ε₂ xy.2 p.1, appendToRow xy.1 (superRowInsertIndex ε₂ xy.2 p.1) p.2))
      ([[y₁]], [[x₁]])
    let pO := w'.foldl (fun (p : List (List α₂) × List (List (Option α₁))) xy ↦
      (superRowInsert ε₂ xy.2 p.1,
        appendToRow (some xy.1) (superRowInsertIndex ε₂ xy.2 p.1) p.2))
      ([[y₁]], [[none]])
    pR.1 = pO.1 ∧ pR.2 = pO.2.map (List.map (Option.getD · x₁)) ∧
      pO.2.length = pO.1.length ∧
      (∀ i j, pO.2[i]?.bind (·[j]?) = some none ↔ (i, j) = (0, 0)) := by
  induction w' using reverseRecOn with
  | nil =>
    refine ⟨rfl, rfl, rfl, fun i j ↦ ?_⟩
    cases i <;> cases j <;> simp [Prod.ext_iff]
  | append_singleton w' xy ih =>
    obtain ⟨h1, h2, hlen, hnone⟩ := ih
    simp only [foldl_append, foldl_cons, foldl_nil]
    set pR := w'.foldl (fun (p : List (List α₂) × List (List α₁)) xy ↦
      (superRowInsert ε₂ xy.2 p.1, appendToRow xy.1 (superRowInsertIndex ε₂ xy.2 p.1) p.2))
      ([[y₁]], [[x₁]])
    set pO := w'.foldl (fun (p : List (List α₂) × List (List (Option α₁))) xy ↦
      (superRowInsert ε₂ xy.2 p.1,
        appendToRow (some xy.1) (superRowInsertIndex ε₂ xy.2 p.1) p.2))
      ([[y₁]], [[none]])
    change pR.1 = pO.1 at h1
    set k := superRowInsertIndex ε₂ xy.2 pO.1
    have hk_len : k ≤ pO.2.length := hlen ▸ superRowInsertIndex_le_length ε₂ xy.2 pO.1
    refine ⟨by rw [h1], by rw [h1, h2, appendToRow_map_opt]; rfl,
      by rw [length_appendToRow _ hk_len, length_superRowInsert, hlen], fun i j ↦ ?_⟩
    rw [getElem?_bind_appendToRow (some xy.1) pO.2 hk_len i j]
    have h00_pos : 0 < (pO.2.getD 0 []).length := by
      have h0 := (hnone 0 0).mpr rfl
      cases hrow0 : pO.2[0]? with
      | none => simp [hrow0] at h0
      | some row0 =>
        rw [hrow0, Option.bind_some] at h0
        rw [getD_eq_getElem?_getD, hrow0, Option.getD_some]
        exact (List.getElem?_eq_some_iff.mp h0).1
    have hne00 : (k, (pO.2.getD k []).length) ≠ (0, 0) := fun h ↦ by
      rcases Prod.mk.inj h with ⟨hk0, hlen0⟩; rw [hk0] at hlen0; omega
    split_ifs with hij
    · constructor
      · intro h; cases h
      · exact fun h ↦ absurd (hij.symm.trans h) hne00
    · exact hnone i j

private theorem superRSKRows_cons_vs_rskSkewInsertRows {α₁ α₂ : Type*} [LinearOrder α₂]
    (ε₂ : α₂ → ZMod 2) (x₁ : α₁) (y₁ : α₂) (w' : List (α₁ × α₂)) :
    (superRSKRows ε₂ ((x₁, y₁) :: w')).1 = (rskSkewInsertRows ε₂ w' [[y₁]]).1 ∧
      (superRSKRows ε₂ ((x₁, y₁) :: w')).2[0]?.bind (·[0]?) = some x₁ ∧
      (∀ i j, (i, j) ≠ (0, 0) →
        (superRSKRows ε₂ ((x₁, y₁) :: w')).2[i]?.bind (·[j]?) =
          Option.join ((rskSkewInsertRows ε₂ w' [[y₁]]).2[i]?.bind (·[j]?))) := by
  obtain ⟨h1, h2, _, hnone⟩ := foldl_superRSK_vs_rskSkew ε₂ x₁ y₁ w'
  set pO := w'.foldl (fun (p : List (List α₂) × List (List (Option α₁))) xy ↦
    (superRowInsert ε₂ xy.2 p.1,
      appendToRow (some xy.1) (superRowInsertIndex ε₂ xy.2 p.1) p.2)) ([[y₁]], [[none]])
  have hrsk : superRSKRows ε₂ ((x₁, y₁) :: w') =
      w'.foldl (fun p xy ↦ (superRowInsert ε₂ xy.2 p.1,
        appendToRow xy.1 (superRowInsertIndex ε₂ xy.2 p.1) p.2)) ([[y₁]], [[x₁]]) := by
    rw [superRSKRows_def, foldl_cons]; simp
  have hskew : rskSkewInsertRows ε₂ w' [[y₁]] = pO := by rw [rskSkewInsertRows_def]; rfl
  rw [hrsk, hskew]
  have hbind (i j : ℕ) : (pO.2.map (List.map (Option.getD · x₁)))[i]?.bind (·[j]?) =
      (pO.2[i]?.bind (·[j]?)).map (Option.getD · x₁) := by
    rw [getElem?_map]; cases pO.2[i]? with | none => rfl | some _ => simp [getElem?_map]
  refine ⟨h1, ?_, fun i j hne ↦ ?_⟩
  · rw [h2, hbind, (hnone 0 0).mpr rfl]; rfl
  · rw [h2, hbind]
    cases h : pO.2[i]?.bind (·[j]?) with
    | none => rfl
    | some o => cases o with
      | none => exact absurd ((hnone i j).mp h) hne
      | some _ => rfl

private theorem superRSKRows_map_orderEmbedding {α₁ α₂ β₁ β₂ : Type*}
    [LinearOrder α₂] [LinearOrder β₂]
    (f₁ : α₁ → β₁) (f₂ : α₂ ↪o β₂) (ε₂ : β₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (superRSKRows ε₂ (w.map (Prod.map f₁ f₂))).1 =
        (superRSKRows (ε₂ ∘ f₂) w).1.map (List.map f₂) ∧
      (superRSKRows ε₂ (w.map (Prod.map f₁ f₂))).2 =
        (superRSKRows (ε₂ ∘ f₂) w).2.map (List.map f₁) := by
  have hb : ∀ (x : α₂) (row : List α₂),
      (superRowBump (ε₂ ∘ f₂) x row).1.map f₂ = (superRowBump ε₂ (f₂ x) (row.map f₂)).1 ∧
        (superRowBump (ε₂ ∘ f₂) x row).2.map f₂ = (superRowBump ε₂ (f₂ x) (row.map f₂)).2 := by
    intro x row
    induction row with
    | nil => simp
    | cons y row ih =>
      have hcol : superColRel (ε₂ ∘ f₂) x y ↔ superColRel ε₂ (f₂ x) (f₂ y) := by
        rw [superColRel_def, superColRel_def]; simp [f₂.lt_iff_lt, f₂.injective.eq_iff]
      have hrow : superRowRel (ε₂ ∘ f₂) y x ↔ superRowRel ε₂ (f₂ y) (f₂ x) := by
        rw [superRowRel_def, superRowRel_def]; simp [f₂.lt_iff_lt, f₂.injective.eq_iff]
      by_cases hc : superColRel (ε₂ ∘ f₂) x y
      · simp [superRowBump_cons_of_colRel, hc, hcol.mp hc]
      · have hr := (not_superColRel_iff (ε₂ ∘ f₂) y x).mp hc
        simp [superRowBump_cons_of_rowRel, hr, hrow.mp hr, ih]
  have hi : ∀ (x : α₂) (rows : List (List α₂)),
      (superRowInsert (ε₂ ∘ f₂) x rows).map (List.map f₂) =
          superRowInsert ε₂ (f₂ x) (rows.map (List.map f₂)) ∧
        superRowInsertIndex (ε₂ ∘ f₂) x rows =
          superRowInsertIndex ε₂ (f₂ x) (rows.map (List.map f₂)) := by
    intro x rows
    induction rows generalizing x with
    | nil => simp
    | cons row rows ih =>
      have hbx := hb x row
      cases h : (superRowBump (ε₂ ∘ f₂) x row).2 with
      | none =>
        have h' : (superRowBump ε₂ (f₂ x) (row.map f₂)).2 = none := by
          simpa [h] using hbx.2.symm
        simp [superRowInsert_cons_of_eq_none, superRowInsertIndex_cons_of_eq_none, h, h', hbx.1]
      | some y =>
        have h' : (superRowBump ε₂ (f₂ x) (row.map f₂)).2 = some (f₂ y) := by
          simpa [h] using hbx.2.symm
        obtain ⟨ih1, ih2⟩ := ih y
        simp [superRowInsert_cons_of_eq_some, superRowInsertIndex_cons_of_eq_some, h, h', hbx.1,
          ih1, ih2]
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w xy ih =>
    rw [map_append, map_singleton, superRSKRows_append_singleton, superRSKRows_append_singleton,
      ih.1, ih.2]
    obtain ⟨hins, hidx⟩ := hi xy.2 (superRSKRows (ε₂ ∘ f₂) w).1
    simp only [Prod.map_fst, Prod.map_snd]
    exact ⟨hins.symm, by rw [← hidx, appendToRow_map_opt]⟩

end TopLeftHelpers

/-! ### Section 3.4.1: Super Evacuation on Super Tableaux and `P:SuperEvacuationPlactic2` -/

section SuperEvacuation

/-- Raw grid produced by the **super evacuation** procedure (`SSS:SuperEvacuation`,
`SuperRSK.tex:2915-2925`): if `μ = ⊥`, returns `fun _ _ ↦ none`; otherwise vacates `(0, 0)`,
applies `forwardSlide`, recurses on the reduced tableau `t*`, and places `(t.get 0 0 _)ᵒᵈ`
into the vacated outer corner `forwardSlideCorner`. -/
def evacuateGrid {α : Type*} [LinearOrder α] {ε : α → ZMod 2} {μ : YoungDiagram}
    (t : SuperTableau ε μ) : ℕ → ℕ → Option αᵒᵈ :=
  if hcard : μ.card = 0 then fun _ _ ↦ none
  else
    have hμ : μ ≠ ⊥ := fun h ↦ hcard ((youngDiagram_eq_bot_iff_card_zero μ).mp h)
    let S := skewEraseTopLeft t hμ
    let hc := isInnerCorner_topLeftDiagram hμ
    let res := forwardSlide S (0, 0) hc
    let c_out := forwardSlideCorner S (0, 0) hc
    let tStar : SuperTableau ε res.1 := stripTopLeft res.2
    have hlt : res.1.card < μ.card := by
      have hcard' : res.1.card + 1 = μ.card := forwardSlide_outer_card S (0, 0) hc
      omega
    let prev := evacuateGrid tStar
    let x := OrderDual.toDual (t.get 0 0 (mem_zero_zero_of_ne_bot hμ))
    fun i j ↦ if (i, j) = c_out then some x else prev i j
termination_by μ.card

theorem evacuateGrid_bot {α : Type*} [LinearOrder α] {ε : α → ZMod 2} (t : SuperTableau ε ⊥) :
    evacuateGrid t = fun _ _ ↦ none := by
  rw [evacuateGrid, dite_eq_left (by simp [YoungDiagram.card])]

theorem evacuateGrid_of_ne_bot {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ : YoungDiagram} (t : SuperTableau ε μ) (hμ : μ ≠ ⊥) :
    evacuateGrid t =
      let S := skewEraseTopLeft t hμ
      let hc := isInnerCorner_topLeftDiagram hμ
      let res := forwardSlide S (0, 0) hc
      let c_out := forwardSlideCorner S (0, 0) hc
      let tStar : SuperTableau ε res.1 := stripTopLeft res.2
      let x := OrderDual.toDual (t.get 0 0 (mem_zero_zero_of_ne_bot hμ))
      fun i j ↦ if (i, j) = c_out then some x else evacuateGrid tStar i j := by
  have hcard : μ.card ≠ 0 := fun h ↦ hμ ((youngDiagram_eq_bot_iff_card_zero μ).mpr h)
  rw [evacuateGrid, dite_eq_right hcard]

private theorem evacuateGrid_sigma_congr {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ₁ μ₂ : YoungDiagram} {t₁ : SuperTableau ε μ₁} {t₂ : SuperTableau ε μ₂}
    (h : (⟨μ₁, t₁⟩ : Σ μ : YoungDiagram, SuperTableau ε μ) = ⟨μ₂, t₂⟩) :
    evacuateGrid t₁ = evacuateGrid t₂ := by
  obtain ⟨rfl, h'⟩ := Sigma.ext_iff.mp h; cases eq_of_heq h'; rfl

/-- The **opposite signed two-rowed array** `w*` over `α₁ᵒᵈ × α₂ᵒᵈ` obtained by reversing `w`
and dualizing every letter (`SuperRSK.tex:2944-2949`). -/
def oppositeTwoRowed {α₁ α₂ : Type*} (w : List (α₁ × α₂)) : List (α₁ᵒᵈ × α₂ᵒᵈ) :=
  (w.map (Prod.map OrderDual.toDual OrderDual.toDual)).reverse

theorem oppositeTwoRowed_def {α₁ α₂ : Type*} (w : List (α₁ × α₂)) :
    oppositeTwoRowed w = (w.map (Prod.map OrderDual.toDual OrderDual.toDual)).reverse := (rfl)

@[simp] theorem oppositeTwoRowed_nil {α₁ α₂ : Type*} :
    oppositeTwoRowed ([] : List (α₁ × α₂)) = [] := (rfl)

@[simp] theorem oppositeTwoRowed_cons {α₁ α₂ : Type*} (p : α₁ × α₂) (w : List (α₁ × α₂)) :
    oppositeTwoRowed (p :: w) =
      oppositeTwoRowed w ++ [(OrderDual.toDual p.1, OrderDual.toDual p.2)] := by
  simp [oppositeTwoRowed_def, Prod.map]

@[simp] theorem oppositeTwoRowed_append {α₁ α₂ : Type*} (u v : List (α₁ × α₂)) :
    oppositeTwoRowed (u ++ v) = oppositeTwoRowed v ++ oppositeTwoRowed u := by
  simp [oppositeTwoRowed_def]

@[simp] theorem length_oppositeTwoRowed {α₁ α₂ : Type*} (w : List (α₁ × α₂)) :
    (oppositeTwoRowed w).length = w.length := by simp [oppositeTwoRowed_def]

@[simp] theorem map_fst_oppositeTwoRowed {α₁ α₂ : Type*} (w : List (α₁ × α₂)) :
    (oppositeTwoRowed w).map Prod.fst = oppositeWord (w.map Prod.fst) := by
  simp [oppositeTwoRowed_def, oppositeWord_def, List.map_reverse, List.map_map, Function.comp_def]

@[simp] theorem map_snd_oppositeTwoRowed {α₁ α₂ : Type*} (w : List (α₁ × α₂)) :
    (oppositeTwoRowed w).map Prod.snd = oppositeWord (w.map Prod.snd) := by
  simp [oppositeTwoRowed_def, oppositeWord_def, List.map_reverse, List.map_map, Function.comp_def]

@[simp] theorem oppositeTwoRowed_involutive {α₁ α₂ : Type*} (w : List (α₁ × α₂)) :
    (oppositeTwoRowed (oppositeTwoRowed w)).map
      (Prod.map (fun x ↦ OrderDual.ofDual (OrderDual.ofDual x))
        (fun y ↦ OrderDual.ofDual (OrderDual.ofDual y))) = w := by
  simp [oppositeTwoRowed_def, List.map_reverse, List.map_map, Function.comp_def, Prod.map]

private theorem signedProdParity_eq {α₁ α₂ : Type*}
    (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (p : α₁ × α₂) :
    signedProdParity ε₁ ε₂ p = ε₁ p.1 + ε₂ p.2 := (rfl)

private theorem signedProdRowRel_dual_iff {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (p q : α₁ × α₂) :
    signedProdRowRel (dualParity ε₁) (dualParity ε₂)
        (Prod.map OrderDual.toDual OrderDual.toDual q)
        (Prod.map OrderDual.toDual OrderDual.toDual p) ↔
      signedProdRowRel ε₁ ε₂ p q := by
  rcases p with ⟨x₁, y₁⟩; rcases q with ⟨x₂, y₂⟩
  rw [signedProdRowRel_def, signedProdRowRel_def, signedProdLT_def, signedProdLT_def,
    signedProdParity_eq, signedProdParity_eq]
  simp only [Prod.map, OrderDual.toDual_lt_toDual, EmbeddingLike.apply_eq_iff_eq,
    dualParity_toDual, Prod.mk.injEq]
  by_cases hx : x₁ = x₂
  · subst hx; by_cases hy : y₁ = y₂
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  · simp [hx, Ne.symm hx]

/-- Reversing and dualizing a signed two-rowed array preserves validity. -/
@[simp]
theorem isSignedTwoRowed_oppositeTwoRowed {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2} {w : List (α₁ × α₂)} :
    IsSignedTwoRowed (dualParity ε₁) (dualParity ε₂) (oppositeTwoRowed w) ↔
      IsSignedTwoRowed ε₁ ε₂ w := by
  rw [isSignedTwoRowed_def, isSignedTwoRowed_def, oppositeTwoRowed_def, pairwise_reverse,
    pairwise_map]
  exact ⟨fun h ↦ h.imp fun {p q} hpq ↦ (signedProdRowRel_dual_iff ε₁ ε₂ p q).mp hpq,
    fun h ↦ h.imp fun {p q} hpq ↦ (signedProdRowRel_dual_iff ε₁ ε₂ p q).mpr hpq⟩

/-- Inversion commutes with taking the opposite two-rowed array: `(w*)^inv = (w^inv)*`
(`SuperRSK.tex:2948`). -/
theorem signedTwoRowInv_oppositeTwoRowed {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2} {w : List (α₁ × α₂)}
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    signedTwoRowInv (dualParity ε₂) (oppositeTwoRowed w) =
      oppositeTwoRowed (signedTwoRowInv ε₂ w) := by
  refine eq_of_isSignedTwoRowed_of_perm ?_
    (isSignedTwoRowed_signedTwoRowInv (isSignedTwoRowed_oppositeTwoRowed.mpr hw))
    (isSignedTwoRowed_oppositeTwoRowed.mpr (isSignedTwoRowed_signedTwoRowInv hw))
  refine (signedTwoRowInv_perm (dualParity ε₂) (oppositeTwoRowed w)).trans ?_
  have h1 : (oppositeTwoRowed w).map Prod.swap =
      ((w.map Prod.swap).map (Prod.map OrderDual.toDual OrderDual.toDual)).reverse := by
    simp [oppositeTwoRowed_def, List.map_reverse, List.map_map, Function.comp_def, Prod.map]
  rw [h1]
  exact (reverse_perm _).trans (((signedTwoRowInv_perm ε₂ w).symm.map
    (Prod.map (OrderDual.toDual : α₂ → α₂ᵒᵈ) (OrderDual.toDual : α₁ → α₁ᵒᵈ))).trans
    (reverse_perm _).symm)

/-- Opposite two-rowed arrays preserve `superRSKShape`. -/
@[simp]
theorem superRSKShape_oppositeTwoRowed {α₁ α₂ : Type*} [LinearOrder α₂]
    (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    superRSKShape (dualParity ε₂) (oppositeTwoRowed w) = superRSKShape ε₂ w := by
  rw [superRSKShape_eq_wordShape, superRSKShape_eq_wordShape, map_snd_oppositeTwoRowed]
  exact wordShape_oppositeWord ε₂ (w.map Prod.snd)

private theorem superRSKShape_nil {α₁ α₂ : Type*} [LinearOrder α₂] (ε₂ : α₂ → ZMod 2) :
    superRSKShape ε₂ ([] : List (α₁ × α₂)) = ⊥ := by
  rw [youngDiagram_eq_bot_iff_card_zero, card_superRSKShape]; rfl

private theorem superRSKShape_cons_ne_bot {α₁ α₂ : Type*} [LinearOrder α₂]
    (ε₂ : α₂ → ZMod 2) (xy : α₁ × α₂) (w' : List (α₁ × α₂)) :
    superRSKShape ε₂ (xy :: w') ≠ ⊥ := by
  intro h; have hc := card_superRSKShape ε₂ (xy :: w')
  rw [h] at hc; simp [YoungDiagram.card] at hc

private theorem superRSK_Q_entry_congr {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2} {u v : List (α₁ × α₂)} (h : u = v)
    (hu : IsSignedTwoRowed ε₁ ε₂ u) (hv : IsSignedTwoRowed ε₁ ε₂ v) :
    (superRSK_Q ε₁ ε₂ u hu).entry = (superRSK_Q ε₁ ε₂ v hv).entry := by
  subst h; rfl

private theorem superRSK_append_singleton_cell {α₁ α₂ : Type*}
    [LinearOrder α₁] [LinearOrder α₂] (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (w' : List (α₁ × α₂)) (x : α₁) (y : α₂)
    (hw : IsSignedTwoRowed ε₁ ε₂ (w' ++ [(x, y)])) :
    let hw' : IsSignedTwoRowed ε₁ ε₂ w' := hw.sublist (sublist_append_left _ _)
    let c := (superRSK_T ε₂ w').rowInsertCell y
    superRSKShape ε₂ (w' ++ [(x, y)]) = (superRSKShape ε₂ w').addCell c ∧
      (superRSKShape ε₂ w').IsAddable c ∧
      ∀ i j, superRSK_Q ε₁ ε₂ (w' ++ [(x, y)]) hw i j =
        if (i, j) = c then some x else superRSK_Q ε₁ ε₂ w' hw' i j := by
  intro hw' c
  have hT_sig : (⟨(superRSKShape ε₂ w').addCell c,
      (superRSK_T ε₂ w').rowInsert y⟩ : Σ μ : YoungDiagram, SuperTableau ε₂ μ) =
      ⟨superRSKShape ε₂ (w' ++ [(x, y)]), superRSK_T ε₂ (w' ++ [(x, y)])⟩ := by
    rw [sigma_superTableau_eq_iff_toRows, SuperTableau.toRows_rowInsert, toRows_superRSK_T,
      toRows_superRSK_T, superRSKRows_append_singleton]
  have hsh : superRSKShape ε₂ (w' ++ [(x, y)]) = (superRSKShape ε₂ w').addCell c :=
    (Sigma.ext_iff.mp hT_sig).1.symm
  have hadd : (superRSKShape ε₂ w').IsAddable c := (superRSK_T ε₂ w').isAddable_rowInsertCell y
  set k := superRowInsertIndex ε₂ y (superRSKRows ε₂ w').1
  have hk_len : k ≤ (superRSKRows ε₂ w').2.length :=
    length_superRSKRows_snd ε₂ w' ▸ superRowInsertIndex_le_length ε₂ y _
  have hrowk : (superRSKShape ε₂ (w' ++ [(x, y)])).rowLen k =
      (superRSKShape ε₂ w').rowLen k + 1 := by
    rw [rowLen_superRSKShape, superRSKRows_append_singleton, length_getD_superRowInsert]
    simp [k]
  have hc_mem : (k, (superRSKShape ε₂ w').rowLen k) ∈ (superRSKShape ε₂ w').addCell c := by
    rw [← hsh, YoungDiagram.mem_iff_lt_rowLen, hrowk]; omega
  have hc_not : (k, (superRSKShape ε₂ w').rowLen k) ∉ superRSKShape ε₂ w' := by
    rw [YoungDiagram.mem_iff_lt_rowLen]; exact lt_irrefl _
  have hc_eq : c = (k, ((superRSKRows ε₂ w').2.getD k []).length) := by
    have := (hadd.mem_addCell_iff.mp hc_mem).resolve_left hc_not
    rw [← this, rowLen_superRSKShape, length_getD_superRSKRows_eq]
  refine ⟨hsh, hadd, fun i j ↦ ?_⟩
  rw [superRSK_Q_apply, superRSK_Q_apply, superRSKRows_append_singleton, hc_eq]
  exact getElem?_bind_appendToRow x (superRSKRows ε₂ w').2 hk_len i j

private theorem superRSK_Q_cons_step_forwardSlide {α₁ α₂ : Type*}
    [LinearOrder α₁] [LinearOrder α₂] (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (x₁ : α₁) (y₁ : α₂) (w' : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ ((x₁, y₁) :: w')) :
    let hw' : IsSignedTwoRowed ε₁ ε₂ w' := hw.sublist (sublist_cons_self _ _)
    let Q := superRSK_Q ε₁ ε₂ ((x₁, y₁) :: w') hw
    let Q' := superRSK_Q ε₁ ε₂ w' hw'
    let μ := superRSKShape ε₂ ((x₁, y₁) :: w')
    let μ' := superRSKShape ε₂ w'
    have hμ : μ ≠ ⊥ := superRSKShape_cons_ne_bot ε₂ (x₁, y₁) w'
    let S := skewEraseTopLeft Q hμ
    let hc := isInnerCorner_topLeftDiagram hμ
    let res := forwardSlide S (0, 0) hc
    Q 0 0 = some x₁ ∧
      (⟨res.1, stripTopLeft res.2⟩ : Σ ν : YoungDiagram, SuperTableau ε₁ ν) = ⟨μ', Q'⟩ ∧
      res.1.addCell (forwardSlideCorner S (0, 0) hc) = μ ∧
      res.1.IsAddable (forwardSlideCorner S (0, 0) hc) := by
  intro hw' Q Q' μ μ' hμ S hc res
  obtain ⟨hTrows, hQ00, hQrest⟩ := superRSKRows_cons_vs_rskSkewInsertRows ε₂ x₁ y₁ w'
  have hQ00' : Q 0 0 = some x₁ := by rw [superRSK_Q_apply]; exact hQ00
  let t₁ := singletonTableau ε₂ y₁
  let S_rsk := rskSkewInsertS ε₁ ε₂ w' t₁ hw'
  have ht₁_rows : t₁.toRows = [[y₁]] := toRows_singletonTableau ε₂ y₁
  have hshape_eq : superRSKShape ε₂ ((x₁, y₁) :: w') = rskSkewInsertShape ε₂ w' t₁ := by
    apply YoungDiagram.rowLen_injective; ext i
    rw [rowLen_superRSKShape, rowLen_rskSkewInsertShape, ht₁_rows, hTrows]
  have hS_entry : ∀ i j, S i j = S_rsk i j := fun i j ↦ by
    by_cases hij : (i, j) = (0, 0)
    · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
      exact (S.none_of_mem_inner (mem_topLeftDiagram_iff.mpr rfl)).trans
        (S_rsk.none_of_mem_inner (mem_topLeftDiagram_iff.mpr rfl)).symm
    · rw [skewEraseTopLeft_apply, ite_eq_right hij, superRSK_Q_apply,
        rskSkewInsertS_apply, ht₁_rows]
      exact hQrest i j hij
  have hS_col : S.colReading = S_rsk.colReading := by
    rw [SuperSkewTableau.colReading_def, SuperSkewTableau.colReading_def,
      congrArg (·.rowLen 0) hshape_eq]
    refine List.flatMap_congr fun j _ ↦ ?_
    rw [SuperSkewTableau.colWord_def, SuperSkewTableau.colWord_def,
      congrArg (·.colLen 0) hshape_eq]
    exact List.filterMap_congr fun i _ ↦ hS_entry i j
  have hrel : SuperPlacticRel ε₁ (stripTopLeft res.2).colReading Q'.colReading := by
    change SuperPlacticRel ε₁ res.2.colReading Q'.colReading
    have h1 := (colReading_forwardSlide_rel S (0, 0) hc).symm
    rw [hS_col] at h1
    exact h1.trans (superRSKSuperJeuDeTaquin_plactic ε₁ ε₂ w' t₁ hw')
  have hsigma : (⟨res.1, stripTopLeft res.2⟩ :
      Σ ν : YoungDiagram, SuperTableau ε₁ ν) = ⟨μ', Q'⟩ := by
    rw [sigma_superTableau_eq_iff_toRows, ← SuperTableau.superRS_fst_colReading,
      ← SuperTableau.superRS_fst_colReading Q', ← crossSectionProperty_rows]
    exact hrel
  exact ⟨hQ00', hsigma, congrArg (fun p ↦ p.2.1) (reverseSlide_forwardSlide S (0, 0) hc),
    isEmptyOuterCorner_iff.mp (isEmptyOuterCorner_forwardSlideCorner S (0, 0) hc)⟩

/-- Entrywise agreement of `evacuateGrid (superRSK_Q ε₁ ε₂ w hw)` with
`superRSK_Q (dualParity ε₁) (dualParity ε₂) (oppositeTwoRowed w) _` by induction on `w`
using `superRSKSuperJeuDeTaquin` and `wordShape_oppositeWord`. -/
theorem superRSK_Q_oppositeTwoRowed_grid {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    (superRSK_Q (dualParity ε₁) (dualParity ε₂) (oppositeTwoRowed w)
      (isSignedTwoRowed_oppositeTwoRowed.mpr hw)).entry =
      evacuateGrid (superRSK_Q ε₁ ε₂ w hw) := by
  induction w with
  | nil =>
    have hevac : evacuateGrid (superRSK_Q ε₁ ε₂ [] hw) = fun _ _ ↦ none := by
      rw [evacuateGrid, dite_eq_left (by simp [card_superRSKShape])]
    rw [hevac]; funext i j
    exact SuperTableau.zeros _
      (by rw [oppositeTwoRowed_nil, superRSKShape_nil]; exact YoungDiagram.notMem_bot (i, j))
  | cons xy w' ih =>
    rcases xy with ⟨x₁, y₁⟩
    have hw' : IsSignedTwoRowed ε₁ ε₂ w' := hw.sublist (sublist_cons_self _ _)
    have hw_opp_app : IsSignedTwoRowed (dualParity ε₁) (dualParity ε₂)
        (oppositeTwoRowed w' ++ [(OrderDual.toDual x₁, OrderDual.toDual y₁)]) := by
      rw [← oppositeTwoRowed_cons (x₁, y₁) w']; exact isSignedTwoRowed_oppositeTwoRowed.mpr hw
    have hcongr := superRSK_Q_entry_congr (oppositeTwoRowed_cons (x₁, y₁) w')
      (isSignedTwoRowed_oppositeTwoRowed.mpr hw) hw_opp_app
    obtain ⟨hsh_app, hadd_app, hQ_app⟩ := superRSK_append_singleton_cell (dualParity ε₁)
      (dualParity ε₂) (oppositeTwoRowed w') (OrderDual.toDual x₁) (OrderDual.toDual y₁)
      hw_opp_app
    obtain ⟨hQ00, hsigma, hadd_fwd, haddable_fwd⟩ :=
      superRSK_Q_cons_step_forwardSlide ε₁ ε₂ x₁ y₁ w' hw
    have hμ : superRSKShape ε₂ ((x₁, y₁) :: w') ≠ ⊥ :=
      superRSKShape_cons_ne_bot ε₂ (x₁, y₁) w'
    have hres1_eq : (forwardSlide (skewEraseTopLeft (superRSK_Q ε₁ ε₂ ((x₁, y₁) :: w') hw) hμ)
        (0, 0) (isInnerCorner_topLeftDiagram hμ)).1 =
        superRSKShape (dualParity ε₂) (oppositeTwoRowed w') := by
      rw [superRSKShape_oppositeTwoRowed]; exact (Sigma.ext_iff.mp hsigma).1
    have hadd_fwd' : (superRSKShape (dualParity ε₂) (oppositeTwoRowed w')).addCell
        (forwardSlideCorner (skewEraseTopLeft (superRSK_Q ε₁ ε₂ ((x₁, y₁) :: w') hw) hμ)
          (0, 0) (isInnerCorner_topLeftDiagram hμ)) =
        superRSKShape (dualParity ε₂)
          (oppositeTwoRowed w' ++ [(OrderDual.toDual x₁, OrderDual.toDual y₁)]) := by
      rw [← hres1_eq, ← oppositeTwoRowed_cons (x₁, y₁) w', superRSKShape_oppositeTwoRowed]
      exact hadd_fwd
    have hc_eq : forwardSlideCorner
        (skewEraseTopLeft (superRSK_Q ε₁ ε₂ ((x₁, y₁) :: w') hw) hμ) (0, 0)
          (isInnerCorner_topLeftDiagram hμ) =
        (superRSK_T (dualParity ε₂) (oppositeTwoRowed w')).rowInsertCell
          (OrderDual.toDual y₁) :=
      eq_of_addCell_eq (hres1_eq ▸ haddable_fwd) hadd_app (hadd_fwd'.trans hsh_app)
    have hget00 : (superRSK_Q ε₁ ε₂ ((x₁, y₁) :: w') hw).get 0 0
        (mem_zero_zero_of_ne_bot hμ) = x₁ := SuperTableau.get_eq_of_eq_some _ _ hQ00
    rw [evacuateGrid_of_ne_bot (superRSK_Q ε₁ ε₂ ((x₁, y₁) :: w') hw) hμ]
    dsimp only
    rw [hc_eq, hget00, evacuateGrid_sigma_congr hsigma, ← ih hw']
    funext i j; rw [congrFun (congrFun hcongr i) j]; exact hQ_app i j

private noncomputable def rowIndexWitnessQ {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ : YoungDiagram} (t : SuperTableau ε μ) :
    { w : List (α × ℕ) // IsSignedTwoRowed ε (fun _ : ℕ ↦ (0 : ZMod 2)) w } :=
  (superRSKEquiv ε (fun _ : ℕ ↦ (0 : ZMod 2))).symm ⟨μ, rowIndexTableau μ, t⟩

private theorem rowIndexWitnessQ_spec {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ : YoungDiagram} (t : SuperTableau ε μ) :
    (⟨superRSKShape (fun _ : ℕ ↦ (0 : ZMod 2)) (rowIndexWitnessQ t).1,
        superRSK_Q ε (fun _ : ℕ ↦ (0 : ZMod 2)) (rowIndexWitnessQ t).1
          (rowIndexWitnessQ t).2⟩ : Σ ν, SuperTableau ε ν) = ⟨μ, t⟩ := by
  have h := (superRSKEquiv ε (fun _ : ℕ ↦ (0 : ZMod 2))).apply_symm_apply
    ⟨μ, rowIndexTableau μ, t⟩
  change superRSKEquiv ε (fun _ ↦ 0) (rowIndexWitnessQ t) = ⟨μ, rowIndexTableau μ, t⟩ at h
  rw [superRSKEquiv_apply] at h
  exact (sigma_pair_toRows h).2

private theorem oppositeTableau_props {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ : YoungDiagram} (t : SuperTableau ε μ) :
    (∀ {i j : ℕ}, (i, j) ∈ μ → (evacuateGrid t i j).isSome) ∧
      (∀ {i j : ℕ}, (i, j) ∉ μ → evacuateGrid t i j = none) ∧
      (∀ {i j₁ j₂ : ℕ} {x y : αᵒᵈ}, j₁ < j₂ → (i, j₂) ∈ μ →
        evacuateGrid t i j₁ = some x → evacuateGrid t i j₂ = some y →
        superRowRel (dualParity ε) x y) ∧
      (∀ {i₁ i₂ j : ℕ} {x y : αᵒᵈ}, i₁ < i₂ → (i₂, j) ∈ μ →
        evacuateGrid t i₁ j = some x → evacuateGrid t i₂ j = some y →
        superColRel (dualParity ε) x y) := by
  let w₀ := rowIndexWitnessQ t
  have hQ_sig := rowIndexWitnessQ_spec t
  have hμ : superRSKShape (dualParity (fun _ : ℕ ↦ (0 : ZMod 2)))
      (oppositeTwoRowed w₀.1) = μ := by
    rw [superRSKShape_oppositeTwoRowed]; exact (Sigma.ext_iff.mp hQ_sig).1
  let Q_opp := superRSK_Q (dualParity ε) (dualParity (fun _ : ℕ ↦ (0 : ZMod 2)))
    (oppositeTwoRowed w₀.1) (isSignedTwoRowed_oppositeTwoRowed.mpr w₀.2)
  have hgrid : Q_opp.entry = evacuateGrid t := by
    rw [superRSK_Q_oppositeTwoRowed_grid ε (fun _ ↦ 0) w₀.1 w₀.2]
    exact evacuateGrid_sigma_congr hQ_sig
  refine ⟨fun {i j} hij ↦ ?_, fun {i j} hij ↦ ?_, fun {i j₁ j₂ x y} hj h₂ hx hy ↦ ?_,
    fun {i₁ i₂ j x y} hi h₂ hx hy ↦ ?_⟩
  · rw [← hgrid]; exact Q_opp.isSome (hμ ▸ hij)
  · rw [← hgrid]; exact Q_opp.zeros (hμ ▸ hij)
  · rw [← hgrid] at hx hy; exact Q_opp.row_rel' hj (hμ ▸ h₂) hx hy
  · rw [← hgrid] at hx hy; exact Q_opp.col_rel' hi (hμ ▸ h₂) hx hy

/-- The **opposite super tableau** `t^{\mathrm{op}}` of `t : SuperTableau ε μ` produced by the
super-evacuation procedure (`SSS:SuperEvacuation`, `SuperRSK.tex:2915-2925`). -/
def oppositeTableau {α : Type*} [LinearOrder α] {ε : α → ZMod 2} {μ : YoungDiagram}
    (t : SuperTableau ε μ) : SuperTableau (dualParity ε) μ where
  entry := evacuateGrid t
  isSome' := (oppositeTableau_props t).1
  zeros' := (oppositeTableau_props t).2.1
  row_rel' := (oppositeTableau_props t).2.2.1
  col_rel' := (oppositeTableau_props t).2.2.2

theorem oppositeTableau_def {α : Type*} [LinearOrder α] {ε : α → ZMod 2} {μ : YoungDiagram}
    (t : SuperTableau ε μ) : (oppositeTableau t).entry = evacuateGrid t := (rfl)

@[simp]
theorem oppositeTableau_apply {α : Type*} [LinearOrder α] {ε : α → ZMod 2} {μ : YoungDiagram}
    (t : SuperTableau ε μ) (i j : ℕ) : oppositeTableau t i j = evacuateGrid t i j := (rfl)

private theorem oppositeTableau_sigma_congr {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ₁ μ₂ : YoungDiagram} {t₁ : SuperTableau ε μ₁} {t₂ : SuperTableau ε μ₂}
    (h : (⟨μ₁, t₁⟩ : Σ μ : YoungDiagram, SuperTableau ε μ) = ⟨μ₂, t₂⟩) :
    (⟨μ₁, oppositeTableau t₁⟩ : Σ μ : YoungDiagram, SuperTableau (dualParity ε) μ) =
      ⟨μ₂, oppositeTableau t₂⟩ := by
  obtain ⟨rfl, h'⟩ := Sigma.ext_iff.mp h; cases eq_of_heq h'; rfl

/-- Recording-tableau super-evacuation identity: `Q(w*) = Q(w)^{\mathrm{op}}`. -/
theorem superRSK_Q_oppositeTwoRowed {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    (⟨superRSKShape (dualParity ε₂) (oppositeTwoRowed w),
        superRSK_Q (dualParity ε₁) (dualParity ε₂) (oppositeTwoRowed w)
          (isSignedTwoRowed_oppositeTwoRowed.mpr hw)⟩ :
        Σ μ : YoungDiagram, SuperTableau (dualParity ε₁) μ) =
      ⟨superRSKShape ε₂ w, oppositeTableau (superRSK_Q ε₁ ε₂ w hw)⟩ := by
  refine sigma_superTableau_ext_entry (superRSKShape_oppositeTwoRowed ε₂ w) fun i j ↦ ?_
  rw [oppositeTableau_apply]
  exact congrFun (congrFun (superRSK_Q_oppositeTwoRowed_grid ε₁ ε₂ w hw) i) j

/-- Insertion-tableau super-evacuation identity: `T(w*) = T(w)^{\mathrm{op}}`, proved via
`symmetryRSK` and `(w*)^inv = (w^inv)*`. -/
theorem superRSK_T_oppositeTwoRowed {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    (⟨superRSKShape (dualParity ε₂) (oppositeTwoRowed w),
        superRSK_T (dualParity ε₂) (oppositeTwoRowed w)⟩ :
        Σ μ : YoungDiagram, SuperTableau (dualParity ε₂) μ) =
      ⟨superRSKShape ε₂ w, oppositeTableau (superRSK_T ε₂ w)⟩ := by
  let u := signedTwoRowInv ε₂ w
  have hu : IsSignedTwoRowed ε₂ ε₁ u := isSignedTwoRowed_signedTwoRowInv hw
  have hsym_w := (hasRSKSymmetry_iff _ _ _).mp (symmetryRSK hw)
  have hTQ_w : (⟨superRSKShape ε₂ w, superRSK_T ε₂ w⟩ :
      Σ μ : YoungDiagram, SuperTableau ε₂ μ) = ⟨superRSKShape ε₁ u, superRSK_Q ε₂ ε₁ u hu⟩ := by
    rw [sigma_superTableau_eq_iff_toRows, toRows_superRSK_T, toRows_superRSK_Q,
      (Prod.mk.inj hsym_w).2]
  have hopp_T := oppositeTableau_sigma_congr hTQ_w
  have hQ_u := (superRSK_Q_oppositeTwoRowed ε₂ ε₁ u hu).symm
  have hinv_opp : oppositeTwoRowed u = signedTwoRowInv (dualParity ε₂) (oppositeTwoRowed w) :=
    (signedTwoRowInv_oppositeTwoRowed hw).symm
  have hsym_opp := (hasRSKSymmetry_iff _ _ _).mp
    (symmetryRSK (isSignedTwoRowed_oppositeTwoRowed.mpr hw))
  have hTQ_opp : (⟨superRSKShape (dualParity ε₁) (oppositeTwoRowed u),
      superRSK_Q (dualParity ε₂) (dualParity ε₁) (oppositeTwoRowed u)
        (isSignedTwoRowed_oppositeTwoRowed.mpr hu)⟩ :
      Σ μ : YoungDiagram, SuperTableau (dualParity ε₂) μ) =
      ⟨superRSKShape (dualParity ε₂) (oppositeTwoRowed w),
        superRSK_T (dualParity ε₂) (oppositeTwoRowed w)⟩ := by
    rw [sigma_superTableau_eq_iff_toRows, toRows_superRSK_Q, toRows_superRSK_T]
    have hrows := (Prod.mk.inj hsym_opp).2; rw [← hinv_opp] at hrows; exact hrows
  exact ((hopp_T.trans hQ_u).trans hTQ_opp).symm

/-- **Proposition (`SuperRSK.tex:2950-2953`)**: if `RSK(w) = (T(w), Q(w))`, then
`RSK(w*) = (T(w)^{\mathrm{op}}, Q(w)^{\mathrm{op}})`. -/
theorem superRSK_oppositeTwoRowed {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    (⟨superRSKShape (dualParity ε₂) (oppositeTwoRowed w),
        superRSK_T (dualParity ε₂) (oppositeTwoRowed w),
        superRSK_Q (dualParity ε₁) (dualParity ε₂) (oppositeTwoRowed w)
          (isSignedTwoRowed_oppositeTwoRowed.mpr hw)⟩ :
        Σ μ : YoungDiagram, SuperTableau (dualParity ε₂) μ × SuperTableau (dualParity ε₁) μ) =
      ⟨superRSKShape ε₂ w,
        oppositeTableau (superRSK_T ε₂ w), oppositeTableau (superRSK_Q ε₁ ε₂ w hw)⟩ := by
  have hT := superRSK_T_oppositeTwoRowed ε₁ ε₂ w hw
  have hQ := superRSK_Q_oppositeTwoRowed ε₁ ε₂ w hw
  have hμ := superRSKShape_oppositeTwoRowed ε₂ w
  exact Sigma.ext hμ (sigma_prod_heq hμ hT hQ)

/-- **Equation `Eq:P:SuperEvacuationPlactic2` (`SuperRSK.tex:2931-2938`)**: the opposite
word of the column reading word of `t` is super-plactic equivalent to the column reading word
of `oppositeTableau t`. -/
theorem superEvacuationPlactic2 {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ : YoungDiagram} (t : SuperTableau ε μ) :
    SuperPlacticRel (dualParity ε) (oppositeWord t.colReading)
      (oppositeTableau t).colReading := by
  let w := (superRSKEquiv (fun _ : ℕ ↦ (0 : ZMod 2)) ε).symm ⟨μ, t, rowIndexTableau μ⟩
  have hw := (superRSKEquiv (fun _ : ℕ ↦ (0 : ZMod 2)) ε).apply_symm_apply
    ⟨μ, t, rowIndexTableau μ⟩
  change superRSKEquiv (fun _ : ℕ ↦ (0 : ZMod 2)) ε w = ⟨μ, t, rowIndexTableau μ⟩ at hw
  rw [superRSKEquiv_apply] at hw
  have hT_sig := (sigma_pair_toRows hw).1
  have hopp_T := (superRSK_T_oppositeTwoRowed (fun _ : ℕ ↦ (0 : ZMod 2)) ε w.1 w.2).trans
    (oppositeTableau_sigma_congr hT_sig)
  rw [sigma_superTableau_eq_iff_toRows] at hT_sig hopp_T
  rw [toRows_superRSK_T, superRSKRows_fst_eq_superRS] at hT_sig hopp_T
  have hrel₁ : SuperPlacticRel ε (w.1.map Prod.snd) t.colReading := by
    rw [crossSectionProperty_rows, hT_sig, SuperTableau.superRS_fst_colReading]
  have hrel₂ := (superEvacuationPlactic1 ε (w.1.map Prod.snd) t.colReading).mp hrel₁
  rw [crossSectionProperty_rows, ← map_snd_oppositeTwoRowed,
    hopp_T, ← SuperTableau.superRS_fst_colReading (oppositeTableau t),
    ← crossSectionProperty_rows] at hrel₂
  exact hrel₂.symm

/-- **Property (`SuperRSK.tex:2937`)**: super evacuation `t ↦ oppositeTableau t` is an
involution (row-list form). -/
theorem oppositeTableau_involutive_toRows {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ : YoungDiagram} (t : SuperTableau ε μ) :
    (oppositeTableau (oppositeTableau t)).toRows.map
        (List.map (fun x : (αᵒᵈ)ᵒᵈ ↦ OrderDual.ofDual (OrderDual.ofDual x))) =
      t.toRows := by
  let w := rowIndexWitnessQ t
  have hQ_sig := rowIndexWitnessQ_spec t
  have h1 := superRSK_Q_oppositeTwoRowed ε (fun _ : ℕ ↦ (0 : ZMod 2)) w.1 w.2
  have h2 := superRSK_Q_oppositeTwoRowed (dualParity ε) (dualParity (fun _ : ℕ ↦ (0 : ZMod 2)))
    (oppositeTwoRowed w.1) (isSignedTwoRowed_oppositeTwoRowed.mpr w.2)
  have h_fin :=
    h2.trans (oppositeTableau_sigma_congr (h1.trans (oppositeTableau_sigma_congr hQ_sig)))
  rw [sigma_superTableau_eq_iff_toRows, toRows_superRSK_Q] at h_fin
  have hQ_rows : t.toRows = (superRSKRows (fun _ : ℕ ↦ (0 : ZMod 2)) w.1).2 := by
    rw [sigma_superTableau_eq_iff_toRows, toRows_superRSK_Q] at hQ_sig; exact hQ_sig.symm
  let f₁ : α → (αᵒᵈ)ᵒᵈ := fun x ↦ OrderDual.toDual (OrderDual.toDual x)
  let f₂ : ℕ ↪o (ℕᵒᵈ)ᵒᵈ := {
    toFun := fun y ↦ OrderDual.toDual (OrderDual.toDual y)
    inj' := fun _ _ h ↦ OrderDual.toDual.injective (OrderDual.toDual.injective h)
    map_rel_iff' := OrderDual.toDual_le_toDual.trans OrderDual.toDual_le_toDual }
  have hw_map : oppositeTwoRowed (oppositeTwoRowed w.1) = w.1.map (Prod.map f₁ f₂) := by
    rw [oppositeTwoRowed_def, oppositeTwoRowed_def, List.map_reverse, List.reverse_reverse,
      List.map_map]; rfl
  have hmap := (superRSKRows_map_orderEmbedding f₁ f₂
    (dualParity (dualParity (fun _ : ℕ ↦ (0 : ZMod 2)))) w.1).2
  have hcomp : dualParity (dualParity (fun _ : ℕ ↦ (0 : ZMod 2))) ∘ f₂ =
      fun _ : ℕ ↦ (0 : ZMod 2) := rfl
  rw [← hw_map, hcomp, ← hQ_rows] at hmap
  rw [← h_fin, hmap, List.map_map]
  have hcomp_list : ((List.map (fun x : (αᵒᵈ)ᵒᵈ ↦ OrderDual.ofDual (OrderDual.ofDual x))) ∘
      (List.map f₁)) = id := funext fun row ↦ by simp [f₁, Function.comp_def]
  rw [hcomp_list, List.map_id]

private theorem superTableau_entry_eq_toRows_bind {δ : Type*} [LinearOrder δ]
    {η : δ → ZMod 2} {μ : YoungDiagram} (U : SuperTableau η μ) (i j : ℕ) :
    U i j = U.toRows[i]?.bind (·[j]?) := by
  have hU : SuperTableau.ofRows U.isSuperTableauRows_toRows U.map_length_toRows = U :=
    SuperTableau.toRows_injective (SuperTableau.toRows_ofRows _ _)
  conv_lhs => rw [← hU, SuperTableau.ofRows_apply]

/-- **Property (`SuperRSK.tex:2937`)**: super evacuation `t ↦ oppositeTableau t` is an
involution (entrywise form). -/
theorem oppositeTableau_involutive {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {μ : YoungDiagram} (t : SuperTableau ε μ) (i j : ℕ) :
    (oppositeTableau (oppositeTableau t) i j).map
        (fun x : (αᵒᵈ)ᵒᵈ ↦ OrderDual.ofDual (OrderDual.ofDual x)) = t i j := by
  rw [superTableau_entry_eq_toRows_bind (oppositeTableau (oppositeTableau t)),
    superTableau_entry_eq_toRows_bind t, ← oppositeTableau_involutive_toRows t, getElem?_map]
  cases (oppositeTableau (oppositeTableau t)).toRows[i]? with
  | none => rfl
  | some row => simp only [Option.map_some, Option.bind_some, getElem?_map]

end SuperEvacuation

/-! ### Section 3.4.2: Dual Super-RSK Algorithm (`A:RSkalgoDual` and `P:RSkalgoDual`) -/

section DualRSKAlgorithm

private theorem reverseSlide_congr {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {i₁ i₂ o₁ o₂ : YoungDiagram} {c₁ c₂ : ℕ × ℕ} (hi : i₁ = i₂) (ho : o₁ = o₂) (hc : c₁ = c₂)
    (S₁ : SuperSkewTableau ε i₁ o₁) (S₂ : SuperSkewTableau ε i₂ o₂) (hS : ∀ i j, S₁ i j = S₂ i j)
    (hc₁ : IsEmptyOuterCorner o₁ c₁) (hc₂ : IsEmptyOuterCorner o₂ c₂) :
    (⟨(reverseSlide S₁ c₁ hc₁).1, o₁.addCell c₁, (reverseSlide S₁ c₁ hc₁).2⟩ :
        Σ μ ν : YoungDiagram, SuperSkewTableau ε μ ν) =
      ⟨(reverseSlide S₂ c₂ hc₂).1, o₂.addCell c₂, (reverseSlide S₂ c₂ hc₂).2⟩ := by
  subst hi ho hc; have hEq : S₁ = S₂ := SuperSkewTableau.ext hS; subst hEq; rfl

private theorem forwardSlide_congr {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    {i₁ i₂ outer : YoungDiagram} {c₁ c₂ : ℕ × ℕ} (hi : i₁ = i₂) (hc : c₁ = c₂)
    (A : SuperSkewTableau ε i₁ outer) (B : SuperSkewTableau ε i₂ outer)
    (hAB : ∀ i j, A i j = B i j)
    (ha : IsInnerCorner i₁ outer c₁) (hb : IsInnerCorner i₂ outer c₂) :
    (⟨eraseInnerCorner i₁ c₁, (forwardSlide A c₁ ha).1, (forwardSlide A c₁ ha).2⟩ :
        Σ μ ν : YoungDiagram, SuperSkewTableau ε μ ν) =
      ⟨eraseInnerCorner i₂ c₂, (forwardSlide B c₂ hb).1, (forwardSlide B c₂ hb).2⟩ ∧
      forwardSlideCorner A c₁ ha = forwardSlideCorner B c₂ hb := by
  subst hi hc; have heq : A = B := SuperSkewTableau.ext hAB; subst heq; exact ⟨rfl, rfl⟩

variable {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]

/-- From any straight tableau `Q' : SuperTableau ε₁ μ'` and empty outer corner `c_out`,
`reverseSlide` always creates its inner hole at `(0, 0)`. -/
theorem reverseSlideCorner_bot_eq_zero_zero (ε₁ : α₁ → ZMod 2) {μ' : YoungDiagram}
    (Q' : SuperTableau ε₁ μ') (c_out : ℕ × ℕ) (hc : IsEmptyOuterCorner μ' c_out) :
    reverseSlideCorner ((SuperSkewTableau.botEquiv ε₁ μ').symm Q') c_out hc = (0, 0) := by
  set S' := (SuperSkewTableau.botEquiv ε₁ μ').symm Q'
  set r := (reverseSlide S' c_out hc).1
  set c := reverseSlideCorner S' c_out hc
  have hinner := isInnerCorner_reverseSlideCorner S' c_out hc
  have hc_mem : c ∈ r := ((YoungDiagram.isCorner_def _ _).mp (isInnerCorner_iff.mp hinner).2).1
  have herase : eraseInnerCorner r c = ⊥ :=
    (Sigma.ext_iff.mp (forwardSlide_reverseSlide S' c_out hc)).1
  have hr_ne : r ≠ ⊥ := fun h ↦ YoungDiagram.notMem_bot c (h ▸ hc_mem)
  by_contra hne
  have h00 : (0, 0) ∈ eraseInnerCorner r c :=
    (mem_eraseInnerCorner_iff (isInnerCorner_iff.mp hinner).2).mpr
      ⟨mem_zero_zero_of_ne_bot hr_ne, fun h ↦ hne h.symm⟩
  rw [herase] at h00; exact YoungDiagram.notMem_bot _ h00

private theorem reverseSlide_bot_inner_eq (ε₁ : α₁ → ZMod 2) {μ' : YoungDiagram}
    (Q' : SuperTableau ε₁ μ') (c_out : ℕ × ℕ) (hc : IsEmptyOuterCorner μ' c_out) :
    (reverseSlide ((SuperSkewTableau.botEquiv ε₁ μ').symm Q') c_out hc).1 = topLeftDiagram := by
  set S' := (SuperSkewTableau.botEquiv ε₁ μ').symm Q'
  set r := (reverseSlide S' c_out hc).1
  have hinner := isInnerCorner_reverseSlideCorner S' c_out hc
  have hhole := reverseSlideCorner_bot_eq_zero_zero ε₁ Q' c_out hc
  have herase : eraseInnerCorner r (0, 0) = ⊥ :=
    hhole ▸ (Sigma.ext_iff.mp (forwardSlide_reverseSlide S' c_out hc)).1
  refine SetLike.ext fun d ↦ ?_
  rw [mem_topLeftDiagram_iff]
  refine ⟨fun hd ↦ ?_, fun hd ↦
    hd ▸ hhole ▸ ((YoungDiagram.isCorner_def _ _).mp (isInnerCorner_iff.mp hinner).2).1⟩
  by_contra hne
  have herr := (mem_eraseInnerCorner_iff (hhole ▸ (isInnerCorner_iff.mp hinner).2)).mpr ⟨hd, hne⟩
  rw [herase] at herr; exact YoungDiagram.notMem_bot d herr

/-- Skew stage of one step of the dual super-RSK algorithm (`A:RSkalgoDual`): left-inserts `y`
into `T'` and applies `reverseSlide` to `Q'` at the newly added cell `leftInsertCell y T'`,
producing a skew tableau on `(μ'.addCell (T'.colInsertCell y)) / topLeftDiagram`. -/
def dualRSKStepSkew (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) {μ' : YoungDiagram}
    (_x : α₁) (y : α₂) (T' : SuperTableau ε₂ μ') (Q' : SuperTableau ε₁ μ') :
    Σ μ : YoungDiagram, SuperTableau ε₂ μ × SuperSkewTableau ε₁ topLeftDiagram μ :=
  let c_out := T'.colInsertCell y
  let hc : IsEmptyOuterCorner μ' c_out :=
    isEmptyOuterCorner_iff.mpr (T'.isAddable_colInsertCell y)
  let rev := reverseSlide ((SuperSkewTableau.botEquiv ε₁ μ').symm Q') c_out hc
  let hinner := reverseSlide_bot_inner_eq ε₁ Q' c_out hc
  let S : SuperSkewTableau ε₁ topLeftDiagram (μ'.addCell c_out) := {
    entry := rev.2.entry
    le := hinner ▸ rev.2.le
    isSome' := fun hin hout ↦ rev.2.isSome (fun hm ↦ hin (hinner ▸ hm)) hout
    none_inner' := fun hin ↦ rev.2.none_of_mem_inner (hinner ▸ hin)
    none_outer' := fun hout ↦ rev.2.none_of_notMem_outer hout
    row_rel' := fun hj hin hout hx hy ↦
      rev.2.row_rel' hj (fun hm ↦ hin (hinner ▸ hm)) hout hx hy
    col_rel' := fun hi hin hout hx hy ↦
      rev.2.col_rel' hi (fun hm ↦ hin (hinner ▸ hm)) hout hx hy }
  ⟨μ'.addCell c_out, leftInsert y T', S⟩

@[simp] theorem dualRSKStepSkew_fst (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) {μ' : YoungDiagram}
    (x : α₁) (y : α₂) (T' : SuperTableau ε₂ μ') (Q' : SuperTableau ε₁ μ') :
    (dualRSKStepSkew ε₁ ε₂ x y T' Q').1 = μ'.addCell (leftInsertCell y T') := by
  rw [leftInsertCell_def]; rfl

theorem dualRSKStepSkew_snd_fst (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) {μ' : YoungDiagram}
    (x : α₁) (y : α₂) (T' : SuperTableau ε₂ μ') (Q' : SuperTableau ε₁ μ') :
    (⟨(dualRSKStepSkew ε₁ ε₂ x y T' Q').1, (dualRSKStepSkew ε₁ ε₂ x y T' Q').2.1⟩ :
        Σ μ : YoungDiagram, SuperTableau ε₂ μ) =
      ⟨μ'.addCell (T'.colInsertCell y), leftInsert y T'⟩ := (rfl)

@[simp] theorem dualRSKStepSkew_snd_fst_apply (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    {μ' : YoungDiagram} (x : α₁) (y : α₂) (T' : SuperTableau ε₂ μ') (Q' : SuperTableau ε₁ μ')
    (i j : ℕ) : (dualRSKStepSkew ε₁ ε₂ x y T' Q').2.1 i j = leftInsert y T' i j := (rfl)

@[simp] theorem dualRSKStepSkew_snd_snd_apply (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    {μ' : YoungDiagram} (x : α₁) (y : α₂) (T' : SuperTableau ε₂ μ') (Q' : SuperTableau ε₁ μ')
    (i j : ℕ) :
    (dualRSKStepSkew ε₁ ε₂ x y T' Q').2.2 i j =
      (reverseSlide ((SuperSkewTableau.botEquiv ε₁ μ').symm Q')
        (T'.colInsertCell y) (isEmptyOuterCorner_iff.mpr (T'.isAddable_colInsertCell y))).2 i j :=
  (rfl)

/-- Single step of **Algorithm `A:RSkalgoDual` (`SuperRSK.tex:3027-3029`)**: left-inserts `y`
into `T'`, reverse-slides `Q'` from the newly added cell `leftInsertCell y T'`, and places `x`
in the top-leftmost box `(0, 0)`. -/
def dualRSKStep (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) {μ' : YoungDiagram}
    (x : α₁) (y : α₂) (T' : SuperTableau ε₂ μ') (Q' : SuperTableau ε₁ μ')
    (hvalid : ((dualRSKStepSkew ε₁ ε₂ x y T' Q').2.2 0 1).elim True (superRowRel ε₁ x) ∧
      ((dualRSKStepSkew ε₁ ε₂ x y T' Q').2.2 1 0).elim True (superColRel ε₁ x)) :
    Σ μ : YoungDiagram, SuperTableau ε₂ μ × SuperTableau ε₁ μ :=
  let step := dualRSKStepSkew ε₁ ε₂ x y T' Q'
  ⟨step.1, step.2.1, placeTopLeft step.2.2 x hvalid.1 hvalid.2⟩

theorem dualRSKStep_def (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) {μ' : YoungDiagram}
    (x : α₁) (y : α₂) (T' : SuperTableau ε₂ μ') (Q' : SuperTableau ε₁ μ')
    (hvalid : ((dualRSKStepSkew ε₁ ε₂ x y T' Q').2.2 0 1).elim True (superRowRel ε₁ x) ∧
      ((dualRSKStepSkew ε₁ ε₂ x y T' Q').2.2 1 0).elim True (superColRel ε₁ x)) :
    dualRSKStep ε₁ ε₂ x y T' Q' hvalid =
      ⟨(dualRSKStepSkew ε₁ ε₂ x y T' Q').1, (dualRSKStepSkew ε₁ ε₂ x y T' Q').2.1,
        placeTopLeft (dualRSKStepSkew ε₁ ε₂ x y T' Q').2.2 x hvalid.1 hvalid.2⟩ := (rfl)

@[simp] theorem dualRSKStep_fst (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) {μ' : YoungDiagram}
    (x : α₁) (y : α₂) (T' : SuperTableau ε₂ μ') (Q' : SuperTableau ε₁ μ') (hvalid) :
    (dualRSKStep ε₁ ε₂ x y T' Q' hvalid).1 = μ'.addCell (leftInsertCell y T') := by
  rw [leftInsertCell_def]; rfl

theorem dualRSKStep_snd_fst (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) {μ' : YoungDiagram}
    (x : α₁) (y : α₂) (T' : SuperTableau ε₂ μ') (Q' : SuperTableau ε₁ μ') (hvalid) :
    (⟨(dualRSKStep ε₁ ε₂ x y T' Q' hvalid).1, (dualRSKStep ε₁ ε₂ x y T' Q' hvalid).2.1⟩ :
        Σ μ : YoungDiagram, SuperTableau ε₂ μ) =
      ⟨μ'.addCell (T'.colInsertCell y), leftInsert y T'⟩ := (rfl)

@[simp] theorem dualRSKStep_snd_fst_apply (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    {μ' : YoungDiagram} (x : α₁) (y : α₂) (T' : SuperTableau ε₂ μ') (Q' : SuperTableau ε₁ μ')
    (hvalid) (i j : ℕ) : (dualRSKStep ε₁ ε₂ x y T' Q' hvalid).2.1 i j = leftInsert y T' i j :=
  (rfl)

@[simp] theorem dualRSKStep_snd_snd_apply (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    {μ' : YoungDiagram} (x : α₁) (y : α₂) (T' : SuperTableau ε₂ μ') (Q' : SuperTableau ε₁ μ')
    (hvalid) (i j : ℕ) :
    (dualRSKStep ε₁ ε₂ x y T' Q' hvalid).2.2 i j =
      if (i, j) = (0, 0) then some x else (dualRSKStepSkew ε₁ ε₂ x y T' Q').2.2 i j := (rfl)

private theorem dualRSKStep_of_superRSK (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (x : α₁) (y : α₂) (w' : List (α₁ × α₂)) (hw : IsSignedTwoRowed ε₁ ε₂ ((x, y) :: w')) :
    let hw' : IsSignedTwoRowed ε₁ ε₂ w' := hw.sublist (sublist_cons_self _ _)
    let T' := superRSK_T ε₂ w'
    let Q' := superRSK_Q ε₁ ε₂ w' hw'
    let step := dualRSKStepSkew ε₁ ε₂ x y T' Q'
    ((step.2.2 0 1).elim True (superRowRel ε₁ x) ∧
        (step.2.2 1 0).elim True (superColRel ε₁ x)) ∧
      ∀ hvalid, dualRSKStep ε₁ ε₂ x y T' Q' hvalid =
        ⟨superRSKShape ε₂ ((x, y) :: w'),
          superRSK_T ε₂ ((x, y) :: w'), superRSK_Q ε₁ ε₂ ((x, y) :: w') hw⟩ := by
  intro hw' T' Q' step
  have hfold (u : List (α₁ × α₂)) : (⟨superRSKShape ε₂ u, superRSK_T ε₂ u⟩ :
      Σ μ : YoungDiagram, SuperTableau ε₂ μ) = foldrLeftInsert ε₂ (u.map Prod.snd) := by
    rw [foldrLeftInsert_eq_ofWord, sigma_superTableau_eq_iff_toRows, toRows_superRSK_T,
      SuperTableau.toRows_ofWord, superRSKRows_fst_eq_superRS]
  have hleft_congr : ∀ {μ₁ μ₂ : YoungDiagram} {A : SuperTableau ε₂ μ₁} {B : SuperTableau ε₂ μ₂},
      (⟨μ₁, A⟩ : Σ μ : YoungDiagram, SuperTableau ε₂ μ) = ⟨μ₂, B⟩ →
      (⟨μ₁.addCell (A.colInsertCell y), leftInsert y A⟩ :
        Σ μ : YoungDiagram, SuperTableau ε₂ μ) =
      ⟨μ₂.addCell (B.colInsertCell y), leftInsert y B⟩ := by
    intro _ _ _ _ h; obtain ⟨rfl, h'⟩ := Sigma.ext_iff.mp h; cases eq_of_heq h'; rfl
  have hT_eq : (⟨(superRSKShape ε₂ w').addCell (T'.colInsertCell y), leftInsert y T'⟩ :
      Σ μ : YoungDiagram, SuperTableau ε₂ μ) =
      ⟨superRSKShape ε₂ ((x, y) :: w'), superRSK_T ε₂ ((x, y) :: w')⟩ := by
    rw [hleft_congr (hfold w'), hfold ((x, y) :: w'), map_cons, foldrLeftInsert_cons]
  have hμ_eq : (superRSKShape ε₂ w').addCell (T'.colInsertCell y) =
      superRSKShape ε₂ ((x, y) :: w') := (Sigma.ext_iff.mp hT_eq).1
  obtain ⟨hQ00, hsigma, hadd_fwd, haddable_fwd⟩ :=
    superRSK_Q_cons_step_forwardSlide ε₁ ε₂ x y w' hw
  have hμ : superRSKShape ε₂ ((x, y) :: w') ≠ ⊥ := superRSKShape_cons_ne_bot ε₂ (x, y) w'
  set Q := superRSK_Q ε₁ ε₂ ((x, y) :: w') hw
  set S_Q := skewEraseTopLeft Q hμ
  set res := forwardSlide S_Q (0, 0) (isInnerCorner_topLeftDiagram hμ)
  have hres1_eq : res.1 = superRSKShape ε₂ w' := (Sigma.ext_iff.mp hsigma).1
  have hadd_fwd' : (superRSKShape ε₂ w').addCell
      (forwardSlideCorner S_Q (0, 0) (isInnerCorner_topLeftDiagram hμ)) =
      superRSKShape ε₂ ((x, y) :: w') := by rw [← hres1_eq]; exact hadd_fwd
  have hc_out_eq : forwardSlideCorner S_Q (0, 0) (isInnerCorner_topLeftDiagram hμ) =
      T'.colInsertCell y :=
    eq_of_addCell_eq (hres1_eq ▸ haddable_fwd) (T'.isAddable_colInsertCell y)
      (hadd_fwd'.trans hμ_eq.symm)
  have hrev_eq : (⟨(reverseSlide ((SuperSkewTableau.botEquiv ε₁ _).symm Q')
        (T'.colInsertCell y) (isEmptyOuterCorner_iff.mpr (T'.isAddable_colInsertCell y))).1,
      (superRSKShape ε₂ w').addCell (T'.colInsertCell y),
      (reverseSlide ((SuperSkewTableau.botEquiv ε₁ _).symm Q')
        (T'.colInsertCell y) (isEmptyOuterCorner_iff.mpr (T'.isAddable_colInsertCell y))).2⟩ :
      Σ μ ν : YoungDiagram, SuperSkewTableau ε₁ μ ν) =
      ⟨topLeftDiagram, superRSKShape ε₂ ((x, y) :: w'), S_Q⟩ :=
    (reverseSlide_congr eraseInnerCorner_topLeftDiagram hres1_eq hc_out_eq res.2
      ((SuperSkewTableau.botEquiv ε₁ _).symm Q') (sigma_superTableau_entry_eq hsigma)
      (isEmptyOuterCorner_forwardSlideCorner S_Q (0, 0) (isInnerCorner_topLeftDiagram hμ))
      (isEmptyOuterCorner_iff.mpr (T'.isAddable_colInsertCell y))).symm.trans
      (reverseSlide_forwardSlide S_Q (0, 0) (isInnerCorner_topLeftDiagram hμ))
  have hstep_entry : ∀ i j, step.2.2 i j = S_Q i j := fun i j ↦ by
    rw [dualRSKStepSkew_snd_snd_apply]; exact sigma_skew_entry_eq hrev_eq i j
  have hrow01 : (step.2.2 0 1).elim True (superRowRel ε₁ x) := by
    rw [hstep_entry 0 1]; cases h : S_Q 0 1 with
    | none => simp
    | some z =>
      have hQ01 : Q 0 1 = some z := by simpa [S_Q] using h
      exact Q.row_rel' (by decide) (Q.isSome_iff.mp (by simp [hQ01])) hQ00 hQ01
  have hcol10 : (step.2.2 1 0).elim True (superColRel ε₁ x) := by
    rw [hstep_entry 1 0]; cases h : S_Q 1 0 with
    | none => simp
    | some z =>
      have hQ10 : Q 1 0 = some z := by simpa [S_Q] using h
      exact Q.col_rel' (by decide) (Q.isSome_iff.mp (by simp [hQ10])) hQ00 hQ10
  refine ⟨⟨hrow01, hcol10⟩, fun hvalid ↦ ?_⟩
  have hfst : (dualRSKStep ε₁ ε₂ x y T' Q' hvalid).1 = superRSKShape ε₂ ((x, y) :: w') := by
    rw [dualRSKStep_fst, leftInsertCell_def, hμ_eq]
  have hT_step := (dualRSKStep_snd_fst ε₁ ε₂ x y T' Q' hvalid).trans hT_eq
  have hQ_eq : (⟨(dualRSKStep ε₁ ε₂ x y T' Q' hvalid).1,
      (dualRSKStep ε₁ ε₂ x y T' Q' hvalid).2.2⟩ :
      Σ μ : YoungDiagram, SuperTableau ε₁ μ) =
      ⟨superRSKShape ε₂ ((x, y) :: w'), Q⟩ := by
    refine sigma_superTableau_ext_entry hfst fun i j ↦ ?_
    rw [dualRSKStep_snd_snd_apply, hstep_entry i j]
    by_cases hij : (i, j) = (0, 0)
    · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩; rw [ite_eq_left rfl, hQ00]
    · rw [ite_eq_right hij, skewEraseTopLeft_apply, ite_eq_right hij]
  exact Sigma.ext hfst (sigma_prod_heq hfst hT_step hQ_eq)

private theorem dualRSKStep_sigma_congr (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    {μ₁ μ₂ : YoungDiagram} (x : α₁) (y : α₂) {T₁ : SuperTableau ε₂ μ₁}
    {Q₁ : SuperTableau ε₁ μ₁} {T₂ : SuperTableau ε₂ μ₂} {Q₂ : SuperTableau ε₁ μ₂}
    (h : (⟨μ₁, T₁, Q₁⟩ : Σ μ, SuperTableau ε₂ μ × SuperTableau ε₁ μ) = ⟨μ₂, T₂, Q₂⟩) :
    ∀ hvalid₁ hvalid₂,
      dualRSKStep ε₁ ε₂ x y T₁ Q₁ hvalid₁ = dualRSKStep ε₁ ε₂ x y T₂ Q₂ hvalid₂ := by
  obtain ⟨rfl, hp⟩ := Sigma.ext_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hp); intro _ _; rfl

private def dualRSKAlgoCert (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) :
    ∀ (w : List (α₁ × α₂)) (hw : IsSignedTwoRowed ε₁ ε₂ w),
      { p : Σ μ : YoungDiagram, SuperTableau ε₂ μ × SuperTableau ε₁ μ //
        p = ⟨superRSKShape ε₂ w, superRSK_T ε₂ w, superRSK_Q ε₁ ε₂ w hw⟩ }
  | [], hw =>
    ⟨⟨⊥, emptyTableau ε₂, emptyTableau ε₁⟩, by
      have hsh : superRSKShape ε₂ ([] : List (α₁ × α₂)) = ⊥ := superRSKShape_nil ε₂
      have hT : (⟨⊥, emptyTableau ε₂⟩ : Σ μ, SuperTableau ε₂ μ) =
          ⟨superRSKShape ε₂ ([] : List (α₁ × α₂)), superRSK_T ε₂ []⟩ := by
        rw [sigma_superTableau_eq_iff_toRows, toRows_emptyTableau, toRows_superRSK_T,
          superRSKRows_nil]
      have hQ : (⟨⊥, emptyTableau ε₁⟩ : Σ μ, SuperTableau ε₁ μ) =
          ⟨superRSKShape ε₂ ([] : List (α₁ × α₂)), superRSK_Q ε₁ ε₂ [] hw⟩ := by
        rw [sigma_superTableau_eq_iff_toRows, toRows_emptyTableau, toRows_superRSK_Q,
          superRSKRows_nil]
      exact Sigma.ext hsh.symm (sigma_prod_heq hsh.symm hT hQ)⟩
  | (x, y) :: w', hw =>
    let hw' : IsSignedTwoRowed ε₁ ε₂ w' := hw.sublist (sublist_cons_self _ _)
    let rec' := dualRSKAlgoCert ε₁ ε₂ w' hw'
    let step := dualRSKStep_of_superRSK ε₁ ε₂ x y w' hw
    have hspec : rec'.1 = ⟨superRSKShape ε₂ w', superRSK_T ε₂ w', superRSK_Q ε₁ ε₂ w' hw'⟩ :=
      rec'.2
    have hvalid : ((dualRSKStepSkew ε₁ ε₂ x y rec'.1.2.1 rec'.1.2.2).2.2 0 1).elim True
        (superRowRel ε₁ x) ∧
        ((dualRSKStepSkew ε₁ ε₂ x y rec'.1.2.1 rec'.1.2.2).2.2 1 0).elim True
          (superColRel ε₁ x) := by
      have hskew : ∀ {μ₁ μ₂ : YoungDiagram} {T₁ : SuperTableau ε₂ μ₁} {Q₁ : SuperTableau ε₁ μ₁}
          {T₂ : SuperTableau ε₂ μ₂} {Q₂ : SuperTableau ε₁ μ₂},
          (⟨μ₁, T₁, Q₁⟩ : Σ μ, SuperTableau ε₂ μ × SuperTableau ε₁ μ) = ⟨μ₂, T₂, Q₂⟩ →
          ∀ i j, (dualRSKStepSkew ε₁ ε₂ x y T₁ Q₁).2.2 i j =
            (dualRSKStepSkew ε₁ ε₂ x y T₂ Q₂).2.2 i j := by
        intro _ _ _ _ _ _ heq _ _; obtain ⟨rfl, hp⟩ := Sigma.ext_iff.mp heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hp); rfl
      rw [hskew hspec 0 1, hskew hspec 1 0]; exact step.1
    ⟨dualRSKStep ε₁ ε₂ x y rec'.1.2.1 rec'.1.2.2 hvalid,
      (dualRSKStep_sigma_congr ε₁ ε₂ x y hspec hvalid step.1).trans (step.2 step.1)⟩

/-- **Dual construction of the super-RSK correspondence (`A:RSkalgoDual`,
`SuperRSK.tex:3015-3030`)**: processes couples `(xᵢ, yᵢ)` from right to left (`i = k, ..., 1`),
left-inserting `yᵢ` into `T'` and reverse-sliding `Q'` from the newly added cell before placing
`xᵢ` at `(0, 0)`. -/
def dualRSKAlgo (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    Σ μ : YoungDiagram, SuperTableau ε₂ μ × SuperTableau ε₁ μ :=
  (dualRSKAlgoCert ε₁ ε₂ w hw).1

@[simp]
theorem dualRSKAlgo_nil (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (hw : IsSignedTwoRowed ε₁ ε₂ []) :
    dualRSKAlgo ε₁ ε₂ [] hw = ⟨⊥, emptyTableau ε₂, emptyTableau ε₁⟩ := (rfl)

theorem dualRSKAlgo_cons (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (x : α₁) (y : α₂)
    (w' : List (α₁ × α₂)) (hw : IsSignedTwoRowed ε₁ ε₂ ((x, y) :: w')) :
    ∃ hvalid, dualRSKAlgo ε₁ ε₂ ((x, y) :: w') hw =
      dualRSKStep ε₁ ε₂ x y
        (dualRSKAlgo ε₁ ε₂ w' (hw.sublist (sublist_cons_self _ _))).2.1
        (dualRSKAlgo ε₁ ε₂ w' (hw.sublist (sublist_cons_self _ _))).2.2 hvalid := by
  dsimp only [dualRSKAlgo, dualRSKAlgoCert]; exact ⟨_, rfl⟩

/-- **Proposition `P:RSkalgoDual` (`SuperRSK.tex:3034-3037`)**: the dual super-RSK algorithm
equals `(superRSK_T ε₂ w, superRSK_Q ε₁ ε₂ w hw)`. -/
theorem rskAlgoDual_eq (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    dualRSKAlgo ε₁ ε₂ w hw =
      ⟨superRSKShape ε₂ w, superRSK_T ε₂ w, superRSK_Q ε₁ ε₂ w hw⟩ :=
  (dualRSKAlgoCert ε₁ ε₂ w hw).2

/-- Row-list equality corresponding to `P:RSkalgoDual`. -/
theorem dualRSKAlgo_toRows (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    ((dualRSKAlgo ε₁ ε₂ w hw).2.1.toRows, (dualRSKAlgo ε₁ ε₂ w hw).2.2.toRows) =
      superRSKRows ε₂ w := by
  rw [rskAlgoDual_eq, toRows_superRSK_T, toRows_superRSK_Q, Prod.mk.eta]

/-- Complementary forward-slide recovery (`forwardSlide_reverseSlide`, `SuperRSK.tex:3044`):
opening `(0, 0)` of the recording tableau produced by `dualRSKStep` and forward-sliding
recovers `Q'` and vacates `leftInsertCell y T'`. -/
theorem forwardSlide_dualRSKStep_eq (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) {μ' : YoungDiagram}
    (x : α₁) (y : α₂) (T' : SuperTableau ε₂ μ') (Q' : SuperTableau ε₁ μ')
    (hvalid : ((dualRSKStepSkew ε₁ ε₂ x y T' Q').2.2 0 1).elim True (superRowRel ε₁ x) ∧
      ((dualRSKStepSkew ε₁ ε₂ x y T' Q').2.2 1 0).elim True (superColRel ε₁ x)) :
    let step := dualRSKStep ε₁ ε₂ x y T' Q' hvalid
    have hμ : step.1 ≠ ⊥ := by
      intro h; have hmem : (0, 0) ∈ step.1 :=
        step.1.up_left_mem (Nat.zero_le _) (Nat.zero_le _) (by
          change T'.colInsertCell y ∈ μ'.addCell (T'.colInsertCell y)
          exact μ'.mem_addCell_self _)
      rw [h] at hmem; exact YoungDiagram.notMem_bot _ hmem
    let S := skewEraseTopLeft step.2.2 hμ
    let hc := isInnerCorner_topLeftDiagram hμ
    let fwd := forwardSlide S (0, 0) hc
    (⟨fwd.1, stripTopLeft fwd.2⟩ : Σ μ : YoungDiagram, SuperTableau ε₁ μ) = ⟨μ', Q'⟩ ∧
      forwardSlideCorner S (0, 0) hc = leftInsertCell y T' := by
  intro step hμ S hc fwd
  let c_out := T'.colInsertCell y
  let hc_out : IsEmptyOuterCorner μ' c_out :=
    isEmptyOuterCorner_iff.mpr (T'.isAddable_colInsertCell y)
  let S' := (SuperSkewTableau.botEquiv ε₁ μ').symm Q'
  let rev := reverseSlide S' c_out hc_out
  let c_in := reverseSlideCorner S' c_out hc_out
  let hc_in := isInnerCorner_reverseSlideCorner S' c_out hc_out
  have hc_in0 : c_in = (0, 0) := reverseSlideCorner_bot_eq_zero_zero ε₁ Q' c_out hc_out
  have hinner : rev.1 = topLeftDiagram := reverseSlide_bot_inner_eq ε₁ Q' c_out hc_out
  have hS_eq : ∀ i j, rev.2 i j = S i j := fun i j ↦ by
    by_cases hij : (i, j) = (0, 0)
    · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
      exact (rev.2.none_of_mem_inner (hinner ▸ mem_topLeftDiagram_iff.mpr rfl)).trans
        (S.none_of_mem_inner (mem_topLeftDiagram_iff.mpr rfl)).symm
    · rw [skewEraseTopLeft_apply, ite_eq_right hij, dualRSKStep_snd_snd_apply, ite_eq_right hij]
      rfl
  have hfwd_rev := forwardSlide_reverseSlide S' c_out hc_out
  obtain ⟨hfc_sig, hfc_corner⟩ := forwardSlide_congr hinner hc_in0 rev.2 S hS_eq hc_in hc
  let f := forwardSlide rev.2 c_in hc_in
  let cf := forwardSlideCorner rev.2 c_in hc_in
  have houter_rev : f.1 = μ' := congrArg (fun p ↦ p.2.1) hfwd_rev
  have hfc1 : fwd.1 = μ' := (sigma_skew_outer_eq hfc_sig).symm.trans houter_rev
  have hfc2 : ∀ i j, (stripTopLeft fwd.2) i j = Q' i j := fun i j ↦
    (sigma_skew_entry_eq hfc_sig i j).symm.trans (sigma_skew_entry_eq hfwd_rev i j)
  have hadd_fwd_rev : μ'.addCell cf = μ'.addCell c_out :=
    (congrArg (·.addCell cf) houter_rev).symm.trans
      (congrArg (fun p ↦ p.2.1) (reverseSlide_forwardSlide rev.2 c_in hc_in))
  have haddable_rev : μ'.IsAddable cf :=
    Eq.mp (congrArg (fun ν ↦ ν.IsAddable cf) houter_rev)
      (isEmptyOuterCorner_iff.mp (isEmptyOuterCorner_forwardSlideCorner rev.2 c_in hc_in))
  refine ⟨sigma_superTableau_ext_entry hfc1 hfc2, ?_⟩
  exact hfc_corner.symm.trans
    ((eq_of_addCell_eq haddable_rev (T'.isAddable_colInsertCell y) hadd_fwd_rev).trans
      (leftInsertCell_def y T').symm)

end DualRSKAlgorithm

/-! ### Worked Examples of Section 3.4 (`SuperRSK.tex:3047-3557`) -/

section DualRSKWorkedExamples

/-- Transparent parity on `Fin 6` (0-indexed `{1, ..., 6}` with even set `{1, 3, 4}`) for
computable trace evaluation of `SuperRSK.tex:3047-3396`. -/
def ex1DualEps (x : Fin 6) : ZMod 2 := if x = 0 ∨ x = 2 ∨ x = 3 then 0 else 1

/-- Transparent `2 × 16` signed two-rowed array of `SuperRSK.tex:3048-3052` (0-indexed). -/
def ex1DualW : List (Fin 6 × Fin 6) :=
  [(0, 1), (1, 3), (1, 1), (1, 0), (2, 3), (2, 4), (2, 5), (3, 2),
   (3, 4), (3, 5), (4, 3), (4, 2), (4, 0), (5, 4), (5, 3), (5, 0)]

/-- Validity of the transparent `ex1DualW` signed two-rowed array. -/
theorem ex1Dual_isSignedTwoRowed : IsSignedTwoRowed ex1DualEps ex1DualEps ex1DualW := by decide

/-- Expected 17-step row-list sequence produced by `dualRSKAlgo` on `ex1DualW`
(`SuperRSK.tex:3055-3396`, over `Fin 6` representing `{1, ..., 6}`). -/
def ex1DualTraceExpected : List (List (List (Fin 6)) × List (List (Fin 6))) :=
  [([], []), ([[0]], [[5]]), ([[0], [3]], [[5], [5]]), ([[0], [3], [4]], [[5], [5], [5]]),
   ([[0, 0], [3], [4]], [[4, 5], [5], [5]]),
   ([[0, 0], [2, 3], [4]], [[4, 5], [4, 5], [5]]),
   ([[0, 0], [2, 3], [3, 4]], [[4, 5], [4, 5], [4, 5]]),
   ([[0, 0], [2, 3], [3, 4], [5]], [[3, 5], [4, 5], [4, 5], [4]]),
   ([[0, 0], [2, 3], [3, 4], [4, 5]], [[3, 3], [4, 5], [4, 5], [4, 5]]),
   ([[0, 0, 3], [2, 2], [3, 4], [4, 5]], [[3, 3, 3], [4, 5], [4, 5], [4, 5]]),
   ([[0, 0, 3], [2, 2], [3, 4], [4, 5], [5]], [[2, 3, 3], [3, 5], [4, 5], [4, 5], [4]]),
   ([[0, 0, 3], [2, 2], [3, 4], [4, 5], [4, 5]], [[2, 2, 3], [3, 3], [4, 5], [4, 5], [4, 5]]),
   ([[0, 0, 3], [2, 2, 4], [3, 3], [4, 5], [4, 5]],
    [[2, 2, 2], [3, 3, 3], [4, 5], [4, 5], [4, 5]]),
   ([[0, 0, 0, 3], [2, 2, 4], [3, 3], [4, 5], [4, 5]],
    [[1, 2, 2, 2], [3, 3, 3], [4, 5], [4, 5], [4, 5]]),
   ([[0, 0, 0, 3], [1, 2, 2, 4], [3, 3], [4, 5], [4, 5]],
    [[1, 2, 2, 2], [1, 3, 3, 3], [4, 5], [4, 5], [4, 5]]),
   ([[0, 0, 0, 3], [1, 2, 2, 4], [3, 3, 3], [4, 5], [4, 5]],
    [[1, 2, 2, 2], [1, 3, 3, 3], [1, 4, 5], [4, 5], [4, 5]]),
   ([[0, 0, 0, 3, 3], [1, 2, 2, 4], [1, 3, 3], [4, 5], [4, 5]],
    [[0, 1, 2, 2, 2], [1, 3, 3, 3], [1, 4, 5], [4, 5], [4, 5]])]

/-- Transparent first-row parity on `ℕ` for `SuperRSK.tex:3398-3556` (even numbers even). -/
def ex2DualEps₁ (x : ℕ) : ZMod 2 := (x : ZMod 2)

/-- Transparent second-row parity on `ℕ` for `SuperRSK.tex:3398-3556` (even numbers odd). -/
def ex2DualEps₂ (y : ℕ) : ZMod 2 := ((y + 1 : ℕ) : ZMod 2)

/-- Transparent `2 × 8` signed two-rowed array of `SuperRSK.tex:3398-3402`. -/
def ex2DualW : List (ℕ × ℕ) :=
  [(1, 3), (1, 2), (2, 1), (2, 2), (3, 4), (3, 3), (4, 1), (4, 2)]

/-- Validity of the transparent `ex2DualW` signed two-rowed array. -/
theorem ex2Dual_isSignedTwoRowed :
    IsSignedTwoRowed ex2DualEps₁ ex2DualEps₂ ex2DualW := by decide

/-- Expected 9-step row-list sequence produced by `dualRSKAlgo` on `ex2DualW`
(`SuperRSK.tex:3405-3556`). -/
def ex2DualTraceExpected : List (List (List ℕ) × List (List ℕ)) :=
  [([], []), ([[2]], [[4]]), ([[1, 2]], [[4, 4]]), ([[1, 2], [3]], [[3, 4], [4]]),
   ([[1, 2], [3], [4]], [[3, 4], [3], [4]]), ([[1, 2], [2, 3], [4]], [[2, 3], [3, 4], [4]]),
   ([[1, 1, 2], [2, 3], [4]], [[2, 2, 3], [3, 4], [4]]),
   ([[1, 1, 2], [2, 3], [2, 4]], [[1, 2, 3], [2, 3], [4, 4]]),
   ([[1, 1, 2], [2, 3], [2, 4], [3]], [[1, 2, 3], [1, 3], [2, 4], [4]])]

/-- Verification of `dualRSKAlgo` on the first worked example (`ex1W`, `SuperRSK.tex:3048`). -/
theorem ex1_dualRSKAlgo :
    (dualRSKAlgo ex1Eps ex1Eps ex1W ex1_isSignedTwoRowed).2.1.toRows = ex1T ∧
      (dualRSKAlgo ex1Eps ex1Eps ex1W ex1_isSignedTwoRowed).2.2.toRows = ex1Q := by
  have h := dualRSKAlgo_toRows ex1Eps ex1Eps ex1W ex1_isSignedTwoRowed
  rw [ex1_superRSKRows] at h
  exact Prod.mk.inj h

/-- Complete 17-step trace verification of `dualRSKAlgo` on `ex1DualW`
(`SuperRSK.tex:3055-3396`). -/
theorem ex1_dualRSKAlgo_trace :
    (List.range 17).map (fun k ↦
      let p := dualRSKAlgo ex1DualEps ex1DualEps (ex1DualW.drop (16 - k))
        (ex1Dual_isSignedTwoRowed.sublist (drop_sublist _ _))
      (p.2.1.toRows, p.2.2.toRows)) = ex1DualTraceExpected := by
  have hmap : (List.range 17).map (fun k ↦
      let p := dualRSKAlgo ex1DualEps ex1DualEps (ex1DualW.drop (16 - k))
        (ex1Dual_isSignedTwoRowed.sublist (drop_sublist _ _))
      (p.2.1.toRows, p.2.2.toRows)) =
      (List.range 17).map (fun k ↦ superRSKRows ex1DualEps (ex1DualW.drop (16 - k))) :=
    map_congr_left fun k _ ↦ dualRSKAlgo_toRows ex1DualEps ex1DualEps _ _
  rw [hmap]
  simp only [superRSKRows_def, appendToRow_eq_modify]
  decide

/-- Verification of `dualRSKAlgo` on the second worked example (`ex2W`, `SuperRSK.tex:3398`). -/
theorem ex2_dualRSKAlgo :
    (dualRSKAlgo ex2Eps₁ ex2Eps₂ ex2W ex2_isSignedTwoRowed).2.1.toRows = ex2T ∧
      (dualRSKAlgo ex2Eps₁ ex2Eps₂ ex2W ex2_isSignedTwoRowed).2.2.toRows = ex2Q := by
  have h := dualRSKAlgo_toRows ex2Eps₁ ex2Eps₂ ex2W ex2_isSignedTwoRowed
  rw [ex2_superRSKRows] at h
  exact Prod.mk.inj h

/-- Complete 9-step trace verification of `dualRSKAlgo` on `ex2DualW`
(`SuperRSK.tex:3405-3556`). -/
theorem ex2_dualRSKAlgo_trace :
    (List.range 9).map (fun k ↦
      let p := dualRSKAlgo ex2DualEps₁ ex2DualEps₂ (ex2DualW.drop (8 - k))
        (ex2Dual_isSignedTwoRowed.sublist (drop_sublist _ _))
      (p.2.1.toRows, p.2.2.toRows)) = ex2DualTraceExpected := by
  have hmap : (List.range 9).map (fun k ↦
      let p := dualRSKAlgo ex2DualEps₁ ex2DualEps₂ (ex2DualW.drop (8 - k))
        (ex2Dual_isSignedTwoRowed.sublist (drop_sublist _ _))
      (p.2.1.toRows, p.2.2.toRows)) =
      (List.range 9).map (fun k ↦ superRSKRows ex2DualEps₂ (ex2DualW.drop (8 - k))) :=
    map_congr_left fun k _ ↦ dualRSKAlgo_toRows ex2DualEps₁ ex2DualEps₂ _ _
  rw [hmap]
  simp only [superRSKRows_def, appendToRow_eq_modify]
  decide

/-- Row-list verification of `superRSK_oppositeTwoRowed` on the second worked example `ex2W`. -/
theorem ex2_oppositeTwoRowed_toRows :
    ((oppositeTableau (superRSK_T ex2Eps₂ ex2W)).toRows.map (List.map OrderDual.ofDual),
      (oppositeTableau (superRSK_Q ex2Eps₁ ex2Eps₂ ex2W ex2_isSignedTwoRowed)).toRows.map
        (List.map OrderDual.ofDual)) =
      (((superRSKRows (dualParity ex2Eps₂) (oppositeTwoRowed ex2W)).1.map
          (List.map OrderDual.ofDual)),
        ((superRSKRows (dualParity ex2Eps₂) (oppositeTwoRowed ex2W)).2.map
          (List.map OrderDual.ofDual))) := by
  have h := superRSK_oppositeTwoRowed ex2Eps₁ ex2Eps₂ ex2W ex2_isSignedTwoRowed
  obtain ⟨hT, hQ⟩ := sigma_pair_toRows h
  rw [sigma_superTableau_eq_iff_toRows, toRows_superRSK_T] at hT
  rw [sigma_superTableau_eq_iff_toRows, toRows_superRSK_Q] at hQ
  rw [← hT, ← hQ]

end DualRSKWorkedExamples

end Papers.arxiv_2206_15451
