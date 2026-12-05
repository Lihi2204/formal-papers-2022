module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George Spahn, "Enumerating solutions to grid based puzzles with a fixed number of rows",
arXiv:2202.06234, https://arxiv.org/abs/2202.06234. Original paper copyright (c) 2022 George Spahn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2202_06234.RingRingDefs
public import Papers.arxiv_2202_06234.TransferMatrix

/-!
# Ring-Ring Forward State-Path Extraction

This module extracts the active boundary row pairs `activeBefore` from any legal Ring-Ring
solution `S : RingRingSolution n k`, proves pairwise row-disjointness and column-transition
legality `RingRingStep k`, and constructs the forward map `ringRingSolutionToPath` into closed
automaton paths.

## Main declarations

- `Papers.arxiv_2202_06234.activeBefore`
- `Papers.arxiv_2202_06234.isRingRingState_activeBefore`
- `Papers.arxiv_2202_06234.unique_rect_of_activeBefore`
- `Papers.arxiv_2202_06234.no_start_and_end_same_col`
- `Papers.arxiv_2202_06234.activeBefore_step`
- `Papers.arxiv_2202_06234.ringRingSolutionToPath`

## Source correspondence

- `main.tex` (Sections 1–2 and Section 4, lines 20–106, 112–114):
  associating a legal $n \times k$ Ring-Ring solution to a closed walk of active row pairs from the
  empty state back to itself.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2202_06234

open Finset

public section

section ForwardExtraction

/-- The set of active row pairs crossing the vertical boundary immediately before column `t`
(for `t : Fin (n + 1)`): row pairs `R.rows` of rectangles `R ∈ S` with `R.left < t ≤ R.right`. -/
def activeBefore {n k : ℕ} (S : Finset (GridRect n k)) (t : Fin (n + 1)) : Finset (RowPair k) :=
  (S.filter fun R ↦ (R.left : ℕ) < t.1 ∧ t.1 ≤ (R.right : ℕ)).image GridRect.rows

/-- Definitional unfolding of `Papers.arxiv_2202_06234.activeBefore`. -/
theorem activeBefore_def {n k : ℕ} (S : Finset (GridRect n k)) (t : Fin (n + 1)) :
    activeBefore S t =
      (S.filter fun R ↦ (R.left : ℕ) < t.1 ∧ t.1 ≤ (R.right : ℕ)).image GridRect.rows := by
  rfl

@[simp, grind =]
theorem activeBefore_zero {n k : ℕ} (S : Finset (GridRect n k)) :
    activeBefore S 0 = ∅ := by
  ext p
  simp [activeBefore_def]

@[simp, grind =]
theorem activeBefore_last {n k : ℕ} (S : Finset (GridRect n k)) :
    activeBefore S (Fin.last n) = ∅ := by
  ext p
  simp only [activeBefore_def, Finset.mem_image, Finset.mem_filter, Fin.val_last,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro R _ h
  have := R.right.isLt
  omega

private lemma rect_disjoint_of_active_at {n k : ℕ} {S : Finset (GridRect n k)}
    (hS : IsRingRingSolution S) {t : Fin (n + 1)} {R₁ R₂ : GridRect n k}
    (h1S : R₁ ∈ S) (h2S : R₂ ∈ S) (hne : R₁ ≠ R₂)
    (h1 : (R₁.left : ℕ) < t.1 ∧ t.1 ≤ (R₁.right : ℕ))
    (h2 : (R₂.left : ℕ) < t.1 ∧ t.1 ≤ (R₂.right : ℕ)) :
    R₁.rows.Disjoint R₂.rows := by
  have ht_pos : 0 < t.1 := by omega
  let c : Fin n := ⟨t.1 - 1, by have := R₁.right.isLt; omega⟩
  have hc1 : R₁.left ≤ c ∧ c < R₁.right :=
    ⟨Fin.le_def.mpr (by dsimp only [c]; omega), Fin.lt_def.mpr (by dsimp only [c]; omega)⟩
  have hc2 : R₂.left ≤ c ∧ c < R₂.right :=
    ⟨Fin.le_def.mpr (by dsimp only [c]; omega), Fin.lt_def.mpr (by dsimp only [c]; omega)⟩
  have hno_share : ∀ r : Fin k,
      (r = R₁.rows.top ∨ r = R₁.rows.bot) → (r = R₂.rows.top ∨ r = R₂.rows.bot) → False := by
    intro r hr1 hr2
    have hcell := hS c r
    have hocc1 : R₁.isCorner c r ∨ R₁.isHorizPass c r := by
      rcases eq_or_lt_of_le hc1.1 with hEq | hLt
      · exact Or.inl ⟨Or.inl hEq.symm, hr1⟩
      · exact Or.inr ⟨hLt, hc1.2, hr1⟩
    have hocc2 : R₂.isCorner c r ∨ R₂.isHorizPass c r := by
      rcases eq_or_lt_of_le hc2.1 with hEq | hLt
      · exact Or.inl ⟨Or.inl hEq.symm, hr2⟩
      · exact Or.inr ⟨hLt, hc2.2, hr2⟩
    have hcard_ge_two : ∀ (P : GridRect n k → Prop) [DecidablePred P],
        P R₁ → P R₂ → 2 ≤ (S.filter P).card := by
      intro P _ hP1 hP2
      have hsub : ({R₁, R₂} : Finset (GridRect n k)) ⊆ S.filter P := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [h1S, h2S, hP1, hP2]
      calc 2 = ({R₁, R₂} : Finset (GridRect n k)).card := (Finset.card_pair hne).symm
        _ ≤ (S.filter P).card := Finset.card_le_card hsub
    have hcard_pos : ∀ (P : GridRect n k → Prop) [DecidablePred P] (R : GridRect n k),
        R ∈ S → P R → 1 ≤ (S.filter P).card := by
      intro P _ R hRS hPR
      exact Finset.card_pos.mpr ⟨R, Finset.mem_filter.mpr ⟨hRS, hPR⟩⟩
    rcases hocc1 with hc1' | hh1' <;> rcases hocc2 with hc2' | hh2'
    · have h2c := hcard_ge_two (fun R ↦ R.isCorner c r) hc1' hc2'
      dsimp only at hcell; omega
    · have h1c := hcard_pos (fun R ↦ R.isCorner c r) R₁ h1S hc1'
      have h1h := hcard_pos (fun R ↦ R.isHorizPass c r) R₂ h2S hh2'
      dsimp only at hcell; omega
    · have h1h := hcard_pos (fun R ↦ R.isHorizPass c r) R₁ h1S hh1'
      have h1c := hcard_pos (fun R ↦ R.isCorner c r) R₂ h2S hc2'
      dsimp only at hcell; omega
    · have h2h := hcard_ge_two (fun R ↦ R.isHorizPass c r) hh1' hh2'
      dsimp only at hcell; omega
  refine ⟨fun h ↦ hno_share R₁.rows.top (Or.inl rfl) (Or.inl h),
    fun h ↦ hno_share R₁.rows.top (Or.inl rfl) (Or.inr h),
    fun h ↦ hno_share R₁.rows.bot (Or.inr rfl) (Or.inl h),
    fun h ↦ hno_share R₁.rows.bot (Or.inr rfl) (Or.inr h)⟩

/-- Active row pairs before any column boundary `t` in a Ring-Ring solution are pairwise disjoint.
-/
theorem isRingRingState_activeBefore {n k : ℕ} {S : Finset (GridRect n k)}
    (hS : IsRingRingSolution S) (t : Fin (n + 1)) :
    IsRingRingState (activeBefore S t) := by
  intro p hp q hq hpq
  rw [activeBefore_def, Finset.mem_image] at hp hq
  obtain ⟨R₁, hR₁, rfl⟩ := hp
  obtain ⟨R₂, hR₂, rfl⟩ := hq
  rw [Finset.mem_filter] at hR₁ hR₂
  have hne : R₁ ≠ R₂ := fun h ↦ hpq (congrArg GridRect.rows h)
  exact rect_disjoint_of_active_at hS hR₁.1 hR₂.1 hne hR₁.2 hR₂.2

/-- Two rectangles in a Ring-Ring solution active at the same boundary `t` with identical row
pairs must be equal. -/
theorem unique_rect_of_activeBefore {n k : ℕ} {S : Finset (GridRect n k)}
    (hS : IsRingRingSolution S) {t : Fin (n + 1)} {R₁ R₂ : GridRect n k}
    (h1S : R₁ ∈ S) (h2S : R₂ ∈ S)
    (h1 : (R₁.left : ℕ) < t.1 ∧ t.1 ≤ (R₁.right : ℕ))
    (h2 : (R₂.left : ℕ) < t.1 ∧ t.1 ≤ (R₂.right : ℕ))
    (hrows : R₁.rows = R₂.rows) : R₁ = R₂ := by
  by_contra hne
  have hdisj := rect_disjoint_of_active_at hS h1S h2S hne h1 h2
  exact hdisj.1 (congrArg RowPair.top hrows)

/-- In a Ring-Ring solution, a rectangle ending at column `c` and a rectangle starting at column
`c` must have disjoint row pairs. -/
theorem no_start_and_end_same_col {n k : ℕ} {S : Finset (GridRect n k)}
    (hS : IsRingRingSolution S) {c : Fin n} {R₁ R₂ : GridRect n k}
    (h1S : R₁ ∈ S) (h2S : R₂ ∈ S) (h1r : R₁.right = c) (h2l : R₂.left = c) :
    R₁.rows.Disjoint R₂.rows := by
  have hne : R₁ ≠ R₂ := by
    intro h; subst h
    have := R₁.col_lt; rw [h1r, h2l] at this; exact lt_irrefl _ this
  have hno_share : ∀ r : Fin k,
      (r = R₁.rows.top ∨ r = R₁.rows.bot) → (r = R₂.rows.top ∨ r = R₂.rows.bot) → False := by
    intro r hr1 hr2
    have hcell := hS c r
    have hc1 : R₁.isCorner c r := ⟨Or.inr h1r.symm, hr1⟩
    have hc2 : R₂.isCorner c r := ⟨Or.inl h2l.symm, hr2⟩
    have hsub : ({R₁, R₂} : Finset (GridRect n k)) ⊆ S.filter (fun R ↦ R.isCorner c r) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h1S, hc1⟩
      · exact Finset.mem_filter.mpr ⟨h2S, hc2⟩
    have h2c : 2 ≤ (S.filter (fun R ↦ R.isCorner c r)).card := by
      calc 2 = ({R₁, R₂} : Finset (GridRect n k)).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    dsimp only at hcell; omega
  refine ⟨fun h ↦ hno_share R₁.rows.top (Or.inl rfl) (Or.inl h),
    fun h ↦ hno_share R₁.rows.top (Or.inl rfl) (Or.inr h),
    fun h ↦ hno_share R₁.rows.bot (Or.inr rfl) (Or.inl h),
    fun h ↦ hno_share R₁.rows.bot (Or.inr rfl) (Or.inr h)⟩

/-- Consecutive column-boundary active sets of a Ring-Ring solution satisfy `RingRingStep`. -/
theorem activeBefore_step {n k : ℕ} {S : Finset (GridRect n k)}
    (hS : IsRingRingSolution S) (c : Fin n) :
    RingRingStep k
      ⟨activeBefore S c.castSucc, isRingRingState_activeBefore hS c.castSucc⟩
      ⟨activeBefore S c.succ, isRingRingState_activeBefore hS c.succ⟩ := by
  let s := activeBefore S c.castSucc
  let s' := activeBefore S c.succ
  have hmem_inter : ∀ p : RowPair k,
      p ∈ s ∩ s' ↔ ∃ R ∈ S, R.left < c ∧ c < R.right ∧ R.rows = p := by
    intro p
    simp only [Finset.mem_inter, s, s', activeBefore_def, Finset.mem_image, Finset.mem_filter,
      Fin.val_castSucc, Fin.val_succ]
    constructor
    · rintro ⟨⟨R₁, ⟨hR₁S, h1l, h1r⟩, rfl⟩, ⟨R₂, ⟨hR₂S, h2l, h2r⟩, hrows⟩⟩
      by_cases h1eq : (R₁.right : ℕ) = c.1
      · by_cases h2eq : (R₂.left : ℕ) = c.1
        · exfalso
          have hdisj := no_start_and_end_same_col hS hR₁S hR₂S (Fin.ext h1eq) (Fin.ext h2eq)
          exact hdisj.1 (congrArg RowPair.top hrows).symm
        · exfalso
          have hlt2 : (R₂.left : ℕ) < c.1 := by omega
          have hle2 : c.1 ≤ (R₂.right : ℕ) := by omega
          have heq := unique_rect_of_activeBefore hS (t := c.castSucc) hR₁S hR₂S
            ⟨h1l, h1r⟩ ⟨hlt2, hle2⟩ hrows.symm
          subst heq
          omega
      · refine ⟨R₁, hR₁S, h1l, ?_, rfl⟩
        exact Fin.lt_def.mpr (by omega)
    · rintro ⟨R, hRS, hl, hr, rfl⟩
      have hl' : (R.left : ℕ) < c.1 := hl
      have hr' : c.1 < (R.right : ℕ) := hr
      exact ⟨⟨R, ⟨hRS, hl', by omega⟩, rfl⟩, ⟨R, ⟨hRS, by omega, by omega⟩, rfl⟩⟩
  have hmem_sdiff_left : ∀ p : RowPair k,
      p ∈ s \ s' ↔ ∃ R ∈ S, R.right = c ∧ R.rows = p := by
    intro p
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hps, hps'⟩
      dsimp only [s, s'] at hps hps'
      rw [activeBefore_def, Finset.mem_image] at hps
      obtain ⟨R, hR, rfl⟩ := hps
      rw [Finset.mem_filter] at hR
      refine ⟨R, hR.1, ?_, rfl⟩
      by_contra hne
      apply hps'
      rw [activeBefore_def, Finset.mem_image]
      refine ⟨R, Finset.mem_filter.mpr ⟨hR.1, ?_⟩, rfl⟩
      have h1 := hR.2.1; have h2 := hR.2.2
      simp only [Fin.val_castSucc] at h1 h2
      have hne' : (R.right : ℕ) ≠ c.1 := fun h ↦ hne (Fin.ext h)
      simp only [Fin.val_succ]
      omega
    · rintro ⟨R, hRS, hr, rfl⟩
      refine ⟨?_, ?_⟩
      · dsimp only [s]
        rw [activeBefore_def, Finset.mem_image]
        refine ⟨R, Finset.mem_filter.mpr ⟨hRS, ?_⟩, rfl⟩
        have hlt := R.col_lt
        rw [hr] at hlt
        simp only [Fin.val_castSucc, hr]
        exact ⟨hlt, le_rfl⟩
      · intro hmem
        have hboth : R.rows ∈ s ∩ s' := Finset.mem_inter.mpr
          ⟨by dsimp only [s]
              rw [activeBefore_def, Finset.mem_image]
              refine ⟨R, Finset.mem_filter.mpr ⟨hRS, ?_⟩, rfl⟩
              have hlt := R.col_lt; rw [hr] at hlt
              simp only [Fin.val_castSucc, hr]; exact ⟨hlt, le_rfl⟩,
            hmem⟩
        obtain ⟨R', hR'S, hR'l, hR'r, hrows⟩ := (hmem_inter R.rows).mp hboth
        have heq := unique_rect_of_activeBefore hS (t := c.castSucc) hRS hR'S
          ⟨by have := R.col_lt; rw [hr] at this; exact this, by simp [hr]⟩
          ⟨hR'l, by simp only [Fin.val_castSucc]; exact le_of_lt hR'r⟩ hrows.symm
        subst heq
        rw [hr] at hR'r
        exact lt_irrefl _ hR'r
  have hmem_sdiff_right : ∀ p : RowPair k,
      p ∈ s' \ s ↔ ∃ R ∈ S, R.left = c ∧ R.rows = p := by
    intro p
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hps', hps⟩
      dsimp only [s, s'] at hps hps'
      rw [activeBefore_def, Finset.mem_image] at hps'
      obtain ⟨R, hR, rfl⟩ := hps'
      rw [Finset.mem_filter] at hR
      refine ⟨R, hR.1, ?_, rfl⟩
      by_contra hne
      apply hps
      rw [activeBefore_def, Finset.mem_image]
      refine ⟨R, Finset.mem_filter.mpr ⟨hR.1, ?_⟩, rfl⟩
      have h1 := hR.2.1; have h2 := hR.2.2
      simp only [Fin.val_succ] at h1 h2
      have hne' : (R.left : ℕ) ≠ c.1 := fun h ↦ hne (Fin.ext h)
      simp only [Fin.val_castSucc]
      omega
    · rintro ⟨R, hRS, hl, rfl⟩
      refine ⟨?_, ?_⟩
      · dsimp only [s']
        rw [activeBefore_def, Finset.mem_image]
        refine ⟨R, Finset.mem_filter.mpr ⟨hRS, ?_⟩, rfl⟩
        have hlt := R.col_lt
        rw [hl] at hlt
        simp only [Fin.val_succ, hl]
        exact ⟨Nat.lt_succ_self _, hlt⟩
      · intro hmem
        have hboth : R.rows ∈ s ∩ s' := Finset.mem_inter.mpr
          ⟨hmem, by dsimp only [s']
                    rw [activeBefore_def, Finset.mem_image]
                    refine ⟨R, Finset.mem_filter.mpr ⟨hRS, ?_⟩, rfl⟩
                    have hlt := R.col_lt; rw [hl] at hlt
                    simp only [Fin.val_succ, hl]; exact ⟨Nat.lt_succ_self _, hlt⟩⟩
        obtain ⟨R', hR'S, hR'l, hR'r, hrows⟩ := (hmem_inter R.rows).mp hboth
        have heq := unique_rect_of_activeBefore hS (t := c.succ) hRS hR'S
          ⟨by simp [hl], by have := R.col_lt; rw [hl] at this; exact this⟩
          ⟨by simp only [Fin.val_succ]; have : (R'.left : ℕ) < c.1 := hR'l; omega,
           by simp only [Fin.val_succ]; exact hR'r⟩ hrows.symm
        subst heq
        rw [hl] at hR'l
        exact lt_irrefl _ hR'l
  have hmem_EB : ∀ p : RowPair k,
      p ∈ (s \ s') ∪ (s' \ s) ↔ ∃ R ∈ S, (R.left = c ∨ R.right = c) ∧ R.rows = p := by
    intro p
    rw [Finset.mem_union, hmem_sdiff_left, hmem_sdiff_right]
    constructor
    · rintro (⟨R, hRS, hr, rfl⟩ | ⟨R, hRS, hl, rfl⟩)
      · exact ⟨R, hRS, Or.inr hr, rfl⟩
      · exact ⟨R, hRS, Or.inl hl, rfl⟩
    · rintro ⟨R, hRS, hl | hr, rfl⟩
      · exact Or.inr ⟨R, hRS, hl, rfl⟩
      · exact Or.inl ⟨R, hRS, hr, rfl⟩
  have hcard_cor : ∀ r : Fin k,
      (((s \ s') ∪ (s' \ s)).filter fun p ↦ r = p.top ∨ r = p.bot).card =
        (S.filter fun R ↦ R.isCorner c r).card := by
    intro r
    symm
    refine Finset.card_bij (fun R _ ↦ R.rows) ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter] at hR ⊢
      exact ⟨(hmem_EB R.rows).mpr ⟨R, hR.1, hR.2.1.imp Eq.symm Eq.symm, rfl⟩, hR.2.2⟩
    · intro R₁ hR₁ R₂ hR₂ hrows
      rw [Finset.mem_filter] at hR₁ hR₂
      rcases hR₁.2.1 with h1l | h1r <;> rcases hR₂.2.1 with h2l | h2r
      · exact unique_rect_of_activeBefore hS (t := c.succ) hR₁.1 hR₂.1
          ⟨by simp [← h1l], by have := R₁.col_lt; rw [← h1l] at this; exact this⟩
          ⟨by simp [← h2l], by have := R₂.col_lt; rw [← h2l] at this; exact this⟩ hrows
      · exfalso
        have hdisj := no_start_and_end_same_col hS hR₂.1 hR₁.1 h2r.symm h1l.symm
        exact hdisj.1 (congrArg RowPair.top hrows).symm
      · exfalso
        have hdisj := no_start_and_end_same_col hS hR₁.1 hR₂.1 h1r.symm h2l.symm
        exact hdisj.1 (congrArg RowPair.top hrows)
      · exact unique_rect_of_activeBefore hS (t := c.castSucc) hR₁.1 hR₂.1
          ⟨by have := R₁.col_lt; rw [← h1r] at this; exact this, by simp [← h1r]⟩
          ⟨by have := R₂.col_lt; rw [← h2r] at this; exact this, by simp [← h2r]⟩ hrows
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨R, hRS, hcol, rfl⟩ := (hmem_EB p).mp hp.1
      exact ⟨R, Finset.mem_filter.mpr ⟨hRS, hcol.imp Eq.symm Eq.symm, hp.2⟩, rfl⟩
  have hcard_H : ∀ r : Fin k,
      ((s ∩ s').filter fun p ↦ r = p.top ∨ r = p.bot).card =
        (S.filter fun R ↦ R.isHorizPass c r).card := by
    intro r
    symm
    refine Finset.card_bij (fun R _ ↦ R.rows) ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter] at hR ⊢
      exact ⟨(hmem_inter R.rows).mpr ⟨R, hR.1, hR.2.1, hR.2.2.1, rfl⟩, hR.2.2.2⟩
    · intro R₁ hR₁ R₂ hR₂ hrows
      rw [Finset.mem_filter] at hR₁ hR₂
      exact unique_rect_of_activeBefore hS (t := c.castSucc) hR₁.1 hR₂.1
        ⟨hR₁.2.1, le_of_lt hR₁.2.2.1⟩ ⟨hR₂.2.1, le_of_lt hR₂.2.2.1⟩ hrows
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨R, hRS, hl, hr, rfl⟩ := (hmem_inter p).mp hp.1
      exact ⟨R, Finset.mem_filter.mpr ⟨hRS, hl, hr, hp.2⟩, rfl⟩
  have hcard_V : ∀ r : Fin k,
      (((s \ s') ∪ (s' \ s)).filter fun p ↦ p.top < r ∧ r < p.bot).card =
        (S.filter fun R ↦ R.isVertPass c r).card := by
    intro r
    symm
    refine Finset.card_bij (fun R _ ↦ R.rows) ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter] at hR ⊢
      exact ⟨(hmem_EB R.rows).mpr ⟨R, hR.1, hR.2.1.imp Eq.symm Eq.symm, rfl⟩, hR.2.2⟩
    · intro R₁ hR₁ R₂ hR₂ hrows
      rw [Finset.mem_filter] at hR₁ hR₂
      rcases hR₁.2.1 with h1l | h1r <;> rcases hR₂.2.1 with h2l | h2r
      · exact unique_rect_of_activeBefore hS (t := c.succ) hR₁.1 hR₂.1
          ⟨by simp [← h1l], by have := R₁.col_lt; rw [← h1l] at this; exact this⟩
          ⟨by simp [← h2l], by have := R₂.col_lt; rw [← h2l] at this; exact this⟩ hrows
      · exfalso
        have hdisj := no_start_and_end_same_col hS hR₂.1 hR₁.1 h2r.symm h1l.symm
        exact hdisj.1 (congrArg RowPair.top hrows).symm
      · exfalso
        have hdisj := no_start_and_end_same_col hS hR₁.1 hR₂.1 h1r.symm h2l.symm
        exact hdisj.1 (congrArg RowPair.top hrows)
      · exact unique_rect_of_activeBefore hS (t := c.castSucc) hR₁.1 hR₂.1
          ⟨by have := R₁.col_lt; rw [← h1r] at this; exact this, by simp [← h1r]⟩
          ⟨by have := R₂.col_lt; rw [← h2r] at this; exact this, by simp [← h2r]⟩ hrows
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨R, hRS, hcol, rfl⟩ := (hmem_EB p).mp hp.1
      exact ⟨R, Finset.mem_filter.mpr ⟨hRS, hcol.imp Eq.symm Eq.symm, hp.2⟩, rfl⟩
  intro r
  dsimp only
  rw [hcard_cor r, hcard_H r, hcard_V r]
  exact hS c r

/-- Forward map from an `n × k` Ring-Ring solution to a length-`n` closed path at
`emptyRingRingState k` in the Ring-Ring automaton. -/
def ringRingSolutionToPath {n k : ℕ} (S : RingRingSolution n k) :
    StatePath (RingRingStep k) (emptyRingRingState k) n (emptyRingRingState k) :=
  ⟨fun t ↦ ⟨activeBefore S.1 t, isRingRingState_activeBefore S.2 t⟩,
    Subtype.ext (activeBefore_zero S.1),
    Subtype.ext (activeBefore_last S.1),
    fun c ↦ activeBefore_step S.2 c⟩

/-- Definitional unfolding of `Papers.arxiv_2202_06234.ringRingSolutionToPath`. -/
theorem ringRingSolutionToPath_def {n k : ℕ} (S : RingRingSolution n k) :
    ringRingSolutionToPath S =
      ⟨fun t ↦ ⟨activeBefore S.1 t, isRingRingState_activeBefore S.2 t⟩,
        Subtype.ext (activeBefore_zero S.1),
        Subtype.ext (activeBefore_last S.1),
        fun c ↦ activeBefore_step S.2 c⟩ := by
  rfl

end ForwardExtraction

end

end Papers.arxiv_2202_06234
