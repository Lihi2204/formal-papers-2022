module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George Spahn, "Enumerating solutions to grid based puzzles with a fixed number of rows",
arXiv:2202.06234, https://arxiv.org/abs/2202.06234. Original paper copyright (c) 2022 George Spahn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2202_06234.RingRingStep

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Ring-Ring Automaton Bijection and Generating Function

This module completes the general bijection between legal $n \times k$ Ring-Ring solutions and
length-$n$ closed paths in the $k$-row Ring-Ring finite state machine (`RingRingStep k`), relates
`ringRingGenFun k` to `stateGenFun`, and proves the closed-subfamily polynomial rationality
certificate `poly_mul_ringRingGenFun_of_closed_subfamily` used for $k = 2, 3, 4, 5$.

## Main declarations

- `Papers.arxiv_2202_06234.rectsOfPath`
- `Papers.arxiv_2202_06234.activeBefore_rectsOfPath`
- `Papers.arxiv_2202_06234.isRingRingSolution_rectsOfPath`
- `Papers.arxiv_2202_06234.rectsOfPath_ringRingSolutionToPath`
- `Papers.arxiv_2202_06234.ringRingSolutionEquivStatePath`
- `Papers.arxiv_2202_06234.ringRingCount_eq_walkCount`
- `Papers.arxiv_2202_06234.ringRingGenFun`
- `Papers.arxiv_2202_06234.ringRingGenFun_eq_stateGenFun`
- `Papers.arxiv_2202_06234.poly_mul_stateGenFun_of_closed_subfamily`
- `Papers.arxiv_2202_06234.poly_mul_ringRingGenFun_of_closed_subfamily`

## Source correspondence

- `main.tex` (Sections 1–4, lines 20–114):
  equivalence between legal $n \times k$ Ring-Ring solutions and closed paths in the $k$-row
  automaton, and reduction of `ringRingGenFun k` to the reachable closed component.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2202_06234

open Finset Polynomial
open scoped PowerSeries

public section

section RingRingBijection

/-- Reconstruct the set of rectangles from a closed state path `q`: a rectangle
`[l, r] × rows` belongs to `rectsOfPath q` iff `rows` starts at column `l` (absent before `l`,
present after `l`), stays active across every boundary strictly between `l` and `r`, and ends at
column `r` (present before `r`, absent after `r`). -/
def rectsOfPath {n k : ℕ}
    (q : StatePath (RingRingStep k) (emptyRingRingState k) n (emptyRingRingState k)) :
    Finset (GridRect n k) :=
  Finset.univ.filter fun R : GridRect n k ↦
    R.rows ∉ (q.1 R.left.castSucc).1 ∧
    R.rows ∉ (q.1 R.right.succ).1 ∧
    ∀ t : Fin (n + 1), (R.left : ℕ) < t.1 → t.1 ≤ (R.right : ℕ) → R.rows ∈ (q.1 t).1

/-- Definitional unfolding of `Papers.arxiv_2202_06234.rectsOfPath`. -/
theorem rectsOfPath_def {n k : ℕ}
    (q : StatePath (RingRingStep k) (emptyRingRingState k) n (emptyRingRingState k)) :
    rectsOfPath q =
      Finset.univ.filter fun R : GridRect n k ↦
        R.rows ∉ (q.1 R.left.castSucc).1 ∧
        R.rows ∉ (q.1 R.right.succ).1 ∧
        ∀ t : Fin (n + 1), (R.left : ℕ) < t.1 → t.1 ≤ (R.right : ℕ) → R.rows ∈ (q.1 t).1 := by
  rfl

/-- Active row pairs of `rectsOfPath q` at every boundary `t` recover the state `q.1 t`. -/
theorem activeBefore_rectsOfPath {n k : ℕ}
    (q : StatePath (RingRingStep k) (emptyRingRingState k) n (emptyRingRingState k))
    (t : Fin (n + 1)) :
    activeBefore (rectsOfPath q) t = (q.1 t).1 := by
  ext p
  rw [activeBefore_def, Finset.mem_image]
  constructor
  · rintro ⟨R, hR, rfl⟩
    rw [Finset.mem_filter, rectsOfPath_def, Finset.mem_filter] at hR
    exact hR.1.2.2.2 t hR.2.1 hR.2.2
  · intro hp
    have ht_pos : 0 < t.1 := by
      by_contra h0
      have ht0 : t = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [ht0, q.2.1, val_emptyRingRingState] at hp
      exact Finset.notMem_empty p hp
    have ht_lt : t.1 < n := by
      by_contra hge
      have htn : t = Fin.last n := Fin.ext (by have := t.isLt; simp only [Fin.val_last]; omega)
      rw [htn, q.2.2.1, val_emptyRingRingState] at hp
      exact Finset.notMem_empty p hp
    let leftOff : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun u ↦ u.1 < t.1 ∧ p ∉ (q.1 u).1
    have hleftOff_ne : leftOff.Nonempty := by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_pos, ?_⟩⟩
      rw [q.2.1, val_emptyRingRingState]
      exact Finset.notMem_empty p
    let l₀ := leftOff.max' hleftOff_ne
    have hl₀_mem := Finset.max'_mem leftOff hleftOff_ne
    rw [Finset.mem_filter] at hl₀_mem
    have hl₀_lt_n : l₀.1 < n := by omega
    let l : Fin n := ⟨l₀.1, hl₀_lt_n⟩
    let rightOff : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun u ↦ t.1 < u.1 ∧ p ∉ (q.1 u).1
    have hrightOff_ne : rightOff.Nonempty := by
      refine ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_lt, ?_⟩⟩
      rw [q.2.2.1, val_emptyRingRingState]
      exact Finset.notMem_empty p
    let r₁ := rightOff.min' hrightOff_ne
    have hr₁_mem := Finset.min'_mem rightOff hrightOff_ne
    rw [Finset.mem_filter] at hr₁_mem
    have hr₁_pos : 0 < r₁.1 := by omega
    let r : Fin n := ⟨r₁.1 - 1, by have := r₁.isLt; omega⟩
    have hlr : l < r := by
      rw [Fin.lt_def]; dsimp only [l, r]; omega
    let R : GridRect n k := ⟨l, r, hlr, p⟩
    refine ⟨R, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [rectsOfPath_def, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · have : R.left.castSucc = l₀ := Fin.ext rfl
        rw [this]; exact hl₀_mem.2.2
      · have : R.right.succ = r₁ := Fin.ext (by dsimp [R, r]; omega)
        rw [this]; exact hr₁_mem.2.2
      · intro u hul hur
        by_contra hnot
        rcases lt_trichotomy u.1 t.1 with hlt | heq | hgt
        · have hu_mem : u ∈ leftOff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hnot⟩
          have hle : u ≤ l₀ := Finset.le_max' leftOff u hu_mem
          have : u.1 ≤ l₀.1 := hle
          dsimp only [R, l] at hul; omega
        · have : u = t := Fin.ext heq
          subst this; exact hnot hp
        · have hu_mem : u ∈ rightOff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hnot⟩
          have hle : r₁ ≤ u := Finset.min'_le rightOff u hu_mem
          have : r₁.1 ≤ u.1 := hle
          dsimp only [R, r] at hur; omega
    · dsimp only [R, l, r]; exact ⟨hl₀_mem.2.1, by omega⟩

/-- The reconstructed rectangle collection `rectsOfPath q` of a valid closed state path `q` is a
legal Ring-Ring solution. -/
theorem isRingRingSolution_rectsOfPath {n k : ℕ}
    (q : StatePath (RingRingStep k) (emptyRingRingState k) n (emptyRingRingState k)) :
    IsRingRingSolution (rectsOfPath q) := by
  intro c r
  let s := (q.1 c.castSucc).1
  let s' := (q.1 c.succ).1
  have hstep := q.2.2.2 c
  have h_same_mem : ∀ R : GridRect n k, R ∈ rectsOfPath q →
      (R.left = c → R.rows ∉ s ∧ R.rows ∈ s') ∧
      (R.right = c → R.rows ∈ s ∧ R.rows ∉ s') ∧
      (R.left < c ∧ c < R.right → R.rows ∈ s ∧ R.rows ∈ s') := by
    intro R hR
    rw [rectsOfPath_def, Finset.mem_filter] at hR
    refine ⟨fun hl ↦ ⟨by dsimp only [s]; rw [← hl]; exact hR.2.1,
        hR.2.2.2 c.succ (by simp [hl])
          (by simp only [Fin.val_succ]; have := R.col_lt; rw [hl] at this; exact this)⟩,
      fun hr ↦ ⟨hR.2.2.2 c.castSucc (by have := R.col_lt; rw [hr] at this; exact this)
          (by simp [hr]),
        by dsimp only [s']; rw [← hr]; exact hR.2.2.1⟩,
      fun ⟨hl, hr⟩ ↦ ⟨hR.2.2.2 c.castSucc hl (le_of_lt hr),
        hR.2.2.2 c.succ (by simp only [Fin.val_succ]; have : (R.left : ℕ) < c.1 := hl; omega)
          (by simp only [Fin.val_succ]; exact hr)⟩⟩
  have hinj_rect : ∀ {R₁ R₂ : GridRect n k},
      R₁ ∈ rectsOfPath q → R₂ ∈ rectsOfPath q →
      (R₁.left = c ∨ R₁.right = c ∨ (R₁.left < c ∧ c < R₁.right)) →
      (R₂.left = c ∨ R₂.right = c ∨ (R₂.left < c ∧ c < R₂.right)) →
      R₁.rows = R₂.rows → R₁ = R₂ := by
    intro R₁ R₂ h1 h2 h1c h2c hrows
    have hm1 := h_same_mem R₁ h1
    have hm2 := h_same_mem R₂ h2
    rw [rectsOfPath_def, Finset.mem_filter] at h1 h2
    have hcommon : ∃ t : Fin (n + 1),
        ((R₁.left : ℕ) < t.1 ∧ t.1 ≤ (R₁.right : ℕ)) ∧
        ((R₂.left : ℕ) < t.1 ∧ t.1 ≤ (R₂.right : ℕ)) := by
      rcases h1c with h1l | h1r | h1m <;> rcases h2c with h2l | h2r | h2m
      · exact ⟨c.succ, ⟨by simp [h1l], by have := R₁.col_lt; rw [h1l] at this; exact this⟩,
          ⟨by simp [h2l], by have := R₂.col_lt; rw [h2l] at this; exact this⟩⟩
      · exact False.elim ((hm1.1 h1l).1 (hrows ▸ (hm2.2.1 h2r).1))
      · exact False.elim ((hm1.1 h1l).1 (hrows ▸ (hm2.2.2 h2m).1))
      · exact False.elim ((hm2.1 h2l).1 (hrows ▸ (hm1.2.1 h1r).1))
      · exact ⟨c.castSucc, ⟨by have := R₁.col_lt; rw [h1r] at this; exact this, by simp [h1r]⟩,
          ⟨by have := R₂.col_lt; rw [h2r] at this; exact this, by simp [h2r]⟩⟩
      · exact False.elim ((hm1.2.1 h1r).2 (hrows ▸ (hm2.2.2 h2m).2))
      · exact False.elim ((hm2.1 h2l).1 (hrows ▸ (hm1.2.2 h1m).1))
      · exact False.elim ((hm2.2.1 h2r).2 (hrows ▸ (hm1.2.2 h1m).2))
      · exact ⟨c.castSucc, ⟨h1m.1, le_of_lt h1m.2⟩, ⟨h2m.1, le_of_lt h2m.2⟩⟩
    obtain ⟨t, ht1, ht2⟩ := hcommon
    have hl_eq : R₁.left = R₂.left := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hmem := h1.2.2.2 R₂.left.castSucc (by simp; omega) (by simp; omega)
        rw [hrows] at hmem; exact h2.2.1 hmem
      · have hmem := h2.2.2.2 R₁.left.castSucc (by simp; omega) (by simp; omega)
        rw [← hrows] at hmem; exact h1.2.1 hmem
    have hr_eq : R₁.right = R₂.right := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hmem := h2.2.2.2 R₁.right.succ (by simp; omega) (by simp; omega)
        rw [← hrows] at hmem; exact h1.2.2.1 hmem
      · have hmem := h1.2.2.2 R₂.right.succ (by simp; omega) (by simp; omega)
        rw [hrows] at hmem; exact h2.2.2.1 hmem
    exact GridRect.ext hl_eq hr_eq hrows
  have hex_inter : ∀ p ∈ s ∩ s',
      ∃ R ∈ rectsOfPath q, R.left < c ∧ c < R.right ∧ R.rows = p := by
    intro p hp
    rw [Finset.mem_inter] at hp
    have hp1 : p ∈ activeBefore (rectsOfPath q) c.castSucc := by
      rw [activeBefore_rectsOfPath]; exact hp.1
    rw [activeBefore_def, Finset.mem_image] at hp1
    obtain ⟨R, hR, rfl⟩ := hp1
    rw [Finset.mem_filter] at hR
    refine ⟨R, hR.1, hR.2.1, ?_, rfl⟩
    by_contra hle
    have heq : R.right = c := Fin.ext
      (by have := hR.2.2; simp only [Fin.val_castSucc] at this; omega)
    rw [rectsOfPath_def, Finset.mem_filter] at hR
    have hnot := hR.1.2.2.1
    rw [heq] at hnot
    exact hnot hp.2
  have hex_EB : ∀ p ∈ (s \ s') ∪ (s' \ s),
      ∃ R ∈ rectsOfPath q, (R.left = c ∨ R.right = c) ∧ R.rows = p := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hp
    rcases hp with ⟨hps, hns'⟩ | ⟨hps', hns⟩
    · have hp1 : p ∈ activeBefore (rectsOfPath q) c.castSucc := by
        rw [activeBefore_rectsOfPath]; exact hps
      rw [activeBefore_def, Finset.mem_image] at hp1
      obtain ⟨R, hR, rfl⟩ := hp1
      rw [Finset.mem_filter] at hR
      refine ⟨R, hR.1, Or.inr ?_, rfl⟩
      by_contra hne
      have hgt : c.1 < (R.right : ℕ) := by
        have := hR.2.2; simp only [Fin.val_castSucc] at this
        have hne' : (R.right : ℕ) ≠ c.1 := fun h ↦ hne (Fin.ext h)
        omega
      rw [rectsOfPath_def, Finset.mem_filter] at hR
      have hmem := hR.1.2.2.2 c.succ
        (by have := hR.2.1; simp only [Fin.val_castSucc] at this; simp only [Fin.val_succ]; omega)
        (by simp only [Fin.val_succ]; omega)
      exact hns' hmem
    · have hp2 : p ∈ activeBefore (rectsOfPath q) c.succ := by
        rw [activeBefore_rectsOfPath]; exact hps'
      rw [activeBefore_def, Finset.mem_image] at hp2
      obtain ⟨R, hR, rfl⟩ := hp2
      rw [Finset.mem_filter] at hR
      refine ⟨R, hR.1, Or.inl ?_, rfl⟩
      by_contra hne
      have hlt : (R.left : ℕ) < c.1 := by
        have := hR.2.1; simp only [Fin.val_succ] at this
        have hne' : (R.left : ℕ) ≠ c.1 := fun h ↦ hne (Fin.ext h)
        omega
      rw [rectsOfPath_def, Finset.mem_filter] at hR
      have hmem := hR.1.2.2.2 c.castSucc (by simp only [Fin.val_castSucc]; exact hlt)
        (by have := hR.2.2; simp only [Fin.val_succ] at this; simp only [Fin.val_castSucc]; omega)
      exact hns hmem
  have hmem_EB_of_end : ∀ R ∈ rectsOfPath q, (c = R.left ∨ c = R.right) →
      R.rows ∈ (s \ s') ∪ (s' \ s) := by
    intro R hR hcol
    have hm := h_same_mem R hR
    rcases hcol with hl | hr
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(hm.1 hl.symm).2, (hm.1 hl.symm).1⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(hm.2.1 hr.symm).1, (hm.2.1 hr.symm).2⟩)
  have hcor_card : ((rectsOfPath q).filter fun R ↦ R.isCorner c r).card =
      (((s \ s') ∪ (s' \ s)).filter fun p ↦ r = p.top ∨ r = p.bot).card := by
    refine Finset.card_bij (fun R _ ↦ R.rows) ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter] at hR ⊢
      exact ⟨hmem_EB_of_end R hR.1 hR.2.1, hR.2.2⟩
    · intro R₁ hR₁ R₂ hR₂ hrows
      rw [Finset.mem_filter] at hR₁ hR₂
      exact hinj_rect hR₁.1 hR₂.1
        (hR₁.2.1.imp Eq.symm (fun h ↦ Or.inl h.symm))
        (hR₂.2.1.imp Eq.symm (fun h ↦ Or.inl h.symm)) hrows
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨R, hR, hcol, rfl⟩ := hex_EB p hp.1
      exact ⟨R, Finset.mem_filter.mpr ⟨hR, hcol.imp Eq.symm Eq.symm, hp.2⟩, rfl⟩
  have hH_card : ((rectsOfPath q).filter fun R ↦ R.isHorizPass c r).card =
      ((s ∩ s').filter fun p ↦ r = p.top ∨ r = p.bot).card := by
    refine Finset.card_bij (fun R _ ↦ R.rows) ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter] at hR ⊢
      have hm := (h_same_mem R hR.1).2.2 ⟨hR.2.1, hR.2.2.1⟩
      exact ⟨Finset.mem_inter.mpr hm, hR.2.2.2⟩
    · intro R₁ hR₁ R₂ hR₂ hrows
      rw [Finset.mem_filter] at hR₁ hR₂
      exact hinj_rect hR₁.1 hR₂.1
        (Or.inr (Or.inr ⟨hR₁.2.1, hR₁.2.2.1⟩))
        (Or.inr (Or.inr ⟨hR₂.2.1, hR₂.2.2.1⟩)) hrows
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨R, hR, hl, hr, rfl⟩ := hex_inter p hp.1
      exact ⟨R, Finset.mem_filter.mpr ⟨hR, hl, hr, hp.2⟩, rfl⟩
  have hV_card : ((rectsOfPath q).filter fun R ↦ R.isVertPass c r).card =
      (((s \ s') ∪ (s' \ s)).filter fun p ↦ p.top < r ∧ r < p.bot).card := by
    refine Finset.card_bij (fun R _ ↦ R.rows) ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter] at hR ⊢
      exact ⟨hmem_EB_of_end R hR.1 hR.2.1, hR.2.2⟩
    · intro R₁ hR₁ R₂ hR₂ hrows
      rw [Finset.mem_filter] at hR₁ hR₂
      exact hinj_rect hR₁.1 hR₂.1
        (hR₁.2.1.imp Eq.symm (fun h ↦ Or.inl h.symm))
        (hR₂.2.1.imp Eq.symm (fun h ↦ Or.inl h.symm)) hrows
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨R, hR, hcol, rfl⟩ := hex_EB p hp.1
      exact ⟨R, Finset.mem_filter.mpr ⟨hR, hcol.imp Eq.symm Eq.symm, hp.2⟩, rfl⟩
  dsimp only
  rw [hcor_card, hH_card, hV_card]
  exact hstep r

/-- Reconstructing rectangles from `ringRingSolutionToPath S` recovers `S.1`. -/
theorem rectsOfPath_ringRingSolutionToPath {n k : ℕ} (S : RingRingSolution n k) :
    rectsOfPath (ringRingSolutionToPath S) = S.1 := by
  ext R
  rw [rectsOfPath_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ringRingSolutionToPath_def]
  constructor
  · rintro ⟨hnotL, hnotR, hmid⟩
    have hmem := hmid R.right.castSucc R.col_lt (by simp)
    rw [activeBefore_def, Finset.mem_image] at hmem
    obtain ⟨R', hR', hrows⟩ := hmem
    rw [Finset.mem_filter] at hR'
    have hleft_eq : R'.left = R.left := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · apply hnotL
        rw [activeBefore_def, Finset.mem_image]
        refine ⟨R', Finset.mem_filter.mpr ⟨hR'.1, ?_, ?_⟩, hrows⟩
        · exact hlt
        · have := R.col_lt; have := hR'.2.2; simp only [Fin.val_castSucc] at this ⊢; omega
      · have hmemL := hmid R'.left.castSucc (by simp; omega)
          (by have := hR'.2.1; simp only [Fin.val_castSucc] at this ⊢; omega)
        rw [activeBefore_def, Finset.mem_image] at hmemL
        obtain ⟨R'', hR'', hrows''⟩ := hmemL
        rw [Finset.mem_filter] at hR''
        have hdisj : R''.rows.Disjoint R'.rows := by
          have h1 := hR''.2.1; have h2 := hR''.2.2; simp only [Fin.val_castSucc] at h1 h2
          by_cases hright : R''.right = R'.left
          · exact no_start_and_end_same_col S.2 hR''.1 hR'.1 hright rfl
          · have hgt'' : (R'.left : ℕ) < (R''.right : ℕ) := by
              have hne' : (R''.right : ℕ) ≠ (R'.left : ℕ) := fun h ↦ hright (Fin.ext h)
              omega
            have heq := unique_rect_of_activeBefore S.2 (t := R'.left.succ) hR''.1 hR'.1
              ⟨by simp only [Fin.val_succ]; omega, by simp only [Fin.val_succ]; omega⟩
              ⟨by simp, by have := R'.col_lt; exact this⟩ (hrows''.trans hrows.symm)
            subst heq
            omega
        exact hdisj.1 (congrArg RowPair.top (hrows''.trans hrows.symm))
    have hright_eq : R'.right = R.right := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 := hR'.2.2; simp only [Fin.val_castSucc] at h1; omega
      · apply hnotR
        rw [activeBefore_def, Finset.mem_image]
        refine ⟨R', Finset.mem_filter.mpr ⟨hR'.1, ?_, ?_⟩, hrows⟩
        · have := hR'.2.1; simp only [Fin.val_castSucc] at this; simp only [Fin.val_succ]; omega
        · simp only [Fin.val_succ]; omega
    have hRR' : R' = R := GridRect.ext hleft_eq hright_eq hrows
    subst hRR'
    exact hR'.1
  · intro hRS
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      rw [activeBefore_def, Finset.mem_image] at hmem
      obtain ⟨R', hR', hrows⟩ := hmem
      rw [Finset.mem_filter] at hR'
      have h1 := hR'.2.1; have h2 := hR'.2.2; simp only [Fin.val_castSucc] at h1 h2
      by_cases hright : R'.right = R.left
      · exact (no_start_and_end_same_col S.2 hR'.1 hRS hright rfl).1 (congrArg RowPair.top hrows)
      · have hgt : (R.left : ℕ) < (R'.right : ℕ) := by
          have hne' : (R'.right : ℕ) ≠ (R.left : ℕ) := fun h ↦ hright (Fin.ext h)
          omega
        have heq := unique_rect_of_activeBefore S.2 (t := R.left.succ) hR'.1 hRS
          ⟨by simp only [Fin.val_succ]; omega, by simp only [Fin.val_succ]; omega⟩
          ⟨by simp, by have := R.col_lt; exact this⟩ hrows
        subst heq; omega
    · intro hmem
      rw [activeBefore_def, Finset.mem_image] at hmem
      obtain ⟨R', hR', hrows⟩ := hmem
      rw [Finset.mem_filter] at hR'
      have h1 := hR'.2.1; have h2 := hR'.2.2; simp only [Fin.val_succ] at h1 h2
      by_cases hleft : R'.left = R.right
      · exact (no_start_and_end_same_col S.2 hRS hR'.1 rfl hleft).1
          (congrArg RowPair.top hrows).symm
      · have hlt : (R'.left : ℕ) < (R.right : ℕ) := by
          have hne' : (R'.left : ℕ) ≠ (R.right : ℕ) := fun h ↦ hleft (Fin.ext h)
          omega
        have heq := unique_rect_of_activeBefore S.2 (t := R.right.castSucc) hR'.1 hRS
          ⟨by simp only [Fin.val_castSucc]; omega, by simp only [Fin.val_castSucc]; omega⟩
          ⟨R.col_lt, by simp⟩ hrows
        subst heq; omega
    · intro t hlt hle
      rw [activeBefore_def, Finset.mem_image]
      exact ⟨R, Finset.mem_filter.mpr ⟨hRS, hlt, hle⟩, rfl⟩

/-- **General Ring-Ring Automaton Bijection**: for every `n, k : ℕ`, legal Ring-Ring solutions on
an `n × k` grid are in canonical bijection with length-`n` closed paths at `emptyRingRingState k`
in the `k`-row Ring-Ring finite state machine `RingRingStep k`. -/
def ringRingSolutionEquivStatePath (n k : ℕ) :
    RingRingSolution n k ≃
      StatePath (RingRingStep k) (emptyRingRingState k) n (emptyRingRingState k) where
  toFun := ringRingSolutionToPath
  invFun q := ⟨rectsOfPath q, isRingRingSolution_rectsOfPath q⟩
  left_inv S := Subtype.ext (rectsOfPath_ringRingSolutionToPath S)
  right_inv q := by
    apply Subtype.ext
    funext t
    apply Subtype.ext
    let S : RingRingSolution n k := ⟨rectsOfPath q, isRingRingSolution_rectsOfPath q⟩
    have h : ((ringRingSolutionToPath S).1 t).1 = activeBefore S.1 t := by
      rw [ringRingSolutionToPath_def]
    exact h.trans (activeBefore_rectsOfPath q t)

/-- For every `k, n : ℕ`, the Ring-Ring count $A_k(n)$ equals the `(∅, ∅)` walk count of length
`n` in the `k`-row Ring-Ring transition matrix over any commutative ring `R`. -/
theorem ringRingCount_eq_walkCount {R : Type*} [CommRing R] (k n : ℕ) :
    (ringRingCount k n : R) =
      walkCount (adjMatrixOfRel (RingRingStep k) R) (Pi.single (emptyRingRingState k) 1) n
        (emptyRingRingState k) := by
  rw [ringRingCount_def, Fintype.card_congr (ringRingSolutionEquivStatePath n k),
    card_statePath_eq_walkCount]

/-- The formal power series generating function $\sum_{n \ge 0} A_k(n)\, X^n \in
\mathbb{Z}\llbracket X \rrbracket$ for Ring-Ring solutions with `k` rows. -/
noncomputable def ringRingGenFun (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (ringRingCount k n : ℤ)

/-- Definitional unfolding of `Papers.arxiv_2202_06234.ringRingGenFun`. -/
theorem ringRingGenFun_def (k : ℕ) :
    ringRingGenFun k = PowerSeries.mk (fun n ↦ (ringRingCount k n : ℤ)) := by
  rfl

@[simp, grind =]
theorem coeff_ringRingGenFun (k n : ℕ) :
    PowerSeries.coeff n (ringRingGenFun k) = (ringRingCount k n : ℤ) :=
  PowerSeries.coeff_mk n _

/-- The Ring-Ring generating function `ringRingGenFun k` equals the start-state generating function
of the `k`-row Ring-Ring finite state machine. -/
theorem ringRingGenFun_eq_stateGenFun (k : ℕ) :
    ringRingGenFun k =
      stateGenFun (adjMatrixOfRel (RingRingStep k) ℤ) (Pi.single (emptyRingRingState k) 1)
        (emptyRingRingState k) := by
  ext n
  rw [coeff_ringRingGenFun, coeff_stateGenFun, ringRingCount_eq_walkCount]

end RingRingBijection

section ReachableCertificate

/-- General helper: if `emb : Fin m → S` is an injective enumeration of a `rel`-closed subset of
states containing `s₀ = emb 0`, then walk counts in `(S, rel)` from `s₀` to `emb i` equal walk
counts in `(Fin m, fun a b ↦ rel (emb a) (emb b))` from `0` to `i`, and a polynomial rationality
certificate on `Fin m` certifies `(Q : ℤ⟦X⟧) * stateGenFun ... = (P 0 : ℤ⟦X⟧)`. -/
theorem poly_mul_stateGenFun_of_closed_subfamily {S : Type*} [Fintype S] [DecidableEq S]
    (rel : S → S → Prop) [DecidableRel rel] (s₀ : S) {m : ℕ} (hm : 0 < m)
    (emb : Fin m → S) (hemb_inj : Function.Injective emb) (hemb_zero : emb ⟨0, hm⟩ = s₀)
    (hclosed : ∀ i : Fin m, ∀ s' : S, rel (emb i) s' → ∃ j : Fin m, emb j = s')
    (Q : ℤ[X]) (P : Fin m → ℤ[X])
    (hP : ∀ i : Fin m, P i = Polynomial.C (if i = ⟨0, hm⟩ then (1 : ℤ) else 0) * Q +
      Polynomial.X * ∑ j : Fin m,
        Polynomial.C (adjMatrixOfRel rel ℤ (emb j) (emb i)) * P j) :
    (Q : ℤ⟦X⟧) * stateGenFun (adjMatrixOfRel rel ℤ) (Pi.single s₀ 1) s₀ =
      (P ⟨0, hm⟩ : ℤ⟦X⟧) := by
  let rel' : Fin m → Fin m → Prop := fun a b ↦ rel (emb a) (emb b)
  let _ : DecidableRel rel' := fun a b ↦ inferInstanceAs (Decidable (rel (emb a) (emb b)))
  have hwalk_all : ∀ n : ℕ,
      (∀ i : Fin m,
        walkCount (adjMatrixOfRel rel ℤ) (Pi.single s₀ 1) n (emb i) =
          walkCount (adjMatrixOfRel rel' ℤ) (Pi.single ⟨0, hm⟩ 1) n i) ∧
      (∀ s : S, (∀ i : Fin m, emb i ≠ s) →
        walkCount (adjMatrixOfRel rel ℤ) (Pi.single s₀ 1) n s = 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i ↦ ?_, fun s hs ↦ ?_⟩
      · simp only [walkCount_zero, Pi.single_apply, ← hemb_zero]
        by_cases hi : i = ⟨0, hm⟩
        · simp [hi]
        · have hne : emb i ≠ emb ⟨0, hm⟩ := fun h ↦ hi (hemb_inj h)
          simp [hi, hne]
      · simp only [walkCount_zero, Pi.single_apply]
        have hne : s ≠ s₀ := fun h ↦ hs ⟨0, hm⟩ (hemb_zero.trans h.symm)
        rw [ite_eq_right hne]
    | succ n ih =>
      obtain ⟨ih_in, ih_out⟩ := ih
      have hsum_restrict : ∀ s : S,
          ∑ t : S, walkCount (adjMatrixOfRel rel ℤ) (Pi.single s₀ 1) n t *
            adjMatrixOfRel rel ℤ t s =
          ∑ j : Fin m, walkCount (adjMatrixOfRel rel' ℤ) (Pi.single ⟨0, hm⟩ 1) n j *
            adjMatrixOfRel rel ℤ (emb j) s := by
        intro s
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
        · rw [Finset.sum_image (fun a _ b _ hab ↦ hemb_inj hab)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ih_in j]
        · intro t _ ht
          have hne : ∀ i : Fin m, emb i ≠ t := fun i hi ↦
            ht (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
          rw [ih_out t hne, zero_mul]
      refine ⟨fun i ↦ ?_, fun s hs ↦ ?_⟩
      · rw [walkCount_succ, walkCount_succ, hsum_restrict (emb i)]
        rfl
      · rw [walkCount_succ, hsum_restrict s]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnostep : ¬ rel (emb j) s := fun hstep ↦ by
          obtain ⟨l, hl⟩ := hclosed j s hstep
          exact hs l hl
        rw [adjMatrixOfRel_apply, ite_eq_right hnostep, mul_zero]
  have hgf : stateGenFun (adjMatrixOfRel rel ℤ) (Pi.single s₀ 1) s₀ =
      stateGenFun (adjMatrixOfRel rel' ℤ) (Pi.single ⟨0, hm⟩ 1) ⟨0, hm⟩ := by
    ext n
    rw [coeff_stateGenFun, coeff_stateGenFun]
    have h0 := (hwalk_all n).1 ⟨0, hm⟩
    rwa [hemb_zero] at h0
  rw [hgf]
  have hP' : ∀ i : Fin m,
      P i = Polynomial.C ((Pi.single (⟨0, hm⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) i) * Q +
        Polynomial.X * ∑ j : Fin m, Polynomial.C (adjMatrixOfRel rel' ℤ j i) * P j := by
    intro i
    have hsi : (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℤ) : Fin m → ℤ) i =
        if i = ⟨0, hm⟩ then 1 else 0 := by
      simp [Pi.single_apply]
    rw [hsi]
    exact hP i
  exact poly_mul_stateGenFun_eq (adjMatrixOfRel rel' ℤ) (Pi.single ⟨0, hm⟩ 1) Q P hP' ⟨0, hm⟩

/-- Specialization of `poly_mul_stateGenFun_of_closed_subfamily` to `ringRingGenFun k`. -/
theorem poly_mul_ringRingGenFun_of_closed_subfamily {k m : ℕ} (hm : 0 < m)
    (emb : Fin m → RingRingState k)
    (hemb_inj : Function.Injective emb)
    (hemb_zero : emb ⟨0, hm⟩ = emptyRingRingState k)
    (hclosed : ∀ i : Fin m, ∀ s' : RingRingState k,
      RingRingStep k (emb i) s' → ∃ j : Fin m, emb j = s')
    (Q : ℤ[X]) (P : Fin m → ℤ[X])
    (hP : ∀ i : Fin m, P i = Polynomial.C (if i = ⟨0, hm⟩ then (1 : ℤ) else 0) * Q +
      Polynomial.X * ∑ j : Fin m,
        Polynomial.C (adjMatrixOfRel (RingRingStep k) ℤ (emb j) (emb i)) * P j) :
    (Q : ℤ⟦X⟧) * ringRingGenFun k = (P ⟨0, hm⟩ : ℤ⟦X⟧) := by
  rw [ringRingGenFun_eq_stateGenFun k]
  exact poly_mul_stateGenFun_of_closed_subfamily (RingRingStep k) (emptyRingRingState k) hm
    emb hemb_inj hemb_zero hclosed Q P hP

end ReachableCertificate

end

end Papers.arxiv_2202_06234
