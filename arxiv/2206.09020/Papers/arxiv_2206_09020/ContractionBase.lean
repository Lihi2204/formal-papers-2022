module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Lyon, Jonas Karge, "Uniform and Modular
   Sequent Systems for Description Logics", arXiv:2206.09020 (v1),
   https://arxiv.org/abs/2206.09020v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09020.Calculus
public import Papers.arxiv_2206_09020.InvertibilityTarget

import Papers.arxiv_2206_09020.StructuralBasic
import Papers.arxiv_2206_09020.StructuralSubst

/-!
# Contraction Helpers and Inductive Step Infrastructure for `G3ALC*`

Multiset duplicate-elimination helpers, `DupMem` target predicate lemmas, and height-induction
step helpers supporting simultaneous single-formula contraction in `ContractionCore.lean`.

## Main declarations

- `multiset_dup_elim`: multiset duplicate-elimination induction helper.
- `DupMem`, `CtrProp`, `CtrIH`: target duplication predicate and strong height-induction motive.
- `ctr_*_at`, `ctr_ms_*_ih`, `nonDel_add4`, `nonDel_*`: inductive step combinators.

## Source correspondence

- `body-2.tex` (`thm:admissible-rules` (iii)) and
  `appendix.tex` (lines 186–288).

## Formalization Notes

None in this module; all helpers operate on the repaired `Deriv` calculus in
`Papers/arxiv_2206_09020/Calculus.lean` (see
`Papers/arxiv_2206_09020/README.md#formalization-notes`).
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

section ContractionHelpers

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

/-- Predicate stating that target formula `t` occurs at least twice in sequent `s`. -/
def DupMem [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] :
    EraseTarget CName RName Ind RelSym → Sequent CName RName Ind RelSym → Prop
  | .antEF F, s => F ∈ s.antEF.erase F
  | .antIF X, s => X ∈ s.antIF.erase X
  | .conIF X, s => X ∈ s.conIF.erase X
  | .conEF F, s => F ∈ s.conEF.erase F

@[simp] lemma dupMem_antEF [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] (F : ExtFormula CName RName Ind RelSym)
    (s : Sequent CName RName Ind RelSym) :
    DupMem (.antEF F) s ↔ F ∈ s.antEF.erase F := Iff.rfl

@[simp] lemma dupMem_antIF [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] (X : IntFormula CName RName Ind)
    (s : Sequent CName RName Ind RelSym) :
    DupMem (.antIF X : EraseTarget CName RName Ind RelSym) s ↔ X ∈ s.antIF.erase X := Iff.rfl

@[simp] lemma dupMem_conIF [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] (X : IntFormula CName RName Ind)
    (s : Sequent CName RName Ind RelSym) :
    DupMem (.conIF X : EraseTarget CName RName Ind RelSym) s ↔ X ∈ s.conIF.erase X := Iff.rfl

@[simp] lemma dupMem_conEF [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] (F : ExtFormula CName RName Ind RelSym)
    (s : Sequent CName RName Ind RelSym) :
    DupMem (.conEF F) s ↔ F ∈ s.conEF.erase F := Iff.rfl

private lemma multiset_exists_cons {α : Type*} {x : α} {M : Multiset α} (h : x ∈ M) :
    ∃ M₁, M = x ::ₘ M₁ := by
  classical
  exact ⟨M.erase x, (Multiset.cons_erase h).symm⟩

private lemma add_cons_ms {α : Type*} (s t : Multiset α) (x : α) :
    s + (x ::ₘ t) = x ::ₘ (s + t) := by
  rw [add_comm, Multiset.cons_add, add_comm]

/-- Eliminate duplicated multiset `L` in `L + (L + A)` via single-element contraction `hstep`. -/
lemma multiset_dup_elim {α : Type*} (Pred : Multiset α → Prop)
    (hstep : ∀ x M, Pred (x ::ₘ x ::ₘ M) → Pred (x ::ₘ M)) :
    ∀ L A, Pred (L + (L + A)) → Pred (L + A) := by
  intro L
  induction L using Multiset.induction_on with
  | empty => intro A h; simpa using h
  | @cons x L ihL =>
    intro A h
    have h1 : (x ::ₘ L) + ((x ::ₘ L) + A) = x ::ₘ x ::ₘ (L + (L + A)) := by
      rw [Multiset.cons_add, Multiset.cons_add, add_cons_ms]
    have h2 : Pred (L + (L + (x ::ₘ A))) := by
      have h' := hstep x (L + (L + A)) (h1 ▸ h)
      rwa [add_cons_ms, add_cons_ms]
    have h3 := ihL (x ::ₘ A) h2
    rwa [add_cons_ms, ← Multiset.cons_add] at h3

private lemma mem_erase_of_dup {α : Type*} [DecidableEq α] {x y : α} {M : Multiset α}
    (hdup : x ∈ M.erase x) (hy : y ∈ M) : y ∈ M.erase x := by
  by_cases h : y = x
  · rwa [h]
  · exact (Multiset.mem_erase_of_ne h).mpr hy

private lemma dup_add_of_dup {α : Type*} [DecidableEq α] {x : α} (L : Multiset α)
    {M : Multiset α} (hdup : x ∈ M.erase x) : x ∈ (L + M).erase x := by
  rw [Multiset.erase_add_right_pos L (Multiset.mem_of_mem_erase hdup)]
  exact Multiset.mem_add.mpr (.inr hdup)

private lemma dup_of_ne_cons {α : Type*} [DecidableEq α] {x u : α} {M : Multiset α}
    (hne : u ≠ x) (hdup : x ∈ (u ::ₘ M).erase x) : x ∈ M.erase x := by
  rw [Multiset.erase_cons_tail M hne] at hdup
  exact (Multiset.mem_cons.mp hdup).resolve_left hne.symm

/-- Package a height-0 derivation as `DerivableLe cfg h s`. -/
lemma axiom_le [DecidableEq Ind] {cfg : CalcSpec RelSym} {h : ℕ}
    {s : Sequent CName RName Ind RelSym}
    (d : Deriv cfg ⟨s.antEF, s.antIF, s.conIF, s.conEF⟩) (hd : d.height = 0) :
    DerivableLe cfg h s :=
  (derivableLe_def _ _ _).mpr ⟨d, by omega⟩

section DupLemmas

variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]
variable {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
variable {S P : Multiset (IntFormula CName RName Ind)}

private lemma dupMem_to_mem {t : EraseTarget CName RName Ind RelSym}
    {s : Sequent CName RName Ind RelSym} (h : DupMem t s) : t.mem s := by
  cases t <;> exact Multiset.mem_of_mem_erase h

/-- Extract duplicate tail witness from `DupMem (.antEF F) ⟨F ::ₘ R, S, P, Q⟩`. -/
lemma dup_head_antEF {F : ExtFormula CName RName Ind RelSym}
    (h : DupMem (.antEF F) ⟨F ::ₘ R, S, P, Q⟩) : ∃ R₁, R = F ::ₘ R₁ := by
  simp only [dupMem_antEF, Multiset.erase_cons_head] at h; exact multiset_exists_cons h

/-- Extract duplicate tail witness from `DupMem (.antIF X) ⟨R, X ::ₘ S, P, Q⟩`. -/
lemma dup_head_antIF {X : IntFormula CName RName Ind}
    (h : DupMem (.antIF X) ⟨R, X ::ₘ S, P, Q⟩) : ∃ S₁, S = X ::ₘ S₁ := by
  simp only [dupMem_antIF, Multiset.erase_cons_head] at h; exact multiset_exists_cons h

/-- Extract duplicate tail witness from `DupMem (.conIF X) ⟨R, S, X ::ₘ P, Q⟩`. -/
lemma dup_head_conIF {X : IntFormula CName RName Ind}
    (h : DupMem (.conIF X) ⟨R, S, X ::ₘ P, Q⟩) : ∃ P₁, P = X ::ₘ P₁ := by
  simp only [dupMem_conIF, Multiset.erase_cons_head] at h; exact multiset_exists_cons h

/-- Extract duplicate tail witness from `DupMem (.conEF F) ⟨R, S, P, F ::ₘ Q⟩`. -/
lemma dup_head_conEF {F : ExtFormula CName RName Ind RelSym}
    (h : DupMem (.conEF F) ⟨R, S, P, F ::ₘ Q⟩) : ∃ Q₁, Q = F ::ₘ Q₁ := by
  simp only [dupMem_conEF, Multiset.erase_cons_head] at h; exact multiset_exists_cons h

/-- Preserve `F ∈ R` under `t.erase` when `DupMem t ⟨R, S, P, Q⟩` holds. -/
lemma mem_erase_antEF_of_dup {t : EraseTarget CName RName Ind RelSym}
    {F : ExtFormula CName RName Ind RelSym} (hdup : DupMem t ⟨R, S, P, Q⟩) (h : F ∈ R) :
    F ∈ (t.erase ⟨R, S, P, Q⟩).antEF := by
  cases t <;> simp only [EraseTarget.erase_antEF, EraseTarget.erase_antIF,
    EraseTarget.erase_conIF, EraseTarget.erase_conEF]
  · exact mem_erase_of_dup hdup h
  all_goals exact h

/-- Preserve `X ∈ S` under `t.erase` when `DupMem t ⟨R, S, P, Q⟩` holds. -/
lemma mem_erase_antIF_of_dup {t : EraseTarget CName RName Ind RelSym}
    {X : IntFormula CName RName Ind} (hdup : DupMem t ⟨R, S, P, Q⟩) (h : X ∈ S) :
    X ∈ (t.erase ⟨R, S, P, Q⟩).antIF := by
  cases t <;> simp only [EraseTarget.erase_antEF, EraseTarget.erase_antIF,
    EraseTarget.erase_conIF, EraseTarget.erase_conEF]
  case antIF => exact mem_erase_of_dup hdup h
  all_goals exact h

/-- Preserve `X ∈ P` under `t.erase` when `DupMem t ⟨R, S, P, Q⟩` holds. -/
lemma mem_erase_conIF_of_dup {t : EraseTarget CName RName Ind RelSym}
    {X : IntFormula CName RName Ind} (hdup : DupMem t ⟨R, S, P, Q⟩) (h : X ∈ P) :
    X ∈ (t.erase ⟨R, S, P, Q⟩).conIF := by
  cases t <;> simp only [EraseTarget.erase_antEF, EraseTarget.erase_antIF,
    EraseTarget.erase_conIF, EraseTarget.erase_conEF]
  case conIF => exact mem_erase_of_dup hdup h
  all_goals exact h

/-- Preserve `F ∈ Q` under `t.erase` when `DupMem t ⟨R, S, P, Q⟩` holds. -/
lemma mem_erase_conEF_of_dup {t : EraseTarget CName RName Ind RelSym}
    {F : ExtFormula CName RName Ind RelSym} (hdup : DupMem t ⟨R, S, P, Q⟩) (h : F ∈ Q) :
    F ∈ (t.erase ⟨R, S, P, Q⟩).conEF := by
  cases t <;> simp only [EraseTarget.erase_antEF, EraseTarget.erase_antIF,
    EraseTarget.erase_conIF, EraseTarget.erase_conEF]
  case conEF => exact mem_erase_of_dup hdup h
  all_goals exact h

private lemma dupMem_add4 {t : EraseTarget CName RName Ind RelSym}
    {L₁ L₄ : Multiset (ExtFormula CName RName Ind RelSym)}
    {L₂ L₃ : Multiset (IntFormula CName RName Ind)} (h : DupMem t ⟨R, S, P, Q⟩) :
    DupMem t ⟨L₁ + R, L₂ + S, L₃ + P, L₄ + Q⟩ := by
  cases t <;> simp only [dupMem_antEF, dupMem_antIF, dupMem_conIF, dupMem_conEF] at h ⊢ <;>
    exact dup_add_of_dup _ h

private lemma erase_add4_of_dup {t : EraseTarget CName RName Ind RelSym}
    {L₁ L₄ : Multiset (ExtFormula CName RName Ind RelSym)}
    {L₂ L₃ : Multiset (IntFormula CName RName Ind)} (h : DupMem t ⟨R, S, P, Q⟩) :
    t.erase ⟨L₁ + R, L₂ + S, L₃ + P, L₄ + Q⟩ =
      ⟨L₁ + (t.erase ⟨R, S, P, Q⟩).antEF, L₂ + (t.erase ⟨R, S, P, Q⟩).antIF,
       L₃ + (t.erase ⟨R, S, P, Q⟩).conIF, L₄ + (t.erase ⟨R, S, P, Q⟩).conEF⟩ := by
  have hm := dupMem_to_mem h
  cases t <;> simp only [EraseTarget.erase_antEF, EraseTarget.erase_antIF,
    EraseTarget.erase_conIF, EraseTarget.erase_conEF, EraseTarget.mem_antEF,
    EraseTarget.mem_antIF, EraseTarget.mem_conIF, EraseTarget.mem_conEF] at hm ⊢ <;>
    rw [Multiset.erase_add_right_pos _ hm]

/-- Strip a non-target head formula in `antEF` from a `DupMem` hypothesis. -/
lemma dupMem_of_ne_antEF {t : EraseTarget CName RName Ind RelSym}
    {F : ExtFormula CName RName Ind RelSym} (hne : EraseTarget.antEF F ≠ t)
    (h : DupMem t ⟨F ::ₘ R, S, P, Q⟩) : DupMem t ⟨R, S, P, Q⟩ := by
  cases t <;> simp only [dupMem_antEF, dupMem_antIF, dupMem_conIF, dupMem_conEF] at h ⊢
  · exact dup_of_ne_cons (fun heq => hne (congrArg _ heq)) h
  all_goals exact h

/-- Strip a non-target head formula in `antIF` from a `DupMem` hypothesis. -/
lemma dupMem_of_ne_antIF {t : EraseTarget CName RName Ind RelSym}
    {X : IntFormula CName RName Ind} (hne : EraseTarget.antIF X ≠ t)
    (h : DupMem t ⟨R, X ::ₘ S, P, Q⟩) : DupMem t ⟨R, S, P, Q⟩ := by
  cases t <;> simp only [dupMem_antEF, dupMem_antIF, dupMem_conIF, dupMem_conEF] at h ⊢
  case antIF => exact dup_of_ne_cons (fun heq => hne (congrArg _ heq)) h
  all_goals exact h

/-- Strip a non-target head formula in `conIF` from a `DupMem` hypothesis. -/
lemma dupMem_of_ne_conIF {t : EraseTarget CName RName Ind RelSym}
    {X : IntFormula CName RName Ind} (hne : EraseTarget.conIF X ≠ t)
    (h : DupMem t ⟨R, S, X ::ₘ P, Q⟩) : DupMem t ⟨R, S, P, Q⟩ := by
  cases t <;> simp only [dupMem_antEF, dupMem_antIF, dupMem_conIF, dupMem_conEF] at h ⊢
  case conIF => exact dup_of_ne_cons (fun heq => hne (congrArg _ heq)) h
  all_goals exact h

/-- Strip a non-target head formula in `conEF` from a `DupMem` hypothesis. -/
lemma dupMem_of_ne_conEF {t : EraseTarget CName RName Ind RelSym}
    {F : ExtFormula CName RName Ind RelSym} (hne : EraseTarget.conEF F ≠ t)
    (h : DupMem t ⟨R, S, P, F ::ₘ Q⟩) : DupMem t ⟨R, S, P, Q⟩ := by
  cases t <;> simp only [dupMem_antEF, dupMem_antIF, dupMem_conIF, dupMem_conEF] at h ⊢
  case conEF => exact dup_of_ne_cons (fun heq => hne (congrArg _ heq)) h
  all_goals exact h

/-- Commute `t.erase` past a non-target head formula in `antEF`. -/
lemma erase_cons_antEF_of_ne {t : EraseTarget CName RName Ind RelSym}
    {F : ExtFormula CName RName Ind RelSym} (hne : EraseTarget.antEF F ≠ t) :
    t.erase ⟨F ::ₘ R, S, P, Q⟩ = ⟨F ::ₘ (t.erase ⟨R, S, P, Q⟩).antEF,
      (t.erase ⟨R, S, P, Q⟩).antIF, (t.erase ⟨R, S, P, Q⟩).conIF,
      (t.erase ⟨R, S, P, Q⟩).conEF⟩ := by
  simpa only [applyTarget_def, zero_add] using
    applyTarget_cons_antEF_of_ne (t := t) (addR := 0) (addS := 0) (addP := 0) (addQ := 0) hne

/-- Commute `t.erase` past a non-target head formula in `antIF`. -/
lemma erase_cons_antIF_of_ne {t : EraseTarget CName RName Ind RelSym}
    {X : IntFormula CName RName Ind} (hne : EraseTarget.antIF X ≠ t) :
    t.erase ⟨R, X ::ₘ S, P, Q⟩ = ⟨(t.erase ⟨R, S, P, Q⟩).antEF,
      X ::ₘ (t.erase ⟨R, S, P, Q⟩).antIF, (t.erase ⟨R, S, P, Q⟩).conIF,
      (t.erase ⟨R, S, P, Q⟩).conEF⟩ := by
  simpa only [applyTarget_def, zero_add] using
    applyTarget_cons_antIF_of_ne (t := t) (addR := 0) (addS := 0) (addP := 0) (addQ := 0) hne

/-- Commute `t.erase` past a non-target head formula in `conIF`. -/
lemma erase_cons_conIF_of_ne {t : EraseTarget CName RName Ind RelSym}
    {X : IntFormula CName RName Ind} (hne : EraseTarget.conIF X ≠ t) :
    t.erase ⟨R, S, X ::ₘ P, Q⟩ = ⟨(t.erase ⟨R, S, P, Q⟩).antEF,
      (t.erase ⟨R, S, P, Q⟩).antIF, X ::ₘ (t.erase ⟨R, S, P, Q⟩).conIF,
      (t.erase ⟨R, S, P, Q⟩).conEF⟩ := by
  simpa only [applyTarget_def, zero_add] using
    applyTarget_cons_conIF_of_ne (t := t) (addR := 0) (addS := 0) (addP := 0) (addQ := 0) hne

/-- Commute `t.erase` past a non-target head formula in `conEF`. -/
lemma erase_cons_conEF_of_ne {t : EraseTarget CName RName Ind RelSym}
    {F : ExtFormula CName RName Ind RelSym} (hne : EraseTarget.conEF F ≠ t) :
    t.erase ⟨R, S, P, F ::ₘ Q⟩ = ⟨(t.erase ⟨R, S, P, Q⟩).antEF,
      (t.erase ⟨R, S, P, Q⟩).antIF, (t.erase ⟨R, S, P, Q⟩).conIF,
      F ::ₘ (t.erase ⟨R, S, P, Q⟩).conEF⟩ := by
  simpa only [applyTarget_def, zero_add] using
    applyTarget_cons_conEF_of_ne (t := t) (addR := 0) (addS := 0) (addP := 0) (addQ := 0) hne

/-- Preserve freshness of `x` after erasing a non-head target from `⟨F ::ₘ R, S, P, Q⟩`. -/
lemma notMem_erase_cons_antEF {t : EraseTarget CName RName Ind RelSym}
    {F : ExtFormula CName RName Ind RelSym} {x : Ind} (hne : EraseTarget.antEF F ≠ t)
    (hx : x ∉ indsSequent ⟨F ::ₘ R, S, P, Q⟩) :
    x ∉ indsSequent ⟨F ::ₘ (t.erase ⟨R, S, P, Q⟩).antEF, (t.erase ⟨R, S, P, Q⟩).antIF,
      (t.erase ⟨R, S, P, Q⟩).conIF, (t.erase ⟨R, S, P, Q⟩).conEF⟩ := by
  rw [← erase_cons_antEF_of_ne hne]; exact notMem_indsSequent_erase hx

/-- Preserve freshness of `x` after erasing a non-head target from `⟨R, X ::ₘ S, P, Q⟩`. -/
lemma notMem_erase_cons_antIF {t : EraseTarget CName RName Ind RelSym}
    {X : IntFormula CName RName Ind} {x : Ind} (hne : EraseTarget.antIF X ≠ t)
    (hx : x ∉ indsSequent ⟨R, X ::ₘ S, P, Q⟩) :
    x ∉ indsSequent ⟨(t.erase ⟨R, S, P, Q⟩).antEF, X ::ₘ (t.erase ⟨R, S, P, Q⟩).antIF,
      (t.erase ⟨R, S, P, Q⟩).conIF, (t.erase ⟨R, S, P, Q⟩).conEF⟩ := by
  rw [← erase_cons_antIF_of_ne hne]; exact notMem_indsSequent_erase hx

/-- Preserve freshness of `x` after erasing a non-head target from `⟨R, S, X ::ₘ P, Q⟩`. -/
lemma notMem_erase_cons_conIF {t : EraseTarget CName RName Ind RelSym}
    {X : IntFormula CName RName Ind} {x : Ind} (hne : EraseTarget.conIF X ≠ t)
    (hx : x ∉ indsSequent ⟨R, S, X ::ₘ P, Q⟩) :
    x ∉ indsSequent ⟨(t.erase ⟨R, S, P, Q⟩).antEF, (t.erase ⟨R, S, P, Q⟩).antIF,
      X ::ₘ (t.erase ⟨R, S, P, Q⟩).conIF, (t.erase ⟨R, S, P, Q⟩).conEF⟩ := by
  rw [← erase_cons_conIF_of_ne hne]; exact notMem_indsSequent_erase hx

/-- Preserve freshness of `x` after erasing a non-head target from `⟨R, S, P, F ::ₘ Q⟩`. -/
lemma notMem_erase_cons_conEF {t : EraseTarget CName RName Ind RelSym}
    {F : ExtFormula CName RName Ind RelSym} {x : Ind} (hne : EraseTarget.conEF F ≠ t)
    (hx : x ∉ indsSequent ⟨R, S, P, F ::ₘ Q⟩) :
    x ∉ indsSequent ⟨(t.erase ⟨R, S, P, Q⟩).antEF, (t.erase ⟨R, S, P, Q⟩).antIF,
      (t.erase ⟨R, S, P, Q⟩).conIF, F ::ₘ (t.erase ⟨R, S, P, Q⟩).conEF⟩ := by
  rw [← erase_cons_conEF_of_ne hne]; exact notMem_indsSequent_erase hx

end DupLemmas

end ContractionHelpers

/-- Height-indexed contraction predicate used as strong-induction motive in `ContractionCore`. -/
abbrev CtrProp (CName : Type u₁) (RName : Type u₂) (Ind : Type u₃) (RelSym : Type u₄)
    [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]
    (cfg : CalcSpec RelSym) (k : ℕ) : Prop :=
  ∀ (t : EraseTarget CName RName Ind RelSym)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)},
    DupMem t ⟨R, S, P, Q⟩ → DerivableLe cfg k ⟨R, S, P, Q⟩ →
    DerivableLe cfg k (t.erase ⟨R, S, P, Q⟩)

/-- Strong height-induction hypothesis up to height `h` for single-formula contraction. -/
abbrev CtrIH (CName : Type u₁) (RName : Type u₂) (Ind : Type u₃) (RelSym : Type u₄)
    [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]
    (cfg : CalcSpec RelSym) (h : ℕ) : Prop :=
  ∀ k < h, CtrProp CName RName Ind RelSym cfg k

section StepHelpers

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]
variable {cfg : CalcSpec RelSym} {h m : ℕ}
variable {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
variable {S P : Multiset (IntFormula CName RName Ind)}

/-- Contract duplicated `F` in `antEF` at height `m < h` using `ih`. -/
lemma ctr_antEF_at (ih : CtrIH CName RName Ind RelSym cfg h)
    (F : ExtFormula CName RName Ind RelSym) (hd : DerivableLe cfg m ⟨F ::ₘ F ::ₘ R, S, P, Q⟩)
    (hm : m < h) : DerivableLe cfg m ⟨F ::ₘ R, S, P, Q⟩ := by
  simpa only [EraseTarget.erase_antEF, Multiset.erase_cons_head] using
    ih m hm (.antEF F) (by simp) hd

/-- Contract duplicated `X` in `antIF` at height `m < h` using `ih`. -/
lemma ctr_antIF_at (ih : CtrIH CName RName Ind RelSym cfg h)
    (X : IntFormula CName RName Ind) (hd : DerivableLe cfg m ⟨R, X ::ₘ X ::ₘ S, P, Q⟩)
    (hm : m < h) : DerivableLe cfg m ⟨R, X ::ₘ S, P, Q⟩ := by
  simpa only [EraseTarget.erase_antIF, Multiset.erase_cons_head] using
    ih m hm (.antIF X) (by simp) hd

/-- Contract duplicated `X` in `conIF` at height `m < h` using `ih`. -/
lemma ctr_conIF_at (ih : CtrIH CName RName Ind RelSym cfg h)
    (X : IntFormula CName RName Ind) (hd : DerivableLe cfg m ⟨R, S, X ::ₘ X ::ₘ P, Q⟩)
    (hm : m < h) : DerivableLe cfg m ⟨R, S, X ::ₘ P, Q⟩ := by
  simpa only [EraseTarget.erase_conIF, Multiset.erase_cons_head] using
    ih m hm (.conIF X) (by simp) hd

/-- Contract duplicated `F` in `conEF` at height `m < h` using `ih`. -/
lemma ctr_conEF_at (ih : CtrIH CName RName Ind RelSym cfg h)
    (F : ExtFormula CName RName Ind RelSym) (hd : DerivableLe cfg m ⟨R, S, P, F ::ₘ F ::ₘ Q⟩)
    (hm : m < h) : DerivableLe cfg m ⟨R, S, P, F ::ₘ Q⟩ := by
  simpa only [EraseTarget.erase_conEF, Multiset.erase_cons_head] using
    ih m hm (.conEF F) (by simp) hd

/-- Contract duplicated multiset `L` in `antEF` at height `m < h` using `ih`. -/
lemma ctr_ms_antEF_ih (ih : CtrIH CName RName Ind RelSym cfg h)
    (L R : Multiset (ExtFormula CName RName Ind RelSym))
    (hd : DerivableLe cfg m ⟨L + (L + R), S, P, Q⟩) (hm : m < h) :
    DerivableLe cfg m ⟨L + R, S, P, Q⟩ :=
  multiset_dup_elim (fun M => DerivableLe cfg m ⟨M, S, P, Q⟩)
    (fun x _ h' => ctr_antEF_at ih x h' hm) L R hd

/-- Contract duplicated multiset `L` in `antIF` at height `m < h` using `ih`. -/
lemma ctr_ms_antIF_ih (ih : CtrIH CName RName Ind RelSym cfg h)
    (L S : Multiset (IntFormula CName RName Ind))
    (hd : DerivableLe cfg m ⟨R, L + (L + S), P, Q⟩) (hm : m < h) :
    DerivableLe cfg m ⟨R, L + S, P, Q⟩ :=
  multiset_dup_elim (fun M => DerivableLe cfg m ⟨R, M, P, Q⟩)
    (fun x _ h' => ctr_antIF_at ih x h' hm) L S hd

/-- Contract duplicated multiset `L` in `conIF` at height `m < h` using `ih`. -/
lemma ctr_ms_conIF_ih (ih : CtrIH CName RName Ind RelSym cfg h)
    (L P : Multiset (IntFormula CName RName Ind))
    (hd : DerivableLe cfg m ⟨R, S, L + (L + P), Q⟩) (hm : m < h) :
    DerivableLe cfg m ⟨R, S, L + P, Q⟩ :=
  multiset_dup_elim (fun M => DerivableLe cfg m ⟨R, S, M, Q⟩)
    (fun x _ h' => ctr_conIF_at ih x h' hm) L P hd

/-- Contract duplicated multiset `L` in `conEF` at height `m < h` using `ih`. -/
lemma ctr_ms_conEF_ih (ih : CtrIH CName RName Ind RelSym cfg h)
    (L Q : Multiset (ExtFormula CName RName Ind RelSym))
    (hd : DerivableLe cfg m ⟨R, S, P, L + (L + Q)⟩) (hm : m < h) :
    DerivableLe cfg m ⟨R, S, P, L + Q⟩ :=
  multiset_dup_elim (fun M => DerivableLe cfg m ⟨R, S, P, M⟩)
    (fun x _ h' => ctr_conEF_at ih x h' hm) L Q hd

/-- Apply `ih` to a premise obtained by prepending `L₁, L₂, L₃, L₄` to the four contexts. -/
lemma nonDel_add4 (ih : CtrIH CName RName Ind RelSym cfg h)
    {t : EraseTarget CName RName Ind RelSym}
    {L₁ L₄ : Multiset (ExtFormula CName RName Ind RelSym)}
    {L₂ L₃ : Multiset (IntFormula CName RName Ind)} (hdup : DupMem t ⟨R, S, P, Q⟩)
    (hd₀ : DerivableLe cfg m ⟨L₁ + R, L₂ + S, L₃ + P, L₄ + Q⟩) (hlt : m < h) :
    DerivableLe cfg m ⟨L₁ + (t.erase ⟨R, S, P, Q⟩).antEF,
      L₂ + (t.erase ⟨R, S, P, Q⟩).antIF, L₃ + (t.erase ⟨R, S, P, Q⟩).conIF,
      L₄ + (t.erase ⟨R, S, P, Q⟩).conEF⟩ := by
  have h1 := ih m hlt t (dupMem_add4 hdup) hd₀; rwa [erase_add4_of_dup hdup] at h1

/-- Apply `ih` to a premise with one passive external formula added to `antEF`. -/
lemma nonDel_antEF (ih : CtrIH CName RName Ind RelSym cfg h)
    {t : EraseTarget CName RName Ind RelSym} (hdup : DupMem t ⟨R, S, P, Q⟩)
    {F : ExtFormula CName RName Ind RelSym} (d₀ : Deriv cfg ⟨F ::ₘ R, S, P, Q⟩)
    (hlt : d₀.height < h) : DerivableLe cfg d₀.height ⟨F ::ₘ (t.erase ⟨R, S, P, Q⟩).antEF,
      (t.erase ⟨R, S, P, Q⟩).antIF, (t.erase ⟨R, S, P, Q⟩).conIF,
      (t.erase ⟨R, S, P, Q⟩).conEF⟩ := by
  simpa only [Multiset.singleton_add, zero_add] using nonDel_add4 ih hdup (L₁ := {F}) (L₂ := 0)
    (L₃ := 0) (L₄ := 0)
    (by simpa only [Multiset.singleton_add, zero_add] using d₀.toDerivableLe) hlt

/-- Apply `ih` to a premise with one passive internal formula added to `antIF`. -/
lemma nonDel_antIF (ih : CtrIH CName RName Ind RelSym cfg h)
    {t : EraseTarget CName RName Ind RelSym} (hdup : DupMem t ⟨R, S, P, Q⟩)
    {X : IntFormula CName RName Ind} (d₀ : Deriv cfg ⟨R, X ::ₘ S, P, Q⟩)
    (hlt : d₀.height < h) : DerivableLe cfg d₀.height ⟨(t.erase ⟨R, S, P, Q⟩).antEF,
      X ::ₘ (t.erase ⟨R, S, P, Q⟩).antIF, (t.erase ⟨R, S, P, Q⟩).conIF,
      (t.erase ⟨R, S, P, Q⟩).conEF⟩ := by
  simpa only [Multiset.singleton_add, zero_add] using nonDel_add4 ih hdup (L₁ := 0) (L₂ := {X})
    (L₃ := 0) (L₄ := 0)
    (by simpa only [Multiset.singleton_add, zero_add] using d₀.toDerivableLe) hlt

/-- Apply `ih` to a premise with one passive internal formula added to `conIF`. -/
lemma nonDel_conIF (ih : CtrIH CName RName Ind RelSym cfg h)
    {t : EraseTarget CName RName Ind RelSym} (hdup : DupMem t ⟨R, S, P, Q⟩)
    {X : IntFormula CName RName Ind} (d₀ : Deriv cfg ⟨R, S, X ::ₘ P, Q⟩)
    (hlt : d₀.height < h) : DerivableLe cfg d₀.height ⟨(t.erase ⟨R, S, P, Q⟩).antEF,
      (t.erase ⟨R, S, P, Q⟩).antIF, X ::ₘ (t.erase ⟨R, S, P, Q⟩).conIF,
      (t.erase ⟨R, S, P, Q⟩).conEF⟩ := by
  simpa only [Multiset.singleton_add, zero_add] using nonDel_add4 ih hdup (L₁ := 0) (L₂ := 0)
    (L₃ := {X}) (L₄ := 0)
    (by simpa only [Multiset.singleton_add, zero_add] using d₀.toDerivableLe) hlt

/-- Apply `ih` to a premise with one passive external formula added to `conEF`. -/
lemma nonDel_conEF (ih : CtrIH CName RName Ind RelSym cfg h)
    {t : EraseTarget CName RName Ind RelSym} (hdup : DupMem t ⟨R, S, P, Q⟩)
    {F : ExtFormula CName RName Ind RelSym} (d₀ : Deriv cfg ⟨R, S, P, F ::ₘ Q⟩)
    (hlt : d₀.height < h) : DerivableLe cfg d₀.height ⟨(t.erase ⟨R, S, P, Q⟩).antEF,
      (t.erase ⟨R, S, P, Q⟩).antIF, (t.erase ⟨R, S, P, Q⟩).conIF,
      F ::ₘ (t.erase ⟨R, S, P, Q⟩).conEF⟩ := by
  simpa only [Multiset.singleton_add, zero_add] using nonDel_add4 ih hdup (L₁ := 0) (L₂ := 0)
    (L₃ := 0) (L₄ := {F})
    (by simpa only [Multiset.singleton_add, zero_add] using d₀.toDerivableLe) hlt

end StepHelpers

end

end Papers.arxiv_2206_09020
