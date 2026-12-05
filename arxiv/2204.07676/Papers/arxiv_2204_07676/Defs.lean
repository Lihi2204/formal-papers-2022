module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu,
   "Limit theorems for patterns in ranked tree‐child networks", arXiv:2204.07676 (v1),
   https://arxiv.org/abs/2204.07676, DOI: https://doi.org/10.1002/rsa.21177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PhylogeneticTree.RankedTreeChild

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod

/-!
# Fringe Pattern Counts, Step-Expectation Tower Formula, and Step-Survival API

This module defines all fringe pattern predicates and occurrence counts of height `1`, height `2`,
and overlapping height `3` on forward-construction evolutionary histories (`ForwardHistory n`),
proves the one-step expectation tower formula under `forwardMeasure`, and develops the
external-lineage survival, index-lookup, step-transition, and cardinality-bound API under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2204_07676.isExt`, `Papers.arxiv_2204_07676.restExt`,
  `Papers.arxiv_2204_07676.isCherry`, `Papers.arxiv_2204_07676.cherryCount`,
  `Papers.arxiv_2204_07676.isTrident`, `Papers.arxiv_2204_07676.tridentCount`,
  `Papers.arxiv_2204_07676.PatternHeight2`, `Papers.arxiv_2204_07676.patternCount`,
  `Papers.arxiv_2204_07676.countA1`–`Papers.arxiv_2204_07676.countC2`,
  `Papers.arxiv_2204_07676.countOverlapB1`, `Papers.arxiv_2204_07676.countOverlapC1`,
  `Papers.arxiv_2204_07676.countOverlapC2`, `Papers.arxiv_2204_07676.countB1_eq`,
  `Papers.arxiv_2204_07676.countC1_eq`, `Papers.arxiv_2204_07676.countC2_eq`.
* `Papers.arxiv_2204_07676.sum_forwardHistory_step`,
  `Papers.arxiv_2204_07676.integral_forwardMeasure_step`,
  `Papers.arxiv_2204_07676.extIndexOf`, `Papers.arxiv_2204_07676.isExt_step_old`,
  `Papers.arxiv_2204_07676.isExt_step_lt`, `Papers.arxiv_2204_07676.isExt_step_extLineages`,
  `Papers.arxiv_2204_07676.isExt_step_last_slot`, `Papers.arxiv_2204_07676.isCherry_step_lt`,
  `Papers.arxiv_2204_07676.isTrident_step_lt`, `Papers.arxiv_2204_07676.isCherry_step_last`,
  `Papers.arxiv_2204_07676.isTrident_step_last`,
  `Papers.arxiv_2204_07676.two_mul_cherryCount_le`,
  `Papers.arxiv_2204_07676.three_mul_tridentCount_le`,
  `Papers.arxiv_2204_07676.patternCount_le_event_bound`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`):
Section 1, Section 2, and Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07676

open PhylogeneticTree MeasureTheory

/-! ### 1. Fringe Pattern Predicates and Counts on `ForwardHistory n` -/

section PatternDefs

variable {n : ℕ}

/-- Decidable Boolean test whether lineage `l` is an external lineage of `h`. -/
@[expose] def isExt (h : ForwardHistory n) (l : Lineage) : Bool :=
  decide (∃ i : Fin n, h.extLineages i = l)

/-- Decidable Boolean test whether all outgoing lineages of event `e` whose slots are not in `used`
are external lineages of `h`. -/
@[expose] def restExt (h : ForwardHistory n) (e : Fin (n - 1)) (used : List LineageSlot) : Bool :=
  ((h.events e).outSlots.filter (fun s ↦ s ∉ used)).all (fun s ↦ isExt h (e.val, s))

@[simp, grind =]
theorem restExt_eq_true_iff (h : ForwardHistory n) (e : Fin (n - 1)) (used : List LineageSlot) :
    restExt h e used = true ↔
      ∀ s ∈ (h.events e).outSlots, s ∉ used → isExt h (e.val, s) = true := by
  simp only [restExt, List.all_eq_true, List.mem_filter, decide_eq_true_eq, and_imp]

/-- Whether event `e` is a cherry (a branching event with both outgoing lineages external). -/
@[expose] def isCherry (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  (h.events e).isBranch && isExt h (e.val, .b0) && isExt h (e.val, .b1)

@[simp, grind =]
theorem isCherry_eq_true_iff (h : ForwardHistory n) (e : Fin (n - 1)) :
    isCherry h e = true ↔
      (h.events e).isBranch = true ∧ isExt h (e.val, .b0) = true ∧ isExt h (e.val, .b1) = true := by
  simp [isCherry, and_assoc]

/-- Number of cherries in a forward history `h`. -/
@[expose] def cherryCount (h : ForwardHistory n) : ℕ := ∑ e, if isCherry h e then 1 else 0

/-- Whether event `e` is a trident (a reticulation event with all three outgoing lineages
external). -/
@[expose] def isTrident (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  (h.events e).isRetic && isExt h (e.val, .o0) && isExt h (e.val, .mid) && isExt h (e.val, .o1)

@[simp, grind =]
theorem isTrident_eq_true_iff (h : ForwardHistory n) (e : Fin (n - 1)) :
    isTrident h e = true ↔
      (h.events e).isRetic = true ∧ isExt h (e.val, .o0) = true ∧
        isExt h (e.val, .mid) = true ∧ isExt h (e.val, .o1) = true := by
  simp [isTrident, and_assoc]

/-- Number of tridents in a forward history `h`. -/
@[expose] def tridentCount (h : ForwardHistory n) : ℕ := ∑ e, if isTrident h e then 1 else 0

/-- Height-`2` degenerate pattern `(a-i)`: a cherry whose parent is a branching event with its
other outgoing lineage external. -/
@[expose] def isPatternA1 (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  match isCherry h e, h.events e with
  | true, .branch (e1, s1) =>
    if he1 : e1 < n - 1 then (h.events ⟨e1, he1⟩).isBranch && restExt h ⟨e1, he1⟩ [s1] else false
  | _, _ => false

/-- Count of occurrences of height-`2` pattern `(a-i)` in `h`. -/
@[expose] def countA1 (h : ForwardHistory n) : ℕ := ∑ e, if isPatternA1 h e then 1 else 0

/-- Height-`2` degenerate pattern `(a-ii)`: a trident whose two parents come from the same
branching event. -/
@[expose] def isPatternA2 (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  match isTrident h e, h.events e with
  | true, .retic (e1a, _) (e1b, _) =>
    if he1 : e1a < n - 1 then decide (e1a = e1b) && (h.events ⟨e1a, he1⟩).isBranch else false
  | _, _ => false

/-- Count of occurrences of height-`2` pattern `(a-ii)` in `h`. -/
@[expose] def countA2 (h : ForwardHistory n) : ℕ := ∑ e, if isPatternA2 h e then 1 else 0

/-- Height-`2` sporadic pattern `(b-i)` attached to parent `side : Fin 2` of trident `e`:
the two parents of `e` come from distinct events, and the chosen parent is a branching event whose
other outgoing lineage is external. -/
@[expose] def isPatternB1On (h : ForwardHistory n) (e : Fin (n - 1)) (side : Fin 2) : Bool :=
  match isTrident h e, h.events e with
  | true, .retic (e1a, s1a) (e1b, s1b) =>
    let (e1, s1) := if side = 0 then (e1a, s1a) else (e1b, s1b)
    if he1 : e1 < n - 1 then
      decide (e1a ≠ e1b) && (h.events ⟨e1, he1⟩).isBranch && restExt h ⟨e1, he1⟩ [s1]
    else false
  | _, _ => false

/-- Overlapping height-`3` pattern for `(b-i)`: both parents of trident `e` realize `(b-i)`. -/
@[expose] def isOverlapB1 (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  isPatternB1On h e 0 && isPatternB1On h e 1
/-- Non-overlapping `(b-i)` pattern: exactly one parent of trident `e` realizes `(b-i)`. -/
@[expose] def isNonOverlapB1 (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  xor (isPatternB1On h e 0) (isPatternB1On h e 1)
/-- Total count of occurrences of height-`2` pattern `(b-i)` in `h`. -/
@[expose] def countB1 (h : ForwardHistory n) : ℕ :=
  ∑ e, ((if isPatternB1On h e 0 then 1 else 0) + if isPatternB1On h e 1 then 1 else 0)
/-- Count of occurrences of the overlapping height-`3` pattern for `(b-i)` in `h`. -/
@[expose] def countOverlapB1 (h : ForwardHistory n) : ℕ := ∑ e, if isOverlapB1 h e then 1 else 0
/-- Count of non-overlapping occurrences of `(b-i)` in `h`. -/
@[expose] def countNonOverlapB1 (h : ForwardHistory n) : ℕ :=
  ∑ e, if isNonOverlapB1 h e then 1 else 0

/-- Height-`2` sporadic pattern `(b-ii)`: a cherry attached to an outer lineage of a reticulation
event whose remaining two outgoing lineages are external. -/
@[expose] def isPatternB2 (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  match isCherry h e, h.events e with
  | true, .branch (e1, s1) =>
    if he1 : e1 < n - 1 then (h.events ⟨e1, he1⟩).isRetic && s1.isOuter && restExt h ⟨e1, he1⟩ [s1]
    else false
  | _, _ => false

/-- Count of occurrences of height-`2` pattern `(b-ii)` in `h`. -/
@[expose] def countB2 (h : ForwardHistory n) : ℕ := ∑ e, if isPatternB2 h e then 1 else 0

/-- Height-`2` sporadic pattern `(b-iii)`: a cherry attached to the middle lineage of a
reticulation event whose two outer lineages are external. -/
@[expose] def isPatternB3 (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  match isCherry h e, h.events e with
  | true, .branch (e1, s1) =>
    if he1 : e1 < n - 1 then (h.events ⟨e1, he1⟩).isRetic && s1.isMid && restExt h ⟨e1, he1⟩ [s1]
    else false
  | _, _ => false

/-- Count of occurrences of height-`2` pattern `(b-iii)` in `h`. -/
@[expose] def countB3 (h : ForwardHistory n) : ℕ := ∑ e, if isPatternB3 h e then 1 else 0

/-- Height-`2` sporadic pattern `(b-iv)`: a trident whose two parents are one outer and one middle
lineage of the same reticulation event, whose remaining outer lineage is external. -/
@[expose] def isPatternB4 (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  match isTrident h e, h.events e with
  | true, .retic (e1a, s1a) (e1b, s1b) =>
    if he1 : e1a < n - 1 then
      decide (e1a = e1b) && (h.events ⟨e1a, he1⟩).isRetic &&
        ((s1a.isOuter && s1b.isMid) || (s1a.isMid && s1b.isOuter)) &&
        restExt h ⟨e1a, he1⟩ [s1a, s1b]
    else false
  | _, _ => false

/-- Count of occurrences of height-`2` pattern `(b-iv)` in `h`. -/
@[expose] def countB4 (h : ForwardHistory n) : ℕ := ∑ e, if isPatternB4 h e then 1 else 0

/-- Height-`2` sporadic pattern `(b-v)`: a trident whose two parents are the two outer lineages of
the same reticulation event, whose middle lineage is external. -/
@[expose] def isPatternB5 (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  match isTrident h e, h.events e with
  | true, .retic (e1a, s1a) (e1b, s1b) =>
    if he1 : e1a < n - 1 then
      decide (e1a = e1b) && (h.events ⟨e1a, he1⟩).isRetic &&
        s1a.isOuter && s1b.isOuter && restExt h ⟨e1a, he1⟩ [s1a, s1b]
    else false
  | _, _ => false

/-- Count of occurrences of height-`2` pattern `(b-v)` in `h`. -/
@[expose] def countB5 (h : ForwardHistory n) : ℕ := ∑ e, if isPatternB5 h e then 1 else 0

/-- Height-`2` frequent pattern `(c-i)` attached to parent `side : Fin 2` of trident `e`:
the two parents of `e` come from distinct events, and the chosen parent is an outer lineage of a
reticulation event whose remaining two outgoing lineages are external. -/
@[expose] def isPatternC1On (h : ForwardHistory n) (e : Fin (n - 1)) (side : Fin 2) : Bool :=
  match isTrident h e, h.events e with
  | true, .retic (e1a, s1a) (e1b, s1b) =>
    let (e1, s1) := if side = 0 then (e1a, s1a) else (e1b, s1b)
    if he1 : e1 < n - 1 then
      decide (e1a ≠ e1b) && (h.events ⟨e1, he1⟩).isRetic && s1.isOuter && restExt h ⟨e1, he1⟩ [s1]
    else false
  | _, _ => false

/-- Overlapping height-`3` pattern for `(c-i)`: both parents of trident `e` realize `(c-i)`. -/
@[expose] def isOverlapC1 (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  isPatternC1On h e 0 && isPatternC1On h e 1
/-- Non-overlapping `(c-i)` pattern: exactly one parent of trident `e` realizes `(c-i)`. -/
@[expose] def isNonOverlapC1 (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  xor (isPatternC1On h e 0) (isPatternC1On h e 1)
/-- Total count of occurrences of height-`2` pattern `(c-i)` in `h`. -/
@[expose] def countC1 (h : ForwardHistory n) : ℕ :=
  ∑ e, ((if isPatternC1On h e 0 then 1 else 0) + if isPatternC1On h e 1 then 1 else 0)
/-- Count of occurrences of the overlapping height-`3` pattern for `(c-i)` in `h`. -/
@[expose] def countOverlapC1 (h : ForwardHistory n) : ℕ := ∑ e, if isOverlapC1 h e then 1 else 0
/-- Count of non-overlapping occurrences of `(c-i)` in `h`. -/
@[expose] def countNonOverlapC1 (h : ForwardHistory n) : ℕ :=
  ∑ e, if isNonOverlapC1 h e then 1 else 0

/-- Height-`2` frequent pattern `(c-ii)` attached to parent `side : Fin 2` of trident `e`:
the two parents of `e` come from distinct events, and the chosen parent is the middle lineage of a
reticulation event whose two outer lineages are external. -/
@[expose] def isPatternC2On (h : ForwardHistory n) (e : Fin (n - 1)) (side : Fin 2) : Bool :=
  match isTrident h e, h.events e with
  | true, .retic (e1a, s1a) (e1b, s1b) =>
    let (e1, s1) := if side = 0 then (e1a, s1a) else (e1b, s1b)
    if he1 : e1 < n - 1 then
      decide (e1a ≠ e1b) && (h.events ⟨e1, he1⟩).isRetic && s1.isMid && restExt h ⟨e1, he1⟩ [s1]
    else false
  | _, _ => false

/-- Overlapping height-`3` pattern for `(c-ii)`: both parents of trident `e` realize `(c-ii)`. -/
@[expose] def isOverlapC2 (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  isPatternC2On h e 0 && isPatternC2On h e 1
/-- Non-overlapping `(c-ii)` pattern: exactly one parent of trident `e` realizes `(c-ii)`. -/
@[expose] def isNonOverlapC2 (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  xor (isPatternC2On h e 0) (isPatternC2On h e 1)
/-- Total count of occurrences of height-`2` pattern `(c-ii)` in `h`. -/
@[expose] def countC2 (h : ForwardHistory n) : ℕ :=
  ∑ e, ((if isPatternC2On h e 0 then 1 else 0) + if isPatternC2On h e 1 then 1 else 0)
/-- Count of occurrences of the overlapping height-`3` pattern for `(c-ii)` in `h`. -/
@[expose] def countOverlapC2 (h : ForwardHistory n) : ℕ := ∑ e, if isOverlapC2 h e then 1 else 0
/-- Count of non-overlapping occurrences of `(c-ii)` in `h`. -/
@[expose] def countNonOverlapC2 (h : ForwardHistory n) : ℕ :=
  ∑ e, if isNonOverlapC2 h e then 1 else 0

section PatternUnfold
variable (h : ForwardHistory n) (e : Fin (n - 1))

theorem isExt_def (l : Lineage) : isExt h l = decide (∃ i : Fin n, h.extLineages i = l) := rfl
theorem restExt_def (used : List LineageSlot) : restExt h e used =
    ((h.events e).outSlots.filter (fun s ↦ s ∉ used)).all (fun s ↦ isExt h (e.val, s)) := rfl
theorem isCherry_def :
    isCherry h e = ((h.events e).isBranch && isExt h (e.val, .b0) && isExt h (e.val, .b1)) := rfl
theorem cherryCount_def : cherryCount h = ∑ e, if isCherry h e then 1 else 0 := rfl
theorem isTrident_def : isTrident h e =
    ((h.events e).isRetic && isExt h (e.val, .o0) &&
      isExt h (e.val, .mid) && isExt h (e.val, .o1)) := rfl
theorem tridentCount_def : tridentCount h = ∑ e, if isTrident h e then 1 else 0 := rfl
theorem isPatternA1_def : isPatternA1 h e = match isCherry h e, h.events e with
    | true, .branch (e1, s1) =>
      if he1 : e1 < n - 1 then (h.events ⟨e1, he1⟩).isBranch && restExt h ⟨e1, he1⟩ [s1] else false
    | _, _ => false := rfl
theorem countA1_def : countA1 h = ∑ e, if isPatternA1 h e then 1 else 0 := rfl
theorem isPatternA2_def : isPatternA2 h e = match isTrident h e, h.events e with
    | true, .retic (e1a, _) (e1b, _) =>
      if he1 : e1a < n - 1 then decide (e1a = e1b) && (h.events ⟨e1a, he1⟩).isBranch else false
    | _, _ => false := rfl
theorem countA2_def : countA2 h = ∑ e, if isPatternA2 h e then 1 else 0 := rfl
theorem isPatternB1On_def (side : Fin 2) : isPatternB1On h e side =
    match isTrident h e, h.events e with
    | true, .retic (e1a, s1a) (e1b, s1b) =>
      let (e1, s1) := if side = 0 then (e1a, s1a) else (e1b, s1b)
      if he1 : e1 < n - 1 then
        decide (e1a ≠ e1b) && (h.events ⟨e1, he1⟩).isBranch && restExt h ⟨e1, he1⟩ [s1]
      else false
    | _, _ => false := rfl
theorem isOverlapB1_def : isOverlapB1 h e = (isPatternB1On h e 0 && isPatternB1On h e 1) := rfl
theorem isNonOverlapB1_def : isNonOverlapB1 h e = xor (isPatternB1On h e 0) (isPatternB1On h e 1) :=
  rfl
theorem countB1_def : countB1 h =
    ∑ e, ((if isPatternB1On h e 0 then 1 else 0) + if isPatternB1On h e 1 then 1 else 0) := rfl
theorem countOverlapB1_def : countOverlapB1 h = ∑ e, if isOverlapB1 h e then 1 else 0 := rfl
theorem countNonOverlapB1_def : countNonOverlapB1 h = ∑ e, if isNonOverlapB1 h e then 1 else 0 :=
  rfl
theorem isPatternB2_def : isPatternB2 h e = match isCherry h e, h.events e with
    | true, .branch (e1, s1) =>
      if he1 : e1 < n - 1 then
        (h.events ⟨e1, he1⟩).isRetic && s1.isOuter && restExt h ⟨e1, he1⟩ [s1]
      else false
    | _, _ => false := rfl
theorem countB2_def : countB2 h = ∑ e, if isPatternB2 h e then 1 else 0 := rfl
theorem isPatternB3_def : isPatternB3 h e = match isCherry h e, h.events e with
    | true, .branch (e1, s1) =>
      if he1 : e1 < n - 1 then (h.events ⟨e1, he1⟩).isRetic && s1.isMid && restExt h ⟨e1, he1⟩ [s1]
      else false
    | _, _ => false := rfl
theorem countB3_def : countB3 h = ∑ e, if isPatternB3 h e then 1 else 0 := rfl
theorem isPatternB4_def : isPatternB4 h e = match isTrident h e, h.events e with
    | true, .retic (e1a, s1a) (e1b, s1b) =>
      if he1 : e1a < n - 1 then
        decide (e1a = e1b) && (h.events ⟨e1a, he1⟩).isRetic &&
          ((s1a.isOuter && s1b.isMid) || (s1a.isMid && s1b.isOuter)) &&
          restExt h ⟨e1a, he1⟩ [s1a, s1b]
      else false
    | _, _ => false := rfl
theorem countB4_def : countB4 h = ∑ e, if isPatternB4 h e then 1 else 0 := rfl
theorem isPatternB5_def : isPatternB5 h e = match isTrident h e, h.events e with
    | true, .retic (e1a, s1a) (e1b, s1b) =>
      if he1 : e1a < n - 1 then
        decide (e1a = e1b) && (h.events ⟨e1a, he1⟩).isRetic &&
          s1a.isOuter && s1b.isOuter && restExt h ⟨e1a, he1⟩ [s1a, s1b]
      else false
    | _, _ => false := rfl
theorem countB5_def : countB5 h = ∑ e, if isPatternB5 h e then 1 else 0 := rfl
theorem isPatternC1On_def (side : Fin 2) : isPatternC1On h e side =
    match isTrident h e, h.events e with
    | true, .retic (e1a, s1a) (e1b, s1b) =>
      let (e1, s1) := if side = 0 then (e1a, s1a) else (e1b, s1b)
      if he1 : e1 < n - 1 then
        decide (e1a ≠ e1b) && (h.events ⟨e1, he1⟩).isRetic && s1.isOuter && restExt h ⟨e1, he1⟩ [s1]
      else false
    | _, _ => false := rfl
theorem isOverlapC1_def : isOverlapC1 h e = (isPatternC1On h e 0 && isPatternC1On h e 1) := rfl
theorem isNonOverlapC1_def : isNonOverlapC1 h e = xor (isPatternC1On h e 0) (isPatternC1On h e 1) :=
  rfl
theorem countC1_def : countC1 h =
    ∑ e, ((if isPatternC1On h e 0 then 1 else 0) + if isPatternC1On h e 1 then 1 else 0) := rfl
theorem countOverlapC1_def : countOverlapC1 h = ∑ e, if isOverlapC1 h e then 1 else 0 := rfl
theorem countNonOverlapC1_def : countNonOverlapC1 h = ∑ e, if isNonOverlapC1 h e then 1 else 0 :=
  rfl
theorem isPatternC2On_def (side : Fin 2) : isPatternC2On h e side =
    match isTrident h e, h.events e with
    | true, .retic (e1a, s1a) (e1b, s1b) =>
      let (e1, s1) := if side = 0 then (e1a, s1a) else (e1b, s1b)
      if he1 : e1 < n - 1 then
        decide (e1a ≠ e1b) && (h.events ⟨e1, he1⟩).isRetic && s1.isMid && restExt h ⟨e1, he1⟩ [s1]
      else false
    | _, _ => false := rfl
theorem isOverlapC2_def : isOverlapC2 h e = (isPatternC2On h e 0 && isPatternC2On h e 1) := rfl
theorem isNonOverlapC2_def : isNonOverlapC2 h e = xor (isPatternC2On h e 0) (isPatternC2On h e 1) :=
  rfl
theorem countC2_def : countC2 h =
    ∑ e, ((if isPatternC2On h e 0 then 1 else 0) + if isPatternC2On h e 1 then 1 else 0) := rfl
theorem countOverlapC2_def : countOverlapC2 h = ∑ e, if isOverlapC2 h e then 1 else 0 := rfl
theorem countNonOverlapC2_def : countNonOverlapC2 h = ∑ e, if isNonOverlapC2 h e then 1 else 0 :=
  rfl

end PatternUnfold

private theorem sum_two_bools_eq {α : Type*} (s : Finset α) (f g : α → Bool) :
    (∑ x ∈ s, ((if f x then 1 else 0) + if g x then 1 else 0)) =
      (∑ x ∈ s, if xor (f x) (g x) then 1 else 0) +
        2 * (∑ x ∈ s, if f x && g x then 1 else 0) := by
  have h2 : ∀ m : ℕ, 2 * m = m + m := fun m ↦ by omega
  rw [h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases f x <;> cases g x <;> decide

/-- Exact decomposition of `(b-i)` occurrences into non-overlapping and overlapping pairs. -/
theorem countB1_eq (h : ForwardHistory n) :
    countB1 h = countNonOverlapB1 h + 2 * countOverlapB1 h :=
  sum_two_bools_eq Finset.univ (fun e ↦ isPatternB1On h e 0) (fun e ↦ isPatternB1On h e 1)

/-- Exact decomposition of `(c-i)` occurrences into non-overlapping and overlapping pairs. -/
theorem countC1_eq (h : ForwardHistory n) :
    countC1 h = countNonOverlapC1 h + 2 * countOverlapC1 h :=
  sum_two_bools_eq Finset.univ (fun e ↦ isPatternC1On h e 0) (fun e ↦ isPatternC1On h e 1)

/-- Exact decomposition of `(c-ii)` occurrences into non-overlapping and overlapping pairs. -/
theorem countC2_eq (h : ForwardHistory n) :
    countC2 h = countNonOverlapC2 h + 2 * countOverlapC2 h :=
  sum_two_bools_eq Finset.univ (fun e ↦ isPatternC2On h e 0) (fun e ↦ isPatternC2On h e 1)

end PatternDefs

/-- Enumeration of all nine fringe patterns of height `2` in a ranked tree-child network. -/
inductive PatternHeight2 : Type
  | a1 | a2 | b1 | b2 | b3 | b4 | b5 | c1 | c2
  deriving DecidableEq, Repr

/-- `Fintype` instance on `PatternHeight2`. -/
instance PatternHeight2.instFintype : Fintype PatternHeight2 where
  elems := {.a1, .a2, .b1, .b2, .b3, .b4, .b5, .c1, .c2}
  complete p := by cases p <;> simp

section PatternEnum

variable {n : ℕ}

/-- Number of occurrences of a height-`2` fringe pattern `p` in a forward history `h`. -/
@[expose] def patternCount (p : PatternHeight2) (h : ForwardHistory n) : ℕ :=
  match p with
  | .a1 => countA1 h | .a2 => countA2 h | .b1 => countB1 h
  | .b2 => countB2 h | .b3 => countB3 h | .b4 => countB4 h
  | .b5 => countB5 h | .c1 => countC1 h | .c2 => countC2 h

@[simp] theorem patternCount_a1 (h : ForwardHistory n) : patternCount .a1 h = countA1 h := rfl
@[simp] theorem patternCount_a2 (h : ForwardHistory n) : patternCount .a2 h = countA2 h := rfl
@[simp] theorem patternCount_b1 (h : ForwardHistory n) : patternCount .b1 h = countB1 h := rfl
@[simp] theorem patternCount_b2 (h : ForwardHistory n) : patternCount .b2 h = countB2 h := rfl
@[simp] theorem patternCount_b3 (h : ForwardHistory n) : patternCount .b3 h = countB3 h := rfl
@[simp] theorem patternCount_b4 (h : ForwardHistory n) : patternCount .b4 h = countB4 h := rfl
@[simp] theorem patternCount_b5 (h : ForwardHistory n) : patternCount .b5 h = countB5 h := rfl
@[simp] theorem patternCount_c1 (h : ForwardHistory n) : patternCount .c1 h = countC1 h := rfl
@[simp] theorem patternCount_c2 (h : ForwardHistory n) : patternCount .c2 h = countC2 h := rfl

end PatternEnum

/-! ### 2. Base-Case and Small-Network Sanity Evaluations -/

/-- The initial `2`-leaf history has exactly `1` cherry. -/
@[simp] theorem cherryCount_init : cherryCount .init = 1 := by decide
/-- The initial `2`-leaf history has `0` tridents. -/
@[simp] theorem tridentCount_init : tridentCount .init = 0 := by decide
@[simp] theorem countA1_init : countA1 .init = 0 := by decide
@[simp] theorem countA2_init : countA2 .init = 0 := by decide
@[simp] theorem countB1_init : countB1 .init = 0 := by decide
@[simp] theorem countB2_init : countB2 .init = 0 := by decide
@[simp] theorem countB3_init : countB3 .init = 0 := by decide
@[simp] theorem countB4_init : countB4 .init = 0 := by decide
@[simp] theorem countB5_init : countB5 .init = 0 := by decide
@[simp] theorem countC1_init : countC1 .init = 0 := by decide
@[simp] theorem countC2_init : countC2 .init = 0 := by decide
/-- The initial `2`-leaf history has `0` occurrences of every height-`2` pattern. -/
@[simp] theorem patternCount_init (p : PatternHeight2) : patternCount p .init = 0 := by
  cases p <;> decide
/-- The initial `2`-leaf history has `0` overlapping `(b-i)` patterns. -/
@[simp] theorem countOverlapB1_init : countOverlapB1 .init = 0 := by decide
/-- The initial `2`-leaf history has `0` overlapping `(c-i)` patterns. -/
@[simp] theorem countOverlapC1_init : countOverlapC1 .init = 0 := by decide
/-- The initial `2`-leaf history has `0` overlapping `(c-ii)` patterns. -/
@[simp] theorem countOverlapC2_init : countOverlapC2 .init = 0 := by decide

/-- Attaching a branching event to `ForwardHistory.init` yields `1` cherry, `0` tridents, and `1`
occurrence of pattern `(a-i)`. -/
theorem step_init_branch_counts :
    cherryCount (.step .init (0, 0)) = 1 ∧
      tridentCount (.step .init (0, 0)) = 0 ∧
      countA1 (.step .init (0, 0)) = 1 := by decide

/-- Attaching a reticulation event to `ForwardHistory.init` yields `0` cherries, `1` trident, and
`1` occurrence of pattern `(a-ii)`. -/
theorem step_init_retic_counts :
    cherryCount (.step .init (0, 1)) = 0 ∧
      tridentCount (.step .init (0, 1)) = 1 ∧
      countA2 (.step .init (0, 1)) = 1 := by decide

/-! ### 3. One-Step Summation and Expectation Tower Formulas -/

/-- Summing a function over `ForwardHistory (n + 1)` (with `2 ≤ n`) decomposes as summing over
`h : ForwardHistory n` and all ordered pairs `p : Fin n × Fin n` of external-lineage indices. -/
theorem sum_forwardHistory_step {n : ℕ} (hn : 2 ≤ n) (f : ForwardHistory (n + 1) → ℝ) :
    (∑ h' : ForwardHistory (n + 1), f h') =
      ∑ h : ForwardHistory n, ∑ p : Fin n × Fin n, f (h.step p) := by
  rw [Fintype.sum_equiv (ForwardHistory.stepEquiv hn) f (fun x ↦ f (x.1.step x.2)),
    Fintype.sum_prod_type]
  intro h'
  obtain ⟨⟨h, p⟩, rfl⟩ := (ForwardHistory.stepEquiv hn).symm.surjective h'
  simp

/-- One-step tower formula for expectations under `forwardMeasure`: for `2 ≤ n`, the uniform
expectation on `ForwardHistory (n + 1)` equals the uniform expectation on `ForwardHistory n` of the
average over the `n^2` step transitions `h.step p`. -/
theorem integral_forwardMeasure_step {n : ℕ} (hn : 2 ≤ n) (f : ForwardHistory (n + 1) → ℝ) :
    ∫ h', f h' ∂(forwardMeasure ⟨n + 1, by omega⟩) =
      ∫ h, ((∑ p : Fin n × Fin n, f (h.step p)) / ((n : ℝ) ^ 2)) ∂(forwardMeasure ⟨n, hn⟩) := by
  rw [integral_forwardMeasure_eq_sum, integral_forwardMeasure_eq_sum]
  dsimp only
  rw [sum_forwardHistory_step hn, ← Finset.sum_div, div_div]
  have hcard1 : Fintype.card (ForwardHistory (n + 1)) = n.factorial ^ 2 := by
    simpa using ForwardHistory.card_forwardHistory (n + 1) (by omega)
  have hcard0 : Fintype.card (ForwardHistory n) = (n - 1).factorial ^ 2 :=
    ForwardHistory.card_forwardHistory n hn
  have hfac : n.factorial ^ 2 = n ^ 2 * (n - 1).factorial ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    rw [hsub1, Nat.factorial_succ (m + 1), mul_pow]
  congr 1; rw [hcard1, hcard0]; exact_mod_cast hfac

/-! ### 4. Step-Survival and External-Lineage Transition API -/

section StepSurvival

variable {n k : ℕ}

@[simp] theorem isExt_extLineages (h : ForwardHistory n) (m : Fin n) :
    isExt h (h.extLineages m) = true := by simp [isExt]

@[simp, grind =] theorem isExt_eq_true_iff (h : ForwardHistory n) (l : Lineage) :
    isExt h l = true ↔ ∃ m : Fin n, h.extLineages m = l := by simp [isExt]

@[simp, grind =] theorem isExt_eq_false_iff (h : ForwardHistory n) (l : Lineage) :
    isExt h l = false ↔ ∀ m : Fin n, h.extLineages m ≠ l := by simp [isExt]

/-- Every external lineage of `h : ForwardHistory n` originates from an event of rank `< n - 1`. -/
theorem isExt_fst_lt {h : ForwardHistory n} {l : Lineage} (hl : isExt h l = true) :
    l.1 < n - 1 := by
  obtain ⟨m, rfl⟩ := (isExt_eq_true_iff h l).mp hl
  exact h.extLineages_fst_lt m

/-- The unique external-lineage index `m : Fin n` such that `h.extLineages m = l`, given
`isExt h l = true`. -/
noncomputable def extIndexOf (h : ForwardHistory n) (l : Lineage) (hl : isExt h l = true) : Fin n :=
  ((isExt_eq_true_iff h l).mp hl).choose

@[simp] theorem extLineages_extIndexOf (h : ForwardHistory n) (l : Lineage)
    (hl : isExt h l = true) : h.extLineages (extIndexOf h l hl) = l :=
  ((isExt_eq_true_iff h l).mp hl).choose_spec

@[simp] theorem extIndexOf_extLineages (h : ForwardHistory n) (m : Fin n) :
    extIndexOf h (h.extLineages m) (isExt_extLineages h m) = m :=
  h.extLineages_injective (extLineages_extIndexOf h (h.extLineages m) (isExt_extLineages h m))

/-- Characterization of `extIndexOf` via `h.extLineages`. -/
theorem extIndexOf_eq_iff (h : ForwardHistory n) (l : Lineage) (hl : isExt h l = true) (m : Fin n) :
    extIndexOf h l hl = m ↔ h.extLineages m = l :=
  ⟨fun hm ↦ hm ▸ extLineages_extIndexOf h l hl,
   fun hm ↦ h.extLineages_injective (by rw [extLineages_extIndexOf, hm])⟩

/-- An old lineage `l` with `l.1 < k - 1` is external in `h.step (i, j)` if and only if it was
represented by an external-lineage index `m : Fin k` of `h` distinct from both `i` and `j`. -/
theorem isExt_step_old (h : ForwardHistory k) (i j : Fin k) {l : Lineage} (hl : l.1 < k - 1) :
    isExt (h.step (i, j)) l = true ↔
      ∃ m : Fin k, m ≠ i ∧ m ≠ j ∧ h.extLineages m = l := by
  rw [isExt_eq_true_iff]
  have hnot_last : ∀ s : LineageSlot, (k - 1, s) ≠ l := fun s hc ↦ by
    rw [← hc] at hl; exact Nat.lt_irrefl _ hl
  constructor
  · rintro ⟨x, hx⟩
    refine Fin.lastCases ?_ (fun m ↦ ?_) x hx
    · simp only [ForwardHistory.extLineages_step_last]
      split_ifs <;> intro hEq <;> exact (hnot_last _ hEq).elim
    · simp only [ForwardHistory.extLineages_step_castSucc]
      split_ifs with hij hmi hmi' hmj <;> intro hEq
      · exact (hnot_last _ hEq).elim
      · exact ⟨m, hmi, hij ▸ hmi, hEq⟩
      · exact (hnot_last _ hEq).elim
      · exact (hnot_last _ hEq).elim
      · exact ⟨m, hmi', hmj, hEq⟩
  · rintro ⟨m, hmi, hmj, hm⟩
    refine ⟨m.castSucc, ?_⟩
    simp only [ForwardHistory.extLineages_step_castSucc]
    split_ifs <;> exact hm

/-- Boolean transition formula for any old lineage `l` (`l.1 < k - 1`) under `h.step (i, j)`. -/
theorem isExt_step_lt (h : ForwardHistory k) (i j : Fin k) (l : Lineage) (hl : l.1 < k - 1) :
    isExt (h.step (i, j)) l =
      (isExt h l && decide (h.extLineages i ≠ l ∧ h.extLineages j ≠ l)) := by
  apply Bool.eq_iff_iff.mpr
  rw [isExt_step_old h i j hl, Bool.and_eq_true, isExt_eq_true_iff, decide_eq_true_eq]
  exact ⟨fun ⟨m, hmi, hmj, hm⟩ ↦ ⟨⟨m, hm⟩,
      fun hi ↦ hmi (h.extLineages_injective (hm.trans hi.symm)),
      fun hj ↦ hmj (h.extLineages_injective (hm.trans hj.symm))⟩,
    fun ⟨⟨m, hm⟩, hi, hj⟩ ↦ ⟨m,
      fun hEq ↦ hi (hEq ▸ hm), fun hEq ↦ hj (hEq ▸ hm), hm⟩⟩

/-- The `m`-th external lineage of `h` remains external after `h.step (i, j)` if and only if
`m ≠ i` and `m ≠ j`. -/
@[simp] theorem isExt_step_extLineages (h : ForwardHistory k) (i j m : Fin k) :
    isExt (h.step (i, j)) (h.extLineages m) = decide (m ≠ i ∧ m ≠ j) := by
  rw [isExt_step_lt h i j _ (h.extLineages_fst_lt m), isExt_extLineages, Bool.true_and]
  simp [h.extLineages_injective.ne_iff, eq_comm]

/-- A non-external lineage `l` with `l.1 < k - 1` remains non-external after `h.step (i, j)`. -/
theorem isExt_step_of_not_isExt (h : ForwardHistory k) (i j : Fin k) {l : Lineage}
    (hl : l.1 < k - 1) (hnot : isExt h l = false) :
    isExt (h.step (i, j)) l = false := by
  rw [isExt_step_lt h i j l hl, hnot, Bool.false_and]

/-- Exact external-lineage status of every slot `(k - 1, s)` at the newly added event of rank
`k - 1` in `h.step (i, j)`: `.b0` and `.b1` when `i = j`, and `.o0`, `.mid`, `.o1` when
`i ≠ j`. -/
@[simp] theorem isExt_step_last_slot (h : ForwardHistory k) (i j : Fin k) (s : LineageSlot) :
    isExt (h.step (i, j)) (k - 1, s) =
      if i = j then decide (s = .b0 ∨ s = .b1)
      else decide (s = .o0 ∨ s = .mid ∨ s = .o1) := by
  have hne : ∀ m : Fin k, h.extLineages m ≠ (k - 1, s) := fun m hc ↦
    Nat.lt_irrefl _ (hc ▸ h.extLineages_fst_lt m)
  apply Bool.eq_iff_iff.mpr; rw [isExt_eq_true_iff]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, decide_eq_true_eq]
    refine ⟨fun ⟨x, hx⟩ ↦ Fin.lastCases ?_ (fun m ↦ ?_) x hx, ?_⟩
    · simp only [ForwardHistory.extLineages_step_last, ↓reduceIte]; rintro ⟨⟩; simp
    · simp only [ForwardHistory.extLineages_step_castSucc, ↓reduceIte]
      split_ifs
      · rintro ⟨⟩; simp
      · exact fun hc ↦ (hne m hc).elim
    · rintro (rfl | rfl)
      · exact ⟨i.castSucc, by simp⟩
      · exact ⟨Fin.last k, by simp⟩
  · simp only [hij, ↓reduceIte, decide_eq_true_eq]
    refine ⟨fun ⟨x, hx⟩ ↦ Fin.lastCases ?_ (fun m ↦ ?_) x hx, ?_⟩
    · simp only [ForwardHistory.extLineages_step_last, hij, ↓reduceIte]; rintro ⟨⟩; simp
    · simp only [ForwardHistory.extLineages_step_castSucc, hij, ↓reduceIte]
      split_ifs
      · rintro ⟨⟩; simp
      · rintro ⟨⟩; simp
      · exact fun hc ↦ (hne m hc).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨i.castSucc, by simp [hij]⟩
      · exact ⟨Fin.last k, by simp [hij]⟩
      · exact ⟨j.castSucc, by simp [hij, Ne.symm hij]⟩

/-- Boolean transition formula for `restExt` at an old event `e` (`e.val < k - 1`) under
`h.step (i, j)`. -/
theorem restExt_step_lt (h : ForwardHistory k) (i j : Fin k) (e : Fin k) (he : e.val < k - 1)
    (used : List LineageSlot) :
    restExt (h.step (i, j)) e used =
      (restExt h ⟨e.val, he⟩ used &&
        decide (∀ s ∈ (h.events ⟨e.val, he⟩).outSlots, s ∉ used →
          h.extLineages i ≠ (e.val, s) ∧ h.extLineages j ≠ (e.val, s))) := by
  apply Bool.eq_iff_iff.mpr
  rw [restExt_eq_true_iff, Bool.and_eq_true, restExt_eq_true_iff, decide_eq_true_eq,
    ForwardHistory.events_step_lt h i j e he]
  refine ⟨fun hall ↦ ⟨fun s hs hu ↦ ?_, fun s hs hu ↦ ?_⟩, fun ⟨h1, h2⟩ s hs hu ↦ ?_⟩
  · have := hall s hs hu; rw [isExt_step_lt h i j (e.val, s) he, Bool.and_eq_true] at this
    exact this.1
  · have := hall s hs hu
    rw [isExt_step_lt h i j (e.val, s) he, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  · rw [isExt_step_lt h i j (e.val, s) he, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1 s hs hu, h2 s hs hu⟩

/-- One-step transition of `isCherry` at an old event `e` with `e.val < k - 1`. -/
theorem isCherry_step_lt (h : ForwardHistory k) (i j : Fin k) (e : Fin k) (he : e.val < k - 1) :
    isCherry (h.step (i, j)) e =
      (isCherry h ⟨e.val, he⟩ &&
        decide (h.extLineages i ≠ (e.val, .b0) ∧ h.extLineages i ≠ (e.val, .b1) ∧
          h.extLineages j ≠ (e.val, .b0) ∧ h.extLineages j ≠ (e.val, .b1))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [isCherry_eq_true_iff, Bool.and_eq_true, decide_eq_true_eq,
    ForwardHistory.events_step_lt h i j e he,
    isExt_step_lt h i j (e.val, .b0) he, isExt_step_lt h i j (e.val, .b1) he]
  tauto

/-- One-step transition of `isTrident` at an old event `e` with `e.val < k - 1`. -/
theorem isTrident_step_lt (h : ForwardHistory k) (i j : Fin k) (e : Fin k) (he : e.val < k - 1) :
    isTrident (h.step (i, j)) e =
      (isTrident h ⟨e.val, he⟩ &&
        decide (h.extLineages i ≠ (e.val, .o0) ∧ h.extLineages i ≠ (e.val, .mid) ∧
          h.extLineages i ≠ (e.val, .o1) ∧ h.extLineages j ≠ (e.val, .o0) ∧
          h.extLineages j ≠ (e.val, .mid) ∧ h.extLineages j ≠ (e.val, .o1))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [isTrident_eq_true_iff, Bool.and_eq_true, decide_eq_true_eq,
    ForwardHistory.events_step_lt h i j e he,
    isExt_step_lt h i j (e.val, .o0) he, isExt_step_lt h i j (e.val, .mid) he,
    isExt_step_lt h i j (e.val, .o1) he]
  tauto

/-- The newly created event of rank `k - 1` in `h.step (i, j)` is a cherry if and only if
`i = j`. -/
@[simp] theorem isCherry_step_last (h : ForwardHistory k) (i j : Fin k) :
    isCherry (h.step (i, j)) ⟨k - 1, by have := h.two_le; omega⟩ = decide (i = j) := by
  simp only [isCherry, ForwardHistory.events_step_last, isExt_step_last_slot]
  split_ifs with hij <;> simp [hij]

/-- The newly created event of rank `k - 1` in `h.step (i, j)` is a trident if and only if
`i ≠ j`. -/
@[simp] theorem isTrident_step_last (h : ForwardHistory k) (i j : Fin k) :
    isTrident (h.step (i, j)) ⟨k - 1, by have := h.two_le; omega⟩ = decide (i ≠ j) := by
  simp only [isTrident, ForwardHistory.events_step_last, isExt_step_last_slot]
  split_ifs with hij <;> simp [hij]

/-- Splitting a finite sum over `Fin k` (for `1 ≤ k`) into the first `k - 1` indices and the final
index `k - 1`. -/
theorem sum_fin_split_last {M : Type*} [AddCommMonoid M] (hk : 1 ≤ k) (g : Fin k → M) :
    (∑ e : Fin k, g e) = (∑ e : Fin (k - 1), g ⟨e.val, by omega⟩) + g ⟨k - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [Fin.sum_univ_castSucc]; rfl

end StepSurvival

/-! ### 5. Disjointness and Cardinality Bounds -/

section Bounds

variable {n : ℕ}

/-- Every cherry owns two distinct external lineages `(e.val, .b0)` and `(e.val, .b1)`, so
`2 * cherryCount h ≤ n`. -/
theorem two_mul_cherryCount_le (h : ForwardHistory n) : 2 * cherryCount h ≤ n := by
  let S := Finset.univ.filter (fun e : Fin (n - 1) ↦ isCherry h e = true)
  have hcard : cherryCount h = S.card := by simp [cherryCount, S]
  have hc : ∀ x : S, isExt h (x.1.val, .b0) = true ∧ isExt h (x.1.val, .b1) = true :=
    fun x ↦ ((isCherry_eq_true_iff h x.1).mp (Finset.mem_filter.mp x.2).2).2
  let slot : Fin 2 → LineageSlot := fun b ↦ if b.val = 0 then .b0 else .b1
  have hslot : Function.Injective slot := by decide
  let φ : S × Fin 2 → Fin n := fun ⟨x, b⟩ ↦
    if b.val = 0 then extIndexOf h (x.1.val, .b0) (hc x).1
    else extIndexOf h (x.1.val, .b1) (hc x).2
  have hφ : ∀ x b, h.extLineages (φ (x, b)) = (x.1.val, slot b) := fun x b ↦ by
    dsimp only [φ, slot]; split_ifs <;> simp
  have hinj : Function.Injective φ := fun ⟨x1, b1⟩ ⟨x2, b2⟩ hEq ↦ by
    have hL := (hφ x1 b1).symm.trans ((congrArg h.extLineages hEq).trans (hφ x2 b2))
    exact Prod.ext (Subtype.ext (Fin.ext (Prod.mk.inj hL).1)) (hslot (Prod.mk.inj hL).2)
  have hle := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hle; omega

/-- Every trident owns three distinct external lineages `(e.val, .o0)`, `(e.val, .mid)`, and
`(e.val, .o1)`, so `3 * tridentCount h ≤ n`. -/
theorem three_mul_tridentCount_le (h : ForwardHistory n) : 3 * tridentCount h ≤ n := by
  let S := Finset.univ.filter (fun e : Fin (n - 1) ↦ isTrident h e = true)
  have hcard : tridentCount h = S.card := by simp [tridentCount, S]
  have ht : ∀ x : S, isExt h (x.1.val, .o0) = true ∧
      isExt h (x.1.val, .mid) = true ∧ isExt h (x.1.val, .o1) = true :=
    fun x ↦ ((isTrident_eq_true_iff h x.1).mp (Finset.mem_filter.mp x.2).2).2
  let slot : Fin 3 → LineageSlot := fun b ↦
    if b.val = 0 then .o0 else if b.val = 1 then .mid else .o1
  have hslot : Function.Injective slot := by decide
  let φ : S × Fin 3 → Fin n := fun ⟨x, b⟩ ↦
    if b.val = 0 then extIndexOf h (x.1.val, .o0) (ht x).1
    else if b.val = 1 then extIndexOf h (x.1.val, .mid) (ht x).2.1
    else extIndexOf h (x.1.val, .o1) (ht x).2.2
  have hφ : ∀ x b, h.extLineages (φ (x, b)) = (x.1.val, slot b) := fun x b ↦ by
    dsimp only [φ, slot]; split_ifs <;> simp
  have hinj : Function.Injective φ := fun ⟨x1, b1⟩ ⟨x2, b2⟩ hEq ↦ by
    have hL := (hφ x1 b1).symm.trans ((congrArg h.extLineages hEq).trans (hφ x2 b2))
    exact Prod.ext (Subtype.ext (Fin.ext (Prod.mk.inj hL).1)) (hslot (Prod.mk.inj hL).2)
  have hle := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hle; omega

/-- Upper bound `cherryCount h ≤ n`. -/
theorem cherryCount_le (h : ForwardHistory n) : cherryCount h ≤ n := by
  have := two_mul_cherryCount_le h; omega

/-- Upper bound `tridentCount h ≤ n`. -/
theorem tridentCount_le (h : ForwardHistory n) : tridentCount h ≤ n := by
  have := three_mul_tridentCount_le h; omega

private theorem sum_boole_le_two_mul (f : Fin (n - 1) → Bool) :
    (∑ e : Fin (n - 1), if f e then 1 else 0) ≤ 2 * n := by
  calc (∑ e : Fin (n - 1), if f e then 1 else 0)
      ≤ ∑ _ : Fin (n - 1), 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = n - 1 := by simp
    _ ≤ 2 * n := by omega

private theorem sum_two_boole_le_two_mul (f g : Fin (n - 1) → Bool) :
    (∑ e : Fin (n - 1), ((if f e then 1 else 0) + if g e then 1 else 0)) ≤ 2 * n := by
  calc (∑ e : Fin (n - 1), ((if f e then 1 else 0) + if g e then 1 else 0))
      ≤ ∑ _ : Fin (n - 1), 2 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = (n - 1) * 2 := by simp
    _ ≤ 2 * n := by omega

/-- Every height-`2` fringe pattern count on `ForwardHistory n` is bounded above by `2 * n`. -/
theorem patternCount_le_event_bound (p : PatternHeight2) (h : ForwardHistory n) :
    patternCount p h ≤ 2 * n := by
  cases p <;> first | exact sum_boole_le_two_mul _ | exact sum_two_boole_le_two_mul _ _

end Bounds

end Papers.arxiv_2204_07676
