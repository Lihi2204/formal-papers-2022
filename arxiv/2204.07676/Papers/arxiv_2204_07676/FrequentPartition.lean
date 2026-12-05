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

public import Papers.arxiv_2204_07676.Asymptotics
public import Papers.arxiv_2204_07676.Defs
public import Papers.arxiv_2204_07676.MomentLimits
public import Papers.arxiv_2204_07676.TridentCherry

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Frequent Patterns `(c-i)` and `(c-ii)`: Disjoint External-Lineage Partition

Formalizes the disjoint `A`/`B`/`C`/`D` external-lineage block partition (`7 a + 5 b + 3 c + d = n`,
Figure 6(b) and its `(c-ii)` analog), macro-class classification (`MacroClass`), bijective block
embedding (`embedB_bijective`), and one-step `(Δa, Δb, Δc)` decomposition (`deltaABC_eq_sum`) used
by `FrequentStepDelta.lean` and `FrequentTransitions.lean` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_07676.FreqPart.CMode`,
  `Papers.arxiv_2204_07676.FreqPart.MacroClass`,
  `Papers.arxiv_2204_07676.FreqPart.BlockRole`,
  `Papers.arxiv_2204_07676.FreqPart.embedB`,
  `Papers.arxiv_2204_07676.FreqPart.embedB_bijective`,
  `Papers.arxiv_2204_07676.FreqPart.deltaABC`,
  `Papers.arxiv_2204_07676.FreqPart.deltaABC_eq_sum`,
  `Papers.arxiv_2204_07676.FreqPart.seven_overlapC_add_five_nonOverlapC_le`,
  `Papers.arxiv_2204_07676.FreqPart.card_dSet`.
* `Papers.arxiv_2204_07676.seven_overlapC1_add_five_nonOverlapC1_le`,
  `Papers.arxiv_2204_07676.seven_overlapC2_add_five_nonOverlapC2_le`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`): Section 3
Normal Limit Laws, Figure 6, and the disjoint type `A`/`B`/`C`/`D`
lineage partition for `(c-i)` and `(c-ii)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07676

open Asymptotics Filter Finset MeasureTheory PhylogeneticTree ProbabilityTheory
open scoped BigOperators

/-! ### 1. Disjoint External-Lineage Partition and Step-Transition Sums -/

section LineagePartition

variable {n : ℕ}

namespace FreqPart

/-- Mode selecting pattern `(c-i)` (outer parents) or `(c-ii)` (middle parent). -/
inductive CMode : Type
  | c1 | c2
  deriving DecidableEq

/-- Predicate selecting qualifying lineage slots for `(c-i)` vs `(c-ii)`. -/
@[expose] def modeSlot : CMode → LineageSlot → Bool
  | .c1 => LineageSlot.isOuter | .c2 => LineageSlot.isMid

/-- Number of qualifying parent slots on a trident's upper reticulation (`2` for `(c-i)`, `1` for
`(c-ii)`). -/
@[expose] def qualCount : CMode → ℕ
  | .c1 => 2 | .c2 => 1

/-- Indicator for pattern `(c-i)` or `(c-ii)` occurring on side `side` of trident `e`. -/
@[expose] def isPatternCOn (mode : CMode) (h : ForwardHistory n) (e : Fin (n - 1))
    (side : Fin 2) : Bool :=
  match isTrident h e, h.events e with
  | true, .retic (e1a, s1a) (e1b, s1b) =>
    let (e1, s1) := if side = 0 then (e1a, s1a) else (e1b, s1b)
    if he1 : e1 < n - 1 then
      decide (e1a ≠ e1b) && (h.events ⟨e1, he1⟩).isRetic && modeSlot mode s1 &&
        restExt h ⟨e1, he1⟩ [s1]
    else false
  | _, _ => false

/-- Indicator that trident `e` hosts an overlapping pair of `(c-i)`/`(c-ii)` occurrences. -/
@[expose] def isOverlapC (mode : CMode) (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  isPatternCOn mode h e 0 && isPatternCOn mode h e 1

/-- Indicator that trident `e` hosts exactly one (non-overlapping) occurrence. -/
@[expose] def isNonOverlapC (mode : CMode) (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  xor (isPatternCOn mode h e 0) (isPatternCOn mode h e 1)

/-- Number of overlapping `(c-i)`/`(c-ii)` pairs (`Y_n`). -/
@[expose] def countOverlapC (mode : CMode) (h : ForwardHistory n) : ℕ :=
  ∑ e, if isOverlapC mode h e then 1 else 0

/-- Number of non-overlapping `(c-i)`/`(c-ii)` occurrences (`b` block count). -/
@[expose] def countNonOverlapC (mode : CMode) (h : ForwardHistory n) : ℕ :=
  ∑ e, if isNonOverlapC mode h e then 1 else 0

/-- Total number of `(c-i)`/`(c-ii)` occurrences (`X_n`). -/
@[expose] def countC (mode : CMode) (h : ForwardHistory n) : ℕ :=
  ∑ e, ((if isPatternCOn mode h e 0 then 1 else 0) + if isPatternCOn mode h e 1 then 1 else 0)

theorem countOverlapC_c1 (h : ForwardHistory n) : countOverlapC .c1 h = countOverlapC1 h :=
  rfl
theorem countOverlapC_c2 (h : ForwardHistory n) : countOverlapC .c2 h = countOverlapC2 h :=
  rfl
theorem countNonOverlapC_c1 (h : ForwardHistory n) :
    countNonOverlapC .c1 h = countNonOverlapC1 h := rfl
theorem countNonOverlapC_c2 (h : ForwardHistory n) :
    countNonOverlapC .c2 h = countNonOverlapC2 h := rfl
theorem countC_c1 (h : ForwardHistory n) : countC .c1 h = countC1 h := rfl
theorem countC_c2 (h : ForwardHistory n) : countC .c2 h = countC2 h := rfl

theorem countC_eq (mode : CMode) (h : ForwardHistory n) :
    countC mode h = countNonOverlapC mode h + 2 * countOverlapC mode h := by
  cases mode
  · exact countC1_eq h
  · exact countC2_eq h

/-- Remaining two reticulation output slots given one slot and index `0` or `1`. -/
@[expose] def otherReticSlot : LineageSlot → Fin 2 → LineageSlot
  | .o0, 0 => .mid | .o0, 1 => .o1 | .mid, 0 => .o0 | .mid, 1 => .o1
  | .o1, 0 => .o0 | .o1, 1 => .mid | _, 0 => .o0 | _, 1 => .o1

/-- Qualifying reticulation parent slot index (`k < qualCount mode`). -/
@[expose] def qualSlot (mode : CMode) (k : Fin (qualCount mode)) : LineageSlot :=
  match mode with | .c1 => if k.val = 0 then .o0 else .o1 | .c2 => .mid

/-- Non-qualifying reticulation parent slot index (`k < 3 - qualCount mode`). -/
@[expose] def nonQualSlot (mode : CMode) (k : Fin (3 - qualCount mode)) : LineageSlot :=
  match mode with | .c1 => .mid | .c2 => if k.val = 0 then .o0 else .o1

theorem validSlot_isRetic_iff {ev : EventRecord} (hr : ev.isRetic = true)
    {s : LineageSlot} : ev.validSlot s = true ↔ s = .o0 ∨ s = .mid ∨ s = .o1 :=
  ⟨fun hv ↦ by
     cases ev with
     | initBranch | branch _ => simp at hr
     | retic _ _ =>
       cases s with
       | b0 | b1 => exact False.elim (Bool.false_ne_true hv)
       | o0 | mid | o1 => simp,
   fun hs ↦ EventRecord.validSlot_of_isRetic hr hs⟩

private lemma outSlots_of_isRetic {ev : EventRecord} (hr : ev.isRetic = true) :
    ev.outSlots = [.o0, .mid, .o1] := by
  cases ev with | initBranch | branch _ => simp at hr | retic _ _ => rfl

private lemma restExt_retic_singleton {k : ℕ} (h : ForwardHistory k) (e : Fin (k - 1))
    (hr : (h.events e).isRetic = true) {s : LineageSlot} (hs : s = .o0 ∨ s = .mid ∨ s = .o1) :
    restExt h e [s] =
      (isExt h (e.val, otherReticSlot s 0) && isExt h (e.val, otherReticSlot s 1)) := by
  rw [restExt_def, outSlots_of_isRetic hr]
  rcases hs with rfl | rfl | rfl <;> simp [otherReticSlot]

private lemma otherReticSlot_inj {s : LineageSlot} (hs : s = .o0 ∨ s = .mid ∨ s = .o1)
    {k1 k2 : Fin 2} (hEq : otherReticSlot s k1 = otherReticSlot s k2) : k1 = k2 := by
  rcases hs with rfl | rfl | rfl <;> fin_cases k1 <;> fin_cases k2 <;> simp_all [otherReticSlot]

private lemma otherReticSlot_ne_self {s : LineageSlot} (hs : s = .o0 ∨ s = .mid ∨ s = .o1)
    (k : Fin 2) : otherReticSlot s k ≠ s := by
  rcases hs with rfl | rfl | rfl <;> fin_cases k <;> decide

private lemma eq_or_otherReticSlot {s s' : LineageSlot}
    (hs : s = .o0 ∨ s = .mid ∨ s = .o1) (hs' : s' = .o0 ∨ s' = .mid ∨ s' = .o1) :
    s' = s ∨ ∃ k : Fin 2, s' = otherReticSlot s k := by
  rcases hs with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr ⟨0, rfl⟩ | exact Or.inr ⟨1, rfl⟩

private lemma qualSlot_injective (mode : CMode) : Function.Injective (qualSlot mode) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
  cases mode with
  | c1 =>
    have ha' : a < 2 := ha; have hb' : b < 2 := hb
    interval_cases a <;> interval_cases b <;> simp_all [qualSlot]
  | c2 => have ha' : a < 1 := ha; have hb' : b < 1 := hb; congr 1; omega

private lemma nonQualSlot_injective (mode : CMode) : Function.Injective (nonQualSlot mode) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
  cases mode with
  | c1 => have ha' : a < 1 := ha; have hb' : b < 1 := hb; congr 1; omega
  | c2 =>
    have ha' : a < 2 := ha; have hb' : b < 2 := hb
    interval_cases a <;> interval_cases b <;> simp_all [nonQualSlot]

private lemma qualSlot_ne_nonQualSlot (mode : CMode) (k1 : Fin (qualCount mode))
    (k2 : Fin (3 - qualCount mode)) : qualSlot mode k1 ≠ nonQualSlot mode k2 := by
  cases mode <;> dsimp [qualSlot, nonQualSlot] <;> split_ifs <;> decide

private lemma qualSlot_mem_retic (mode : CMode) (k : Fin (qualCount mode)) :
    qualSlot mode k = .o0 ∨ qualSlot mode k = .mid ∨ qualSlot mode k = .o1 := by
  cases mode with | c1 => dsimp [qualSlot]; split_ifs <;> simp | c2 => simp [qualSlot]

private lemma nonQualSlot_mem_retic (mode : CMode) (k : Fin (3 - qualCount mode)) :
    nonQualSlot mode k = .o0 ∨ nonQualSlot mode k = .mid ∨ nonQualSlot mode k = .o1 := by
  cases mode with | c1 => simp [nonQualSlot] | c2 => dsimp [nonQualSlot]; split_ifs <;> simp

private lemma exists_qualSlot_of_modeSlot (mode : CMode) {s : LineageSlot}
    (hs : s = .o0 ∨ s = .mid ∨ s = .o1) (hm : modeSlot mode s = true) :
    ∃ k : Fin (qualCount mode), qualSlot mode k = s := by
  cases mode <;> rcases hs with rfl | rfl | rfl <;>
    first | exact ⟨⟨0, by decide⟩, rfl⟩ | exact ⟨⟨1, by decide⟩, rfl⟩ | simp [modeSlot] at hm

private lemma exists_nonQualSlot_of_modeSlot (mode : CMode) {s : LineageSlot}
    (hs : s = .o0 ∨ s = .mid ∨ s = .o1) (hm : modeSlot mode s = false) :
    ∃ k : Fin (3 - qualCount mode), nonQualSlot mode k = s := by
  cases mode <;> rcases hs with rfl | rfl | rfl <;>
    first | exact ⟨⟨0, by decide⟩, rfl⟩ | exact ⟨⟨1, by decide⟩, rfl⟩ | simp [modeSlot] at hm

private lemma not_isExt_of_mem_parents (h : ForwardHistory n) (e : Fin (n - 1)) {l : Lineage}
    (hl : l ∈ (h.events e).parents) : isExt h l = false := by
  cases h0 : isExt h l; · rfl
  obtain ⟨_, _, huniq⟩ := h.lineage_unique_consumer
    ⟨l.1, Nat.lt_trans (h.event_parent_lt e hl) e.isLt⟩ l.2 (h.event_parent_validSlot e hl)
  have hcL : h.consumes l ⟨.leaf (extIndexOf h l h0), rfl⟩ := extLineages_extIndexOf h l h0
  cases hev : h.events e with
  | initBranch => rw [hev] at hl; cases hl
  | branch _ =>
    rw [hev] at hl; obtain rfl := List.mem_singleton.mp hl
    cases congrArg Subtype.val ((huniq _ hcL).trans (huniq ⟨.branchNode e, by
      change (h.events e).isBranch = true; rw [hev]; rfl⟩ hev).symm)
  | retic p1 p2 =>
    rw [hev] at hl; have hr : (h.events e).isRetic = true := by rw [hev]; rfl
    rcases List.mem_pair.mp hl with rfl | rfl <;>
      [have hv := huniq ⟨.reticLeft e, hr⟩ ⟨p2, hev⟩;
       have hv := huniq ⟨.reticRight e, hr⟩ ⟨p1, hev⟩] <;>
      cases congrArg Subtype.val ((huniq _ hcL).trans hv.symm)

private lemma isPatternCOn_retic {k : ℕ} (mode : CMode) (h : ForwardHistory k) (e : Fin (k - 1))
    {p0 p1 : Lineage} (hev : h.events e = .retic p0 p1) (side : Fin 2) :
    isPatternCOn mode h e side =
      let p := if side = 0 then p0 else p1
      if hp : p.1 < k - 1 then
        isTrident h e && decide (p0.1 ≠ p1.1) &&
          (h.events ⟨p.1, hp⟩).isRetic && modeSlot mode p.2 && restExt h ⟨p.1, hp⟩ [p.2]
      else false := by
  rcases p0 with ⟨_, _⟩; rcases p1 with ⟨_, _⟩
  rw [isPatternCOn, hev]; cases isTrident h e <;> fin_cases side <;> simp

theorem isPatternCOn_imp_isTrident {mode : CMode} {h : ForwardHistory n}
    {e : Fin (n - 1)} {side : Fin 2} (hb : isPatternCOn mode h e side = true) :
    isTrident h e = true := by
  rw [isPatternCOn] at hb; cases htr : isTrident h e <;> simp_all

/-- Parent lineage feeding side `side` of reticulation event `e`. -/
@[expose] def cPar (h : ForwardHistory n) (e : Fin (n - 1)) (side : Fin 2) : Lineage :=
  match h.events e with | .retic p0 p1 => if side = 0 then p0 else p1 | _ => (0, .o0)

/-- The `k`-th external upper reticulation child lineage above `cPar h e side`. -/
@[expose] def cUp (h : ForwardHistory n) (e : Fin (n - 1)) (side : Fin 2) (k : Fin 2) : Lineage :=
  let p := cPar h e side; (p.1, otherReticSlot p.2 k)

theorem isPatternCOn_spec {mode : CMode} {h : ForwardHistory n} {e : Fin (n - 1)}
    {side : Fin 2} (hb : isPatternCOn mode h e side = true) :
    isTrident h e = true ∧ (∀ k : Fin 2, isExt h (cUp h e side k) = true) ∧
      (∀ et : Fin (n - 1), isTrident h et = true → ∀ k : Fin 2, (cUp h e side k).1 ≠ et.val) ∧
      ((cPar h e side).2 = .o0 ∨ (cPar h e side).2 = .mid ∨ (cPar h e side).2 = .o1) ∧
      ∃ q : Lineage, h.events e =
        (if side = 0 then .retic (cPar h e side) q else .retic q (cPar h e side)) := by
  cases hev : h.events e with
  | initBranch | branch _ =>
    rw [isPatternCOn, hev] at hb; cases htr : isTrident h e <;> simp_all
  | retic p0 p1 =>
    rw [isPatternCOn_retic mode h e hev side] at hb
    have hpar : cPar h e side = if side = 0 then p0 else p1 := by simp [cPar, hev]
    have hmem : cPar h e side ∈ (h.events e).parents := by
      rw [hev, hpar]; fin_cases side <;> [exact .head _; exact .tail _ (.head _)]
    have hp : (cPar h e side).1 < n - 1 := Nat.lt_trans (h.event_parent_lt e hmem) e.isLt
    rw [← hpar, dite_eq_left_of_eq_true (eq_true hp)] at hb
    simp only [Bool.and_eq_true, and_assoc] at hb
    have hslot := (validSlot_isRetic_iff hb.2.2.1).mp (h.event_parent_validSlot e hmem)
    rw [restExt_retic_singleton h ⟨(cPar h e side).1, hp⟩ hb.2.2.1 hslot, Bool.and_eq_true] at hb
    have hnot := not_isExt_of_mem_parents h e hmem
    refine ⟨hb.1, fun k ↦ by fin_cases k <;> [exact hb.2.2.2.2.1; exact hb.2.2.2.2.2],
      fun et het k hEq ↦ ?_, hslot, if side = 0 then p1 else p0, by
        fin_cases side <;> simp [cPar, hev]⟩
    have htr := (isTrident_eq_true_iff h et).mp het
    have heq' : (cPar h e side).1 = et.val := hEq
    rcases hslot with hs | hs | hs <;>
      [have hp0 : cPar h e side = (et.val, .o0) := Prod.ext heq' hs;
       have hp0 : cPar h e side = (et.val, .mid) := Prod.ext heq' hs;
       have hp0 : cPar h e side = (et.val, .o1) := Prod.ext heq' hs] <;> simp_all

theorem cUp_inj {mode : CMode} {h : ForwardHistory n} {e e' : Fin (n - 1)}
    {side side' k k' : Fin 2} (hb : isPatternCOn mode h e side = true)
    (hb' : isPatternCOn mode h e' side' = true) (hEq : cUp h e side k = cUp h e' side' k') :
    e = e' ∧ side = side' ∧ k = k' := by
  obtain ⟨_, hex, _, hs, _, hev⟩ := isPatternCOn_spec hb
  obtain ⟨_, _, _, hs', _, hev'⟩ := isPatternCOn_spec hb'
  rw [cUp, cUp, Prod.mk.injEq] at hEq
  have hm : cPar h e side ∈ (h.events e).parents := by
    rw [hev]; fin_cases side <;> [exact .head _; exact .tail _ (.head _)]
  have hm' : cPar h e' side' ∈ (h.events e').parents := by
    rw [hev']; fin_cases side' <;> [exact .head _; exact .tail _ (.head _)]
  have hs_eq : (cPar h e side).2 = (cPar h e' side').2 := by
    rcases eq_or_otherReticSlot hs hs' with h1 | ⟨k0, h1⟩
    · exact h1.symm
    · have hex0 := hex k0; have hnot := not_isExt_of_mem_parents h e' hm'
      have hprod : cUp h e side k0 = cPar h e' side' := Prod.ext hEq.1 h1.symm
      rw [hprod, hnot] at hex0; cases hex0
  have hk_eq : k = k' := otherReticSlot_inj hs (hEq.2.trans (by rw [← hs_eq]))
  have hp_eq : cPar h e side = cPar h e' side' := Prod.ext hEq.1 hs_eq
  obtain ⟨_, _, huniq⟩ := h.lineage_unique_consumer
    ⟨(cPar h e side).1, Nat.lt_trans (h.event_parent_lt e hm) e.isLt⟩ (cPar h e side).2
    (h.event_parent_validSlot e hm)
  have hcons (m : Fin (n - 1)) (sd : Fin 2) {p b : Lineage}
      (hm_ev : h.events m = if sd = 0 then .retic p b else .retic b p) :
      ∃ v : ForwardHistory.ForwardVertex h,
        v.1 = (if sd = 0 then .reticLeft m else .reticRight m) ∧ h.consumes p v := by
    fin_cases sd <;> exact ⟨⟨_, by change (h.events m).isRetic = true; rw [hm_ev]; rfl⟩,
      rfl, ⟨b, hm_ev⟩⟩
  obtain ⟨v1, hv1, hc1⟩ := hcons e side hev; obtain ⟨v2, hv2, hc2⟩ := hcons e' side' hev'
  have hv := hv1.symm.trans ((congrArg Subtype.val ((huniq _ hc1).trans
    (huniq _ (by simpa only [hp_eq] using hc2)).symm)).trans hv2)
  fin_cases side <;> fin_cases side' <;>
    first | (cases hv; exact ⟨rfl, rfl, hk_eq⟩) | exact absurd hv (by simp)

/-- Active side (`0` or `1`) of a non-overlapping trident `e`. -/
@[expose] def nonOvSide (mode : CMode) (h : ForwardHistory n) (e : Fin (n - 1)) : Fin 2 :=
  if isPatternCOn mode h e 0 then 0 else 1

theorem isPatternCOn_nonOvSide {mode : CMode} {h : ForwardHistory n} {e : Fin (n - 1)}
    (hb : isNonOverlapC mode h e = true) (side : Fin 2) :
    isPatternCOn mode h e side = decide (side = nonOvSide mode h e) := by
  rw [isNonOverlapC] at hb; dsimp only [nonOvSide]
  by_cases h0 : isPatternCOn mode h e 0 = true <;>
    by_cases h1 : isPatternCOn mode h e 1 = true <;> fin_cases side <;> simp_all

/-- Set of tridents hosting overlapping pairs of occurrences (type `A` blocks). -/
abbrev aSet (mode : CMode) (h : ForwardHistory n) :=
  Finset.univ.filter fun e : Fin (n - 1) ↦ isOverlapC mode h e = true
/-- Set of tridents hosting a single non-overlapping occurrence (type `B` blocks). -/
abbrev bSet (mode : CMode) (h : ForwardHistory n) :=
  Finset.univ.filter fun e : Fin (n - 1) ↦ isNonOverlapC mode h e = true
/-- Set of remaining tridents hosting zero occurrences (type `C` blocks). -/
abbrev cSet (mode : CMode) (h : ForwardHistory n) :=
  Finset.univ.filter fun e : Fin (n - 1) ↦
    (isTrident h e && !isPatternCOn mode h e 0 && !isPatternCOn mode h e 1) = true

/-- Number of type-`C` tridents (`#(cSet mode h)`). -/
@[expose] def cCount (mode : CMode) (h : ForwardHistory n) : ℕ := #(cSet mode h)

theorem card_aSet (mode : CMode) (h : ForwardHistory n) :
    #(aSet mode h) = countOverlapC mode h := by simp [countOverlapC]
theorem card_bSet (mode : CMode) (h : ForwardHistory n) :
    #(bSet mode h) = countNonOverlapC mode h := by simp [countNonOverlapC]
theorem card_cSet (mode : CMode) (h : ForwardHistory n) :
    #(cSet mode h) = cCount mode h := rfl

theorem isPatternCOn_aSet {mode : CMode} {h : ForwardHistory n} (x : aSet mode h)
    (s : Fin 2) : isPatternCOn mode h x.1 s = true := by
  have hx := (Finset.mem_filter.mp x.2).2; rw [isOverlapC, Bool.and_eq_true] at hx
  fin_cases s <;> [exact hx.1; exact hx.2]

theorem isPatternCOn_bSet {mode : CMode} {h : ForwardHistory n} (y : bSet mode h) :
    isPatternCOn mode h y.1 (nonOvSide mode h y.1) = true := by
  simpa using isPatternCOn_nonOvSide (Finset.mem_filter.mp y.2).2 (nonOvSide mode h y.1)

theorem isTrident_cSet {mode : CMode} {h : ForwardHistory n} (z : cSet mode h) :
    isTrident h z.1 = true := by
  have hz := (Finset.mem_filter.mp z.2).2; simp only [Bool.and_eq_true] at hz; exact hz.1.1

theorem disj_ab {mode : CMode} {h : ForwardHistory n} (x : aSet mode h) (y : bSet mode h) :
    x.1 ≠ y.1 := fun hc ↦ by
  have hA := (Finset.mem_filter.mp x.2).2
  have hB : isNonOverlapC mode h x.1 = true := hc ▸ (Finset.mem_filter.mp y.2).2
  rw [isOverlapC] at hA; rw [isNonOverlapC] at hB
  cases h0 : isPatternCOn mode h x.1 0 <;> cases h1 : isPatternCOn mode h x.1 1 <;> simp_all

private lemma countOverlapC_add_nonOverlapC_add_cCount (mode : CMode) (h : ForwardHistory n) :
    countOverlapC mode h + countNonOverlapC mode h + cCount mode h = tridentCount h := by
  have hdisj_ab : Disjoint (aSet mode h) (bSet mode h) :=
    Finset.disjoint_left.mpr fun _ hA hB ↦ disj_ab ⟨_, hA⟩ ⟨_, hB⟩ rfl
  have hdisj_c : Disjoint (aSet mode h ∪ bSet mode h) (cSet mode h) := by
    rw [Finset.disjoint_left]; intro e hab hc
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, isOverlapC,
      isNonOverlapC, Bool.and_eq_true, Bool.not_eq_true'] at hab hc
    rcases hab with ⟨h0, _⟩ | hxor
    · rw [h0] at hc; cases hc.1.2
    · cases p0 : isPatternCOn mode h e 0 <;> cases p1 : isPatternCOn mode h e 1 <;> simp_all
  have hunion : (aSet mode h ∪ bSet mode h) ∪ cSet mode h =
      Finset.univ.filter (fun e : Fin (n - 1) ↦ isTrident h e = true) := by
    ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, isOverlapC,
      isNonOverlapC, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, fun ht ↦ ?_⟩
    · rintro ((⟨h0, _⟩ | hxor) | ⟨⟨ht, _⟩, _⟩)
      · exact isPatternCOn_imp_isTrident h0
      · cases p0 : isPatternCOn mode h e 0 <;> cases p1 : isPatternCOn mode h e 1
        · simp [p0, p1] at hxor
        · exact isPatternCOn_imp_isTrident p1
        · exact isPatternCOn_imp_isTrident p0
        · simp [p0, p1] at hxor
      · exact ht
    · cases p0 : isPatternCOn mode h e 0 <;> cases p1 : isPatternCOn mode h e 1 <;> simp [ht]
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj_c, Finset.card_union_of_disjoint hdisj_ab,
    card_aSet, card_bSet, card_cSet, Finset.card_filter, ← tridentCount_def] at hcard
  exact hcard

theorem cCount_eq (mode : CMode) (h : ForwardHistory n) :
    cCount mode h = tridentCount h - countOverlapC mode h - countNonOverlapC mode h := by
  have := countOverlapC_add_nonOverlapC_add_cCount mode h; omega

/-- Index of one of the `3` external slots of a trident block, split into qualifying vs other. -/
abbrev TridSlot (mode : CMode) : Type :=
  Fin (qualCount mode) ⊕ Fin (3 - qualCount mode)

/-- Map a `TridSlot mode` to its concrete `LineageSlot` (`o0`, `mid`, or `o1`). -/
@[expose] def tridSlot (mode : CMode) : TridSlot mode → LineageSlot
  | .inl k => qualSlot mode k | .inr k => nonQualSlot mode k

private lemma tridSlot_injective (mode : CMode) : Function.Injective (tridSlot mode) := by
  intro t1 t2 hEq
  rcases t1 with k1 | k1 <;> rcases t2 with k2 | k2 <;> simp only [tridSlot] at hEq
  · exact congrArg Sum.inl (qualSlot_injective mode hEq)
  · exact (qualSlot_ne_nonQualSlot mode k1 k2 hEq).elim
  · exact (qualSlot_ne_nonQualSlot mode k2 k1 hEq.symm).elim
  · exact congrArg Sum.inr (nonQualSlot_injective mode hEq)

theorem tridSlot_mem_retic (mode : CMode) (t : TridSlot mode) :
    tridSlot mode t = .o0 ∨ tridSlot mode t = .mid ∨ tridSlot mode t = .o1 := by
  rcases t with k | k
  · exact qualSlot_mem_retic mode k
  · exact nonQualSlot_mem_retic mode k

private lemma exists_tridSlot_of_retic (mode : CMode) {s : LineageSlot}
    (hs : s = .o0 ∨ s = .mid ∨ s = .o1) : ∃ t : TridSlot mode, tridSlot mode t = s := by
  cases hm : modeSlot mode s with
  | true => obtain ⟨k, rfl⟩ := exists_qualSlot_of_modeSlot mode hs hm; exact ⟨.inl k, rfl⟩
  | false => obtain ⟨k, rfl⟩ := exists_nonQualSlot_of_modeSlot mode hs hm; exact ⟨.inr k, rfl⟩

/-- `7` external lineage slots belonging to a type-`A` (overlapping) block. -/
abbrev ASlot (mode : CMode) : Type := Fin 2 ⊕ Fin 2 ⊕ TridSlot mode
/-- `5` external lineage slots belonging to a type-`B` (non-overlapping) block. -/
abbrev BSlot (mode : CMode) : Type := Fin 2 ⊕ TridSlot mode
/-- `3` external lineage slots belonging to a type-`C` (bare trident) block. -/
abbrev CSlot (mode : CMode) : Type := TridSlot mode

/-- Disjoint union of all external-lineage roles owned by blocks of types `A`, `B`, and `C`. -/
abbrev SRole (mode : CMode) (h : ForwardHistory n) : Type :=
  (aSet mode h × ASlot mode) ⊕ (bSet mode h × BSlot mode) ⊕ (cSet mode h × CSlot mode)

theorem card_sRole (mode : CMode) (h : ForwardHistory n) :
    Fintype.card (SRole mode h) =
      7 * countOverlapC mode h + 5 * countNonOverlapC mode h + 3 * cCount mode h := by
  have hq : qualCount mode + (3 - qualCount mode) = 3 := by cases mode <;> decide
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    card_aSet, card_bSet, card_cSet]
  have h1 : countOverlapC mode h * (2 + (2 + (qualCount mode + (3 - qualCount mode)))) =
      7 * countOverlapC mode h := by rw [hq]; omega
  have h2 : countNonOverlapC mode h * (2 + (qualCount mode + (3 - qualCount mode))) =
      5 * countNonOverlapC mode h := by rw [hq]; omega
  have h3 : cCount mode h * (qualCount mode + (3 - qualCount mode)) =
      3 * cCount mode h := by rw [hq]; omega
  omega

/-- Concrete external `Lineage` assigned to each `SRole mode h`. -/
@[expose] def sLineage (mode : CMode) (h : ForwardHistory n) : SRole mode h → Lineage
  | .inl (x, .inl k) => cUp h x.1 0 k
  | .inl (x, .inr (.inl k)) => cUp h x.1 1 k
  | .inl (x, .inr (.inr t)) => (x.1.val, tridSlot mode t)
  | .inr (.inl (y, .inl k)) => cUp h y.1 (nonOvSide mode h y.1) k
  | .inr (.inl (y, .inr t)) => (y.1.val, tridSlot mode t)
  | .inr (.inr (z, t)) => (z.1.val, tridSlot mode t)

theorem isExt_sLineage (mode : CMode) (h : ForwardHistory n) (r : SRole mode h) :
    isExt h (sLineage mode h r) = true := by
  rcases r with ⟨x, k | k | t⟩ | ⟨y, k | t⟩ | ⟨z, t⟩
  · exact (isPatternCOn_spec (isPatternCOn_aSet x 0)).2.1 k
  · exact (isPatternCOn_spec (isPatternCOn_aSet x 1)).2.1 k
  · have ht := (isTrident_eq_true_iff h x.1).mp (isPatternCOn_spec (isPatternCOn_aSet x 0)).1
    rcases tridSlot_mem_retic mode t with hs | hs | hs <;> simp [sLineage, hs, ht]
  · exact (isPatternCOn_spec (isPatternCOn_bSet y)).2.1 k
  · have ht := (isTrident_eq_true_iff h y.1).mp (isPatternCOn_spec (isPatternCOn_bSet y)).1
    rcases tridSlot_mem_retic mode t with hs | hs | hs <;> simp [sLineage, hs, ht]
  · have ht := (isTrident_eq_true_iff h z.1).mp (isTrident_cSet z)
    rcases tridSlot_mem_retic mode t with hs | hs | hs <;> simp [sLineage, hs, ht]

private def upperInfo {mode : CMode} {h : ForwardHistory n} :
    SRole mode h → Option (Fin (n - 1) × Fin 2 × Fin 2)
  | .inl (x, .inl k) => some (x.1, 0, k)
  | .inl (x, .inr (.inl k)) => some (x.1, 1, k)
  | .inr (.inl (y, .inl k)) => some (y.1, nonOvSide mode h y.1, k)
  | _ => none

private def tridInfo {mode : CMode} {h : ForwardHistory n} :
    SRole mode h → Option (Fin (n - 1) × TridSlot mode)
  | .inl (x, .inr (.inr t)) => some (x.1, t)
  | .inr (.inl (y, .inr t)) => some (y.1, t)
  | .inr (.inr (z, t)) => some (z.1, t)
  | _ => none

private lemma upperInfo_spec {mode : CMode} {h : ForwardHistory n} {r : SRole mode h}
    {e : Fin (n - 1)} {sd k : Fin 2} (hu : upperInfo r = some (e, sd, k)) :
    isPatternCOn mode h e sd = true ∧ sLineage mode h r = cUp h e sd k := by
  rcases r with ⟨x, k0 | k0 | _⟩ | ⟨y, k0 | _⟩ | ⟨_, _⟩ <;>
    simp only [upperInfo, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hu <;>
    obtain ⟨rfl, rfl, rfl⟩ := hu
  · exact ⟨isPatternCOn_aSet x 0, rfl⟩
  · exact ⟨isPatternCOn_aSet x 1, rfl⟩
  · exact ⟨isPatternCOn_bSet y, rfl⟩

private lemma tridInfo_spec {mode : CMode} {h : ForwardHistory n} {r : SRole mode h}
    {e : Fin (n - 1)} {t : TridSlot mode} (ht : tridInfo r = some (e, t)) :
    isTrident h e = true ∧ sLineage mode h r = (e.val, tridSlot mode t) := by
  rcases r with ⟨x, _ | _ | t0⟩ | ⟨y, _ | t0⟩ | ⟨z, t0⟩ <;>
    simp only [tridInfo, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ht <;>
    obtain ⟨rfl, rfl⟩ := ht
  · exact ⟨(isPatternCOn_spec (isPatternCOn_aSet x 0)).1, rfl⟩
  · exact ⟨(isPatternCOn_spec (isPatternCOn_bSet y)).1, rfl⟩
  · exact ⟨isTrident_cSet z, rfl⟩

private lemma upperInfo_eq_inj {mode : CMode} {h : ForwardHistory n} {r1 r2 : SRole mode h}
    {e : Fin (n - 1)} {sd k : Fin 2} (h1 : upperInfo r1 = some (e, sd, k))
    (h2 : upperInfo r2 = some (e, sd, k)) : r1 = r2 := by
  rcases r1 with ⟨x1, k1 | k1 | _⟩ | ⟨y1, k1 | _⟩ | ⟨_, _⟩ <;>
    rcases r2 with ⟨x2, k2 | k2 | _⟩ | ⟨y2, k2 | _⟩ | ⟨_, _⟩ <;>
    simp only [upperInfo, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h1 h2
  · obtain ⟨rfl, _, rfl⟩ := h1; obtain ⟨hx, _, rfl⟩ := h2; obtain rfl := Subtype.ext hx; rfl
  · obtain ⟨_, h0, _⟩ := h1; obtain ⟨_, h1', _⟩ := h2; cases h0.trans h1'.symm
  · obtain ⟨rfl, _, _⟩ := h1; obtain ⟨hy, _, _⟩ := h2; exact (disj_ab x1 y2 hy.symm).elim
  · obtain ⟨_, h0, _⟩ := h1; obtain ⟨_, h1', _⟩ := h2; cases h0.trans h1'.symm
  · obtain ⟨rfl, _, rfl⟩ := h1; obtain ⟨hx, _, rfl⟩ := h2; obtain rfl := Subtype.ext hx; rfl
  · obtain ⟨rfl, _, _⟩ := h1; obtain ⟨hy, _, _⟩ := h2; exact (disj_ab x1 y2 hy.symm).elim
  · obtain ⟨rfl, _, _⟩ := h1; obtain ⟨hx, _, _⟩ := h2; exact (disj_ab x2 y1 hx).elim
  · obtain ⟨rfl, _, _⟩ := h1; obtain ⟨hx, _, _⟩ := h2; exact (disj_ab x2 y1 hx).elim
  · obtain ⟨rfl, _, rfl⟩ := h1; obtain ⟨hy, _, rfl⟩ := h2; obtain rfl := Subtype.ext hy; rfl

theorem disj_ac {mode : CMode} {h : ForwardHistory n} {x : aSet mode h} {z : cSet mode h}
    (hEq : x.1 = z.1) : False := by
  have hz := (Finset.mem_filter.mp z.2).2; rw [← hEq, isPatternCOn_aSet x 0] at hz; simp at hz

theorem disj_bc {mode : CMode} {h : ForwardHistory n} {y : bSet mode h} {z : cSet mode h}
    (hEq : y.1 = z.1) : False := by
  have hz := (Finset.mem_filter.mp z.2).2; rw [← hEq] at hz
  have hy := isPatternCOn_bSet y
  have h01 : nonOvSide mode h y.1 = 0 ∨ nonOvSide mode h y.1 = 1 := by
    generalize nonOvSide mode h y.1 = sd; fin_cases sd <;> simp
  rcases h01 with hns | hns <;> rw [hns] at hy <;> simp [hy] at hz

private lemma tridInfo_eq_inj {mode : CMode} {h : ForwardHistory n} {r1 r2 : SRole mode h}
    {e : Fin (n - 1)} {t : TridSlot mode} (h1 : tridInfo r1 = some (e, t))
    (h2 : tridInfo r2 = some (e, t)) : r1 = r2 := by
  rcases r1 with ⟨x1, _ | _ | t1⟩ | ⟨y1, _ | t1⟩ | ⟨z1, t1⟩ <;>
    rcases r2 with ⟨x2, _ | _ | t2⟩ | ⟨y2, _ | t2⟩ | ⟨z2, t2⟩ <;>
    simp only [tridInfo, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h1 h2
  · obtain ⟨rfl, rfl⟩ := h1; obtain ⟨hx, rfl⟩ := h2; obtain rfl := Subtype.ext hx; rfl
  · obtain ⟨rfl, _⟩ := h1; obtain ⟨hy, _⟩ := h2; exact (disj_ab x1 y2 hy.symm).elim
  · obtain ⟨rfl, _⟩ := h1; obtain ⟨hz, _⟩ := h2; exact (disj_ac hz.symm).elim
  · obtain ⟨rfl, _⟩ := h1; obtain ⟨hx, _⟩ := h2; exact (disj_ab x2 y1 hx).elim
  · obtain ⟨rfl, rfl⟩ := h1; obtain ⟨hy, rfl⟩ := h2; obtain rfl := Subtype.ext hy; rfl
  · obtain ⟨rfl, _⟩ := h1; obtain ⟨hz, _⟩ := h2; exact (disj_bc hz.symm).elim
  · obtain ⟨rfl, _⟩ := h1; obtain ⟨hx, _⟩ := h2; exact (disj_ac hx).elim
  · obtain ⟨rfl, _⟩ := h1; obtain ⟨hy, _⟩ := h2; exact (disj_bc hy).elim
  · obtain ⟨rfl, rfl⟩ := h1; obtain ⟨hz, rfl⟩ := h2; obtain rfl := Subtype.ext hz; rfl

theorem sLineage_injective (mode : CMode) (h : ForwardHistory n) :
    Function.Injective (sLineage mode h) := by
  intro r1 r2 hEq
  cases hu1 : upperInfo r1 with
  | some p1 =>
    rcases p1 with ⟨e1, sd1, k1⟩; obtain ⟨hp1, hl1⟩ := upperInfo_spec hu1
    cases hu2 : upperInfo r2 with
    | some p2 =>
      rcases p2 with ⟨e2, sd2, k2⟩; obtain ⟨hp2, hl2⟩ := upperInfo_spec hu2
      obtain ⟨rfl, rfl, rfl⟩ := cUp_inj hp1 hp2 (hl1.symm.trans (hEq.trans hl2))
      exact upperInfo_eq_inj hu1 hu2
    | none =>
      have ht2 : ∃ q, tridInfo r2 = some q := by
        rcases r2 with ⟨_, _ | _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ <;> simp [upperInfo, tridInfo] at hu2 ⊢
      obtain ⟨⟨e2, t2⟩, ht2⟩ := ht2; obtain ⟨hp2, hl2⟩ := tridInfo_spec ht2
      exact ((isPatternCOn_spec hp1).2.2.1 e2 hp2 k1
        (congrArg Prod.fst (hl1.symm.trans (hEq.trans hl2)))).elim
  | none =>
    have ht1 : ∃ q, tridInfo r1 = some q := by
      rcases r1 with ⟨_, _ | _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ <;> simp [upperInfo, tridInfo] at hu1 ⊢
    obtain ⟨⟨e1, t1⟩, ht1⟩ := ht1; obtain ⟨hp1, hl1⟩ := tridInfo_spec ht1
    cases hu2 : upperInfo r2 with
    | some p2 =>
      rcases p2 with ⟨e2, sd2, k2⟩; obtain ⟨hp2, hl2⟩ := upperInfo_spec hu2
      exact ((isPatternCOn_spec hp2).2.2.1 e1 hp1 k2
        (congrArg Prod.fst (hl2.symm.trans (hEq.symm.trans hl1)))).elim
    | none =>
      have ht2 : ∃ q, tridInfo r2 = some q := by
        rcases r2 with ⟨_, _ | _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ <;> simp [upperInfo, tridInfo] at hu2 ⊢
      obtain ⟨⟨e2, t2⟩, ht2⟩ := ht2; obtain ⟨hp2, hl2⟩ := tridInfo_spec ht2
      obtain ⟨hfeq, hseq⟩ := Prod.mk.inj (hl1.symm.trans (hEq.trans hl2))
      obtain rfl := Fin.ext hfeq; obtain rfl := tridSlot_injective mode hseq
      exact tridInfo_eq_inj ht1 ht2

/-- Bijective-onto-image embedding of `SRole mode h` into external leaf indices `Fin n`. -/
@[expose] noncomputable def embedS (mode : CMode) (h : ForwardHistory n) (r : SRole mode h) :
    Fin n :=
  extIndexOf h (sLineage mode h r) (isExt_sLineage mode h r)

theorem embedS_injective (mode : CMode) (h : ForwardHistory n) :
    Function.Injective (embedS mode h) :=
  fun _ _ hEq ↦ sLineage_injective mode h <| (extLineages_extIndexOf h _ _).symm.trans
    ((congrArg h.extLineages hEq).trans (extLineages_extIndexOf h _ _))

theorem seven_overlapC_add_five_nonOverlapC_le (mode : CMode) (h : ForwardHistory n) :
    7 * countOverlapC mode h + 5 * countNonOverlapC mode h +
      3 * (tridentCount h - countOverlapC mode h - countNonOverlapC mode h) ≤ n := by
  have hle := Fintype.card_le_of_injective (embedS mode h) (embedS_injective mode h)
  have hc := cCount_eq mode h; rw [card_sRole, Fintype.card_fin] at hle; omega

end FreqPart

open FreqPart

/-- Disjoint external-lineage ownership bound for pattern `(c-i)`: `countOverlapC1 h`,
`countNonOverlapC1 h`, and remaining tridents own `7`, `5`, and `3` disjoint lineages. -/
theorem seven_overlapC1_add_five_nonOverlapC1_le (h : ForwardHistory n) :
    7 * countOverlapC1 h + 5 * countNonOverlapC1 h +
      3 * (tridentCount h - countOverlapC1 h - countNonOverlapC1 h) ≤ n :=
  seven_overlapC_add_five_nonOverlapC_le .c1 h

/-- Disjoint external-lineage ownership bound for pattern `(c-ii)`: `countOverlapC2 h`,
`countNonOverlapC2 h`, and remaining tridents own `7`, `5`, and `3` disjoint lineages. -/
theorem seven_overlapC2_add_five_nonOverlapC2_le (h : ForwardHistory n) :
    7 * countOverlapC2 h + 5 * countNonOverlapC2 h +
      3 * (tridentCount h - countOverlapC2 h - countNonOverlapC2 h) ≤ n :=
  seven_overlapC_add_five_nonOverlapC_le .c2 h

namespace FreqPart

theorem isPatternCOn_step_lt (mode : CMode) (h : ForwardHistory n) (i j : Fin n)
    (e : Fin (n - 1)) (side : Fin 2) :
    isPatternCOn mode (h.step (i, j)) ⟨e.val, by have := h.two_le; omega⟩ side =
      (isPatternCOn mode h e side &&
        decide (h.extLineages i ≠ (e.val, .o0) ∧ h.extLineages i ≠ (e.val, .mid) ∧
          h.extLineages i ≠ (e.val, .o1) ∧ h.extLineages j ≠ (e.val, .o0) ∧
          h.extLineages j ≠ (e.val, .mid) ∧ h.extLineages j ≠ (e.val, .o1) ∧
          h.extLineages i ≠ cUp h e side 0 ∧ h.extLineages i ≠ cUp h e side 1 ∧
          h.extLineages j ≠ cUp h e side 0 ∧ h.extLineages j ≠ cUp h e side 1)) := by
  have hn2 := h.two_le; let e' : Fin (n + 1 - 1) := ⟨e.val, by omega⟩
  have hev_e : (h.step (i, j)).events e' = h.events e :=
    ForwardHistory.events_step_lt h i j e' e.isLt
  cases hpat : isPatternCOn mode h e side with
  | false =>
    rw [Bool.false_and]; by_contra hne
    have h1 : isPatternCOn mode (h.step (i, j)) e' side = true := by
      cases hval : isPatternCOn mode (h.step (i, j)) e' side
      · exact absurd hne (by simpa [e'] using hval)
      · rfl
    cases htr' : isTrident (h.step (i, j)) e' with
    | false => rw [isPatternCOn, htr'] at h1; simp at h1
    | true =>
      have htr : isTrident h e = true := by
        rw [isTrident_step_lt h i j e' e.isLt, Bool.and_eq_true] at htr'; exact htr'.1
      cases hev : h.events e with
      | initBranch | branch _ =>
        rw [isPatternCOn, hev_e, hev] at h1; cases isTrident (h.step (i, j)) e' <;> simp at h1
      | retic p0 p1 =>
        rw [isPatternCOn_retic mode (h.step (i, j)) e' (hev_e.trans hev) side] at h1
        let p := if side = 0 then p0 else p1
        have hp_mem : p ∈ (h.events e).parents := by
          rw [hev]; fin_cases side <;> [exact .head _; exact .tail _ (.head _)]
        have hp : p.1 < n - 1 := Nat.lt_trans (h.event_parent_lt e hp_mem) e.isLt
        have hp' : p.1 < n + 1 - 1 := by omega
        rw [dite_eq_left_of_eq_true (eq_true hp')] at h1; simp only [Bool.and_eq_true] at h1
        have hev_p : (h.step (i, j)).events ⟨p.1, hp'⟩ = h.events ⟨p.1, hp⟩ :=
          ForwardHistory.events_step_lt h i j ⟨p.1, hp'⟩ hp
        have hrest : restExt h ⟨p.1, hp⟩ [p.2] = true := by
          rw [restExt_step_lt h i j ⟨p.1, hp'⟩ hp [p.2], Bool.and_eq_true] at h1; exact h1.2.1
        rw [isPatternCOn_retic mode h e hev side, dite_eq_left_of_eq_true (eq_true hp)] at hpat
        rw [hev_p] at h1; rw [htr, h1.1.1.1.2, h1.1.1.2, h1.1.2, hrest] at hpat; simp at hpat
  | true =>
    rw [Bool.true_and]; obtain ⟨htr, _, _, hslot, q, hev⟩ := isPatternCOn_spec hpat
    let p := cPar h e side
    let p0 := if side = 0 then p else q; let p1 := if side = 0 then q else p
    have hev' : h.events e = .retic p0 p1 := by dsimp [p0, p1]; rw [hev]; split_ifs <;> rfl
    have hpside : (if side = 0 then p0 else p1) = p := by dsimp [p0, p1]; split_ifs <;> rfl
    have hp_mem : p ∈ (h.events e).parents := by
      rw [hev]; fin_cases side <;> [exact .head _; exact .tail _ (.head _)]
    have hp : p.1 < n - 1 := Nat.lt_trans (h.event_parent_lt e hp_mem) e.isLt
    have hp' : p.1 < n + 1 - 1 := by omega
    have hev_p : (h.step (i, j)).events ⟨p.1, hp'⟩ = h.events ⟨p.1, hp⟩ :=
      ForwardHistory.events_step_lt h i j ⟨p.1, hp'⟩ hp
    rw [isPatternCOn_retic mode h e hev' side,
      dite_eq_left_of_eq_true (eq_true (hpside ▸ hp))] at hpat
    simp only [hpside, Bool.and_eq_true] at hpat
    rw [isPatternCOn_retic mode (h.step (i, j)) e' (hev_e.trans hev') side,
      dite_eq_left_of_eq_true (eq_true (hpside ▸ hp'))]
    simp only [hpside, hev_p, hpat.1.1.1.2, hpat.1.1.2]
    rw [isTrident_step_lt h i j e' e.isLt, htr, Bool.true_and,
      restExt_step_lt h i j ⟨p.1, hp'⟩ hp [p.2], hpat.2, Bool.true_and,
      outSlots_of_isRetic hpat.1.1.2]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    have hmem_other (k : Fin 2) :
        otherReticSlot p.2 k = .o0 ∨ otherReticSlot p.2 k = .mid ∨
          otherReticSlot p.2 k = .o1 := by
      rcases hslot with h' | h' | h' <;> rw [h'] <;> fin_cases k <;> decide
    have hup_iff : (∀ s, (s = .o0 ∨ s = .mid ∨ s = .o1) → s ≠ p.2 →
        h.extLineages i ≠ (p.1, s) ∧ h.extLineages j ≠ (p.1, s)) ↔
        (h.extLineages i ≠ cUp h e side 0 ∧ h.extLineages i ≠ cUp h e side 1 ∧
          h.extLineages j ≠ cUp h e side 0 ∧ h.extLineages j ≠ cUp h e side 1) := by
      refine ⟨fun hall ↦ ?_, fun ⟨hi0, hi1, hj0, hj1⟩ s hs hne ↦ ?_⟩
      · exact ⟨(hall _ (hmem_other 0) (otherReticSlot_ne_self hslot 0)).1,
          (hall _ (hmem_other 1) (otherReticSlot_ne_self hslot 1)).1,
          (hall _ (hmem_other 0) (otherReticSlot_ne_self hslot 0)).2,
          (hall _ (hmem_other 1) (otherReticSlot_ne_self hslot 1)).2⟩
      · rcases eq_or_otherReticSlot hslot hs with rfl | ⟨k, rfl⟩
        · exact absurd rfl hne
        · fin_cases k <;> exact ⟨‹_›, ‹_›⟩
    tauto

private lemma isTrident_iff_restExt_of_isExt {k : ℕ} (h : ForwardHistory k) (e : Fin (k - 1))
    (hr : (h.events e).isRetic = true) {s : LineageSlot} (hs : s = .o0 ∨ s = .mid ∨ s = .o1)
    (hex : isExt h (e.val, s) = true) : isTrident h e = restExt h e [s] := by
  rw [isTrident_def, restExt_retic_singleton h e hr hs, hr, Bool.true_and]
  rcases hs with rfl | rfl | rfl <;> cases h0 : isExt h (e.val, .o0) <;>
    cases hm : isExt h (e.val, .mid) <;> cases h1 : isExt h (e.val, .o1) <;>
    simp_all [otherReticSlot]

theorem isPatternCOn_step_last (mode : CMode) (h : ForwardHistory n) (i j : Fin n)
    (side : Fin 2) :
    isPatternCOn mode (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩ side =
      (decide (i ≠ j) && decide (extEventIdx h i ≠ extEventIdx h j) &&
        isTrident h (extEventIdx h (if side = 0 then i else j)) &&
        modeSlot mode (h.extLineages (if side = 0 then i else j)).2) := by
  have hn2 := h.two_le; let e_last : Fin (n + 1 - 1) := ⟨n - 1, by omega⟩
  by_cases hij : i = j
  · subst hij; simp [isPatternCOn]
  · have hev : (h.step (i, j)).events e_last = .retic (h.extLineages i) (h.extLineages j) := by
      rw [ForwardHistory.events_step_last]; simp [hij]
    rw [isPatternCOn_retic mode (h.step (i, j)) e_last hev side, isTrident_step_last]
    let w := if side = 0 then i else j; let w' := if side = 0 then j else i
    change _ = (decide (i ≠ j) && decide (extEventIdx h i ≠ extEventIdx h j) &&
      isTrident h (extEventIdx h w) && modeSlot mode (h.extLineages w).2)
    let ew := extEventIdx h w
    have hlt : (h.extLineages w).1 < n - 1 := h.extLineages_fst_lt w
    have hlt' : (h.extLineages w).1 < n + 1 - 1 := by omega
    have hw_eq : (if side = 0 then h.extLineages i else h.extLineages j) = h.extLineages w := by
      fin_cases side <;> rfl
    have hne_eq : ((h.extLineages i).1 ≠ (h.extLineages j).1) ↔
        extEventIdx h i ≠ extEventIdx h j := by
      simp [Fin.ext_iff, extEventIdx_val]
    have hlt_eq : ((h.extLineages i).1 ≠ (h.extLineages j).1) ↔
        (h.extLineages w').1 ≠ (h.extLineages w).1 := by
      fin_cases side <;> [exact ne_comm; rfl]
    dsimp only; rw [hw_eq, dite_eq_left_of_eq_true (eq_true hlt'),
      ForwardHistory.events_step_lt h i j ⟨(h.extLineages w).1, hlt'⟩ hlt,
      restExt_step_lt h i j ⟨(h.extLineages w).1, hlt'⟩ hlt [(h.extLineages w).2]]
    by_cases hne : extEventIdx h i = extEventIdx h j
    · have hf : ((h.extLineages i).1 ≠ (h.extLineages j).1) = False := by
        rw [hne_eq]; simp [hne]
      simp [hij, hne, hf]
    · have hfst : (h.extLineages i).1 ≠ (h.extLineages j).1 := hne_eq.mpr hne
      have hw'_fst : (h.extLineages w').1 ≠ (h.extLineages w).1 := hlt_eq.mp hfst
      have ew_eq : ew = ⟨(h.extLineages w).1, hlt⟩ := Fin.ext (extEventIdx_val h w)
      cases hret : (h.events ew).isRetic with
      | false =>
        have hret' : (h.events ⟨(h.extLineages w).1, hlt⟩).isRetic = false := ew_eq ▸ hret
        have htr' : isTrident h ew = false := by rw [isTrident_def, hret]; simp
        simp only [hij, ne_eq, not_false_eq_true, decide_true, hfst, Bool.true_and, hret',
          Bool.false_and, Bool.and_false, hne]
        change false = (true && true && isTrident h ew && modeSlot mode (h.extLineages w).2)
        rw [htr']; simp
      | true =>
        have hret' : (h.events ⟨(h.extLineages w).1, hlt⟩).isRetic = true := ew_eq ▸ hret
        have hslot := (validSlot_isRetic_iff hret).mp (ew_eq ▸ h.extLineages_validSlot w)
        have hex : isExt h (ew.val, (h.extLineages w).2) = true := by
          have : (ew.val, (h.extLineages w).2) = h.extLineages w :=
            Prod.ext (extEventIdx_val h w) rfl
          rw [this]; exact isExt_extLineages h w
        have hrest := isTrident_iff_restExt_of_isExt h ew hret hslot hex
        have hall : ∀ s ∈ (h.events ew).outSlots, s ∉ [(h.extLineages w).2] →
            h.extLineages i ≠ (ew.val, s) ∧ h.extLineages j ≠ (ew.val, s) := by
          intro s _ hns
          have h1 : h.extLineages w ≠ (ew.val, s) := fun hc ↦
            hns (List.mem_singleton.mpr (Prod.mk.inj hc).2.symm)
          have h2 : h.extLineages w' ≠ (ew.val, s) := fun hc ↦
            hw'_fst ((Prod.mk.inj hc).1.trans (extEventIdx_val h w))
          fin_cases side <;> [exact ⟨h1, h2⟩; exact ⟨h2, h1⟩]
        have hrest_eq : restExt h ⟨(h.extLineages w).1, hlt⟩ [(h.extLineages w).2] =
            isTrident h ew := ew_eq ▸ hrest.symm
        have hall' : ∀ s ∈ (h.events ⟨(h.extLineages w).1, hlt⟩).outSlots,
            s ∉ [(h.extLineages w).2] →
              h.extLineages i ≠ ((h.extLineages w).1, s) ∧
                h.extLineages j ≠ ((h.extLineages w).1, s) := by
          intro s hs hns
          have h' := hall s (ew_eq ▸ hs) hns
          rwa [← extEventIdx_val h w]
        simp only [hij, ne_eq, not_false_eq_true, decide_true, hfst, Bool.true_and, hret',
          hrest_eq, decide_eq_true hall', Bool.and_true, hne]
        exact Bool.and_comm _ _

/-- The `9` macro-classes partitioning all external lineages across `A`, `B`, `C`, and `D`
blocks. -/
inductive MacroClass : Type
  | aUp | aQual | aNqual | bUp | bQual | bNqual | cQual | cNqual | dSlot
  deriving DecidableEq

/-- Canonical enumeration of the `9` constructors of `MacroClass`. -/
@[expose] def macroClassList : List MacroClass :=
  [.aUp, .aQual, .aNqual, .bUp, .bQual, .bNqual, .cQual, .cNqual, .dSlot]

instance instFintypeMacroClass : Fintype MacroClass where
  elems := ⟨macroClassList, by decide⟩
  complete m := by cases m <;> decide

/-- Whether `MacroClass` represents a qualifying parent slot creating `(c-i)`/`(c-ii)`. -/
@[expose] def isQualMacro : MacroClass → Bool
  | .aQual | .bQual | .cQual => true | _ => false

/-- Whether `MacroClass` belongs directly to a trident's `3` output slots (`aUp`/`bUp`/`dSlot`
excluded). -/
@[expose] def isTridMacro : MacroClass → Bool
  | .aUp | .bUp | .dSlot => false | _ => true

/-- Old-event `(Δa, Δb, Δc)` change produced when selecting one lineage of the given `MacroClass`.
-/
@[expose] def singleDelta : MacroClass → ℤ × ℤ × ℤ
  | .aUp => (-1, 1, 0) | .aQual | .aNqual => (-1, 0, 0) | .bUp => (0, -1, 1)
  | .bQual | .bNqual => (0, -1, 0) | .cQual | .cNqual => (0, 0, -1) | .dSlot => (0, 0, 0)

/-- New-event `(Δa, Δb, Δc)` contribution from creating a reticulation using `q1, q2` flags. -/
@[expose] def newDelta (q1 q2 : Bool) : ℤ × ℤ × ℤ :=
  (if q1 && q2 then 1 else 0, if xor q1 q2 then 1 else 0, if !q1 && !q2 then 1 else 0)

/-- Combined `(Δa, Δb, Δc)` change when choosing two lineages from distinct blocks `m1, m2`. -/
@[expose] def distDelta (m1 m2 : MacroClass) : ℤ × ℤ × ℤ :=
  let d1 := singleDelta m1; let d2 := singleDelta m2
  let dn := newDelta (isQualMacro m1) (isQualMacro m2)
  (d1.1 + d2.1 + dn.1, d1.2.1 + d2.2.1 + dn.2.1, d1.2.2 + d2.2.2 + dn.2.2)

/-- Set of remaining external leaf indices outside all `A`, `B`, and `C` blocks (type `D`). -/
noncomputable abbrev dSet (mode : CMode) (h : ForwardHistory n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i ∉ Finset.univ.image (embedS mode h))

/-- Disjoint sum indexing all `n` external lineages across `A`, `B`, `C`, and `D` blocks. -/
abbrev BlockRole (mode : CMode) (h : ForwardHistory n) : Type :=
  SRole mode h ⊕ dSet mode h

/-- Bijection between `BlockRole mode h` and external leaf indices `Fin n`. -/
@[expose] noncomputable def embedB (mode : CMode) (h : ForwardHistory n) :
    BlockRole mode h → Fin n
  | .inl r => embedS mode h r | .inr d => d.1

theorem embedB_bijective (mode : CMode) (h : ForwardHistory n) :
    Function.Bijective (embedB mode h) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · intro u1 u2 hEq
    rcases u1 with r1 | d1 <;> rcases u2 with r2 | d2 <;> simp only [embedB] at hEq
    · exact congrArg Sum.inl (embedS_injective mode h hEq)
    · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ r1))
        (hEq ▸ (Finset.mem_filter.mp d2.2).2)
    · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ r2))
        (hEq.symm ▸ (Finset.mem_filter.mp d1.2).2)
    · exact congrArg Sum.inr (Subtype.ext hEq)
  · by_cases hi : i ∈ Finset.univ.image (embedS mode h)
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨.inl r, rfl⟩
    · exact ⟨.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, rfl⟩

/-- Map a `TridSlot mode` to qualifying (`gq`) or non-qualifying (`gn`) `MacroClass`. -/
@[expose] def macroOfTrid {mode : CMode} (gq gn : MacroClass) : TridSlot mode → MacroClass
  | .inl _ => gq | .inr _ => gn

/-- `MacroClass` assigned to each slot of a type-`A` block. -/
@[expose] def macroOfA {mode : CMode} : ASlot mode → MacroClass
  | .inl _ | .inr (.inl _) => .aUp | .inr (.inr t) => macroOfTrid .aQual .aNqual t

/-- `MacroClass` assigned to each slot of a type-`B` block. -/
@[expose] def macroOfBSlot {mode : CMode} : BSlot mode → MacroClass
  | .inl _ => .bUp | .inr t => macroOfTrid .bQual .bNqual t

/-- `MacroClass` assigned to each element of `BlockRole mode h`. -/
@[expose] def macroOfB {mode : CMode} {h : ForwardHistory n} : BlockRole mode h → MacroClass
  | .inl (.inl (_, s)) => macroOfA s
  | .inl (.inr (.inl (_, s))) => macroOfBSlot s
  | .inl (.inr (.inr (_, t))) => macroOfTrid .cQual .cNqual t
  | .inr _ => .dSlot

/-- Owning trident event `some e` for `A`/`B`/`C` roles, or `none` for type-`D` roles. -/
@[expose] def blockOfB {mode : CMode} {h : ForwardHistory n} :
    BlockRole mode h → Option (Fin (n - 1))
  | .inl (.inl (x, _)) => some x.1
  | .inl (.inr (.inl (y, _))) => some y.1
  | .inl (.inr (.inr (z, _))) => some z.1
  | .inr _ => none

theorem card_dSet (mode : CMode) (h : ForwardHistory n) :
    #(dSet mode h) =
      n - (7 * countOverlapC mode h + 5 * countNonOverlapC mode h + 3 * cCount mode h) := by
  have hunion : dSet mode h ∪ Finset.univ.image (embedS mode h) = Finset.univ := by
    ext i; rw [Finset.mem_union, Finset.mem_filter]
    by_cases hi : i ∈ Finset.univ.image (embedS mode h) <;> simp [hi]
  have hdisj : Disjoint (dSet mode h) (Finset.univ.image (embedS mode h)) :=
    Finset.disjoint_left.mpr fun _ hd himg ↦ (Finset.mem_filter.mp hd).2 himg
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (embedS_injective mode h),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, card_sRole] at hcard
  omega

theorem h_extLineages_embedS {mode : CMode} {h : ForwardHistory n} (r : SRole mode h) :
    h.extLineages (embedS mode h r) = sLineage mode h r :=
  extLineages_extIndexOf h (sLineage mode h r) (isExt_sLineage mode h r)

theorem avoid_trident_of_blockOfB_ne {mode : CMode} {h : ForwardHistory n}
    {u : BlockRole mode h} {e : Fin (n - 1)} (htr : isTrident h e = true)
    (hne : blockOfB u ≠ some e) {s : LineageSlot} (hs : s = .o0 ∨ s = .mid ∨ s = .o1) :
    h.extLineages (embedB mode h u) ≠ (e.val, s) := by
  intro hEq
  have he_mem : e ∈ (aSet mode h ∪ bSet mode h) ∪ cSet mode h := by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, isOverlapC,
      isNonOverlapC, Bool.and_eq_true, Bool.not_eq_true']
    cases p0 : isPatternCOn mode h e 0 <;> cases p1 : isPatternCOn mode h e 1 <;> simp [htr]
  obtain ⟨t, rfl⟩ := exists_tridSlot_of_retic mode hs
  obtain ⟨r, hr_block, hr_lin⟩ : ∃ u' : BlockRole mode h,
      blockOfB u' = some e ∧ h.extLineages (embedB mode h u') = (e.val, tridSlot mode t) := by
    rcases Finset.mem_union.mp he_mem with hab | hc
    · rcases Finset.mem_union.mp hab with ha | hb
      · exact ⟨.inl (.inl (⟨e, ha⟩, .inr (.inr t))), rfl, h_extLineages_embedS _⟩
      · exact ⟨.inl (.inr (.inl (⟨e, hb⟩, .inr t))), rfl, h_extLineages_embedS _⟩
    · exact ⟨.inl (.inr (.inr (⟨e, hc⟩, t))), rfl, h_extLineages_embedS _⟩
  exact hne ((embedB_bijective mode h).1 (h.extLineages_injective (hEq.trans hr_lin.symm)) ▸
    hr_block)

private lemma avoid_cUp_of_blockOfB_ne {mode : CMode} {h : ForwardHistory n}
    {u : BlockRole mode h} {e : Fin (n - 1)} {side : Fin 2}
    (hpat : isPatternCOn mode h e side = true) (hne : blockOfB u ≠ some e) (k : Fin 2) :
    h.extLineages (embedB mode h u) ≠ cUp h e side k := by
  intro hEq
  obtain ⟨r, hr_block, hr_lin⟩ : ∃ u' : BlockRole mode h,
      blockOfB u' = some e ∧ h.extLineages (embedB mode h u') = cUp h e side k := by
    by_cases hov : isOverlapC mode h e = true
    · fin_cases side
      · exact ⟨.inl (.inl (⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hov⟩⟩, .inl k)), rfl,
          h_extLineages_embedS _⟩
      · exact ⟨.inl (.inl (⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hov⟩⟩, .inr (.inl k))),
          rfl, h_extLineages_embedS _⟩
    · have hnon : isNonOverlapC mode h e = true := by
        rw [isOverlapC, Bool.and_eq_true] at hov; rw [isNonOverlapC]
        fin_cases side <;> cases h0 : isPatternCOn mode h e 0 <;>
          cases h1 : isPatternCOn mode h e 1 <;> simp_all
      have hsd : nonOvSide mode h e = side := by
        have hns := isPatternCOn_nonOvSide hnon side; rw [hpat] at hns
        exact (decide_eq_true_eq.mp hns.symm).symm
      exact ⟨.inl (.inr (.inl (⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hnon⟩⟩, .inl k))),
        rfl, (h_extLineages_embedS _).trans (by dsimp only [sLineage]; rw [hsd])⟩
  exact hne ((embedB_bijective mode h).1 (h.extLineages_injective (hEq.trans hr_lin.symm)) ▸
    hr_block)

/-- Whether `u` occupies one of the `3` bottom trident output slots. -/
@[expose] def tridFlag {mode : CMode} {h : ForwardHistory n} (u : BlockRole mode h) : Bool :=
  isTridMacro (macroOfB u)

/-- Active pattern side (`0` or `1`) if `u` is an upper reticulation slot, else `none`. -/
@[expose] def upSide {mode : CMode} {h : ForwardHistory n} : BlockRole mode h → Option (Fin 2)
  | .inl (.inl (_, .inl _)) => some 0
  | .inl (.inl (_, .inr (.inl _))) => some 1
  | .inl (.inr (.inl (y, .inl _))) => some (nonOvSide mode h y.1)
  | _ => none

/-- Indicator triple `(a, b, c)` encoded from Booleans `(isTrident, pat0, pat1)`. -/
@[expose] def triBool (ht p0 p1 : Bool) : ℤ × ℤ × ℤ :=
  (if p0 && p1 then 1 else 0, if xor p0 p1 then 1 else 0, if ht && !p0 && !p1 then 1 else 0)

/-- Indicator contribution `(a, b, c)` of trident `e` in history `h`. -/
@[expose] def patTriple (mode : CMode) (h : ForwardHistory n) (e : Fin (n - 1)) : ℤ × ℤ × ℤ :=
  triBool (isTrident h e) (isPatternCOn mode h e 0) (isPatternCOn mode h e 1)

/-- Indicator contribution `(a, b, c)` of pre-existing trident `e` after step `(i, j)`. -/
@[expose] def stepPatTriple (mode : CMode) (h : ForwardHistory n) (i j : Fin n)
    (e : Fin (n - 1)) : ℤ × ℤ × ℤ :=
  let e' : Fin (n + 1 - 1) := ⟨e.val, by have := h.two_le; omega⟩
  triBool (isTrident (h.step (i, j)) e')
    (isPatternCOn mode (h.step (i, j)) e' 0) (isPatternCOn mode (h.step (i, j)) e' 1)

/-- Net one-step change `(Δa, Δb, Δc)` under step `(i, j)`. -/
@[expose] def deltaABC (mode : CMode) (h : ForwardHistory n) (i j : Fin n) : ℤ × ℤ × ℤ :=
  ((countOverlapC mode (h.step (i, j)) : ℤ) - countOverlapC mode h,
   (countNonOverlapC mode (h.step (i, j)) : ℤ) - countNonOverlapC mode h,
   (cCount mode (h.step (i, j)) : ℤ) - cCount mode h)

/-- Contribution `(a, b, c)` of the newly added event `e_last = n - 1` after step `(i, j)`. -/
@[expose] def deltaLast (mode : CMode) (h : ForwardHistory n) (i j : Fin n) : ℤ × ℤ × ℤ :=
  let e_last : Fin (n + 1 - 1) := ⟨n - 1, by have := h.two_le; omega⟩
  triBool (isTrident (h.step (i, j)) e_last)
    (isPatternCOn mode (h.step (i, j)) e_last 0) (isPatternCOn mode (h.step (i, j)) e_last 1)

private lemma sum_triple_fst {α : Type*} (s : Finset α) (f : α → ℤ × ℤ × ℤ) :
    (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Prod.fst_add, ih]

private lemma sum_triple_snd_fst {α : Type*} (s : Finset α) (f : α → ℤ × ℤ × ℤ) :
    (∑ x ∈ s, f x).2.1 = ∑ x ∈ s, (f x).2.1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Prod.snd_add, Prod.fst_add, ih]

private lemma sum_triple_snd_snd {α : Type*} (s : Finset α) (f : α → ℤ × ℤ × ℤ) :
    (∑ x ∈ s, f x).2.2 = ∑ x ∈ s, (f x).2.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Prod.snd_add, Prod.snd_add, ih]

theorem deltaABC_eq_sum (mode : CMode) (h : ForwardHistory n) (i j : Fin n) :
    deltaABC mode h i j =
      (∑ e : Fin (n - 1), (stepPatTriple mode h i j e - patTriple mode h e)) +
        deltaLast mode h i j := by
  have hn2 := h.two_le
  have hsplit (f : Fin (n + 1 - 1) → ℤ) :
      (∑ e : Fin (n + 1 - 1), f e) =
        (∑ e : Fin (n - 1), f ⟨e.val, by omega⟩) + f ⟨n - 1, by omega⟩ := by
    have h0 := (Equiv.sum_comp (finCongr (by omega : n = n + 1 - 1)) f).symm
    rw [h0, sum_fin_split_last (by omega : 1 ≤ n)]; rfl
  have hnat (p : Fin (n - 1) → Bool) :
      ((∑ e : Fin (n - 1), if p e then (1 : ℕ) else 0 : ℕ) : ℤ) =
        ∑ e : Fin (n - 1), if p e then (1 : ℤ) else 0 := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun e _ ↦ by cases p e <;> rfl
  have hnat' (p : Fin (n + 1 - 1) → Bool) :
      ((∑ e : Fin (n + 1 - 1), if p e then (1 : ℕ) else 0 : ℕ) : ℤ) =
        ∑ e : Fin (n + 1 - 1), if p e then (1 : ℤ) else 0 := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun e _ ↦ by cases p e <;> rfl
  have hcc (k : ℕ) (hk : ForwardHistory k) : (cCount mode hk : ℤ) =
      ∑ e : Fin (k - 1),
        if isTrident hk e && !isPatternCOn mode hk e 0 && !isPatternCOn mode hk e 1
          then (1 : ℤ) else 0 := by
    rw [cCount, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by
      cases (isTrident hk e && !isPatternCOn mode hk e 0 && !isPatternCOn mode hk e 1) <;> rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only [deltaABC, Prod.fst_add, countOverlapC]
    rw [sum_triple_fst, hnat', hnat, hsplit]
    simp [stepPatTriple, patTriple, deltaLast, triBool, isOverlapC, Finset.sum_sub_distrib]; ring
  · dsimp only [deltaABC, Prod.snd_add, Prod.fst_add, countNonOverlapC]
    rw [sum_triple_snd_fst, hnat', hnat, hsplit]
    simp [stepPatTriple, patTriple, deltaLast, triBool, isNonOverlapC, Finset.sum_sub_distrib]; ring
  · dsimp only [deltaABC, Prod.snd_add]
    rw [sum_triple_snd_snd, hcc _ (h.step (i, j)), hcc _ h, hsplit]
    simp [stepPatTriple, patTriple, deltaLast, triBool, Finset.sum_sub_distrib]; ring

/-- Predicate testing whether `u` is a bottom trident slot of event `e`. -/
@[expose] def hitsTrid {mode : CMode} {h : ForwardHistory n} (u : BlockRole mode h)
    (e : Fin (n - 1)) : Bool :=
  decide (blockOfB u = some e) && tridFlag u

/-- Side (`some 0` or `some 1`) of event `e` hit by upper role `u`, else `none`. -/
@[expose] def hitsUp {mode : CMode} {h : ForwardHistory n} (u : BlockRole mode h)
    (e : Fin (n - 1)) : Option (Fin 2) :=
  if blockOfB u = some e then upSide u else none

private lemma trid_avoid_embedB_iff {mode : CMode} {h : ForwardHistory n} (u : BlockRole mode h)
    {e : Fin (n - 1)} (ht : isTrident h e = true) :
    (h.extLineages (embedB mode h u) ≠ (e.val, .o0) ∧
      h.extLineages (embedB mode h u) ≠ (e.val, .mid) ∧
      h.extLineages (embedB mode h u) ≠ (e.val, .o1)) ↔ hitsTrid u e = false := by
  constructor
  · intro hall; by_contra htf
    have htr' := Bool.eq_true_of_not_eq_false htf
    simp only [hitsTrid, Bool.and_eq_true, decide_eq_true_eq] at htr'
    rcases u with ⟨⟨x, _ | _ | t⟩ | ⟨y, _ | t⟩ | ⟨z, t⟩⟩ | d <;>
      simp only [blockOfB, tridFlag, macroOfB, macroOfA, macroOfBSlot, isTridMacro,
        reduceCtorEq, Bool.false_eq_true, and_false, Option.some.injEq] at htr'
    · obtain ⟨rfl, _⟩ := htr'
      have hl : h.extLineages (embedB mode h (.inl (.inl (x, .inr (.inr t))))) =
          (x.1.val, tridSlot mode t) := by simp [embedB, h_extLineages_embedS, sLineage]
      rcases tridSlot_mem_retic mode t with hs | hs | hs <;> simp_all
    · obtain ⟨rfl, _⟩ := htr'
      have hl : h.extLineages (embedB mode h (.inl (.inr (.inl (y, .inr t))))) =
          (y.1.val, tridSlot mode t) := by simp [embedB, h_extLineages_embedS, sLineage]
      rcases tridSlot_mem_retic mode t with hs | hs | hs <;> simp_all
    · obtain ⟨rfl, _⟩ := htr'
      have hl : h.extLineages (embedB mode h (.inl (.inr (.inr (z, t))))) =
          (z.1.val, tridSlot mode t) := by simp [embedB, h_extLineages_embedS, sLineage]
      rcases tridSlot_mem_retic mode t with hs | hs | hs <;> simp_all
  · intro hft
    by_cases hbu : blockOfB u = some e
    · have hf : tridFlag u = false := by simpa [hitsTrid, hbu] using hft
      have hspec (sd k : Fin 2) (hp : isPatternCOn mode h e sd = true)
          (hl : h.extLineages (embedB mode h u) = cUp h e sd k) :
          h.extLineages (embedB mode h u) ≠ (e.val, .o0) ∧
            h.extLineages (embedB mode h u) ≠ (e.val, .mid) ∧
            h.extLineages (embedB mode h u) ≠ (e.val, .o1) := by
        have hs := isPatternCOn_spec hp
        exact ⟨fun hc ↦ hs.2.2.1 e hs.1 k (by rw [← hl]; exact congrArg Prod.fst hc),
          fun hc ↦ hs.2.2.1 e hs.1 k (by rw [← hl]; exact congrArg Prod.fst hc),
          fun hc ↦ hs.2.2.1 e hs.1 k (by rw [← hl]; exact congrArg Prod.fst hc)⟩
      rcases u with ⟨⟨x, k | k | t⟩ | ⟨y, k | t⟩ | ⟨z, t⟩⟩ | d
      · simp only [blockOfB, Option.some.injEq] at hbu; subst hbu
        exact hspec 0 k (isPatternCOn_aSet x 0) (by simp [embedB, h_extLineages_embedS, sLineage])
      · simp only [blockOfB, Option.some.injEq] at hbu; subst hbu
        exact hspec 1 k (isPatternCOn_aSet x 1) (by simp [embedB, h_extLineages_embedS, sLineage])
      · rcases t with _ | _ <;>
          simp only [tridFlag, macroOfB, macroOfA, macroOfTrid, isTridMacro,
            Bool.true_eq_false] at hf
      · simp only [blockOfB, Option.some.injEq] at hbu; subst hbu
        exact hspec (nonOvSide mode h y.1) k (isPatternCOn_bSet y)
          (by simp [embedB, h_extLineages_embedS, sLineage])
      · rcases t with _ | _ <;>
          simp only [tridFlag, macroOfB, macroOfBSlot, macroOfTrid, isTridMacro,
            Bool.true_eq_false] at hf
      · rcases t with _ | _ <;>
          simp only [tridFlag, macroOfB, macroOfTrid, isTridMacro, Bool.true_eq_false] at hf
      · simp only [blockOfB, reduceCtorEq] at hbu
    · exact ⟨avoid_trident_of_blockOfB_ne ht hbu (.inl rfl),
        avoid_trident_of_blockOfB_ne ht hbu (.inr (.inl rfl)),
        avoid_trident_of_blockOfB_ne ht hbu (.inr (.inr rfl))⟩

private lemma cUp_avoid_embedB_iff {mode : CMode} {h : ForwardHistory n} (u : BlockRole mode h)
    {e : Fin (n - 1)} {sd : Fin 2} (hp : isPatternCOn mode h e sd = true) :
    (h.extLineages (embedB mode h u) ≠ cUp h e sd 0 ∧
      h.extLineages (embedB mode h u) ≠ cUp h e sd 1) ↔ hitsUp u e ≠ some sd := by
  have ht := isPatternCOn_imp_isTrident hp
  by_cases hbu : blockOfB u = some e
  · have hup : hitsUp u e = upSide u := by simp [hitsUp, hbu]
    rw [hup]
    rcases u with ⟨⟨x, k | k | t⟩ | ⟨y, k | t⟩ | ⟨z, t⟩⟩ | d <;>
      simp only [blockOfB, Option.some.injEq, reduceCtorEq] at hbu <;> subst hbu
    · simp only [upSide, Option.some.injEq, ne_eq, embedB, h_extLineages_embedS, sLineage]
      refine ⟨fun ⟨h0, h1⟩ hsd ↦ ?_, fun hsd ↦ ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩⟩
      · subst hsd; fin_cases k <;> [exact h0 rfl; exact h1 rfl]
      · exact hsd (cUp_inj (isPatternCOn_aSet x 0) hp hEq).2.1
      · exact hsd (cUp_inj (isPatternCOn_aSet x 0) hp hEq).2.1
    · simp only [upSide, Option.some.injEq, ne_eq, embedB, h_extLineages_embedS, sLineage]
      refine ⟨fun ⟨h0, h1⟩ hsd ↦ ?_, fun hsd ↦ ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩⟩
      · subst hsd; fin_cases k <;> [exact h0 rfl; exact h1 rfl]
      · exact hsd (cUp_inj (isPatternCOn_aSet x 1) hp hEq).2.1
      · exact hsd (cUp_inj (isPatternCOn_aSet x 1) hp hEq).2.1
    · have hl : h.extLineages (embedB mode h (.inl (.inl (x, .inr (.inr t))))) =
          (x.1.val, tridSlot mode t) := by simp [embedB, h_extLineages_embedS, sLineage]
      simp only [upSide, hl, reduceCtorEq, ne_eq, not_false_eq_true, iff_true, ne_eq]
      exact ⟨fun hc ↦ (isPatternCOn_spec hp).2.2.1 _ ht 0 (congrArg Prod.fst hc.symm),
        fun hc ↦ (isPatternCOn_spec hp).2.2.1 _ ht 1 (congrArg Prod.fst hc.symm)⟩
    · simp only [upSide, Option.some.injEq, ne_eq, embedB, h_extLineages_embedS, sLineage]
      refine ⟨fun ⟨h0, h1⟩ hsd ↦ ?_, fun hsd ↦ ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩⟩
      · subst hsd; fin_cases k <;> [exact h0 rfl; exact h1 rfl]
      · exact hsd (cUp_inj (isPatternCOn_bSet y) hp hEq).2.1
      · exact hsd (cUp_inj (isPatternCOn_bSet y) hp hEq).2.1
    · have hl : h.extLineages (embedB mode h (.inl (.inr (.inl (y, .inr t))))) =
          (y.1.val, tridSlot mode t) := by simp [embedB, h_extLineages_embedS, sLineage]
      simp only [upSide, hl, reduceCtorEq, ne_eq, not_false_eq_true, iff_true, ne_eq]
      exact ⟨fun hc ↦ (isPatternCOn_spec hp).2.2.1 _ ht 0 (congrArg Prod.fst hc.symm),
        fun hc ↦ (isPatternCOn_spec hp).2.2.1 _ ht 1 (congrArg Prod.fst hc.symm)⟩
    · have hl : h.extLineages (embedB mode h (.inl (.inr (.inr (z, t))))) =
          (z.1.val, tridSlot mode t) := by simp [embedB, h_extLineages_embedS, sLineage]
      simp only [upSide, hl, reduceCtorEq, ne_eq, not_false_eq_true, iff_true, ne_eq]
      exact ⟨fun hc ↦ (isPatternCOn_spec hp).2.2.1 _ ht 0 (congrArg Prod.fst hc.symm),
        fun hc ↦ (isPatternCOn_spec hp).2.2.1 _ ht 1 (congrArg Prod.fst hc.symm)⟩
  · simp [hitsUp, hbu, avoid_cUp_of_blockOfB_ne hp hbu 0, avoid_cUp_of_blockOfB_ne hp hbu 1]

theorem isTrident_step_embedB (mode : CMode) (h : ForwardHistory n)
    (u1 u2 : BlockRole mode h) (e : Fin (n - 1)) :
    isTrident (h.step (embedB mode h u1, embedB mode h u2)) ⟨e.val, by have := h.two_le; omega⟩ =
      (isTrident h e && !hitsTrid u1 e && !hitsTrid u2 e) := by
  have hn2 := h.two_le; let e' : Fin (n + 1 - 1) := ⟨e.val, by omega⟩
  cases ht : isTrident h e
  · simp [e', isTrident_step_lt h _ _ e' e.isLt, ht]
  · rw [isTrident_step_lt h _ _ e' e.isLt, ht, Bool.true_and, Bool.true_and, Bool.eq_iff_iff,
      decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
    have h1 := trid_avoid_embedB_iff u1 ht; have h2 := trid_avoid_embedB_iff u2 ht; tauto

theorem isPatternCOn_step_embedB (mode : CMode) (h : ForwardHistory n)
    (u1 u2 : BlockRole mode h) (e : Fin (n - 1)) (sd : Fin 2) :
    isPatternCOn mode (h.step (embedB mode h u1, embedB mode h u2))
        ⟨e.val, by have := h.two_le; omega⟩ sd =
      (isPatternCOn mode h e sd && !hitsTrid u1 e && !hitsTrid u2 e &&
        decide (hitsUp u1 e ≠ some sd) && decide (hitsUp u2 e ≠ some sd)) := by
  have hn2 := h.two_le; let e' : Fin (n + 1 - 1) := ⟨e.val, by omega⟩
  cases hp : isPatternCOn mode h e sd
  · simp [isPatternCOn_step_lt, hp]
  · rw [isPatternCOn_step_lt, hp, Bool.true_and, Bool.true_and, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    have ht := isPatternCOn_imp_isTrident hp
    have ht1 := trid_avoid_embedB_iff u1 ht; have ht2 := trid_avoid_embedB_iff u2 ht
    have hc1 := cUp_avoid_embedB_iff u1 hp; have hc2 := cUp_avoid_embedB_iff u2 hp; tauto


theorem patTriple_def (mode : CMode) (h : ForwardHistory n) (e : Fin (n - 1)) :
    patTriple mode h e =
      triBool (isTrident h e) (isPatternCOn mode h e 0) (isPatternCOn mode h e 1) := rfl

theorem stepPatTriple_def (mode : CMode) (h : ForwardHistory n) (i j : Fin n) (e : Fin (n - 1)) :
    stepPatTriple mode h i j e =
      triBool (isTrident (h.step (i, j)) ⟨e.val, by have := h.two_le; omega⟩)
        (isPatternCOn mode (h.step (i, j)) ⟨e.val, by have := h.two_le; omega⟩ 0)
        (isPatternCOn mode (h.step (i, j)) ⟨e.val, by have := h.two_le; omega⟩ 1) := rfl

theorem deltaLast_def (mode : CMode) (h : ForwardHistory n) (i j : Fin n) :
    deltaLast mode h i j =
      triBool (isTrident (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩)
        (isPatternCOn mode (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩ 0)
        (isPatternCOn mode (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩ 1) := rfl

theorem hitsTrid_def {mode : CMode} {h : ForwardHistory n} (u : BlockRole mode h)
    (e : Fin (n - 1)) : hitsTrid u e = (decide (blockOfB u = some e) && tridFlag u) := rfl

theorem hitsUp_def {mode : CMode} {h : ForwardHistory n} (u : BlockRole mode h) (e : Fin (n - 1)) :
    hitsUp u e = (if blockOfB u = some e then upSide u else none) := rfl

theorem tridFlag_def {mode : CMode} {h : ForwardHistory n} (u : BlockRole mode h) :
    tridFlag u = isTridMacro (macroOfB u) := rfl

theorem qualCount_def (mode : CMode) :
    qualCount mode = match mode with | .c1 => 2 | .c2 => 1 := rfl

theorem modeSlot_def (mode : CMode) (s : LineageSlot) :
    modeSlot mode s = match mode with | .c1 => s.isOuter | .c2 => s.isMid := by
  cases mode <;> rfl

theorem blockOfB_eq_none_of_d {mode : CMode} {h : ForwardHistory n} (d : dSet mode h) :
    blockOfB (mode := mode) (h := h) (.inr d) = none := rfl

theorem blockOfB_a {mode : CMode} {h : ForwardHistory n} (x : aSet mode h) (s : ASlot mode) :
    blockOfB (mode := mode) (h := h) (.inl (.inl (x, s))) = some x.1 := rfl

theorem blockOfB_b {mode : CMode} {h : ForwardHistory n} (y : bSet mode h) (s : BSlot mode) :
    blockOfB (mode := mode) (h := h) (.inl (.inr (.inl (y, s)))) = some y.1 := rfl

theorem blockOfB_c {mode : CMode} {h : ForwardHistory n} (z : cSet mode h) (t : CSlot mode) :
    blockOfB (mode := mode) (h := h) (.inl (.inr (.inr (z, t)))) = some z.1 := rfl

theorem macroOfB_a {mode : CMode} {h : ForwardHistory n} (x : aSet mode h) (s : ASlot mode) :
    macroOfB (mode := mode) (h := h) (.inl (.inl (x, s))) = macroOfA s := rfl

theorem macroOfB_b {mode : CMode} {h : ForwardHistory n} (y : bSet mode h) (s : BSlot mode) :
    macroOfB (mode := mode) (h := h) (.inl (.inr (.inl (y, s)))) = macroOfBSlot s := rfl

theorem macroOfB_c {mode : CMode} {h : ForwardHistory n} (z : cSet mode h) (t : CSlot mode) :
    macroOfB (mode := mode) (h := h) (.inl (.inr (.inr (z, t)))) =
      macroOfTrid .cQual .cNqual t := rfl

theorem macroOfB_d {mode : CMode} {h : ForwardHistory n} (d : dSet mode h) :
    macroOfB (mode := mode) (h := h) (.inr d) = .dSlot := rfl

theorem upSide_a0 {mode : CMode} {h : ForwardHistory n} (x : aSet mode h) (k : Fin 2) :
    upSide (mode := mode) (h := h) (.inl (.inl (x, .inl k))) = some 0 := rfl

theorem upSide_a1 {mode : CMode} {h : ForwardHistory n} (x : aSet mode h) (k : Fin 2) :
    upSide (mode := mode) (h := h) (.inl (.inl (x, .inr (.inl k)))) = some 1 := rfl

theorem upSide_aT {mode : CMode} {h : ForwardHistory n} (x : aSet mode h) (t : TridSlot mode) :
    upSide (mode := mode) (h := h) (.inl (.inl (x, .inr (.inr t)))) = none := rfl

theorem upSide_bU {mode : CMode} {h : ForwardHistory n} (y : bSet mode h) (k : Fin 2) :
    upSide (mode := mode) (h := h) (.inl (.inr (.inl (y, .inl k)))) =
      some (nonOvSide mode h y.1) := rfl

theorem upSide_bT {mode : CMode} {h : ForwardHistory n} (y : bSet mode h) (t : TridSlot mode) :
    upSide (mode := mode) (h := h) (.inl (.inr (.inl (y, .inr t)))) = none := rfl

theorem upSide_c {mode : CMode} {h : ForwardHistory n} (z : cSet mode h) (t : CSlot mode) :
    upSide (mode := mode) (h := h) (.inl (.inr (.inr (z, t)))) = none := rfl

theorem upSide_d {mode : CMode} {h : ForwardHistory n} (d : dSet mode h) :
    upSide (mode := mode) (h := h) (.inr d) = none := rfl

theorem isOverlapC_def (mode : CMode) (h : ForwardHistory n) (e : Fin (n - 1)) :
    isOverlapC mode h e = (isPatternCOn mode h e 0 && isPatternCOn mode h e 1) := rfl

theorem isNonOverlapC_def (mode : CMode) (h : ForwardHistory n) (e : Fin (n - 1)) :
    isNonOverlapC mode h e = xor (isPatternCOn mode h e 0) (isPatternCOn mode h e 1) := rfl

theorem countOverlapC_def (mode : CMode) (h : ForwardHistory n) :
    countOverlapC mode h = ∑ e, if isOverlapC mode h e then 1 else 0 := rfl

theorem countNonOverlapC_def (mode : CMode) (h : ForwardHistory n) :
    countNonOverlapC mode h = ∑ e, if isNonOverlapC mode h e then 1 else 0 := rfl

theorem countC_def (mode : CMode) (h : ForwardHistory n) :
    countC mode h =
      ∑ e, ((if isPatternCOn mode h e 0 then 1 else 0) +
        if isPatternCOn mode h e 1 then 1 else 0) :=
  rfl

theorem deltaABC_def (mode : CMode) (h : ForwardHistory n) (i j : Fin n) :
    deltaABC mode h i j =
      ((countOverlapC mode (h.step (i, j)) : ℤ) - countOverlapC mode h,
       (countNonOverlapC mode (h.step (i, j)) : ℤ) - countNonOverlapC mode h,
       (cCount mode (h.step (i, j)) : ℤ) - cCount mode h) := rfl

theorem embedB_inl {mode : CMode} {h : ForwardHistory n} (r : SRole mode h) :
    embedB mode h (.inl r) = embedS mode h r := rfl

theorem embedB_inr {mode : CMode} {h : ForwardHistory n} (d : dSet mode h) :
    embedB mode h (.inr d) = d.1 := rfl

theorem sLineage_a0 {mode : CMode} {h : ForwardHistory n} (x : aSet mode h) (k : Fin 2) :
    sLineage mode h (.inl (x, .inl k)) = cUp h x.1 0 k := rfl

theorem sLineage_a1 {mode : CMode} {h : ForwardHistory n} (x : aSet mode h) (k : Fin 2) :
    sLineage mode h (.inl (x, .inr (.inl k))) = cUp h x.1 1 k := rfl

theorem sLineage_aT {mode : CMode} {h : ForwardHistory n} (x : aSet mode h)
    (t : TridSlot mode) :
    sLineage mode h (.inl (x, .inr (.inr t))) = (x.1.val, tridSlot mode t) := rfl

theorem sLineage_bU {mode : CMode} {h : ForwardHistory n} (y : bSet mode h) (k : Fin 2) :
    sLineage mode h (.inr (.inl (y, .inl k))) = cUp h y.1 (nonOvSide mode h y.1) k := rfl

theorem sLineage_bT {mode : CMode} {h : ForwardHistory n} (y : bSet mode h)
    (t : TridSlot mode) :
    sLineage mode h (.inr (.inl (y, .inr t))) = (y.1.val, tridSlot mode t) := rfl

theorem sLineage_c {mode : CMode} {h : ForwardHistory n} (z : cSet mode h) (t : CSlot mode) :
    sLineage mode h (.inr (.inr (z, t))) = (z.1.val, tridSlot mode t) := rfl

theorem macroOfTrid_inl {mode : CMode} (gq gn : MacroClass) (k : Fin (qualCount mode)) :
    macroOfTrid gq gn (.inl k) = gq := rfl

theorem macroOfTrid_inr {mode : CMode} (gq gn : MacroClass) (k : Fin (3 - qualCount mode)) :
    macroOfTrid gq gn (.inr k) = gn := rfl

theorem macroOfA_inl {mode : CMode} (k : Fin 2) : macroOfA (mode := mode) (.inl k) = .aUp := rfl

theorem macroOfA_inr_inl {mode : CMode} (k : Fin 2) :
    macroOfA (mode := mode) (.inr (.inl k)) = .aUp := rfl

theorem macroOfA_inr_inr {mode : CMode} (t : TridSlot mode) :
    macroOfA (.inr (.inr t)) = macroOfTrid .aQual .aNqual t := rfl

theorem macroOfBSlot_inl {mode : CMode} (k : Fin 2) :
    macroOfBSlot (mode := mode) (.inl k) = .bUp := rfl

theorem macroOfBSlot_inr {mode : CMode} (t : TridSlot mode) :
    macroOfBSlot (.inr t) = macroOfTrid .bQual .bNqual t := rfl

theorem isQualMacro_def (m : MacroClass) :
    isQualMacro m = match m with | .aQual | .bQual | .cQual => true | _ => false := by
  cases m <;> rfl

theorem isTridMacro_def (m : MacroClass) :
    isTridMacro m = match m with | .aUp | .bUp | .dSlot => false | _ => true := by
  cases m <;> rfl

theorem singleDelta_def (m : MacroClass) :
    singleDelta m = match m with
      | .aUp => (-1, 1, 0) | .aQual | .aNqual => (-1, 0, 0) | .bUp => (0, -1, 1)
      | .bQual | .bNqual => (0, -1, 0) | .cQual | .cNqual => (0, 0, -1)
      | .dSlot => (0, 0, 0) := by
  cases m <;> rfl

theorem triBool_def (ht p0 p1 : Bool) :
    triBool ht p0 p1 =
      (if p0 && p1 then 1 else 0, if xor p0 p1 then 1 else 0, if ht && !p0 && !p1 then 1 else 0) :=
  rfl

theorem macroClassList_def :
    macroClassList =
      [.aUp, .aQual, .aNqual, .bUp, .bQual, .bNqual, .cQual, .cNqual, .dSlot] := rfl

end FreqPart

end LineagePartition

end Papers.arxiv_2204_07676
