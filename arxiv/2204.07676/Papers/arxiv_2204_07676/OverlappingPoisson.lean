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

import PaperLib.Probability.Distributions.PoissonFactorialLimit
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.LinearCombination
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Discrete

/-!
# Overlapping Sporadic Pattern `(b-i)`: Transition Tables, Moment Recurrence, and Poisson Limit

Formalizes the external-lineage partition, joint falling-factorial moment recurrence, moment
pumping, and joint/marginal Poisson limit laws for the overlapping height-`2` fringe pattern `(b-i)`
in random ranked tree-child networks under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_07676.five_overlapB1_add_four_nonOverlapB1_add_two_cherry_le`,
  `Papers.arxiv_2204_07676.sum_step_diag_b1Counts`,
  `Papers.arxiv_2204_07676.sum_step_offDiag_b1Counts`,
  `Papers.arxiv_2204_07676.sum_step_b1Counts`.
* `Papers.arxiv_2204_07676.mixedB1Moment`, `Papers.arxiv_2204_07676.mixedB1Remainder`,
  `Papers.arxiv_2204_07676.rec_mixedB1Moment`.
* `Papers.arxiv_2204_07676.asymptoticSim_mixedB1Moment`,
  `Papers.arxiv_2204_07676.tendsto_l1_overlapB1_forward`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_nonOverlapB1_cherry_forward`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_b1_cherry_forward`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_b1_forward`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_b1_cherry_forward_real`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_b1_forward_real`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`): Section 1
(, case `(b-i)`) and Section 3.

## Formalization Notes

Formalization note on Section 3 (, line 508 of `pattern-RTCN-sub.tex`): the
probability column of the first row (`A`, changes `-1, 0, 0`) prints `20an^2` for `20a/n^2`;
`sum_step_offDiag_b1Counts` proves the exact numerator `20a`.
-/

public section

namespace Papers.arxiv_2204_07676

open Asymptotics Filter Finset MeasureTheory PhylogeneticTree ProbabilityTheory Polynomial
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Disjoint External-Lineage Partition and Step-Transition Sums -/

section LineagePartition

variable {n : ℕ}

private def otherBSlot : LineageSlot → LineageSlot | .b0 => .b1 | _ => .b0
private def isBSlot : LineageSlot → Bool | .b0 | .b1 => true | _ => false
private def tridSlot : Fin 3 → LineageSlot | 0 => .o0 | 1 => .mid | 2 => .o1
private def cherSlot : Fin 2 → LineageSlot | 0 => .b0 | 1 => .b1

private lemma validSlot_isBranch_iff {ev : EventRecord} (hb : ev.isBranch = true)
    {s : LineageSlot} : ev.validSlot s = true ↔ s = .b0 ∨ s = .b1 :=
  ⟨fun hv ↦ by
     cases ev with
     | retic _ _ => simp at hb
     | initBranch | branch _ =>
       cases s with
       | b0 | b1 => simp
       | o0 | mid | o1 => exact False.elim (Bool.false_ne_true hv),
   fun hs ↦ EventRecord.validSlot_of_isBranch hb hs⟩

private lemma outSlots_of_isBranch {ev : EventRecord} (hb : ev.isBranch = true) :
    ev.outSlots = [.b0, .b1] := by cases ev with | retic _ _ => simp at hb | _ => rfl

private lemma restExt_branch_singleton {k : ℕ} (h : ForwardHistory k) (e : Fin (k - 1))
    (hb : (h.events e).isBranch = true) {s : LineageSlot} (hs : s = .b0 ∨ s = .b1) :
    restExt h e [s] = isExt h (e.val, otherBSlot s) := by
  rw [restExt_def, outSlots_of_isBranch hb]; rcases hs with rfl | rfl <;> simp [otherBSlot]

private lemma isPatternB1On_retic {k : ℕ} (h : ForwardHistory k) (e : Fin (k - 1))
    {p0 p1 : Lineage} (hev : h.events e = .retic p0 p1) (side : Fin 2) :
    isPatternB1On h e side =
      let p := if side = 0 then p0 else p1
      if hp : p.1 < k - 1 then
        isTrident h e && decide (p0.1 ≠ p1.1) &&
          (h.events ⟨p.1, hp⟩).isBranch && restExt h ⟨p.1, hp⟩ [p.2]
      else false := by
  rcases p0 with ⟨_, _⟩; rcases p1 with ⟨_, _⟩
  rw [isPatternB1On_def, hev]; cases isTrident h e <;> fin_cases side <;> simp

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

private def b1Par (h : ForwardHistory n) (e : Fin (n - 1)) (side : Fin 2) : Lineage :=
  match h.events e with | .retic p0 p1 => if side = 0 then p0 else p1 | _ => (0, .b0)

private def b1Up (h : ForwardHistory n) (e : Fin (n - 1)) (side : Fin 2) : Lineage :=
  let p := b1Par h e side; (p.1, otherBSlot p.2)

private lemma isPatternB1On_spec {h : ForwardHistory n} {e : Fin (n - 1)} {side : Fin 2}
    (hb : isPatternB1On h e side = true) :
    isTrident h e = true ∧ isExt h (b1Up h e side) = true ∧ isBSlot (b1Up h e side).2 = true ∧
      (∀ ec : Fin (n - 1), isCherry h ec = true → (b1Up h e side).1 ≠ ec.val) ∧
      ((b1Par h e side).2 = .b0 ∨ (b1Par h e side).2 = .b1) ∧
      ∃ q : Lineage, h.events e =
        (if side = 0 then .retic (b1Par h e side) q else .retic q (b1Par h e side)) := by
  cases hev : h.events e with
  | initBranch | branch _ =>
    rw [isPatternB1On_def, hev] at hb; cases isTrident h e <;> simp at hb
  | retic p0 p1 =>
    rw [isPatternB1On_retic h e hev side] at hb
    have hpar : b1Par h e side = if side = 0 then p0 else p1 := by simp [b1Par, hev]
    have hmem : b1Par h e side ∈ (h.events e).parents := by
      rw [hev, hpar]; fin_cases side <;> [exact .head _; exact .tail _ (.head _)]
    have hp : (b1Par h e side).1 < n - 1 := Nat.lt_trans (h.event_parent_lt e hmem) e.isLt
    rw [← hpar, dite_eq_left_of_eq_true (eq_true hp)] at hb
    simp only [Bool.and_eq_true, and_assoc] at hb
    have hslot := (validSlot_isBranch_iff hb.2.2.1).mp (h.event_parent_validSlot e hmem)
    rw [restExt_branch_singleton h ⟨(b1Par h e side).1, hp⟩ hb.2.2.1 hslot] at hb
    have hnot := not_isExt_of_mem_parents h e hmem
    refine ⟨hb.1, hb.2.2.2, by rcases hslot with h0 | h0 <;> simp [b1Up, h0, otherBSlot, isBSlot],
      fun ec hec hEq ↦ ?_, hslot, if side = 0 then p1 else p0, by
        fin_cases side <;> simp [b1Par, hev]⟩
    have hch := (isCherry_eq_true_iff h ec).mp hec; dsimp only [b1Up] at hEq
    rcases hslot with hs | hs <;>
      [have hp0 : b1Par h e side = (ec.val, .b0) := Prod.ext hEq hs;
       have hp0 : b1Par h e side = (ec.val, .b1) := Prod.ext hEq hs] <;> simp_all

private lemma b1Up_inj {h : ForwardHistory n} {e e' : Fin (n - 1)} {side side' : Fin 2}
    (hb : isPatternB1On h e side = true) (hb' : isPatternB1On h e' side' = true)
    (hEq : b1Up h e side = b1Up h e' side') : e = e' ∧ side = side' := by
  obtain ⟨_, _, _, _, hs, _, hev⟩ := isPatternB1On_spec hb
  obtain ⟨_, _, _, _, hs', _, hev'⟩ := isPatternB1On_spec hb'
  rw [b1Up, b1Up, Prod.mk.injEq] at hEq
  have hp_eq : b1Par h e side = b1Par h e' side' := Prod.ext hEq.1 <| by
    rcases hs with h0 | h0 <;> rcases hs' with h1 | h1 <;> simp_all [otherBSlot]
  have hm : b1Par h e side ∈ (h.events e).parents := by
    rw [hev]; fin_cases side <;> [exact .head _; exact .tail _ (.head _)]
  obtain ⟨_, _, huniq⟩ := h.lineage_unique_consumer
    ⟨(b1Par h e side).1, Nat.lt_trans (h.event_parent_lt e hm) e.isLt⟩ (b1Par h e side).2
    (h.event_parent_validSlot e hm)
  have hcons (k : Fin (n - 1)) (sd : Fin 2) {p b : Lineage}
      (hk : h.events k = if sd = 0 then .retic p b else .retic b p) :
      ∃ v : ForwardHistory.ForwardVertex h,
        v.1 = (if sd = 0 then .reticLeft k else .reticRight k) ∧ h.consumes p v := by
    fin_cases sd <;> exact ⟨⟨_, by change (h.events k).isRetic = true; rw [hk]; rfl⟩, rfl, ⟨b, hk⟩⟩
  obtain ⟨v1, hv1, hc1⟩ := hcons e side hev; obtain ⟨v2, hv2, hc2⟩ := hcons e' side' hev'
  have hv := hv1.symm.trans ((congrArg Subtype.val ((huniq _ hc1).trans
    (huniq _ (by simpa only [hp_eq] using hc2)).symm)).trans hv2)
  fin_cases side <;> fin_cases side' <;>
    first | (cases hv; exact ⟨rfl, rfl⟩) | exact absurd hv (by simp)

private def nonOvSide (h : ForwardHistory n) (e : Fin (n - 1)) : Fin 2 :=
  if isPatternB1On h e 0 then 0 else 1

private lemma isPatternB1On_nonOvSide {h : ForwardHistory n} {e : Fin (n - 1)}
    (hb : isNonOverlapB1 h e = true) (side : Fin 2) :
    isPatternB1On h e side = decide (side = nonOvSide h e) := by
  rw [isNonOverlapB1_def] at hb; dsimp only [nonOvSide]
  by_cases h0 : isPatternB1On h e 0 = true <;> by_cases h1 : isPatternB1On h e 1 = true <;>
    fin_cases side <;> simp_all

private abbrev aSet (h : ForwardHistory n) := Finset.univ.filter fun e ↦ isOverlapB1 h e = true
private abbrev bSet (h : ForwardHistory n) := Finset.univ.filter fun e ↦ isNonOverlapB1 h e = true
private abbrev cSet (h : ForwardHistory n) := Finset.univ.filter fun e ↦ isCherry h e = true

private lemma card_aSet (h : ForwardHistory n) : #(aSet h) = countOverlapB1 h := by
  simp [countOverlapB1_def]
private lemma card_bSet (h : ForwardHistory n) : #(bSet h) = countNonOverlapB1 h := by
  simp [countNonOverlapB1_def]
private lemma card_cSet (h : ForwardHistory n) : #(cSet h) = cherryCount h := by
  rw [cherryCount_def, Finset.card_filter]

private lemma isPatternB1On_aSet {h : ForwardHistory n} (x : aSet h) (s : Fin 2) :
    isPatternB1On h x.1 s = true := by
  have hx := (Finset.mem_filter.mp x.2).2; rw [isOverlapB1_def, Bool.and_eq_true] at hx
  fin_cases s <;> [exact hx.1; exact hx.2]
private lemma isPatternB1On_bSet {h : ForwardHistory n} (y : bSet h) :
    isPatternB1On h y.1 (nonOvSide h y.1) = true := by
  simpa using isPatternB1On_nonOvSide (Finset.mem_filter.mp y.2).2 (nonOvSide h y.1)
private lemma disj_ab {h : ForwardHistory n} (x : aSet h) (y : bSet h) : x.1 ≠ y.1 := fun hc ↦ by
  have hA := (Finset.mem_filter.mp x.2).2
  have hB : isNonOverlapB1 h x.1 = true := hc ▸ (Finset.mem_filter.mp y.2).2
  rw [isOverlapB1_def] at hA; rw [isNonOverlapB1_def] at hB
  cases h0 : isPatternB1On h x.1 0 <;> cases h1 : isPatternB1On h x.1 1 <;> simp_all

private abbrev SRole (h : ForwardHistory n) : Type :=
  (aSet h × Fin 2) ⊕ (aSet h × Fin 3) ⊕ (bSet h × Fin 4) ⊕ (cSet h × Fin 2)

private lemma card_sRole (h : ForwardHistory n) : Fintype.card (SRole h) =
    5 * countOverlapB1 h + 4 * countNonOverlapB1 h + 2 * cherryCount h := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    card_aSet, card_bSet, card_cSet]; omega

private def bSlot (h : ForwardHistory n) (y : bSet h) (k : Fin 4) : Lineage :=
  if hk : k = 0 then b1Up h y.1 (nonOvSide h y.1) else (y.1.val, tridSlot ⟨k.val - 1, by omega⟩)

private def sLineage (h : ForwardHistory n) : SRole h → Lineage
  | .inl (x, s) => b1Up h x.1 s | .inr (.inl (x, s)) => (x.1.val, tridSlot s)
  | .inr (.inr (.inl (y, k))) => bSlot h y k | .inr (.inr (.inr (z, s))) => (z.1.val, cherSlot s)

private lemma isExt_sLineage (h : ForwardHistory n) (r : SRole h) :
    isExt h (sLineage h r) = true := by
  rcases r with ⟨x, s⟩ | ⟨x, s⟩ | ⟨y, k⟩ | ⟨z, s⟩
  · exact (isPatternB1On_spec (isPatternB1On_aSet x s)).2.1
  · have ht := (isTrident_eq_true_iff h x.1).mp (isPatternB1On_spec (isPatternB1On_aSet x 0)).1
    fin_cases s <;> simp [sLineage, tridSlot, ht]
  · have hb := isPatternB1On_spec (isPatternB1On_bSet y)
    have ht := (isTrident_eq_true_iff h y.1).mp hb.1
    fin_cases k <;> simp [sLineage, bSlot, tridSlot, hb.2.1, ht]
  · have hz := (isCherry_eq_true_iff h z.1).mp (Finset.mem_filter.mp z.2).2
    fin_cases s <;> simp [sLineage, cherSlot, hz]

private lemma sLineage_injective (h : ForwardHistory n) : Function.Injective (sLineage h) := by
  let br : SRole h → Bool
    | .inl _ | .inr (.inr (.inr _)) => true
    | .inr (.inl _) => false
    | .inr (.inr (.inl (_, k))) => decide (k = 0)
  have hbr : ∀ r, isBSlot (sLineage h r).2 = br r := fun r ↦ by
    rcases r with ⟨x, s⟩ | ⟨x, s⟩ | ⟨y, k⟩ | ⟨z, s⟩
    · exact (isPatternB1On_spec (isPatternB1On_aSet x s)).2.2.1
    · fin_cases s <;> rfl
    · fin_cases k <;> [exact (isPatternB1On_spec (isPatternB1On_bSet y)).2.2.1; rfl; rfl; rfl]
    · fin_cases s <;> rfl
  have hnotC (e : Fin (n - 1)) (sd : Fin 2) (hb : isPatternB1On h e sd = true)
      (z : cSet h) (hEq : (b1Up h e sd).1 = z.1.val) : False :=
    (isPatternB1On_spec hb).2.2.2.1 z.1 (Finset.mem_filter.mp z.2).2 hEq
  have htr : Function.Injective tridSlot := by decide
  have hch : Function.Injective cherSlot := by decide
  intro r1 r2 hEq
  have hsl := (hbr r1).symm.trans ((congrArg (fun l : Lineage ↦ isBSlot l.2) hEq).trans (hbr r2))
  rcases r1 with ⟨x1, s1⟩ | ⟨x1, s1⟩ | ⟨y1, k1⟩ | ⟨z1, s1⟩ <;>
    rcases r2 with ⟨x2, s2⟩ | ⟨x2, s2⟩ | ⟨y2, k2⟩ | ⟨z2, s2⟩
  · obtain ⟨h1, h2⟩ := b1Up_inj (isPatternB1On_aSet _ _) (isPatternB1On_aSet _ _) hEq
    exact congrArg Sum.inl (Prod.ext (Subtype.ext h1) h2)
  · cases hsl
  · have hk2 : k2 = 0 := by simpa [br] using hsl.symm
    subst hk2; simp only [sLineage, bSlot, ↓reduceDIte] at hEq
    exact (disj_ab _ _ (b1Up_inj (isPatternB1On_aSet _ _) (isPatternB1On_bSet _) hEq).1).elim
  · exact (hnotC _ _ (isPatternB1On_aSet _ _) _ (congrArg Prod.fst hEq)).elim
  · cases hsl
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
    exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Subtype.ext (Fin.ext h1)) (htr h2))
  · have hk2 : k2 ≠ 0 := by simpa [br] using hsl.symm
    simp only [sLineage, bSlot, hk2, ↓reduceDIte] at hEq
    exact (disj_ab _ _ (Fin.ext (Prod.mk.inj hEq).1)).elim
  · cases hsl
  · have hk1 : k1 = 0 := by simpa [br] using hsl
    subst hk1; simp only [sLineage, bSlot, ↓reduceDIte] at hEq
    exact (disj_ab _ _ (b1Up_inj (isPatternB1On_aSet _ _) (isPatternB1On_bSet _) hEq.symm).1).elim
  · have hk1 : k1 ≠ 0 := by simpa [br] using hsl
    simp only [sLineage, bSlot, hk1, ↓reduceDIte] at hEq
    exact (disj_ab _ _ (Fin.ext (Prod.mk.inj hEq).1.symm)).elim
  · by_cases hk1 : k1 = 0 <;> by_cases hk2 : k2 = 0
    · subst hk1; subst hk2; simp only [sLineage, bSlot, ↓reduceDIte] at hEq
      exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) <| Prod.ext
        (Subtype.ext (b1Up_inj (isPatternB1On_bSet _) (isPatternB1On_bSet _) hEq).1) rfl
    · simp_all [br]
    · simp_all [br]
    · simp only [sLineage, bSlot, hk1, hk2, ↓reduceDIte] at hEq
      obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      have hkv : (⟨k1.val - 1, by omega⟩ : Fin 3).val = (⟨k2.val - 1, by omega⟩ : Fin 3).val :=
        congrArg Fin.val (htr h2)
      have hk10 : k1.val ≠ 0 := Fin.val_ne_of_ne hk1
      have hk20 : k2.val ≠ 0 := Fin.val_ne_of_ne hk2
      have hk : k1 = k2 := Fin.ext (by dsimp only at hkv; omega)
      exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Prod.ext (Subtype.ext (Fin.ext h1)) hk)
  · have hk1 : k1 = 0 := by simpa [br] using hsl
    subst hk1; exact (hnotC _ _ (isPatternB1On_bSet _) _ (congrArg Prod.fst hEq)).elim
  · exact (hnotC _ _ (isPatternB1On_aSet _ _) _ (congrArg Prod.fst hEq).symm).elim
  · cases hsl
  · have hk2 : k2 = 0 := by simpa [br] using hsl.symm
    subst hk2; exact (hnotC _ _ (isPatternB1On_bSet _) _ (congrArg Prod.fst hEq).symm).elim
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
    exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Prod.ext (Subtype.ext (Fin.ext h1)) (hch h2))

private noncomputable def embedS (h : ForwardHistory n) (r : SRole h) : Fin n :=
  extIndexOf h (sLineage h r) (isExt_sLineage h r)

private lemma embedS_injective (h : ForwardHistory n) : Function.Injective (embedS h) :=
  fun _ _ hEq ↦ sLineage_injective h <| (extLineages_extIndexOf h _ _).symm.trans
    ((congrArg h.extLineages hEq).trans (extLineages_extIndexOf h _ _))

/-- Disjoint external-lineage ownership bound for pattern `(b-i)`: in any `h : ForwardHistory n`,
overlapping height-`3` patterns (`countOverlapB1 h`), non-overlapping `(b-i)` patterns
(`countNonOverlapB1 h`), and cherries (`cherryCount h`) own `5`, `4`, and `2` pairwise disjoint
external lineages respectively. -/
theorem five_overlapB1_add_four_nonOverlapB1_add_two_cherry_le (h : ForwardHistory n) :
    5 * countOverlapB1 h + 4 * countNonOverlapB1 h + 2 * cherryCount h ≤ n := by
  have hle := Fintype.card_le_of_injective (embedS h) (embedS_injective h)
  rwa [card_sRole, Fintype.card_fin] at hle

private noncomputable def dSet (h : ForwardHistory n) : Finset (Fin n) :=
  Finset.univ \ Finset.univ.image (embedS h)

private lemma card_dSet (h : ForwardHistory n) :
    #(dSet h) = n - 5 * countOverlapB1 h - 4 * countNonOverlapB1 h - 2 * cherryCount h := by
  rw [dSet, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ (embedS_injective h), Finset.card_univ, card_sRole]; omega

private abbrev Role (h : ForwardHistory n) : Type := SRole h ⊕ dSet h

private noncomputable def roleEquiv (h : ForwardHistory n) : Role h ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (embedS h) Subtype.val) <| by
    refine ⟨fun u1 u2 hEq ↦ ?_, fun m ↦ ?_⟩
    · rcases u1 with r1 | w1 <;> rcases u2 with r2 | w2
      · exact congrArg Sum.inl (embedS_injective h hEq)
      · exact ((Finset.mem_sdiff.mp w2.2).2 (Finset.mem_image.mpr ⟨r1, mem_univ _, hEq⟩)).elim
      · exact ((Finset.mem_sdiff.mp w1.2).2 (Finset.mem_image.mpr ⟨r2, mem_univ _, hEq.symm⟩)).elim
      · exact congrArg Sum.inr (Subtype.ext hEq)
    · by_cases hm : m ∈ Finset.univ.image (embedS h)
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hm; exact ⟨.inl r, rfl⟩
      · exact ⟨.inr ⟨m, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm⟩⟩, rfl⟩

private lemma extLineages_roleEquiv_iff (h : ForwardHistory n) (u : Role h) (r : SRole h) :
    h.extLineages (roleEquiv h u) = sLineage h r ↔ u = .inl r := by
  have h1 : roleEquiv h (.inl r) = embedS h r := rfl
  rw [← extLineages_extIndexOf h (sLineage h r) (isExt_sLineage h r), ← embedS, ← h1,
    h.extLineages_injective.eq_iff, (roleEquiv h).injective.eq_iff]

private inductive RTag (h : ForwardHistory n) : Type
  | aU (x : aSet h) | aT (x : aSet h) | bB (y : bSet h) | cC (z : cSet h) | dD

private def rTag (h : ForwardHistory n) : Role h → RTag h
  | .inl (.inl (x, _)) => .aU x | .inl (.inr (.inl (x, _))) => .aT x
  | .inl (.inr (.inr (.inl (y, _)))) => .bB y | .inl (.inr (.inr (.inr (z, _)))) => .cC z
  | .inr _ => .dD

private def tagAU? {h : ForwardHistory n} : RTag h → Option (aSet h)
  | .aU x => some x | _ => none
private def tagA? {h : ForwardHistory n} : RTag h → Option (aSet h)
  | .aU x | .aT x => some x | _ => none
private def tagB? {h : ForwardHistory n} : RTag h → Option (bSet h)
  | .bB y => some y | _ => none
private def tagC? {h : ForwardHistory n} : RTag h → Option (cSet h)
  | .cC z => some z | _ => none

private lemma sum_rTag (h : ForwardHistory n) (Φ : RTag h → ℝ) :
    (∑ u : Role h, Φ (rTag h u)) =
      2 * (∑ x : aSet h, Φ (.aU x)) + 3 * (∑ x : aSet h, Φ (.aT x)) +
      4 * (∑ y : bSet h, Φ (.bB y)) + 2 * (∑ z : cSet h, Φ (.cC z)) +
      ((n - 5 * countOverlapB1 h - 4 * countNonOverlapB1 h - 2 * cherryCount h : ℕ) : ℝ) *
        Φ .dD := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, rTag, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_coe, card_dSet, nsmul_eq_mul, Nat.cast_ofNat,
    ← Finset.mul_sum]; ring

private lemma isPatternB1On_step_lt (h : ForwardHistory n) (i j : Fin n)
    (e : Fin (n - 1)) (side : Fin 2) :
    isPatternB1On (h.step (i, j)) ⟨e.val, by have := h.two_le; omega⟩ side =
      (isPatternB1On h e side &&
        decide (h.extLineages i ≠ (e.val, .o0) ∧ h.extLineages i ≠ (e.val, .mid) ∧
          h.extLineages i ≠ (e.val, .o1) ∧ h.extLineages j ≠ (e.val, .o0) ∧
          h.extLineages j ≠ (e.val, .mid) ∧ h.extLineages j ≠ (e.val, .o1)) &&
        decide (h.extLineages i ≠ b1Up h e side ∧ h.extLineages j ≠ b1Up h e side)) := by
  let e' : Fin n := ⟨e.val, by have := h.two_le; omega⟩
  cases hev : h.events e with
  | initBranch | branch _ =>
    rw [isPatternB1On_def, isPatternB1On_def, ForwardHistory.events_step_lt h i j e' e.isLt, hev]
    cases isTrident (h.step (i, j)) e' <;> cases isTrident h e <;> simp
  | retic p0 p1 =>
    rw [isPatternB1On_retic (h.step (i, j)) e'
        ((ForwardHistory.events_step_lt h i j e' e.isLt).trans hev) side,
      isPatternB1On_retic h e hev side]
    have hside (p : Lineage) (hmem : p ∈ (h.events e).parents) :
        (if hp' : p.1 < (n + 1) - 1 then
            isTrident (h.step (i, j)) e' && decide (p0.1 ≠ p1.1) &&
              ((h.step (i, j)).events ⟨p.1, hp'⟩).isBranch &&
              restExt (h.step (i, j)) ⟨p.1, hp'⟩ [p.2]
          else false) =
        ((if hp : p.1 < n - 1 then
            isTrident h e && decide (p0.1 ≠ p1.1) &&
              (h.events ⟨p.1, hp⟩).isBranch && restExt h ⟨p.1, hp⟩ [p.2]
          else false) &&
          decide (h.extLineages i ≠ (e.val, .o0) ∧ h.extLineages i ≠ (e.val, .mid) ∧
            h.extLineages i ≠ (e.val, .o1) ∧ h.extLineages j ≠ (e.val, .o0) ∧
            h.extLineages j ≠ (e.val, .mid) ∧ h.extLineages j ≠ (e.val, .o1)) &&
          decide (h.extLineages i ≠ (p.1, otherBSlot p.2) ∧
            h.extLineages j ≠ (p.1, otherBSlot p.2))) := by
      have hp : p.1 < n - 1 := Nat.lt_trans (h.event_parent_lt e hmem) e.isLt
      have hp' : p.1 < (n + 1) - 1 := by omega
      simp only [hp', hp, ↓reduceDIte, isTrident_step_lt h i j e' e.isLt,
        ForwardHistory.events_step_lt h i j ⟨p.1, hp'⟩ hp]
      cases hbr : (h.events ⟨p.1, hp⟩).isBranch; · simp
      · have hslot := (validSlot_isBranch_iff hbr).mp (h.event_parent_validSlot e hmem)
        rw [Bool.eq_iff_iff, restExt_step_lt h i j ⟨p.1, hp'⟩ hp [p.2], outSlots_of_isBranch hbr]
        simp only [e', Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        rcases hslot with hs | hs <;> simp [hs, otherBSlot] <;> tauto
    have hub : b1Up h e side =
        ((if side = 0 then p0 else p1).1, otherBSlot (if side = 0 then p0 else p1).2) := by
      simp [b1Up, b1Par, hev]
    rw [hub]; fin_cases side
    · exact hside p0 (by rw [hev]; exact List.Mem.head _)
    · exact hside p1 (by rw [hev]; exact List.Mem.tail _ (List.Mem.head _))

private lemma extLineages_fst_eq_cSet_iff (h : ForwardHistory n) (u : Role h) (z : cSet h) :
    (h.extLineages (roleEquiv h u)).1 = z.1.val ↔ tagC? (rTag h u) = some z := by
  constructor
  · intro hfst
    have hval := h.extLineages_validSlot (roleEquiv h u)
    rw [show (⟨(h.extLineages (roleEquiv h u)).1, h.extLineages_fst_lt _⟩ : Fin (n - 1)) =
      z.1 from Fin.ext hfst] at hval
    have hbr := ((isCherry_eq_true_iff h z.1).mp (Finset.mem_filter.mp z.2).2).1
    rcases (validSlot_isBranch_iff hbr).mp hval with hs | hs
    · have h0 := (extLineages_roleEquiv_iff h u (.inr (.inr (.inr (z, 0))))).mp (Prod.ext hfst hs)
      simp [h0, rTag, tagC?]
    · have h0 := (extLineages_roleEquiv_iff h u (.inr (.inr (.inr (z, 1))))).mp (Prod.ext hfst hs)
      simp [h0, rTag, tagC?]
  · intro hc
    rcases u with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨z', s⟩) | _ <;>
      simp only [rTag, tagC?, Option.some.injEq, reduceCtorEq] at hc
    subst hc
    exact congrArg Prod.fst <| (extLineages_roleEquiv_iff h _ (.inr (.inr (.inr (z', s))))).mpr rfl

private lemma isPatternB1On_step_last (h : ForwardHistory n) (u v : Role h) (side : Fin 2) :
    isPatternB1On (h.step (roleEquiv h u, roleEquiv h v))
      ⟨n - 1, by have := h.two_le; omega⟩ side =
      match tagC? (rTag h (if side = 0 then u else v)) with
      | some z => decide (tagC? (rTag h (if side = 0 then v else u)) ≠ some z) | none => false := by
  let i := roleEquiv h u; let j := roleEquiv h v
  by_cases huv : u = v
  · subst huv; rw [isPatternB1On_def, isTrident_step_last, decide_eq_false (not_not.mpr rfl)]
    simp only [ite_self]; cases tagC? (rTag h u) <;> simp
  · have hij : i ≠ j := (roleEquiv h).injective.ne huv
    have hev : (h.step (i, j)).events ⟨n - 1, by have := h.two_le; omega⟩ =
        .retic (h.extLineages i) (h.extLineages j) := by
      rw [ForwardHistory.events_step_last]; simp [hij]
    rw [isPatternB1On_retic _ _ hev side, isTrident_step_last, decide_eq_true hij]
    let w := if side = 0 then u else v; let w' := if side = 0 then v else u
    let m := roleEquiv h w; let m' := roleEquiv h w'
    have hm : (if side = 0 then h.extLineages i else h.extLineages j) = h.extLineages m := by
      fin_cases side <;> rfl
    have hlt := h.extLineages_fst_lt m; have hlt' : (h.extLineages m).1 < (n + 1) - 1 := by omega
    have hfst_ne : ((h.extLineages i).1 ≠ (h.extLineages j).1) ↔
        (h.extLineages m').1 ≠ (h.extLineages m).1 := by
      fin_cases side <;> [exact ne_comm; exact Iff.rfl]
    dsimp only; rw [hm, dite_eq_left_of_eq_true (eq_true hlt'),
      ForwardHistory.events_step_lt h i j ⟨(h.extLineages m).1, hlt'⟩ hlt,
      restExt_step_lt h i j ⟨(h.extLineages m).1, hlt'⟩ hlt [(h.extLineages m).2], Bool.eq_iff_iff]
    simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, and_assoc, hfst_ne]
    let ec : Fin (n - 1) := ⟨(h.extLineages m).1, hlt⟩
    change ((h.extLineages m').1 ≠ (h.extLineages m).1 ∧ (h.events ec).isBranch = true ∧
        restExt h ec [(h.extLineages m).2] = true ∧
        ∀ s ∈ (h.events ec).outSlots, s ∉ [(h.extLineages m).2] →
          h.extLineages i ≠ (ec.val, s) ∧ h.extLineages j ≠ (ec.val, s)) ↔
      (match tagC? (rTag h w) with | some z => decide (tagC? (rTag h w') ≠ some z) | none => false)
        = true
    constructor
    · rintro ⟨hne_fst, hbr, hrest, _⟩
      have hslot := (validSlot_isBranch_iff hbr).mp (h.extLineages_validSlot m)
      rw [restExt_branch_singleton h ec hbr hslot] at hrest
      have hch : isCherry h ec = true := by
        rw [isCherry_eq_true_iff]
        have hex_m : isExt h (ec.val, (h.extLineages m).2) = true := isExt_extLineages h m
        exact ⟨hbr, by rcases hslot with hs | hs <;> simp_all [otherBSlot]⟩
      let z : cSet h := ⟨ec, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩⟩
      rw [(extLineages_fst_eq_cSet_iff h w z).mp rfl]; simp only [decide_eq_true_eq]
      exact mt (extLineages_fst_eq_cSet_iff h w' z).mpr hne_fst
    · intro hrhs; cases hw : tagC? (rTag h w) with
      | none => simp [hw] at hrhs
      | some z =>
        rw [hw, decide_eq_true_eq] at hrhs
        have hfst_w : (h.extLineages m).1 = z.1.val := (extLineages_fst_eq_cSet_iff h w z).mpr hw
        have hec : ec = z.1 := Fin.ext hfst_w
        have hch := (isCherry_eq_true_iff h z.1).mp (Finset.mem_filter.mp z.2).2
        have hbr : (h.events ec).isBranch = true := hec ▸ hch.1
        have hslot := (validSlot_isBranch_iff hbr).mp (h.extLineages_validSlot m)
        have hne_fst : (h.extLineages m').1 ≠ (h.extLineages m).1 := by
          rw [hfst_w]; exact mt (extLineages_fst_eq_cSet_iff h w' z).mp hrhs
        refine ⟨hne_fst, hbr, ?_, fun s' _ hs_not ↦ ?_⟩
        · rw [restExt_branch_singleton h ec hbr hslot, hec]
          rcases hslot with hs | hs <;> simp [hs, otherBSlot, hch.2]
        · have h1 : h.extLineages m ≠ (ec.val, s') := fun hc ↦
            hs_not (List.mem_singleton.mpr (Prod.mk.inj hc).2.symm)
          have h2 : h.extLineages m' ≠ (ec.val, s') := fun hc ↦ hne_fst (Prod.mk.inj hc).1
          fin_cases side <;> [exact ⟨h1, h2⟩; exact ⟨h2, h1⟩]

private def avoidTwo (m : ℕ) {α : Type*} [DecidableEq α] (o1 o2 : Option α) : ℕ :=
  match o1, o2 with
  | none, none => m | some _, none | none, some _ => m - 1
  | some x, some y => if x = y then m - 1 else m - 2

private lemma sum_pred_avoid_two {p q : Fin (n - 1) → Bool}
    (o1 o2 : Option (Finset.univ.filter fun e ↦ p e = true))
    (hq0 : ∀ e, p e = false → q e = false)
    (hq1 : ∀ x : Finset.univ.filter (fun e ↦ p e = true),
      q x.1 = true ↔ o1 ≠ some x ∧ o2 ≠ some x) :
    (∑ e : Fin (n - 1), if q e then 1 else 0) =
      avoidTwo #(Finset.univ.filter fun e ↦ p e = true) o1 o2 := by
  let S := Finset.univ.filter fun e : Fin (n - 1) ↦ p e = true
  have hcard : #(Finset.univ.filter fun x : S ↦ o1 ≠ some x ∧ o2 ≠ some x) = avoidTwo #S o1 o2 := by
    have hsub (x : S) : (Finset.univ.filter fun z : S ↦ some x ≠ some z) = Finset.univ.erase x := by
      ext z; simp [ne_comm]
    rcases o1 with _ | x <;> rcases o2 with _ | y <;> simp only [avoidTwo]
    · simp
    · simpa [Finset.card_univ, Fintype.card_coe] using congrArg Finset.card (hsub y)
    · simpa [Finset.card_univ, Fintype.card_coe] using congrArg Finset.card (hsub x)
    · by_cases hxy : x = y
      · subst hxy; simpa [Finset.card_univ, Fintype.card_coe] using congrArg Finset.card (hsub x)
      · rw [ite_eq_right hxy, show (Finset.univ.filter fun z : S ↦ some x ≠ some z ∧
          some y ≠ some z) = (Finset.univ.erase x).erase y by ext z; simp [ne_comm, and_comm],
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩),
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_coe]
        dsimp only [S]; omega
  have hsub : (∑ e : Fin (n - 1), if q e then 1 else 0) = ∑ x : S, if q x.1 then 1 else 0 := by
    rw [← Finset.sum_subtype S (fun _ ↦ Iff.rfl) (fun e ↦ if q e then 1 else 0)]
    exact (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ by
      simp [hq0 e (by simpa [S] using he)]).symm
  rw [hsub, ← hcard, Finset.card_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : o1 ≠ some x ∧ o2 ≠ some x <;>
    [simp [hx, (hq1 x).mpr hx]; simp [hx, mt (hq1 x).mp hx]]

private lemma cherryCount_step_role (h : ForwardHistory n) (u v : Role h) :
    cherryCount (h.step (roleEquiv h u, roleEquiv h v)) =
      avoidTwo (cherryCount h) (tagC? (rTag h u)) (tagC? (rTag h v)) +
        if roleEquiv h u = roleEquiv h v then 1 else 0 := by
  let i := roleEquiv h u; let j := roleEquiv h v
  have hhit (z : cSet h) (w : Role h) :
      (h.extLineages (roleEquiv h w) ≠ (z.1.val, .b0) ∧
        h.extLineages (roleEquiv h w) ≠ (z.1.val, .b1)) ↔ tagC? (rTag h w) ≠ some z := by
    have hz0 := (extLineages_roleEquiv_iff h w (.inr (.inr (.inr (z, 0))))).not
    have hz1 := (extLineages_roleEquiv_iff h w (.inr (.inr (.inr (z, 1))))).not
    change h.extLineages (roleEquiv h w) ≠ (z.1.val, .b0) ↔ w ≠ .inl (.inr (.inr (.inr (z, 0))))
      at hz0
    change h.extLineages (roleEquiv h w) ≠ (z.1.val, .b1) ↔ w ≠ .inl (.inr (.inr (.inr (z, 1))))
      at hz1
    rw [hz0, hz1, ← Fin.forall_fin_two (p := fun s ↦ w ≠ .inl (.inr (.inr (.inr (z, s)))))]
    rcases w with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | _ <;> simp [rTag, tagC?]
  rw [cherryCount_def, sum_fin_split_last (by have := h.two_le; omega), ← card_cSet h]
  have hlast : isCherry (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩ = decide (i = j) := by
    simp [i, j]
  change (∑ e : Fin (n - 1), _) + (if isCherry (h.step (i, j)) ⟨n - 1, _⟩ = true then 1 else 0) = _
  rw [hlast]; congr 1
  · exact sum_pred_avoid_two (tagC? (rTag h u)) (tagC? (rTag h v))
      (fun e he ↦ by rw [isCherry_step_lt h i j _ e.isLt, he]; rfl)
      (fun z ↦ by
        rw [isCherry_step_lt h i j _ z.1.isLt, (Finset.mem_filter.mp z.2).2, Bool.true_and,
          decide_eq_true_eq, ← hhit z u, ← hhit z v]; dsimp only [i, j]; tauto)
  · by_cases hij : roleEquiv h u = roleEquiv h v <;> simp [i, j, hij]

private lemma trid_avoid_iff (h : ForwardHistory n) (e : Fin (n - 1)) (r : Fin 3 → SRole h)
    (hr : ∀ s : Fin 3, sLineage h (r s) = (e.val, tridSlot s)) (w : Role h) :
    (h.extLineages (roleEquiv h w) ≠ (e.val, .o0) ∧
      h.extLineages (roleEquiv h w) ≠ (e.val, .mid) ∧
      h.extLineages (roleEquiv h w) ≠ (e.val, .o1)) ↔ ∀ s : Fin 3, w ≠ .inl (r s) := by
  have hs (k : Fin 3) : h.extLineages (roleEquiv h w) ≠ (e.val, tridSlot k) ↔ w ≠ .inl (r k) := by
    rw [← hr k]; exact (extLineages_roleEquiv_iff h w (r k)).not
  exact ⟨fun ⟨h0, h1, h2⟩ s ↦ (hs s).mp (by fin_cases s <;> assumption),
    fun H ↦ ⟨(hs 0).mpr (H 0), (hs 1).mpr (H 1), (hs 2).mpr (H 2)⟩⟩

private lemma isPatternB1On_step_aSet (h : ForwardHistory n) (u v : Role h)
    (x : aSet h) (side : Fin 2) :
    isPatternB1On (h.step (roleEquiv h u, roleEquiv h v))
        ⟨x.1.val, by have := h.two_le; omega⟩ side = true ↔
      (∀ s : Fin 3, u ≠ .inl (.inr (.inl (x, s))) ∧ v ≠ .inl (.inr (.inl (x, s)))) ∧
        u ≠ .inl (.inl (x, side)) ∧ v ≠ .inl (.inl (x, side)) := by
  rw [isPatternB1On_step_lt, isPatternB1On_aSet x side, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  have htu := trid_avoid_iff h x.1 (fun s ↦ .inr (.inl (x, s))) (fun _ ↦ rfl) u
  have htv := trid_avoid_iff h x.1 (fun s ↦ .inr (.inl (x, s))) (fun _ ↦ rfl) v
  have hu := (extLineages_roleEquiv_iff h u (.inl (x, side))).not
  have hv := (extLineages_roleEquiv_iff h v (.inl (x, side))).not
  dsimp only [sLineage] at hu hv
  exact ⟨fun ⟨⟨a1, a2, a3, b1, b2, b3⟩, hu', hv'⟩ ↦
      ⟨fun s ↦ ⟨htu.mp ⟨a1, a2, a3⟩ s, htv.mp ⟨b1, b2, b3⟩ s⟩, hu.mp hu', hv.mp hv'⟩,
    fun ⟨hs, hu', hv'⟩ ↦
      let ⟨a1, a2, a3⟩ := htu.mpr fun s ↦ (hs s).1
      let ⟨b1, b2, b3⟩ := htv.mpr fun s ↦ (hs s).2
      ⟨⟨a1, a2, a3, b1, b2, b3⟩, hu.mpr hu', hv.mpr hv'⟩⟩

private lemma countOverlapB1_step_role (h : ForwardHistory n) (u v : Role h) :
    countOverlapB1 (h.step (roleEquiv h u, roleEquiv h v)) =
      avoidTwo (countOverlapB1 h) (tagA? (rTag h u)) (tagA? (rTag h v)) +
        match tagC? (rTag h u), tagC? (rTag h v) with
        | some z1, some z2 => if z1 ≠ z2 then 1 else 0 | _, _ => 0 := by
  let i := roleEquiv h u; let j := roleEquiv h v
  have hhit (x : aSet h) (w : Role h) :
      ((∀ s : Fin 3, w ≠ .inl (.inr (.inl (x, s)))) ∧
        w ≠ .inl (.inl (x, 0)) ∧ w ≠ .inl (.inl (x, 1))) ↔ tagA? (rTag h w) ≠ some x := by
    rw [← Fin.forall_fin_two (p := fun s ↦ w ≠ .inl (.inl (x, s)))]
    rcases w with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | _ <;> simp [rTag, tagA?]
  rw [countOverlapB1_def, sum_fin_split_last (by have := h.two_le; omega), ← card_aSet h]
  congr 1
  · exact sum_pred_avoid_two (tagA? (rTag h u)) (tagA? (rTag h v))
      (fun e he ↦ by
        rw [isOverlapB1_def] at he ⊢
        rcases Bool.and_eq_false_iff.mp he with hs | hs <;> simp [isPatternB1On_step_lt, hs])
      (fun x ↦ by
        rw [isOverlapB1_def, Bool.and_eq_true, isPatternB1On_step_aSet, isPatternB1On_step_aSet,
          ← hhit x u, ← hhit x v]
        exact ⟨fun ⟨⟨ht, hu0, hv0⟩, ⟨_, hu1, hv1⟩⟩ ↦
            ⟨⟨fun s ↦ (ht s).1, hu0, hu1⟩, fun s ↦ (ht s).2, hv0, hv1⟩,
          fun ⟨⟨ht1, hu0, hu1⟩, ⟨ht2, hv0, hv1⟩⟩ ↦
            ⟨⟨fun s ↦ ⟨ht1 s, ht2 s⟩, hu0, hv0⟩, ⟨fun s ↦ ⟨ht1 s, ht2 s⟩, hu1, hv1⟩⟩⟩)
  · rw [isOverlapB1_def]; change (if (isPatternB1On (h.step (i, j))
      ⟨n - 1, by have := h.two_le; omega⟩ 0 && isPatternB1On (h.step (i, j))
      ⟨n - 1, by have := h.two_le; omega⟩ 1) = true then 1 else 0) = _
    rw [isPatternB1On_step_last h u v 0, isPatternB1On_step_last h u v 1]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    rcases tagC? (rTag h u) with _ | z1 <;> rcases tagC? (rTag h v) with _ | z2 <;> simp [ne_comm]

private def dropACount (h : ForwardHistory n) (t1 t2 : RTag h) : ℕ :=
  (match tagAU? t1 with | some x => if tagA? t2 = some x then 0 else 1 | none => 0) +
  (match tagAU? t2 with | some x => if tagA? t1 = some x then 0 else 1 | none => 0)

private lemma dropA_eval (h : ForwardHistory n) (u v : Role h) (x : aSet h) :
    (if isNonOverlapB1 (h.step (roleEquiv h u, roleEquiv h v))
        ⟨x.1.val, by have := h.two_le; omega⟩ = true then 1 else 0) =
      ((if tagAU? (rTag h u) = some x ∧ tagA? (rTag h v) ≠ some x then 1 else 0) +
       (if tagAU? (rTag h v) = some x ∧ tagA? (rTag h u) ≠ some x then 1 else 0) +
       (if roleEquiv h u = roleEquiv h v ∧ tagAU? (rTag h u) = some x then 1 else 0)) := by
  have hxor (b0 b1 : Bool) : (xor b0 b1 = true) ↔ (b0 = true ↔ ¬b1 = true) := by
    cases b0 <;> cases b1 <;> decide
  let pos (w : Role h) : Fin 4 := match w with
    | .inl (.inl (x', s')) => if x' = x then (if s' = 0 then 1 else 2) else 3
    | .inl (.inr (.inl (x', _))) => if x' = x then 0 else 3 | _ => 3
  have hpos (w : Role h) :
      ((∀ s : Fin 3, w ≠ .inl (.inr (.inl (x, s)))) ↔ pos w ≠ 0) ∧
      (w ≠ .inl (.inl (x, 0)) ↔ pos w ≠ 1) ∧ (w ≠ .inl (.inl (x, 1)) ↔ pos w ≠ 2) ∧
      (tagAU? (rTag h w) = some x ↔ pos w = 1 ∨ pos w = 2) ∧
      (tagA? (rTag h w) ≠ some x ↔ pos w = 3) := by
    rcases w with (⟨x', s'⟩ | ⟨x', s'⟩ | ⟨_, _⟩ | ⟨_, _⟩) | _ <;>
      simp only [pos, rTag, tagAU?, tagA?, ne_eq, Option.some.injEq, reduceCtorEq]
    · by_cases hx : x' = x <;> [subst hx; simp [hx]]; fin_cases s' <;> simp
    · by_cases hx : x' = x
      · subst hx; simp only [↓reduceIte]
        exact ⟨⟨fun H ↦ absurd (H s') (by simp), fun h0 _ ↦ absurd trivial h0⟩, by simp⟩
      · simp [hx]
    all_goals simp
  have h12 (w : Role h) (hw : pos w = 1 ∨ pos w = 2) :
      w = .inl (.inl (x, if pos w = 1 then 0 else 1)) := by
    rcases hw with h1 | h2
    · simpa [h1] using not_not.mp ((hpos w).2.1.not.mpr (not_not.mpr h1))
    · simpa [h2] using not_not.mp ((hpos w).2.2.1.not.mpr (not_not.mpr h2))
  have huv_eq : (roleEquiv h u = roleEquiv h v ∧ tagAU? (rTag h u) = some x) ↔
      ((pos u = 1 ∨ pos u = 2) ∧ pos u = pos v) :=
    ⟨fun ⟨heq, hu⟩ ↦ ⟨(hpos u).2.2.2.1.mp hu, congrArg pos ((roleEquiv h).injective heq)⟩,
      fun ⟨hu, heq⟩ ↦ ⟨congrArg (roleEquiv h) (by rw [h12 u hu, h12 v (heq ▸ hu), heq]),
        (hpos u).2.2.2.1.mpr hu⟩⟩
  have hiff : isNonOverlapB1 (h.step (roleEquiv h u, roleEquiv h v))
        ⟨x.1.val, by have := h.two_le; omega⟩ = true ↔
      (pos u ≠ 0 ∧ pos v ≠ 0) ∧ ((pos u ≠ 1 ∧ pos v ≠ 1) ↔ ¬(pos u ≠ 2 ∧ pos v ≠ 2)) := by
    rw [isNonOverlapB1_def, hxor, isPatternB1On_step_aSet, isPatternB1On_step_aSet]
    simp_rw [forall_and, (hpos _).1, (hpos _).2.1, (hpos _).2.2.1]; tauto
  rw [if_congr hiff rfl rfl, if_congr huv_eq rfl rfl]
  simp_rw [(hpos _).2.2.2.1, (hpos _).2.2.2.2]
  generalize pos u = pu; generalize pos v = pv; fin_cases pu <;> fin_cases pv <;> simp

private lemma countNonOverlapB1_step_role (h : ForwardHistory n) (u v : Role h) :
    countNonOverlapB1 (h.step (roleEquiv h u, roleEquiv h v)) =
      avoidTwo (countNonOverlapB1 h) (tagB? (rTag h u)) (tagB? (rTag h v)) +
        dropACount h (rTag h u) (rTag h v) +
        (if roleEquiv h u = roleEquiv h v ∧ (tagAU? (rTag h u)).isSome = true then 1 else 0) +
        match tagC? (rTag h u), tagC? (rTag h v) with
        | some _, none | none, some _ => 1 | _, _ => 0 := by
  let i := roleEquiv h u; let j := roleEquiv h v; let h' := h.step (i, j)
  let q (e : Fin (n - 1)) : Bool := isNonOverlapB1 h' ⟨e.val, by have := h.two_le; omega⟩
  have hdisj : Disjoint (aSet h) (bSet h) := Finset.disjoint_left.mpr fun _ hA hB ↦
    disj_ab ⟨_, hA⟩ ⟨_, hB⟩ rfl
  have hsplit : (∑ e : Fin (n - 1), if q e then 1 else 0) =
      (∑ x : aSet h, if q x.1 then 1 else 0) +
        ∑ e : Fin (n - 1), if isNonOverlapB1 h e && q e then 1 else 0 := by
    have h0 : ∀ e ∉ aSet h ∪ bSet h, (if q e then 1 else 0) = 0 := fun e he ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, mem_univ, true_and, not_or,
        Bool.not_eq_true, isOverlapB1_def, isNonOverlapB1_def] at he
      have h01 : isPatternB1On h e 0 = false ∧ isPatternB1On h e 1 = false := by
        cases p0 : isPatternB1On h e 0 <;> cases p1 : isPatternB1On h e 1 <;> simp_all
      simp [q, h', i, j, isNonOverlapB1_def, isPatternB1On_step_lt, h01.1, h01.2]
    rw [← Finset.sum_subtype (aSet h) (fun _ ↦ Iff.rfl) (fun e ↦ if q e then 1 else 0),
      ← Finset.sum_subset (Finset.union_subset (subset_univ _) (subset_univ _))
        (fun e _ he ↦ h0 e he), Finset.sum_union hdisj]
    congr 1
    rw [← Finset.sum_subset (subset_univ (bSet h)) fun e _ he ↦ by
      simp [show isNonOverlapB1 h e = false by simpa using he]]
    exact Finset.sum_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
  have hB : (∑ e : Fin (n - 1), if isNonOverlapB1 h e && q e then 1 else 0) =
      avoidTwo (countNonOverlapB1 h) (tagB? (rTag h u)) (tagB? (rTag h v)) := by
    rw [← card_bSet h]
    refine sum_pred_avoid_two (tagB? (rTag h u)) (tagB? (rTag h v)) (fun _ he ↦ by simp [he])
      fun y ↦ ?_
    have hy := (Finset.mem_filter.mp y.2).2
    have hhitB' (w : Role h) :
        (h.extLineages (roleEquiv h w) ≠ (y.1.val, .o0) ∧
          h.extLineages (roleEquiv h w) ≠ (y.1.val, .mid) ∧
          h.extLineages (roleEquiv h w) ≠ (y.1.val, .o1) ∧
          h.extLineages (roleEquiv h w) ≠ b1Up h y.1 (nonOvSide h y.1)) ↔
          tagB? (rTag h w) ≠ some y := by
      have htrw := trid_avoid_iff h y.1
        (fun s : Fin 3 ↦ .inr (.inr (.inl (y, ⟨s.val + 1, by omega⟩))))
        (fun s ↦ by fin_cases s <;> rfl) w
      have h0 := (extLineages_roleEquiv_iff h w (.inr (.inr (.inl (y, 0))))).not
      have hline0 : sLineage h (.inr (.inr (.inl (y, (0 : Fin 4))))) =
          b1Up h y.1 (nonOvSide h y.1) := rfl
      rw [hline0] at h0
      have hhitB : (∀ k : Fin 4, w ≠ .inl (.inr (.inr (.inl (y, k))))) ↔
          tagB? (rTag h w) ≠ some y := by
        rcases w with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | _ <;> simp [rTag, tagB?]
      rw [← hhitB]; refine ⟨fun ⟨h1, h2, h3, h4⟩ k ↦ ?_, fun hk ↦ ?_⟩
      · fin_cases k
        · exact h0.mp h4
        · exact (htrw.mp ⟨h1, h2, h3⟩) 0
        · exact (htrw.mp ⟨h1, h2, h3⟩) 1
        · exact (htrw.mp ⟨h1, h2, h3⟩) 2
      · have ht := htrw.mpr fun s ↦ hk ⟨s.val + 1, by omega⟩
        exact ⟨ht.1, ht.2.1, ht.2.2, h0.mpr (hk 0)⟩
    rw [show ((isNonOverlapB1 h y.1 && q y.1) = true) ↔ q y.1 = true by simp [hy]]
    dsimp only [q, h', i, j]
    rw [isNonOverlapB1_def, isPatternB1On_step_lt, isPatternB1On_step_lt,
      isPatternB1On_nonOvSide hy 0, isPatternB1On_nonOvSide hy 1]
    have h01 : nonOvSide h y.1 = 0 ∨ nonOvSide h y.1 = 1 := by
      rcases nonOvSide h y.1 with ⟨k, hk⟩; have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> [exact .inl rfl; exact .inr rfl]
    rcases h01 with hns | hns
    · rw [hns]; simp only [decide_true, show (1 : Fin 2) ≠ 0 by decide, decide_false,
        Bool.true_and, Bool.false_and, Bool.xor_false, Bool.and_eq_true, decide_eq_true_eq]
      have hu := (hhitB' u).symm; have hv := (hhitB' v).symm; rw [hns] at hu hv; tauto
    · rw [hns]; simp only [show (0 : Fin 2) ≠ 1 by decide, decide_false, decide_true,
        Bool.false_and, Bool.true_and, Bool.false_xor, Bool.and_eq_true, decide_eq_true_eq]
      have hu := (hhitB' u).symm; have hv := (hhitB' v).symm; rw [hns] at hu hv; tauto
  have hA : (∑ x : aSet h, if q x.1 then 1 else 0) = dropACount h (rTag h u) (rTag h v) +
        (if roleEquiv h u = roleEquiv h v ∧ (tagAU? (rTag h u)).isSome = true then 1 else 0) := by
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (aSet h))) rfl fun x _ ↦
      dropA_eval h u v x
    simp only [Finset.sum_add_distrib] at hsum
    have hup (w1 w2 : Role h) : (∑ x : aSet h,
        if tagAU? (rTag h w1) = some x ∧ tagA? (rTag h w2) ≠ some x then 1 else 0) =
        match tagAU? (rTag h w1) with
        | some x => if tagA? (rTag h w2) = some x then 0 else 1 | none => 0 := by
      cases hw1 : tagAU? (rTag h w1) with
      | none => simp
      | some x0 =>
        rw [Finset.sum_eq_single x0]
        · by_cases h2 : tagA? (rTag h w2) = some x0 <;> simp [h2]
        · intro b _ hb; simp [Ne.symm hb]
        · intro hmem; exact absurd (Finset.mem_univ x0) hmem
    have h3 : (∑ x : aSet h,
          if roleEquiv h u = roleEquiv h v ∧ tagAU? (rTag h u) = some x then 1 else 0) =
        if roleEquiv h u = roleEquiv h v ∧ (tagAU? (rTag h u)).isSome = true then 1 else 0 := by
      by_cases huv : roleEquiv h u = roleEquiv h v
      · cases hu : tagAU? (rTag h u) with
        | none => simp [huv]
        | some x1 =>
          simp only [huv, Option.isSome_some, and_self, ↓reduceIte, true_and]
          rw [Finset.sum_eq_single x1 (fun b _ hb ↦ by simp [Ne.symm hb])
            (fun hm ↦ absurd (Finset.mem_univ x1) hm)]
          simp
      · simp [huv]
    change (∑ x : aSet h, if q x.1 then 1 else 0) = _ at hsum
    rw [hsum, hup u v, hup v u, h3]; rfl
  rw [countNonOverlapB1_def, sum_fin_split_last (by have := h.two_le; omega)]
  change (∑ e : Fin (n - 1), if q e then 1 else 0) +
      (if isNonOverlapB1 h' ⟨n - 1, _⟩ = true then 1 else 0) = _
  rw [hsplit, hA, hB]
  have hlast_eq : (if isNonOverlapB1 h' ⟨n - 1, by have := h.two_le; omega⟩ = true then 1 else 0) =
      match tagC? (rTag h u), tagC? (rTag h v) with
      | some _, none | none, some _ => 1 | _, _ => 0 := by
    rw [isNonOverlapB1_def, isPatternB1On_step_last h u v 0, isPatternB1On_step_last h u v 1]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    rcases tagC? (rTag h u) with _ | z1 <;> rcases tagC? (rTag h v) with _ | z2 <;>
      [simp; simp; simp; (by_cases hz : z1 = z2 <;> simp [hz, eq_comm])]
  change _ + (if isNonOverlapB1 h' ⟨n - 1, _⟩ = true then 1 else 0) = _
  rw [hlast_eq]; omega

private lemma sum_pair_ite {α : Type*} [Fintype α] (k : ℕ) (f : α → α → ℝ)
    (hk : Fintype.card α = k) (A B : ℝ) (hdiag : ∀ x, f x x = A)
    (hoff : ∀ x y, x ≠ y → f x y = B) :
    (∑ x : α, ∑ y : α, f x y) = (k : ℝ) * A + (k : ℝ) * ((k : ℝ) - 1) * B := by
  classical
  subst hk
  by_cases h0 : Fintype.card α = 0
  · have := Fintype.card_eq_zero_iff.mp h0; simp
  · have h1 (x : α) : (∑ y : α, f x y) = A + ((Fintype.card α : ℝ) - 1) * B := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), hdiag x,
        Finset.sum_congr rfl fun y hy ↦ hoff x y (Ne.symm (Finset.mem_erase.mp hy).1)]
      simp [Finset.card_erase_of_mem (Finset.mem_univ x),
        Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨x⟩)]; ring
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma sum_rTag_pair (h : ForwardHistory n) (G : RTag h → RTag h → ℝ) :
    (∑ u : Role h, ∑ v : Role h, G (rTag h u) (rTag h v)) =
      let d : ℝ :=
        ((n - 5 * countOverlapB1 h - 4 * countNonOverlapB1 h - 2 * cherryCount h : ℕ) : ℝ)
      4 * (∑ x1 : aSet h, ∑ x2 : aSet h, G (.aU x1) (.aU x2)) +
      6 * (∑ x1 : aSet h, ∑ x2 : aSet h, G (.aU x1) (.aT x2)) +
      8 * (∑ x1 : aSet h, ∑ y2 : bSet h, G (.aU x1) (.bB y2)) +
      4 * (∑ x1 : aSet h, ∑ z2 : cSet h, G (.aU x1) (.cC z2)) +
      2 * d * (∑ x1 : aSet h, G (.aU x1) .dD) +
      6 * (∑ x1 : aSet h, ∑ x2 : aSet h, G (.aT x1) (.aU x2)) +
      9 * (∑ x1 : aSet h, ∑ x2 : aSet h, G (.aT x1) (.aT x2)) +
      12 * (∑ x1 : aSet h, ∑ y2 : bSet h, G (.aT x1) (.bB y2)) +
      6 * (∑ x1 : aSet h, ∑ z2 : cSet h, G (.aT x1) (.cC z2)) +
      3 * d * (∑ x1 : aSet h, G (.aT x1) .dD) +
      8 * (∑ y1 : bSet h, ∑ x2 : aSet h, G (.bB y1) (.aU x2)) +
      12 * (∑ y1 : bSet h, ∑ x2 : aSet h, G (.bB y1) (.aT x2)) +
      16 * (∑ y1 : bSet h, ∑ y2 : bSet h, G (.bB y1) (.bB y2)) +
      8 * (∑ y1 : bSet h, ∑ z2 : cSet h, G (.bB y1) (.cC z2)) +
      4 * d * (∑ y1 : bSet h, G (.bB y1) .dD) +
      4 * (∑ z1 : cSet h, ∑ x2 : aSet h, G (.cC z1) (.aU x2)) +
      6 * (∑ z1 : cSet h, ∑ x2 : aSet h, G (.cC z1) (.aT x2)) +
      8 * (∑ z1 : cSet h, ∑ y2 : bSet h, G (.cC z1) (.bB y2)) +
      4 * (∑ z1 : cSet h, ∑ z2 : cSet h, G (.cC z1) (.cC z2)) +
      2 * d * (∑ z1 : cSet h, G (.cC z1) .dD) +
      2 * d * (∑ x2 : aSet h, G .dD (.aU x2)) +
      3 * d * (∑ x2 : aSet h, G .dD (.aT x2)) +
      4 * d * (∑ y2 : bSet h, G .dD (.bB y2)) +
      2 * d * (∑ z2 : cSet h, G .dD (.cC z2)) + d * d * G .dD .dD := by
  rw [sum_rTag h (fun t1 ↦ ∑ v : Role h, G t1 (rTag h v))]
  simp only [sum_rTag h, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma cast_mul_sub_add_one (m : ℕ) (f : ℕ → ℝ) :
    (m : ℝ) * f (m - 1 + 1) = (m : ℝ) * f m := by cases m <;> simp

private def stepG (h : ForwardHistory n) (g : ℕ → ℕ → ℕ → ℝ) (t1 t2 : RTag h) : ℝ :=
  g (avoidTwo (countOverlapB1 h) (tagA? t1) (tagA? t2) +
      match tagC? t1, tagC? t2 with
      | some z1, some z2 => if z1 ≠ z2 then 1 else 0 | _, _ => 0)
    (avoidTwo (countNonOverlapB1 h) (tagB? t1) (tagB? t2) + dropACount h t1 t2 +
      match tagC? t1, tagC? t2 with | some _, none | none, some _ => 1 | _, _ => 0)
    (avoidTwo (cherryCount h) (tagC? t1) (tagC? t2))

private lemma stepG_diag (h : ForwardHistory n) (g : ℕ → ℕ → ℕ → ℝ) (t : RTag h) :
    stepG h g t t =
      g (avoidTwo (countOverlapB1 h) (tagA? t) (tagA? t))
        (avoidTwo (countNonOverlapB1 h) (tagB? t) (tagB? t) + dropACount h t t)
        (avoidTwo (cherryCount h) (tagC? t) (tagC? t)) := by
  cases t <;> simp [stepG, tagC?]

private lemma stepG_aU_aU (h : ForwardHistory n) (g : ℕ → ℕ → ℕ → ℝ) (x1 x2 : aSet h) :
    stepG h g (.aU x1) (.aU x2) =
      g (if x1 = x2 then countOverlapB1 h - 1 else countOverlapB1 h - 2)
        (if x1 = x2 then countNonOverlapB1 h else countNonOverlapB1 h + 2) (cherryCount h) := by
  by_cases hx : x1 = x2 <;>
    simp [stepG, avoidTwo, dropACount, tagA?, tagB?, tagC?, tagAU?, hx, Ne.symm]

private lemma stepG_aU_aT (h : ForwardHistory n) (g : ℕ → ℕ → ℕ → ℝ) (x1 x2 : aSet h) :
    stepG h g (.aU x1) (.aT x2) =
      g (if x1 = x2 then countOverlapB1 h - 1 else countOverlapB1 h - 2)
        (if x1 = x2 then countNonOverlapB1 h else countNonOverlapB1 h + 1) (cherryCount h) := by
  by_cases hx : x1 = x2 <;>
    simp [stepG, avoidTwo, dropACount, tagA?, tagB?, tagC?, tagAU?, hx, Ne.symm]

private lemma stepG_aT_aU (h : ForwardHistory n) (g : ℕ → ℕ → ℕ → ℝ) (x1 x2 : aSet h) :
    stepG h g (.aT x1) (.aU x2) =
      g (if x1 = x2 then countOverlapB1 h - 1 else countOverlapB1 h - 2)
        (if x1 = x2 then countNonOverlapB1 h else countNonOverlapB1 h + 1) (cherryCount h) := by
  by_cases hx : x1 = x2 <;> simp [stepG, avoidTwo, dropACount, tagA?, tagB?, tagC?, tagAU?, hx]

private lemma stepG_aT_aT (h : ForwardHistory n) (g : ℕ → ℕ → ℕ → ℝ) (x1 x2 : aSet h) :
    stepG h g (.aT x1) (.aT x2) =
      g (if x1 = x2 then countOverlapB1 h - 1 else countOverlapB1 h - 2)
        (countNonOverlapB1 h) (cherryCount h) := by
  by_cases hx : x1 = x2 <;> simp [stepG, avoidTwo, dropACount, tagA?, tagB?, tagC?, tagAU?, hx]

private lemma stepG_bB_bB (h : ForwardHistory n) (g : ℕ → ℕ → ℕ → ℝ) (y1 y2 : bSet h) :
    stepG h g (.bB y1) (.bB y2) =
      g (countOverlapB1 h)
        (if y1 = y2 then countNonOverlapB1 h - 1 else countNonOverlapB1 h - 2)
        (cherryCount h) := by
  by_cases hy : y1 = y2 <;> simp [stepG, avoidTwo, dropACount, tagA?, tagB?, tagC?, tagAU?, hy]

private lemma stepG_cC_cC (h : ForwardHistory n) (g : ℕ → ℕ → ℕ → ℝ) (z1 z2 : cSet h) :
    stepG h g (.cC z1) (.cC z2) =
      g (if z1 = z2 then countOverlapB1 h else countOverlapB1 h + 1) (countNonOverlapB1 h)
        (if z1 = z2 then cherryCount h - 1 else cherryCount h - 2) := by
  by_cases hz : z1 = z2 <;> simp [stepG, avoidTwo, dropACount, tagA?, tagB?, tagC?, tagAU?, hz]

/-- Exact branching-step (`i = j`) sum decomposition of `(countOverlapB1, countNonOverlapB1,
cherryCount)` over `i : Fin n`, matching all five branching transition rows for pattern `(b-i)`. -/
theorem sum_step_diag_b1Counts (h : ForwardHistory n) (g : ℕ → ℕ → ℕ → ℝ) :
    (∑ i : Fin n, g (countOverlapB1 (h.step (i, i)))
        (countNonOverlapB1 (h.step (i, i))) (cherryCount (h.step (i, i)))) =
      let a := countOverlapB1 h; let b := countNonOverlapB1 h; let c := cherryCount h
      let d := n - 5 * a - 4 * b - 2 * c
      3 * (a : ℝ) * g (a - 1) b (c + 1) + 2 * (a : ℝ) * g (a - 1) (b + 1) (c + 1) +
      4 * (b : ℝ) * g a (b - 1) (c + 1) + 2 * (c : ℝ) * g a b c + (d : ℝ) * g a b (c + 1) := by
  let f (i : Fin n) : ℝ := g (countOverlapB1 (h.step (i, i)))
    (countNonOverlapB1 (h.step (i, i))) (cherryCount (h.step (i, i)))
  let Φ (t : RTag h) : ℝ :=
    g (avoidTwo (countOverlapB1 h) (tagA? t) (tagA? t))
      (avoidTwo (countNonOverlapB1 h) (tagB? t) (tagB? t) + dropACount h t t +
        if (tagAU? t).isSome then 1 else 0)
      (avoidTwo (cherryCount h) (tagC? t) (tagC? t) + 1)
  rw [Fintype.sum_equiv (roleEquiv h).symm f (fun u ↦ f (roleEquiv h u)) (fun _ ↦ by simp)]
  have hrew : (∑ u : Role h, f (roleEquiv h u)) = ∑ u : Role h, Φ (rTag h u) :=
    Finset.sum_congr rfl fun u _ ↦ by
      dsimp only [f, Φ]
      rw [countOverlapB1_step_role, countNonOverlapB1_step_role, cherryCount_step_role]
      cases rTag h u <;> simp [tagC?]
  rw [hrew, sum_rTag]
  simp only [Φ, avoidTwo, dropACount, tagAU?, tagA?, tagB?, tagC?, Option.isSome_some,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, card_aSet, card_bSet, card_cSet, nsmul_eq_mul]
  have hc2 := cast_mul_sub_add_one (cherryCount h)
    (fun m ↦ g (countOverlapB1 h) (countNonOverlapB1 h) m)
  linear_combination 2 * hc2

/-- Exact reticulation-step (`i ≠ j`) sum decomposition of `(countOverlapB1, countNonOverlapB1,
cherryCount)` over ordered pairs `p : Fin n × Fin n` with `p.1 ≠ p.2`, matching all eighteen
reticulation transition rows for pattern `(b-i)`. -/
theorem sum_step_offDiag_b1Counts (h : ForwardHistory n) (g : ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        g (countOverlapB1 (h.step p)) (countNonOverlapB1 (h.step p)) (cherryCount (h.step p))) =
      let a := countOverlapB1 h; let b := countNonOverlapB1 h; let c := cherryCount h
      let d := n - 5 * a - 4 * b - 2 * c
      20 * (a : ℝ) * g (a - 1) b c + 9 * (a : ℝ) * ((a : ℝ) - 1) * g (a - 2) b c +
      12 * (a : ℝ) * ((a : ℝ) - 1) * g (a - 2) (b + 1) c +
      4 * (a : ℝ) * ((a : ℝ) - 1) * g (a - 2) (b + 2) c + 12 * (b : ℝ) * g a (b - 1) c +
      16 * (b : ℝ) * ((b : ℝ) - 1) * g a (b - 2) c + 2 * (c : ℝ) * g a b (c - 1) +
      4 * (c : ℝ) * ((c : ℝ) - 1) * g (a + 1) b (c - 2) + (d : ℝ) * ((d : ℝ) - 1) * g a b c +
      24 * (a : ℝ) * (b : ℝ) * g (a - 1) (b - 1) c + 16 * (a : ℝ) * (b : ℝ) * g (a - 1) b c +
      12 * (a : ℝ) * (c : ℝ) * g (a - 1) (b + 1) (c - 1) +
      8 * (a : ℝ) * (c : ℝ) * g (a - 1) (b + 2) (c - 1) + 6 * (a : ℝ) * (d : ℝ) * g (a - 1) b c +
      4 * (a : ℝ) * (d : ℝ) * g (a - 1) (b + 1) c + 16 * (b : ℝ) * (c : ℝ) * g a b (c - 1) +
      8 * (b : ℝ) * (d : ℝ) * g a (b - 1) c + 4 * (c : ℝ) * (d : ℝ) * g a (b + 1) (c - 1) := by
  classical
  let a := countOverlapB1 h; let b := countNonOverlapB1 h; let c := cherryCount h
  let d := n - 5 * a - 4 * b - 2 * c
  let F (p : Fin n × Fin n) : ℝ :=
    g (countOverlapB1 (h.step p)) (countNonOverlapB1 (h.step p)) (cherryCount (h.step p))
  let D (t : RTag h) : ℝ :=
    g (avoidTwo a (tagA? t) (tagA? t)) (avoidTwo b (tagB? t) (tagB? t) + dropACount h t t)
      (avoidTwo c (tagC? t) (tagC? t))
  have hrew : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), F p) =
      (∑ u : Role h, ∑ v : Role h, stepG h g (rTag h u) (rTag h v)) -
        ∑ u : Role h, D (rTag h u) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hidx : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then F (i, j) else 0) =
        ∑ u : Role h, ∑ v : Role h, if u ≠ v then F (roleEquiv h u, roleEquiv h v) else 0 :=
      (Fintype.sum_equiv (roleEquiv h) _ _ fun u ↦
        Fintype.sum_equiv (roleEquiv h) _ _ fun v ↦ by
          simp [(roleEquiv h).injective.ne_iff]).symm
    rw [hidx, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdiag : (if u ≠ u then F (roleEquiv h u, roleEquiv h u) else 0) + D (rTag h u) =
        stepG h g (rTag h u) (rTag h u) := by
      simpa only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add] using
        (stepG_diag h g (rTag h u)).symm
    let L : Role h → ℝ := fun v ↦ if u ≠ v then F (roleEquiv h u, roleEquiv h v) else 0
    let R : Role h → ℝ := fun v ↦ stepG h g (rTag h u) (rTag h v)
    change (∑ v, L v) + D (rTag h u) = ∑ v, R v
    rw [← Finset.add_sum_erase Finset.univ L (Finset.mem_univ u),
      ← Finset.add_sum_erase Finset.univ R (Finset.mem_univ u), add_right_comm, hdiag]
    congr 1; refine Finset.sum_congr rfl fun v hv ↦ ?_
    have huv : u ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
    simp [L, R, huv, F, stepG, countOverlapB1_step_role, countNonOverlapB1_step_role,
      cherryCount_step_role]
  have hdiag_sum : (∑ u : Role h, D (rTag h u)) =
      2 * (a : ℝ) * g (a - 1) b c + 3 * (a : ℝ) * g (a - 1) b c + 4 * (b : ℝ) * g a (b - 1) c +
      2 * (c : ℝ) * g a b (c - 1) + (d : ℝ) * g a b c := by
    rw [sum_rTag]; simp only [D, avoidTwo, dropACount, tagAU?, tagA?, tagB?, tagC?, ↓reduceIte,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_aSet, card_bSet,
      card_cSet, nsmul_eq_mul]; dsimp only [a, b, c, d]; ring
  have ha_card : Fintype.card (aSet h) = a := by simpa only [Fintype.card_coe] using card_aSet h
  have hb_card : Fintype.card (bSet h) = b := by simpa only [Fintype.card_coe] using card_bSet h
  have hc_card : Fintype.card (cSet h) = c := by simpa only [Fintype.card_coe] using card_cSet h
  rw [hrew, hdiag_sum, sum_rTag_pair,
    sum_pair_ite a (fun x1 x2 ↦ stepG h g (.aU x1) (.aU x2)) ha_card (g (a - 1) b c)
      (g (a - 2) (b + 2) c) (fun x ↦ by simp [stepG_aU_aU, a, b, c])
      (fun x y hxy ↦ by simp [stepG_aU_aU, hxy, a, b, c]),
    sum_pair_ite a (fun x1 x2 ↦ stepG h g (.aU x1) (.aT x2)) ha_card (g (a - 1) b c)
      (g (a - 2) (b + 1) c) (fun x ↦ by simp [stepG_aU_aT, a, b, c])
      (fun x y hxy ↦ by simp [stepG_aU_aT, hxy, a, b, c]),
    sum_pair_ite a (fun x1 x2 ↦ stepG h g (.aT x1) (.aU x2)) ha_card (g (a - 1) b c)
      (g (a - 2) (b + 1) c) (fun x ↦ by simp [stepG_aT_aU, a, b, c])
      (fun x y hxy ↦ by simp [stepG_aT_aU, hxy, a, b, c]),
    sum_pair_ite a (fun x1 x2 ↦ stepG h g (.aT x1) (.aT x2)) ha_card (g (a - 1) b c)
      (g (a - 2) b c) (fun x ↦ by simp [stepG_aT_aT, a, b, c])
      (fun x y hxy ↦ by simp [stepG_aT_aT, hxy, a, b, c]),
    sum_pair_ite b (fun y1 y2 ↦ stepG h g (.bB y1) (.bB y2)) hb_card (g a (b - 1) c)
      (g a (b - 2) c) (fun y ↦ by simp [stepG_bB_bB, a, b, c])
      (fun y1 y2 hne ↦ by simp [stepG_bB_bB, hne, a, b, c]),
    sum_pair_ite c (fun z1 z2 ↦ stepG h g (.cC z1) (.cC z2)) hc_card (g a b (c - 1))
      (g (a + 1) b (c - 2)) (fun z ↦ by simp [stepG_cC_cC, a, b, c])
      (fun z1 z2 hne ↦ by simp [stepG_cC_cC, hne, a, b, c])]
  simp only [stepG, avoidTwo, dropACount, tagA?, tagB?, tagC?, tagAU?, reduceCtorEq,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_aSet, card_bSet,
    card_cSet, nsmul_eq_mul]
  have hb1 := cast_mul_sub_add_one b (fun m ↦ g (a - 1) m c)
  have hb2 := cast_mul_sub_add_one b (fun m ↦ g a m (c - 1))
  dsimp only [a, b, c, d]
  linear_combination 16 * (a : ℝ) * hb1 + 16 * (c : ℝ) * hb2

/-- Combined full-step (`Fin n × Fin n`) sum decomposition of `(countOverlapB1, countNonOverlapB1,
cherryCount)` into the `5` branching rows (`i = j`) and `18` reticulation rows (`i ≠ j`). -/
theorem sum_step_b1Counts (h : ForwardHistory n) (g : ℕ → ℕ → ℕ → ℝ) :
    (∑ p : Fin n × Fin n,
        g (countOverlapB1 (h.step p)) (countNonOverlapB1 (h.step p)) (cherryCount (h.step p))) =
      (∑ i : Fin n, g (countOverlapB1 (h.step (i, i)))
          (countNonOverlapB1 (h.step (i, i))) (cherryCount (h.step (i, i)))) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          g (countOverlapB1 (h.step p)) (countNonOverlapB1 (h.step p))
            (cherryCount (h.step p)) := by
  let F (p : Fin n × Fin n) : ℝ :=
    g (countOverlapB1 (h.step p)) (countNonOverlapB1 (h.step p)) (cherryCount (h.step p))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n ↦ p.1 = p.2) F]
  congr 1
  rw [show Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2) =
    Finset.univ.image (fun i : Fin n ↦ (i, i)) by ext ⟨_, _⟩; simp [eq_comm],
    Finset.sum_image (fun _ _ _ _ hEq ↦ (Prod.mk.inj hEq).1)]

end LineagePartition

/-! ### 2. Joint Falling-Factorial Moment Recurrence -/

/-- Joint falling-factorial moment of `countOverlapB1`, `countNonOverlapB1`, and `cherryCount`
under `forwardMeasure` for `2 ≤ n` (and `0` for `n < 2`). -/
@[expose] noncomputable def mixedB1Moment (n r s t : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    ∫ h, ((countOverlapB1 h).descFactorial r : ℝ) *
        ((countNonOverlapB1 h).descFactorial s : ℝ) *
        ((cherryCount h).descFactorial t : ℝ) ∂(forwardMeasure ⟨n, hn⟩)
  else 0

/-- Unfolding characterization of `mixedB1Moment`. -/
theorem mixedB1Moment_def (n r s t : ℕ) :
    mixedB1Moment n r s t =
      if hn : 2 ≤ n then
        ∫ h, ((countOverlapB1 h).descFactorial r : ℝ) *
            ((countNonOverlapB1 h).descFactorial s : ℝ) *
            ((cherryCount h).descFactorial t : ℝ) ∂(forwardMeasure ⟨n, hn⟩)
      else 0 := rfl

@[simp, grind =]
theorem mixedB1Moment_of_two_le {n : ℕ} (hn : 2 ≤ n) (r s t : ℕ) :
    mixedB1Moment n r s t =
      ∫ h, ((countOverlapB1 h).descFactorial r : ℝ) *
          ((countNonOverlapB1 h).descFactorial s : ℝ) *
          ((cherryCount h).descFactorial t : ℝ) ∂(forwardMeasure ⟨n, hn⟩) := by
  simp [mixedB1Moment, hn]

/-- Base moment `mixedB1Moment n 0 0 0 = 1` for `2 ≤ n`. -/
theorem mixedB1Moment_zero {n : ℕ} (hn : 2 ≤ n) : mixedB1Moment n 0 0 0 = 1 := by
  let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩
  simp [mixedB1Moment_of_two_le hn]

/-- Eight-term lower-order remainder combination in the `1 / n^2` term of the `mixedB1Moment`
recurrence. -/
@[expose] noncomputable def mixedB1Remainder (n r s t : ℕ) : ℝ :=
  (t : ℝ) * (2 - 5 * (r : ℝ) - 4 * (s : ℝ) - 2 * (t : ℝ)) * mixedB1Moment n r s (t - 1) +
  4 * (r : ℝ) * mixedB1Moment n (r - 1) s (t + 2) -
  2 * (s : ℝ) * (1 + 10 * (r : ℝ) + 8 * (s : ℝ) + 4 * (t : ℝ)) *
    mixedB1Moment n (r + 1) (s - 1) t +
  2 * (s : ℝ) * (t : ℝ) * mixedB1Moment n (r + 1) (s - 1) (t - 1) -
  8 * (s : ℝ) * mixedB1Moment n r (s - 1) (t + 2) +
  4 * (s : ℝ) * (2 - 5 * (r : ℝ) - 4 * (s : ℝ) - 2 * (t : ℝ)) *
    mixedB1Moment n r (s - 1) (t + 1) +
  4 * (s : ℝ) * ((s : ℝ) - 1) * mixedB1Moment n (r + 2) (s - 2) t +
  8 * (s : ℝ) * ((s : ℝ) - 1) * mixedB1Moment n (r + 1) (s - 2) (t + 1)

/-- Unfolding characterization of `mixedB1Remainder`. -/
theorem mixedB1Remainder_def (n r s t : ℕ) :
    mixedB1Remainder n r s t =
      (t : ℝ) * (2 - 5 * (r : ℝ) - 4 * (s : ℝ) - 2 * (t : ℝ)) * mixedB1Moment n r s (t - 1) +
      4 * (r : ℝ) * mixedB1Moment n (r - 1) s (t + 2) -
      2 * (s : ℝ) * (1 + 10 * (r : ℝ) + 8 * (s : ℝ) + 4 * (t : ℝ)) *
        mixedB1Moment n (r + 1) (s - 1) t +
      2 * (s : ℝ) * (t : ℝ) * mixedB1Moment n (r + 1) (s - 1) (t - 1) -
      8 * (s : ℝ) * mixedB1Moment n r (s - 1) (t + 2) +
      4 * (s : ℝ) * (2 - 5 * (r : ℝ) - 4 * (s : ℝ) - 2 * (t : ℝ)) *
        mixedB1Moment n r (s - 1) (t + 1) +
      4 * (s : ℝ) * ((s : ℝ) - 1) * mixedB1Moment n (r + 2) (s - 2) t +
      8 * (s : ℝ) * ((s : ℝ) - 1) * mixedB1Moment n (r + 1) (s - 2) (t + 1) := rfl

private lemma descFac_succ_real (x k : ℕ) :
    (x.descFactorial (k + 1) : ℝ) = ((x : ℝ) - (k : ℝ)) * (x.descFactorial k : ℝ) := by
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  by_cases h : k ≤ x; · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_of_lt (not_le.mp h), Nat.cast_zero, mul_zero, mul_zero]

private lemma mul_descFac_sub_one (x k : ℕ) :
    (x : ℝ) * ((x - 1).descFactorial k : ℝ) = ((x : ℝ) - (k : ℝ)) * (x.descFactorial k : ℝ) := by
  cases x with
  | zero => cases k <;> simp
  | succ m =>
    rw [Nat.add_sub_cancel, ← Nat.cast_mul, ← Nat.succ_descFactorial_succ m k, descFac_succ_real]

private lemma mul_descFac_sub_two (x k : ℕ) :
    (x : ℝ) * ((x : ℝ) - 1) * ((x - 2).descFactorial k : ℝ) =
      ((x : ℝ) - (k : ℝ)) * ((x : ℝ) - (k : ℝ) - 1) * (x.descFactorial k : ℝ) := by
  cases x with
  | zero => cases k <;> simp
  | succ m =>
    have h1 := mul_descFac_sub_one m k; have h2 := mul_descFac_sub_one (m + 1) k
    rw [Nat.add_sub_cancel] at h2
    rw [show (m + 1 : ℕ) - 2 = m - 1 by omega,
      show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring, mul_assoc, h1]
    push_cast at h2 ⊢; linear_combination ((m : ℝ) - (k : ℝ)) * h2

private lemma descFac_add_one (x k : ℕ) :
    ((x + 1).descFactorial k : ℝ) =
      (x.descFactorial k : ℝ) + (k : ℝ) * (x.descFactorial (k - 1) : ℝ) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, Nat.succ_descFactorial_succ, Nat.cast_mul, descFac_succ_real]
    push_cast; ring

private lemma descFac_add_two (x k : ℕ) :
    ((x + 2).descFactorial k : ℝ) =
      (x.descFactorial k : ℝ) + 2 * (k : ℝ) * (x.descFactorial (k - 1) : ℝ) +
        (k : ℝ) * ((k : ℝ) - 1) * (x.descFactorial (k - 2) : ℝ) := by
  rcases k with _ | _ | j <;> [simp; simp; skip]
  rw [show x + 2 = (x + 1) + 1 by omega, descFac_add_one (x + 1) (j + 2),
    descFac_add_one x (j + 2), show j + 2 - 1 = j + 1 by omega, descFac_add_one x (j + 1)]
  simp only [Nat.add_sub_cancel]; push_cast; ring

private lemma mul_descFac_shift_one (x k : ℕ) :
    (k : ℝ) * (x : ℝ) * (x.descFactorial (k - 1) : ℝ) =
      (k : ℝ) * (x.descFactorial k : ℝ) + (k : ℝ) * ((k : ℝ) - 1) *
        (x.descFactorial (k - 1) : ℝ) := by
  cases k with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, descFac_succ_real x m]; push_cast; ring

/-- Exact one-step recurrence for `mixedB1Moment` for all `2 ≤ n` and `r, s, t : ℕ`. -/
theorem rec_mixedB1Moment {n : ℕ} (hn : 2 ≤ n) (r s t : ℕ) :
    mixedB1Moment (n + 1) r s t =
      (1 - (5 * (r : ℝ) + 4 * (s : ℝ) + 2 * (t : ℝ)) / (n : ℝ)) ^ 2 * mixedB1Moment n r s t +
      (t : ℝ) / (n : ℝ) * mixedB1Moment n r s (t - 1) +
      4 * (s : ℝ) / (n : ℝ) * mixedB1Moment n (r + 1) (s - 1) t +
      4 * (s : ℝ) / (n : ℝ) * mixedB1Moment n r (s - 1) (t + 1) +
      mixedB1Remainder n r s t / (n : ℝ) ^ 2 := by
  let m : NatGe2 := ⟨n, hn⟩; let _ := instIsProbabilityMeasureForwardMeasure m
  let Φ (r' s' t' : ℕ) (h : ForwardHistory m.1) : ℝ :=
    ((countOverlapB1 h).descFactorial r' : ℝ) *
      ((countNonOverlapB1 h).descFactorial s' : ℝ) * ((cherryCount h).descFactorial t' : ℝ)
  let g (a b c : ℕ) : ℝ :=
    (a.descFactorial r : ℝ) * (b.descFactorial s : ℝ) * (c.descFactorial t : ℝ)
  let rem (M : ℕ → ℕ → ℕ → ℝ) : ℝ :=
    (t : ℝ) * (2 - 5 * (r : ℝ) - 4 * (s : ℝ) - 2 * (t : ℝ)) * M r s (t - 1) +
    4 * (r : ℝ) * M (r - 1) s (t + 2) -
    2 * (s : ℝ) * (1 + 10 * (r : ℝ) + 8 * (s : ℝ) + 4 * (t : ℝ)) * M (r + 1) (s - 1) t +
    2 * (s : ℝ) * (t : ℝ) * M (r + 1) (s - 1) (t - 1) - 8 * (s : ℝ) * M r (s - 1) (t + 2) +
    4 * (s : ℝ) * (2 - 5 * (r : ℝ) - 4 * (s : ℝ) - 2 * (t : ℝ)) * M r (s - 1) (t + 1) +
    4 * (s : ℝ) * ((s : ℝ) - 1) * M (r + 2) (s - 2) t +
    8 * (s : ℝ) * ((s : ℝ) - 1) * M (r + 1) (s - 2) (t + 1)
  have hstep_poly (h : ForwardHistory m.1) :
      (∑ p : Fin n × Fin n, g (countOverlapB1 (h.step p)) (countNonOverlapB1 (h.step p))
          (cherryCount (h.step p))) =
        ((n : ℝ) - (5 * (r : ℝ) + 4 * (s : ℝ) + 2 * (t : ℝ))) ^ 2 * Φ r s t h +
        (t : ℝ) * (n : ℝ) * Φ r s (t - 1) h + 4 * (s : ℝ) * (n : ℝ) * Φ (r + 1) (s - 1) t h +
        4 * (s : ℝ) * (n : ℝ) * Φ r (s - 1) (t + 1) h + rem (fun r' s' t' ↦ Φ r' s' t' h) := by
    rw [sum_step_b1Counts h g, sum_step_diag_b1Counts h g, sum_step_offDiag_b1Counts h g]
    let a := countOverlapB1 h; let b := countNonOverlapB1 h; let c := cherryCount h
    have hd : ((n - 5 * a - 4 * b - 2 * c : ℕ) : ℝ) =
        (n : ℝ) - 5 * (a : ℝ) - 4 * (b : ℝ) - 2 * (c : ℝ) := by
      have hle := five_overlapB1_add_four_nonOverlapB1_add_two_cherry_le h
      rw [show n - 5 * a - 4 * b - 2 * c = n - (5 * a + 4 * b + 2 * c) by omega, Nat.cast_sub hle]
      push_cast; ring
    dsimp only [g, Φ, rem]; rw [hd]
    have ha1 := mul_descFac_sub_one a r; have ha2 := mul_descFac_sub_two a r
    have hb1 := mul_descFac_sub_one b s; have hb2 := mul_descFac_sub_two b s
    have hc1 := mul_descFac_sub_one c t; have hc2 := mul_descFac_sub_two c t
    rw [descFac_add_one a r, descFac_add_one b s, descFac_add_two b s, descFac_add_one c t,
      show r + 2 = (r + 1) + 1 from rfl, descFac_succ_real a (r + 1), descFac_succ_real a r,
      show t + 2 = (t + 1) + 1 from rfl, descFac_succ_real c (t + 1), descFac_succ_real c t]
    push_cast; have hB := mul_descFac_shift_one b s; have hC := mul_descFac_shift_one c t
    let A0 : ℝ := (a.descFactorial r : ℝ); let Am1 : ℝ := (a.descFactorial (r - 1) : ℝ)
    let B0 : ℝ := (b.descFactorial s : ℝ); let Bm1 : ℝ := (b.descFactorial (s - 1) : ℝ)
    let Bm2 : ℝ := (b.descFactorial (s - 2) : ℝ)
    let C0 : ℝ := (c.descFactorial t : ℝ); let Cm1 : ℝ := (c.descFactorial (t - 1) : ℝ)
    change _ = _
    linear_combination
      (3 * B0 * (C0 + t * Cm1) + 2 * (B0 + s * Bm1) * (C0 + t * Cm1) + 20 * B0 * C0 +
          16 * b * B0 * C0 + 6 * ((n : ℝ) - 5 * a - 4 * b - 2 * c) * B0 * C0 +
          4 * ((n : ℝ) - 5 * a - 4 * b - 2 * c) * (B0 + s * Bm1) * C0) * ha1 +
      (9 * B0 * C0 + 12 * (B0 + s * Bm1) * C0 +
          4 * (B0 + 2 * s * Bm1 + s * (s - 1) * Bm2) * C0) * ha2 +
      (4 * A0 * (C0 + t * Cm1) + 12 * A0 * C0 +
          8 * ((n : ℝ) - 5 * a - 4 * b - 2 * c) * A0 * C0) * hb1 + (16 * A0 * C0) * hb2 +
      (2 * A0 * B0 + 16 * b * A0 * B0 +
          4 * ((n : ℝ) - 5 * a - 4 * b - 2 * c) * A0 * (B0 + s * Bm1)) * hc1 +
      (4 * (A0 + r * Am1) * B0) * hc2 +
      (24 * C0) * ((a : ℝ) * ((a - 1).descFactorial r : ℝ) * hb1 + ((b : ℝ) - s) * B0 * ha1) +
      (12 * (B0 + s * Bm1) + 8 * (B0 + 2 * s * Bm1 + s * (s - 1) * Bm2)) *
        ((a : ℝ) * ((a - 1).descFactorial r : ℝ) * hc1 + ((c : ℝ) - t) * C0 * ha1) -
      2 * A0 * B0 * hC - 16 * A0 * C0 * ((a : ℝ) + c - r - t) * hB
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hadd (f1 f2 : ForwardHistory m.1 → ℝ) : ∫ h, (f1 h + f2 h) ∂(forwardMeasure m) =
      (∫ h, f1 h ∂(forwardMeasure m)) + ∫ h, f2 h ∂(forwardMeasure m) :=
    integral_add Integrable.of_finite Integrable.of_finite
  have hsub (f1 f2 : ForwardHistory m.1 → ℝ) : ∫ h, (f1 h - f2 h) ∂(forwardMeasure m) =
      (∫ h, f1 h ∂(forwardMeasure m)) - ∫ h, f2 h ∂(forwardMeasure m) :=
    integral_sub Integrable.of_finite Integrable.of_finite
  rw [mixedB1Moment_of_two_le (by omega : 2 ≤ n + 1), integral_forwardMeasure_step hn]
  have hpt (h : ForwardHistory m.1) :
      (∑ p : Fin n × Fin n, g (countOverlapB1 (h.step p)) (countNonOverlapB1 (h.step p))
          (cherryCount (h.step p))) / (n : ℝ) ^ 2 =
        (1 - (5 * (r : ℝ) + 4 * (s : ℝ) + 2 * (t : ℝ)) / (n : ℝ)) ^ 2 * Φ r s t h +
        ((t : ℝ) / (n : ℝ)) * Φ r s (t - 1) h + (4 * (s : ℝ) / (n : ℝ)) * Φ (r + 1) (s - 1) t h +
        (4 * (s : ℝ) / (n : ℝ)) * Φ r (s - 1) (t + 1) h + rem (fun r' s' t' ↦ Φ r' s' t' h) /
          (n : ℝ) ^ 2 := by rw [hstep_poly h]; field_simp [hn0]
  change ∫ h : ForwardHistory m.1, _ ∂(forwardMeasure m) = _
  rw [integral_congr_ae (ae_of_all _ hpt)]
  simp only [rem, hadd, hsub, integral_const_mul, integral_div, Φ, m,
    ← mixedB1Moment_of_two_le hn, mixedB1Remainder_def]

/-! ### 3. Asymptotic Moments and Poisson Limit Laws -/

private lemma rem_term_isLittleO (a : ℝ) {f : ℕ → ℝ} {c : ℝ}
    (hf : AsymptoticSim f c (fun _ ↦ 1)) :
    (fun n : ℕ ↦ a * f n / (n : ℝ) ^ 2) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
  have hsq : AsymptoticSim (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1 (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) := by
    rw [asymptoticSim_def]
    exact (isLittleO_zero _ _).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      dsimp only; rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
        Real.rpow_natCast, one_mul, one_div, sub_self]) EventuallyEq.rfl
  exact ((((hf.const_mul a).mul hsq).congr_eventually_right
    (Eventually.of_forall fun _ ↦ by dsimp only; ring)).congr_eventually
    (Eventually.of_forall fun _ ↦ by dsimp only; ring)).isLittleO_rpow_of_lt (by norm_num)

private lemma asymptoticSim_div_natCast {f : ℕ → ℝ} {c : ℝ} (a : ℝ)
    (hf : AsymptoticSim f c (fun _ ↦ 1)) :
    AsymptoticSim (fun n : ℕ ↦ a / (n : ℝ) * f n) (a * c) (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
  have h1 : AsymptoticSim (fun n : ℕ ↦ a / (n : ℝ)) a (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
    rw [asymptoticSim_def]
    exact (isLittleO_zero _ _).congr' ((eventually_ge_atTop 1).mono fun _ _ ↦ by
      dsimp only; rw [Real.rpow_neg_one, div_eq_mul_inv, sub_self]) EventuallyEq.rfl
  exact (h1.mul hf).congr_eventually_right (Eventually.of_forall fun _ ↦ by simp)

/-- Asymptotic evaluation `mixedB1Moment n r s t ~ 0^r * (1 / 8)^s * (1 / 4)^t` as `n → ∞`. -/
theorem asymptoticSim_mixedB1Moment (r s t : ℕ) :
    AsymptoticSim (fun n ↦ mixedB1Moment n r s t)
      ((if r = 0 then 1 else 0) * (1 / 8 : ℝ) ^ s * (1 / 4 : ℝ) ^ t) (fun _ ↦ 1) := by
  let L (r' s' t' : ℕ) : ℝ := (if r' = 0 then 1 else 0) * (1 / 8 : ℝ) ^ s' * (1 / 4 : ℝ) ^ t'
  change AsymptoticSim (fun n ↦ mixedB1Moment n r s t) (L r s t) (fun _ ↦ 1)
  induction s using Nat.strong_induction_on generalizing r t with | _ s ih_s =>
  induction r using Nat.strong_induction_on generalizing t with | _ r ih_r =>
  induction t using Nat.strong_induction_on with | _ t ih_t =>
  by_cases h0 : r = 0 ∧ s = 0 ∧ t = 0
  · rcases h0 with ⟨rfl, rfl, rfl⟩
    have hc : AsymptoticSim (fun _ : ℕ ↦ (1 : ℝ)) 1 (fun _ ↦ 1) := by simp [asymptoticSim_def]
    simpa [L] using hc.congr_eventually ((eventually_ge_atTop 2).mono fun n hn ↦
      (mixedB1Moment_zero hn).symm)
  · let κ : ℕ := 5 * r + 4 * s + 2 * t
    have remO (a : ℝ) (r' s' t' : ℕ)
        (hlt : a ≠ 0 → s' < s ∨ (s' = s ∧ r' < r) ∨ (s' = s ∧ r' = r ∧ t' < t)) :
        (fun n : ℕ ↦ a * mixedB1Moment n r' s' t' / (n : ℝ) ^ 2) =o[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
      by_cases ha : a = 0; · subst ha; simp
      · rcases hlt ha with hs | ⟨rfl, hr⟩ | ⟨rfl, rfl, ht⟩
        · exact rem_term_isLittleO a (ih_s s' hs r' t')
        · exact rem_term_isLittleO a (ih_r r' hr t')
        · exact rem_term_isLittleO a (ih_t t' ht)
    have hrem : (fun n : ℕ ↦ mixedB1Remainder n r s t / (n : ℝ) ^ 2) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
      have p1 := remO ((t : ℝ) * (2 - 5 * (r : ℝ) - 4 * (s : ℝ) - 2 * (t : ℝ))) r s (t - 1)
        fun ha ↦ by rcases t with _ | _ <;> [simp at ha; exact .inr (.inr ⟨rfl, rfl, by omega⟩)]
      have p2 := remO (4 * (r : ℝ)) (r - 1) s (t + 2)
        fun ha ↦ by rcases r with _ | _ <;> [simp at ha; exact .inr (.inl ⟨rfl, by omega⟩)]
      have r1 (a : ℝ) (r' t' : ℕ) := remO ((s : ℝ) * a) r' (s - 1) t'
        fun ha ↦ .inl (by rcases s with _ | _ <;> [simp at ha; omega])
      have r2 (a : ℝ) (r' t' : ℕ) := remO ((s : ℝ) * ((s : ℝ) - 1) * a) r' (s - 2) t'
        fun ha ↦ .inl (by rcases s with _ | _ | _ <;> [simp at ha; norm_num at ha; omega])
      exact (((((((p1.add p2).sub (r1 (2 * (1 + 10 * (r : ℝ) + 8 * (s : ℝ) + 4 * (t : ℝ))) (r + 1)
        t)).add (r1 (2 * (t : ℝ)) (r + 1) (t - 1))).sub (r1 8 r (t + 2))).add
        (r1 (4 * (2 - 5 * (r : ℝ) - 4 * (s : ℝ) - 2 * (t : ℝ))) r (t + 1))).add
        (r2 4 (r + 2) t)).add (r2 8 (r + 1) (t + 1))).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [mixedB1Remainder_def]; ring)
        EventuallyEq.rfl
    have hA : AsymptoticSim (fun n : ℕ ↦ (t : ℝ) / (n : ℝ) * mixedB1Moment n r s (t - 1))
        (4 * (t : ℝ) * L r s t) (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
      cases t with
      | zero => simp [asymptoticSim_zero_iff]
      | succ m =>
        simpa only [Nat.add_sub_cancel, show ((m + 1 : ℕ) : ℝ) * L r s m =
          4 * ((m + 1 : ℕ) : ℝ) * L r s (m + 1) by dsimp only [L]; rw [pow_succ]; ring] using
          asymptoticSim_div_natCast ((m + 1 : ℕ) : ℝ) (ih_t m (by omega))
    have hB : AsymptoticSim (fun n : ℕ ↦ 4 * (s : ℝ) / (n : ℝ) *
          mixedB1Moment n (r + 1) (s - 1) t) 0 (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
      cases s with
      | zero => simp [asymptoticSim_zero_iff]
      | succ m =>
        simpa only [Nat.add_sub_cancel, show L (r + 1) m t = 0 by simp [L], mul_zero] using
          asymptoticSim_div_natCast (4 * ((m + 1 : ℕ) : ℝ)) (ih_s m (by omega) (r + 1) t)
    have hC : AsymptoticSim (fun n : ℕ ↦ 4 * (s : ℝ) / (n : ℝ) *
          mixedB1Moment n r (s - 1) (t + 1)) (8 * (s : ℝ) * L r s t)
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
      cases s with
      | zero => simp [asymptoticSim_zero_iff]
      | succ m =>
        simpa only [Nat.add_sub_cancel, show 4 * ((m + 1 : ℕ) : ℝ) * L r m (t + 1) =
          8 * ((m + 1 : ℕ) : ℝ) * L r (m + 1) t by
          dsimp only [L]; rw [pow_succ _ m, pow_succ _ t]; ring] using
          asymptoticSim_div_natCast (4 * ((m + 1 : ℕ) : ℝ)) (ih_s m (by omega) r (t + 1))
    let ψ (n : ℕ) : ℝ := (t : ℝ) / (n : ℝ) * mixedB1Moment n r s (t - 1) +
      4 * (s : ℝ) / (n : ℝ) * mixedB1Moment n (r + 1) (s - 1) t +
      4 * (s : ℝ) / (n : ℝ) * mixedB1Moment n r (s - 1) (t + 1) +
      mixedB1Remainder n r s t / (n : ℝ) ^ 2
    have hψ : AsymptoticSim ψ ((8 * (s : ℝ) + 4 * (t : ℝ)) * L r s t)
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) := by
      have h123 := (((hA.add hB).add hC).add_isLittleO hrem).congr_eventually
        (Eventually.of_forall fun _ ↦ rfl)
      rwa [show 4 * (t : ℝ) * L r s t + 0 + 8 * (s : ℝ) * L r s t =
        (8 * (s : ℝ) + 4 * (t : ℝ)) * L r s t by ring] at h123
    have htrans := asymptoticSim_of_recurrence (φ := fun n ↦ mixedB1Moment n r s t)
      (by have : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr (by omega); linarith)
      (fun n hn ↦ by
        rw [rec_mixedB1Moment (by omega : 2 ≤ n) r s t]; dsimp only [κ, ψ]; push_cast; ring) hψ
    have hconst : ((8 * (s : ℝ) + 4 * (t : ℝ)) * L r s t) / (2 * (κ : ℝ) + (-1 : ℝ) + 1) =
        L r s t := by
      by_cases hr : r = 0
      · subst hr
        have hst : (0 : ℝ) < 8 * (s : ℝ) + 4 * (t : ℝ) := by
          have : (0 : ℝ) < (s : ℝ) + (t : ℝ) := by exact_mod_cast (by omega : 0 < s + t)
          linarith
        rw [show 2 * (κ : ℝ) + (-1 : ℝ) + 1 = 8 * (s : ℝ) + 4 * (t : ℝ) by
          dsimp only [κ]; push_cast; ring, mul_div_cancel_left₀ _ hst.ne']
      · simp [L, hr]
    rw [neg_add_cancel, hconst] at htrans
    exact htrans.congr_eventually_right (Eventually.of_forall fun _ ↦ Real.rpow_zero _)

private lemma tendsto_joint_nonOverlapB1_cherry_descFac (s t : ℕ) :
    Tendsto (fun n : NatGe2 ↦ ∫ h, ((countNonOverlapB1 h).descFactorial s : ℝ) *
      ((cherryCount h).descFactorial t : ℝ) ∂(forwardMeasure n)) atTop
      (𝓝 ((1 / 8 : ℝ) ^ s * (1 / 4 : ℝ) ^ t)) := by
  have h0 := (asymptoticSim_iff_tendsto_div (Eventually.of_forall fun _ ↦ one_ne_zero)).mp
    (asymptoticSim_mixedB1Moment 0 s t)
  simp only [↓reduceIte, one_mul, div_one] at h0
  refine (tendsto_natGe2_atTop_iff.mpr h0).congr fun ⟨v, hv⟩ ↦ ?_
  rw [mixedB1Moment_of_two_le hv]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp)

/-- `L¹` convergence to `0` of `countOverlapB1` under `forwardMeasure` as `n → ∞`. -/
theorem tendsto_l1_overlapB1_forward :
    Tendsto (fun n : NatGe2 ↦ ∫ h, |(countOverlapB1 h : ℝ)| ∂(forwardMeasure n)) atTop (𝓝 0) := by
  have h100 := (asymptoticSim_iff_tendsto_div (Eventually.of_forall fun _ ↦ one_ne_zero)).mp
    (asymptoticSim_mixedB1Moment 1 0 0)
  simp only [one_ne_zero, ↓reduceIte, pow_zero, mul_one, div_one] at h100
  refine (tendsto_natGe2_atTop_iff.mpr h100).congr fun ⟨v, hv⟩ ↦ ?_
  rw [mixedB1Moment_of_two_le hv]
  exact integral_congr_ae (ae_of_all _ fun h ↦ by
    dsimp only; rw [Nat.descFactorial_one, Nat.descFactorial_zero, Nat.descFactorial_zero,
      Nat.cast_one, mul_one, mul_one, abs_of_nonneg (Nat.cast_nonneg (countOverlapB1 h))])

/-- Joint convergence in distribution of `(countNonOverlapB1, cherryCount)` on `ForwardHistory n`
to `Poisson(1 / 8) ⊗ Poisson(1 / 4)` on `ℕ × ℕ`. -/
theorem tendstoInDistribution_nonOverlapB1_cherry_forward :
    TendstoInDistribution
      (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ (countNonOverlapB1 h, cherryCount h))
      atTop id forwardMeasure
      ((ProbabilityTheory.poissonMeasure (1 / 8)).prod
        (ProbabilityTheory.poissonMeasure (1 / 4))) where
  forall_aemeasurable _ := Measurable.of_discrete.aemeasurable
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    refine MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_tendsto_singleton.mpr fun q ↦ ?_
    rw [← NNReal.tendsto_coe]
    let Z (n : NatGe2) : Fin 2 → ForwardHistory n.1 → ℕ := ![countNonOverlapB1, cherryCount]
    have hpmf := ProbabilityTheory.tendsto_probReal_forall_eq_of_tendsto_joint_factorialMoment
      (s := (Finset.univ : Finset (Fin 2))) (Z := Z) (y := ![1 / 8, 1 / 4])
      (fun _ _ _ ↦ Measurable.of_discrete.aemeasurable)
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite)
      (fun r _ ↦ by
        rw [Fin.prod_univ_two, show ((![1 / 8, 1 / 4] : Fin 2 → ℝ≥0) 0 : ℝ) ^ r 0 *
          ((![1 / 8, 1 / 4] : Fin 2 → ℝ≥0) 1 : ℝ) ^ r 1 =
          (1 / 8 : ℝ) ^ r 0 * (1 / 4 : ℝ) ^ r 1 by simp]
        exact (tendsto_joint_nonOverlapB1_cherry_descFac (r 0) (r 1)).congr fun n ↦
          integral_congr_ae (ae_of_all _ fun h ↦ by
            dsimp only; rw [Fin.prod_univ_two]; simp [Z, descPochhammer_eval_eq_descFactorial]))
      ![q.1, q.2]
    have hq : ({q} : Set (ℕ × ℕ)) = {q.1} ×ˢ {q.2} := by ext ⟨_, _⟩; simp [Prod.ext_iff]
    refine (hpmf.congr fun n ↦ ?_).trans_eq ?_
    · have hset : {ω : ForwardHistory n.1 | ∀ k : Fin 2, Z n k ω = ![q.1, q.2] k} =
          (fun h ↦ (countNonOverlapB1 h, cherryCount h)) ⁻¹' {q} := by
        ext h; simp [Fin.forall_fin_two, Z, Prod.ext_iff]
      simp only [Measure.real_def, ProbabilityMeasure.mk_apply, ENNReal.coe_toNNReal_eq_toReal]
      congr 1; rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton q), ← hset]
      simp
    · rw [ProbabilityMeasure.mk_apply, Measure.map_id, ENNReal.coe_toNNReal_eq_toReal, hq,
        Measure.prod_prod, ENNReal.toReal_mul]; simp [Measure.real]

/-- Joint convergence in distribution of `(countB1, cherryCount)` on `ForwardHistory n` to
`Poisson(1 / 8) ⊗ Poisson(1 / 4)` on `ℕ × ℕ`. -/
theorem tendstoInDistribution_b1_cherry_forward :
    TendstoInDistribution
      (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ (countB1 h, cherryCount h))
      atTop id forwardMeasure
      ((ProbabilityTheory.poissonMeasure (1 / 8)).prod
        (ProbabilityTheory.poissonMeasure (1 / 4))) where
  forall_aemeasurable _ := Measurable.of_discrete.aemeasurable
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    have htilde := MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_tendsto_singleton.mp
      tendstoInDistribution_nonOverlapB1_cherry_forward.tendsto
    refine MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_tendsto_singleton.mpr fun q ↦ ?_
    rw [← NNReal.tendsto_coe]
    have hdiff : Tendsto (fun n : NatGe2 ↦
        (((forwardMeasure n).map (fun h ↦ (countB1 h, cherryCount h)) : Measure (ℕ × ℕ))
          {q}).toReal -
        (((forwardMeasure n).map (fun h ↦ (countNonOverlapB1 h, cherryCount h)) :
          Measure (ℕ × ℕ)) {q}).toReal) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) tendsto_l1_overlapB1_forward
      have hprob (U : ForwardHistory n.1 → ℕ × ℕ) :
          (((forwardMeasure n).map U : Measure (ℕ × ℕ)) {q}).toReal =
            ∫ h, (if U h = q then (1 : ℝ) else 0) ∂(forwardMeasure n) := by
        rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton q),
          ← Measure.real_def,
          ← integral_indicator_one (Measurable.of_discrete (MeasurableSet.singleton q))]
        exact integral_congr_ae (ae_of_all _ fun h ↦ by simp [Set.indicator])
      rw [hprob, hprob, ← integral_sub Integrable.of_finite Integrable.of_finite, Real.norm_eq_abs]
      refine abs_integral_le_integral_abs.trans (integral_mono Integrable.of_finite
        Integrable.of_finite fun h ↦ ?_)
      by_cases hY : countOverlapB1 h = 0
      · have hEq : countB1 h = countNonOverlapB1 h := by have := countB1_eq h; omega
        simp [hEq]
      · have h1 : (1 : ℝ) ≤ |(countOverlapB1 h : ℝ)| := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.pos_of_ne_zero hY
        refine le_trans ?_ h1; dsimp only; split_ifs <;> norm_num
    refine (hdiff.add (NNReal.tendsto_coe.mpr (htilde q))).congr' (Eventually.of_forall fun _ ↦ ?_)
      |> fun h ↦ by rwa [zero_add] at h
    simp only [ProbabilityMeasure.mk_apply, ENNReal.coe_toNNReal_eq_toReal]; ring

/-- Marginal `Poisson(1 / 8)` limit law for `countB1` on `ForwardHistory n` as `n → ∞`. -/
theorem tendstoInDistribution_b1_forward :
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ countB1 h)
      atTop id forwardMeasure (ProbabilityTheory.poissonMeasure (1 / 8)) :=
  tendstoInDistribution_fst_of_prod tendstoInDistribution_b1_cherry_forward

/-- Real-valued joint convergence in distribution of `((countB1 h : ℝ), (cherryCount h : ℝ))` on
`ForwardHistory n` to `((poissonMeasure (1 / 8)).map Nat.cast) ⊗
((poissonMeasure (1 / 4)).map Nat.cast)` on `ℝ × ℝ`. -/
theorem tendstoInDistribution_b1_cherry_forward_real :
    TendstoInDistribution
      (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ ((countB1 h : ℝ), (cherryCount h : ℝ)))
      atTop id forwardMeasure
      (((ProbabilityTheory.poissonMeasure (1 / 8)).map Nat.cast).prod
        ((ProbabilityTheory.poissonMeasure (1 / 4)).map Nat.cast)) := by
  have htilde := tendstoInDistribution_prod_poissonMeasure_of_descFactorial
    (μ := forwardMeasure) (Q₁ := fun _ ↦ countNonOverlapB1) (Q₂ := fun _ ↦ cherryCount)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (1 / 8) (1 / 4) (fun _ _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite)
    (fun s t ↦ by simpa using tendsto_joint_nonOverlapB1_cherry_descFac s t)
  refine tendstoInDistribution_of_tendsto_integral_norm_sub_zero htilde
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (Eventually.of_forall fun _ ↦ Integrable.of_finite) ?_
  refine (tendsto_l1_overlapB1_forward.const_mul 2).congr' (Eventually.of_forall fun n ↦ ?_)
    |> fun h ↦ by simpa only [mul_zero] using h
  rw [← integral_const_mul 2 _]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  have hEq : (countB1 h : ℝ) - (countNonOverlapB1 h : ℝ) = 2 * (countOverlapB1 h : ℝ) := by
    have := countB1_eq h
    exact_mod_cast (by omega : (countB1 h : ℤ) - (countNonOverlapB1 h : ℤ) = 2 * countOverlapB1 h)
  dsimp only; rw [Prod.mk_sub_mk, sub_self, hEq, Prod.norm_mk, norm_zero, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), max_eq_left (by positivity)]

/-- Real-valued marginal `Poisson(1 / 8)` limit law for `(countB1 h : ℝ)` on `ForwardHistory n` as
`n → ∞`. -/
theorem tendstoInDistribution_b1_forward_real :
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ (countB1 h : ℝ))
      atTop id forwardMeasure ((ProbabilityTheory.poissonMeasure (1 / 8)).map Nat.cast) :=
  tendstoInDistribution_fst_of_prod tendstoInDistribution_b1_cherry_forward_real

end Papers.arxiv_2204_07676
