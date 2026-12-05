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

public import Papers.arxiv_2204_07676.Defs
public import Papers.arxiv_2204_07676.FrequentPartition
public import Papers.arxiv_2204_07676.TridentCherry

import Mathlib.Data.Fintype.Prod

/-!
# Frequent Patterns `(c-i)` and `(c-ii)`: Block-Level Step-Delta Classification

Evaluates the exact one-step change `deltaABC mode h i j` in the `(A, B, C)` macro-block counts
under `ForwardHistory.step (i, j)` in terms of the disjoint `BlockRole mode h` partition from
`FrequentPartition.lean`, proving the diagonal (`singleDelta`) and off-diagonal
(`sameBlockDelta` / `distDelta`) formulas used to derive Tables 7–9 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_07676.FreqPart.sameBlockDelta`,
  `Papers.arxiv_2204_07676.FreqPart.deltaABC_embedB_diag`,
  `Papers.arxiv_2204_07676.FreqPart.deltaABC_embedB_ne`,
  `Papers.arxiv_2204_07676.FreqPart.sameBlockDelta_bSlot`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`): Section 3
(Tables 7–9 –, Figure 6(b) ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07676

open Finset PhylogeneticTree
open scoped BigOperators

namespace FreqPart

variable {n : ℕ}

/-- Old-event `(Δa, Δb, Δc)` change when picking two lineages inside the same block. -/
@[expose] def sameBlockOldDelta (m1 m2 : MacroClass) (sameSd : Bool) : ℤ × ℤ × ℤ :=
  if isTridMacro m1 then singleDelta m1
  else if isTridMacro m2 then singleDelta m2
  else if sameSd then singleDelta m1
  else (-1, 0, 1)

/-- New-event `(Δa, Δb, Δc)` change when picking two lineages inside the same block. -/
@[expose] def sameBlockLastDelta (m1 m2 : MacroClass) : ℤ × ℤ × ℤ :=
  if isTridMacro m1 && isTridMacro m2 then (0, 0, 1)
  else newDelta (isQualMacro m1) (isQualMacro m2)

/-- Combined old-event plus new-event `(Δa, Δb, Δc)` change when picking two distinct external
lineages inside the same block of type `A`, `B`, or `C`. -/
@[expose] def sameBlockDelta (m1 m2 : MacroClass) (sameSd : Bool) : ℤ × ℤ × ℤ :=
  let do1 := sameBlockOldDelta m1 m2 sameSd
  let dl1 := sameBlockLastDelta m1 m2
  (do1.1 + dl1.1, do1.2.1 + dl1.2.1, do1.2.2 + dl1.2.2)

theorem sameBlockDelta_bSlot {mode : CMode} {h : ForwardHistory n} (y1 y2 : bSet mode h)
    (heq : y1.1 = y2.1) (s1 s2 : BSlot mode) :
    sameBlockDelta (macroOfBSlot s1) (macroOfBSlot s2)
        (decide (upSide (.inl (.inr (.inl (y1, s1)))) = upSide (.inl (.inr (.inl (y2, s2)))))) =
      sameBlockDelta (macroOfBSlot s1) (macroOfBSlot s2) true := by
  rcases s1 with _ | (_ | _) <;> rcases s2 with _ | (_ | _)
  · rw [upSide_bU, upSide_bU, heq, decide_eq_true rfl]
  all_goals
    simp only [macroOfBSlot_inl, macroOfBSlot_inr, macroOfTrid_inl, macroOfTrid_inr]
    generalize decide (upSide _ = upSide _) = sameSd
    cases sameSd <;> decide

private lemma sameBlockLastDelta_eq_triBool (m1 m2 : MacroClass) :
    sameBlockLastDelta m1 m2 =
      triBool true (!(isTridMacro m1 && isTridMacro m2) && isQualMacro m1)
        (!(isTridMacro m1 && isTridMacro m2) && isQualMacro m2) := by
  cases m1 <;> cases m2 <;> decide

private lemma stepPatTriple_embedB_eq_patTriple {mode : CMode} {h : ForwardHistory n}
    {u1 u2 : BlockRole mode h} {e : Fin (n - 1)} (h1 : blockOfB u1 ≠ some e)
    (h2 : blockOfB u2 ≠ some e) :
    stepPatTriple mode h (embedB mode h u1) (embedB mode h u2) e = patTriple mode h e := by
  simp [stepPatTriple_def, patTriple_def, isTrident_step_embedB, isPatternCOn_step_embedB,
    hitsTrid_def, hitsUp_def, h1, h2]

private def stepOldTri (ht p0 p1 : Bool) (h1 h2 : Fin 4) : ℤ × ℤ × ℤ :=
  let ntr1 := decide (h1 ≠ 0); let ntr2 := decide (h2 ≠ 0)
  let nu10 := decide (h1 ≠ 1); let nu20 := decide (h2 ≠ 1)
  let nu11 := decide (h1 ≠ 2); let nu21 := decide (h2 ≠ 2)
  triBool (ht && ntr1 && ntr2) (p0 && ntr1 && ntr2 && nu10 && nu20)
    (p1 && ntr1 && ntr2 && nu11 && nu21)

private def macroHitCode (m : MacroClass) (sd : Bool) : Fin 4 :=
  if isTridMacro m then 0
  else match m with
    | .aUp => if sd then 2 else 1
    | .bUp => if sd then 2 else 1
    | _ => 3

private lemma stepOldTri_single_check :
    ∀ (m : MacroClass) (sd : Bool), m ≠ .dSlot →
      let (p0, p1) := match m with
        | .aUp | .aQual | .aNqual => (true, true)
        | .bUp | .bQual | .bNqual => (if sd then false else true, if sd then true else false)
        | _ => (false, false)
      stepOldTri true p0 p1 (macroHitCode m sd) 3 - triBool true p0 p1 = singleDelta m := by
  decide

private lemma stepOldTri_same_check (m1 m2 : MacroClass) (sd1 sd2 : Bool) (kind : Fin 4)
    (h0 : kind = 0 → (m1 = .aUp ∨ m1 = .aQual ∨ m1 = .aNqual) ∧
      (m2 = .aUp ∨ m2 = .aQual ∨ m2 = .aNqual))
    (h1 : kind = 1 → (m1 = .bUp ∨ m1 = .bQual ∨ m1 = .bNqual) ∧
      (m2 = .bUp ∨ m2 = .bQual ∨ m2 = .bNqual))
    (h2 : kind = 2 → (m1 = .bUp ∨ m1 = .bQual ∨ m1 = .bNqual) ∧
      (m2 = .bUp ∨ m2 = .bQual ∨ m2 = .bNqual))
    (h3 : kind = 3 → (m1 = .cQual ∨ m1 = .cNqual) ∧ (m2 = .cQual ∨ m2 = .cNqual)) :
    let (p0, p1) := match kind with
      | 0 => (true, true) | 1 => (true, false) | 2 => (false, true) | 3 => (false, false)
    let c1 := if kind = 1 then false else if kind = 2 then true else sd1
    let c2 := if kind = 1 then false else if kind = 2 then true else sd2
    stepOldTri true p0 p1 (macroHitCode m1 c1) (macroHitCode m2 c2) - triBool true p0 p1 =
      sameBlockOldDelta m1 m2 (decide (c1 = c2)) := by
  fin_cases kind
  · obtain ⟨hm1, hm2⟩ := h0 rfl
    rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl <;>
      cases sd1 <;> cases sd2 <;> decide
  · obtain ⟨hm1, hm2⟩ := h1 rfl
    rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl <;> decide +revert
  · obtain ⟨hm1, hm2⟩ := h2 rfl
    rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl <;> decide +revert
  · obtain ⟨hm1, hm2⟩ := h3 rfl
    rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;> decide +revert

private def hitCodeAt {mode : CMode} {h : ForwardHistory n} (u : BlockRole mode h)
    (e : Fin (n - 1)) : Fin 4 :=
  if blockOfB u = some e then
    if tridFlag u then 0 else if upSide u = some 1 then 2 else 1
  else 3

private lemma tridFlag_eq_false_of_upSide {mode : CMode} {h : ForwardHistory n}
    {u : BlockRole mode h} {s : Fin 2} (hu : upSide u = some s) : tridFlag u = false := by
  rcases u with ⟨⟨_, _ | _ | (k | k)⟩ | ⟨_, _ | (k | k)⟩ | ⟨_, (k | k)⟩⟩ | _
  · rw [tridFlag_def, macroOfB_a, macroOfA_inl, isTridMacro_def]
  · rw [tridFlag_def, macroOfB_a, macroOfA_inr_inl, isTridMacro_def]
  · rw [upSide_aT] at hu; cases hu
  · rw [upSide_aT] at hu; cases hu
  · rw [tridFlag_def, macroOfB_b, macroOfBSlot_inl, isTridMacro_def]
  · rw [upSide_bT] at hu; cases hu
  · rw [upSide_bT] at hu; cases hu
  · rw [upSide_c] at hu; cases hu
  · rw [upSide_c] at hu; cases hu
  · rw [upSide_d] at hu; cases hu

private lemma upSide_eq_none_of_tridFlag {mode : CMode} {h : ForwardHistory n}
    {u : BlockRole mode h} (ht : tridFlag u = true) : upSide u = none := by
  rcases u with ⟨⟨_, _ | _ | (k | k)⟩ | ⟨_, _ | (k | k)⟩ | ⟨_, (k | k)⟩⟩ | _
  · rw [tridFlag_def, macroOfB_a, macroOfA_inl, isTridMacro_def] at ht; cases ht
  · rw [tridFlag_def, macroOfB_a, macroOfA_inr_inl, isTridMacro_def] at ht; cases ht
  · exact upSide_aT _ _
  · exact upSide_aT _ _
  · rw [tridFlag_def, macroOfB_b, macroOfBSlot_inl, isTridMacro_def] at ht; cases ht
  · exact upSide_bT _ _
  · exact upSide_bT _ _
  · exact upSide_c _ _
  · exact upSide_c _ _
  · exact upSide_d _

private lemma hitCodeAt_spec {mode : CMode} {h : ForwardHistory n} (u : BlockRole mode h)
    (e : Fin (n - 1)) (hu : blockOfB u = some e → upSide u = some 0 ∨ upSide u = some 1 ∨
      tridFlag u = true) :
    ((!hitsTrid u e) = decide (hitCodeAt u e ≠ 0)) ∧
    (decide (hitsUp u e ≠ some 0) = decide (hitCodeAt u e ≠ 1)) ∧
    (decide (hitsUp u e ≠ some 1) = decide (hitCodeAt u e ≠ 2)) := by
  by_cases hbu : blockOfB u = some e
  · rcases hu hbu with h0 | h1 | ht
    · have hf := tridFlag_eq_false_of_upSide h0
      rw [hitsTrid_def, hitsUp_def]; unfold hitCodeAt; simp [hbu, hf, h0]
    · have hf := tridFlag_eq_false_of_upSide h1
      rw [hitsTrid_def, hitsUp_def]; unfold hitCodeAt; simp [hbu, hf, h1]
    · have hn := upSide_eq_none_of_tridFlag ht
      rw [hitsTrid_def, hitsUp_def]; unfold hitCodeAt; simp [hbu, ht, hn]
  · rw [hitsTrid_def, hitsUp_def]; unfold hitCodeAt; simp [hbu]

private lemma blockRole_up_or_trid {mode : CMode} {h : ForwardHistory n} (u : BlockRole mode h)
    {e : Fin (n - 1)} (hbu : blockOfB u = some e) :
    upSide u = some 0 ∨ upSide u = some 1 ∨ tridFlag u = true := by
  rcases u with ⟨⟨_, _ | _ | (k | k)⟩ | ⟨y, _ | (k | k)⟩ | ⟨_, (k | k)⟩⟩ | _
  · simp [upSide_a0]
  · simp [upSide_a1]
  · simp [tridFlag_def, macroOfB_a, macroOfA_inr_inr, macroOfTrid_inl, isTridMacro_def]
  · simp [tridFlag_def, macroOfB_a, macroOfA_inr_inr, macroOfTrid_inr, isTridMacro_def]
  · rw [upSide_bU]; generalize nonOvSide mode h y.1 = sd; fin_cases sd <;> simp
  · simp [tridFlag_def, macroOfB_b, macroOfBSlot_inr, macroOfTrid_inl, isTridMacro_def]
  · simp [tridFlag_def, macroOfB_b, macroOfBSlot_inr, macroOfTrid_inr, isTridMacro_def]
  · simp [tridFlag_def, macroOfB_c, macroOfTrid_inl, isTridMacro_def]
  · simp [tridFlag_def, macroOfB_c, macroOfTrid_inr, isTridMacro_def]
  · rw [blockOfB_eq_none_of_d] at hbu; cases hbu

private lemma upSide_eq_macroHitCode {mode : CMode} {h : ForwardHistory n} (u : BlockRole mode h)
    {e : Fin (n - 1)} (hbu : blockOfB u = some e) :
    hitCodeAt u e = macroHitCode (macroOfB u) (decide (upSide u = some 1)) := by
  simp only [hitCodeAt, hbu, ↓reduceIte]
  rcases u with ⟨⟨_, _ | _ | (k | k)⟩ | ⟨y, _ | (k | k)⟩ | ⟨_, (k | k)⟩⟩ | _
  · simp [tridFlag_def, upSide_a0, macroOfB_a, macroOfA_inl, isTridMacro_def, macroHitCode]
  · simp [tridFlag_def, upSide_a1, macroOfB_a, macroOfA_inr_inl, isTridMacro_def, macroHitCode]
  · simp [tridFlag_def, macroOfB_a, macroOfA_inr_inr, macroOfTrid_inl, isTridMacro_def,
      macroHitCode]
  · simp [tridFlag_def, macroOfB_a, macroOfA_inr_inr, macroOfTrid_inr, isTridMacro_def,
      macroHitCode]
  · simp only [tridFlag_def, macroOfB_b, upSide_bU, macroOfBSlot_inl, isTridMacro_def]
    dsimp only [macroHitCode]
    by_cases hs : nonOvSide mode h y.1 = 1 <;> simp [hs, isTridMacro_def]
  · simp [tridFlag_def, macroOfB_b, macroOfBSlot_inr, macroOfTrid_inl, isTridMacro_def,
      macroHitCode]
  · simp [tridFlag_def, macroOfB_b, macroOfBSlot_inr, macroOfTrid_inr, isTridMacro_def,
      macroHitCode]
  · simp [tridFlag_def, macroOfB_c, macroOfTrid_inl, isTridMacro_def, macroHitCode]
  · simp [tridFlag_def, macroOfB_c, macroOfTrid_inr, isTridMacro_def, macroHitCode]
  · rw [blockOfB_eq_none_of_d] at hbu; cases hbu

private lemma stepPatTriple_embedB_single {mode : CMode} {h : ForwardHistory n}
    {u1 u2 : BlockRole mode h} {e : Fin (n - 1)} (h1 : blockOfB u1 = some e)
    (h2 : blockOfB u2 ≠ some e) :
    stepPatTriple mode h (embedB mode h u1) (embedB mode h u2) e - patTriple mode h e =
      singleDelta (macroOfB u1) := by
  have hc1 := hitCodeAt_spec u1 e (fun _ ↦ blockRole_up_or_trid u1 h1)
  have hc2 := hitCodeAt_spec u2 e (fun h' ↦ absurd h' h2)
  have hh2 : hitCodeAt u2 e = 3 := by unfold hitCodeAt; simp [h2]
  have hst : stepPatTriple mode h (embedB mode h u1) (embedB mode h u2) e =
      stepOldTri (isTrident h e) (isPatternCOn mode h e 0) (isPatternCOn mode h e 1)
        (hitCodeAt u1 e) 3 := by
    simp only [stepPatTriple_def, stepOldTri, isTrident_step_embedB, isPatternCOn_step_embedB,
      hc1.1, hc1.2.1, hc1.2.2, hc2.2.1, hc2.2.2, hh2]
    rw [hc2.1, hh2]
  rw [hst, patTriple_def, upSide_eq_macroHitCode u1 h1]
  rcases u1 with ⟨⟨x, _ | _ | t1⟩ | ⟨y, _ | t2⟩ | ⟨z, t3⟩⟩ | _
  · rw [blockOfB_a, Option.some.injEq] at h1; subst h1
    have hp0 := isPatternCOn_aSet x 0; have hp1 := isPatternCOn_aSet x 1
    have ht := (isPatternCOn_spec hp0).1
    rw [macroOfB_a, macroOfA_inl, upSide_a0]
    simpa [hp0, hp1, ht] using stepOldTri_single_check .aUp false (by decide)
  · rw [blockOfB_a, Option.some.injEq] at h1; subst h1
    have hp0 := isPatternCOn_aSet x 0; have hp1 := isPatternCOn_aSet x 1
    have ht := (isPatternCOn_spec hp0).1
    rw [macroOfB_a, macroOfA_inr_inl, upSide_a1]
    simpa [hp0, hp1, ht] using stepOldTri_single_check .aUp true (by decide)
  · rw [blockOfB_a, Option.some.injEq] at h1; subst h1
    have hp0 := isPatternCOn_aSet x 0; have hp1 := isPatternCOn_aSet x 1
    have ht := (isPatternCOn_spec hp0).1
    rw [macroOfB_a, macroOfA_inr_inr, upSide_aT]
    rcases t1 with _ | _
    · rw [macroOfTrid_inl]
      simpa [hp0, hp1, ht] using stepOldTri_single_check .aQual false (by decide)
    · rw [macroOfTrid_inr]
      simpa [hp0, hp1, ht] using stepOldTri_single_check .aNqual false (by decide)
  · rw [blockOfB_b, Option.some.injEq] at h1; subst h1
    have hnon := (Finset.mem_filter.mp y.2).2
    have hp0 := isPatternCOn_nonOvSide hnon 0; have hp1 := isPatternCOn_nonOvSide hnon 1
    have ht := (isPatternCOn_spec (isPatternCOn_bSet y)).1
    rw [upSide_bU, macroOfB_b, macroOfBSlot_inl]
    generalize nonOvSide mode h y.1 = sd at hp0 hp1 ⊢
    fin_cases sd
    · simpa [hp0, hp1, ht] using stepOldTri_single_check .bUp false (by decide)
    · simpa [hp0, hp1, ht] using stepOldTri_single_check .bUp true (by decide)
  · rw [blockOfB_b, Option.some.injEq] at h1; subst h1
    have hnon := (Finset.mem_filter.mp y.2).2
    have hp0 := isPatternCOn_nonOvSide hnon 0; have hp1 := isPatternCOn_nonOvSide hnon 1
    have ht := (isPatternCOn_spec (isPatternCOn_bSet y)).1
    rw [upSide_bT, macroOfB_b, macroOfBSlot_inr]
    generalize nonOvSide mode h y.1 = sd at hp0 hp1 ⊢
    rcases t2 with _ | _ <;> fin_cases sd
    · rw [macroOfTrid_inl]
      simpa [hp0, hp1, ht] using stepOldTri_single_check .bQual false (by decide)
    · rw [macroOfTrid_inl]
      have hmc : macroHitCode .bQual true = macroHitCode .bQual false := rfl
      simpa [hp0, hp1, ht, hmc] using stepOldTri_single_check .bQual true (by decide)
    · rw [macroOfTrid_inr]
      simpa [hp0, hp1, ht] using stepOldTri_single_check .bNqual false (by decide)
    · rw [macroOfTrid_inr]
      have hmc : macroHitCode .bNqual true = macroHitCode .bNqual false := rfl
      simpa [hp0, hp1, ht, hmc] using stepOldTri_single_check .bNqual true (by decide)
  · rw [blockOfB_c, Option.some.injEq] at h1; subst h1
    have hz := (Finset.mem_filter.mp z.2).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz
    rw [macroOfB_c, upSide_c]
    rcases t3 with _ | _
    · rw [macroOfTrid_inl]
      simpa [hz.1.1, hz.1.2, hz.2] using stepOldTri_single_check .cQual false (by decide)
    · rw [macroOfTrid_inr]
      simpa [hz.1.1, hz.1.2, hz.2] using stepOldTri_single_check .cNqual false (by decide)
  · rw [blockOfB_eq_none_of_d] at h1; cases h1

private lemma stepPatTriple_embedB_comm (mode : CMode) (h : ForwardHistory n)
    (u1 u2 : BlockRole mode h) (e : Fin (n - 1)) :
    stepPatTriple mode h (embedB mode h u1) (embedB mode h u2) e =
      stepPatTriple mode h (embedB mode h u2) (embedB mode h u1) e := by
  simp only [stepPatTriple_def, isTrident_step_embedB, isPatternCOn_step_embedB]
  congr 1
  · generalize isTrident h e = b0; generalize hitsTrid u1 e = b1; generalize hitsTrid u2 e = b2
    cases b0 <;> cases b1 <;> cases b2 <;> rfl
  · generalize isPatternCOn mode h e 0 = p0
    generalize hitsTrid u1 e = t1; generalize hitsTrid u2 e = t2
    generalize decide (hitsUp u1 e ≠ some 0) = h1; generalize decide (hitsUp u2 e ≠ some 0) = h2
    cases p0 <;> cases t1 <;> cases t2 <;> cases h1 <;> cases h2 <;> rfl
  · generalize isPatternCOn mode h e 1 = p1
    generalize hitsTrid u1 e = t1; generalize hitsTrid u2 e = t2
    generalize decide (hitsUp u1 e ≠ some 1) = h1; generalize decide (hitsUp u2 e ≠ some 1) = h2
    cases p1 <;> cases t1 <;> cases t2 <;> cases h1 <;> cases h2 <;> rfl

private lemma stepPatTriple_embedB_same (mode : CMode) (h : ForwardHistory n)
    (u1 u2 : BlockRole mode h) (e : Fin (n - 1)) (h1 : blockOfB u1 = some e)
    (h2 : blockOfB u2 = some e) :
    stepPatTriple mode h (embedB mode h u1) (embedB mode h u2) e - patTriple mode h e =
      sameBlockOldDelta (macroOfB u1) (macroOfB u2) (decide (upSide u1 = upSide u2)) := by
  have hc1 := hitCodeAt_spec u1 e (fun _ ↦ blockRole_up_or_trid u1 h1)
  have hc2 := hitCodeAt_spec u2 e (fun _ ↦ blockRole_up_or_trid u2 h2)
  have hst : stepPatTriple mode h (embedB mode h u1) (embedB mode h u2) e =
      stepOldTri (isTrident h e) (isPatternCOn mode h e 0) (isPatternCOn mode h e 1)
        (hitCodeAt u1 e) (hitCodeAt u2 e) := by
    simp only [stepPatTriple_def, stepOldTri, isTrident_step_embedB, isPatternCOn_step_embedB,
      hc1.2.1, hc1.2.2, hc2.2.1, hc2.2.2]
    rw [hc1.1, hc2.1]
  rw [hst, patTriple_def, upSide_eq_macroHitCode u1 h1, upSide_eq_macroHitCode u2 h2]
  rcases u1 with ⟨⟨x1, s1⟩ | ⟨y1, s1⟩ | ⟨z1, t1⟩⟩ | d1 <;>
    rcases u2 with ⟨⟨x2, s2⟩ | ⟨y2, s2⟩ | ⟨z2, t2⟩⟩ | d2 <;>
    simp only [blockOfB_a, blockOfB_b, blockOfB_c, blockOfB_eq_none_of_d,
      Option.some.injEq, reduceCtorEq] at h1 h2
  · obtain rfl := h1; obtain rfl := Subtype.ext h2.symm
    have hp0 := isPatternCOn_aSet x1 0; have hp1 := isPatternCOn_aSet x1 1
    have ht := (isPatternCOn_spec hp0).1
    have hmA : ∀ s : ASlot mode, macroOfA s = .aUp ∨ macroOfA s = .aQual ∨
        macroOfA s = .aNqual := by
      rintro (_ | _ | (_ | _)) <;>
        simp [macroOfA_inl, macroOfA_inr_inl, macroOfA_inr_inr, macroOfTrid_inl, macroOfTrid_inr]
    have hchk := stepOldTri_same_check (macroOfA s1) (macroOfA s2)
      (decide (upSide (.inl (.inl (x1, s1))) = some 1))
      (decide (upSide (.inl (.inl (x1, s2))) = some 1)) 0
      (fun _ ↦ ⟨hmA s1, hmA s2⟩) (fun hc ↦ by cases hc) (fun hc ↦ by cases hc)
      (fun hc ↦ by cases hc)
    rw [hp0, hp1, ht]; dsimp only at hchk
    rw [macroOfB_a, macroOfB_a]
    refine hchk.trans ?_
    rcases s1 with _ | _ | (_ | _) <;> rcases s2 with _ | _ | (_ | _) <;>
      simp only [upSide_a0, upSide_a1, upSide_aT, macroOfA_inl, macroOfA_inr_inl,
        macroOfA_inr_inr, macroOfTrid_inl, macroOfTrid_inr] <;>
      simp [sameBlockOldDelta, isTridMacro_def]
  · exact absurd (h1.trans h2.symm) (disj_ab x1 y2)
  · exact absurd (h1.trans h2.symm) (disj_ac (x := x1) (z := z2))
  · exact absurd (h2.trans h1.symm) (disj_ab x2 y1)
  · obtain rfl := h1; obtain rfl := Subtype.ext h2.symm
    have hnon := (Finset.mem_filter.mp y1.2).2
    have hp0 := isPatternCOn_nonOvSide hnon 0; have hp1 := isPatternCOn_nonOvSide hnon 1
    have ht := (isPatternCOn_spec (isPatternCOn_bSet y1)).1
    have hmB : ∀ s : BSlot mode, macroOfBSlot s = .bUp ∨ macroOfBSlot s = .bQual ∨
        macroOfBSlot s = .bNqual := by
      rintro (_ | (_ | _)) <;>
        simp [macroOfBSlot_inl, macroOfBSlot_inr, macroOfTrid_inl, macroOfTrid_inr]
    have hsB (s : BSlot mode) : decide (upSide (.inl (.inr (.inl (y1, s)))) = some 1) =
        (match s with | .inl _ => decide (nonOvSide mode h y1.1 = 1) | .inr _ => false) := by
      rcases s with _ | (_ | _) <;> simp [upSide_bU, upSide_bT]
    have hc_eq (s : BSlot mode) :
        macroHitCode (macroOfBSlot s) (match s with | .inl _ => true | .inr _ => false) =
          macroHitCode (macroOfBSlot s) true := by
      rcases s with _ | (_ | _) <;>
        simp only [macroOfBSlot_inl, macroOfBSlot_inr, macroOfTrid_inl, macroOfTrid_inr] <;> rfl
    rw [hp0, hp1, ht, macroOfB_b, macroOfB_b]
    generalize nonOvSide mode h y1.1 = sd at hsB ⊢
    fin_cases sd
    · have hchk := stepOldTri_same_check (macroOfBSlot s1) (macroOfBSlot s2) false false 1
        (fun hc ↦ by cases hc) (fun _ ↦ ⟨hmB s1, hmB s2⟩) (fun hc ↦ by cases hc)
        (fun hc ↦ by cases hc)
      dsimp only at hchk ⊢
      have h1' : decide (upSide (.inl (.inr (.inl (y1, s1)))) = some 1) = false := by
        rw [hsB]; rcases s1 with _ | _ <;> rfl
      have h2' : decide (upSide (.inl (.inr (.inl (y1, s2)))) = some 1) = false := by
        rw [hsB]; rcases s2 with _ | _ <;> rfl
      rw [h1', h2']
      refine hchk.trans ?_
      rcases s1 with _ | (_ | _) <;> rcases s2 with _ | (_ | _) <;>
        simp [upSide_bU, macroOfBSlot_inl, macroOfBSlot_inr, macroOfTrid_inl,
          macroOfTrid_inr, sameBlockOldDelta, isTridMacro_def]
    · have hchk := stepOldTri_same_check (macroOfBSlot s1) (macroOfBSlot s2) true true 2
        (fun hc ↦ by cases hc) (fun hc ↦ by cases hc) (fun _ ↦ ⟨hmB s1, hmB s2⟩)
        (fun hc ↦ by cases hc)
      dsimp only at hchk ⊢
      rw [hsB s1, hsB s2]
      have h1val : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
      simp only [h1val, decide_true, hc_eq s1, hc_eq s2]
      refine hchk.trans ?_
      rcases s1 with _ | (_ | _) <;> rcases s2 with _ | (_ | _) <;>
        simp [upSide_bU, macroOfBSlot_inl, macroOfBSlot_inr, macroOfTrid_inl,
          macroOfTrid_inr, sameBlockOldDelta, isTridMacro_def]
  · exact absurd (h1.trans h2.symm) (disj_bc (y := y1) (z := z2))
  · exact absurd (h2.trans h1.symm) (disj_ac (x := x2) (z := z1))
  · exact absurd (h2.trans h1.symm) (disj_bc (y := y2) (z := z1))
  · obtain rfl := h1; obtain rfl := Subtype.ext h2.symm
    have hz := (Finset.mem_filter.mp z1.2).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz
    have hmC : ∀ t : TridSlot mode,
        macroOfTrid MacroClass.cQual .cNqual t = .cQual ∨
          macroOfTrid MacroClass.cQual .cNqual t = .cNqual := by
      rintro (_ | _) <;> simp [macroOfTrid_inl, macroOfTrid_inr]
    have hchk := stepOldTri_same_check (macroOfTrid .cQual .cNqual t1)
      (macroOfTrid .cQual .cNqual t2) false false 3
      (fun hc ↦ by cases hc) (fun hc ↦ by cases hc) (fun hc ↦ by cases hc)
      (fun _ ↦ ⟨hmC t1, hmC t2⟩)
    rw [hz.1.1, hz.1.2, hz.2, macroOfB_c, macroOfB_c, upSide_c, upSide_c]
    dsimp only at hchk ⊢
    refine hchk.trans ?_
    rcases t1 with _ | _ <;> rcases t2 with _ | _ <;>
      simp [macroOfTrid_inl, macroOfTrid_inr, sameBlockOldDelta, isTridMacro_def]

private lemma extEventIdx_embedB_spec (mode : CMode) (h : ForwardHistory n)
    (u : BlockRole mode h) :
    isTrident h (extEventIdx h (embedB mode h u)) = tridFlag u ∧
      (isTrident h (extEventIdx h (embedB mode h u)) &&
        modeSlot mode (h.extLineages (embedB mode h u)).2) = isQualMacro (macroOfB u) ∧
      (tridFlag u = true → blockOfB u = some (extEventIdx h (embedB mode h u))) := by
  have htr_slot (t : TridSlot mode) :
      modeSlot mode (tridSlot mode t) = match t with | .inl _ => true | .inr _ => false := by
    cases mode <;> rcases t with k | k <;> fin_cases k <;> rfl
  rcases u with ⟨⟨x, k | k | t⟩ | ⟨y, k | t⟩ | ⟨z, t⟩⟩ | d
  · have hs := isPatternCOn_spec (isPatternCOn_aSet x 0)
    have hl : h.extLineages (embedB mode h (.inl (.inl (x, .inl k)))) = cUp h x.1 0 k := by
      rw [embedB_inl, h_extLineages_embedS, sLineage_a0]
    have hnt : isTrident h (extEventIdx h (embedB mode h (.inl (.inl (x, .inl k))))) = false := by
      cases htr : isTrident h (extEventIdx h (embedB mode h (.inl (.inl (x, .inl k)))))
      · rfl
      · exact absurd (by simp [hl, extEventIdx_val]) (hs.2.2.1 _ htr k)
    simp [hnt, tridFlag_def, macroOfB_a, macroOfA_inl, isTridMacro_def, isQualMacro_def]
  · have hs := isPatternCOn_spec (isPatternCOn_aSet x 1)
    have hl : h.extLineages (embedB mode h (.inl (.inl (x, .inr (.inl k))))) = cUp h x.1 1 k := by
      rw [embedB_inl, h_extLineages_embedS, sLineage_a1]
    have hnt : isTrident h (extEventIdx h (embedB mode h (.inl (.inl (x, .inr (.inl k)))))) =
        false := by
      cases htr : isTrident h (extEventIdx h (embedB mode h (.inl (.inl (x, .inr (.inl k))))))
      · rfl
      · exact absurd (by simp [hl, extEventIdx_val]) (hs.2.2.1 _ htr k)
    simp [hnt, tridFlag_def, macroOfB_a, macroOfA_inr_inl, isTridMacro_def, isQualMacro_def]
  · have hl : h.extLineages (embedB mode h (.inl (.inl (x, .inr (.inr t))))) =
        (x.1.val, tridSlot mode t) := by
      rw [embedB_inl, h_extLineages_embedS, sLineage_aT]
    have hev : extEventIdx h (embedB mode h (.inl (.inl (x, .inr (.inr t))))) = x.1 :=
      Fin.ext (by simp [extEventIdx_val, hl])
    have ht := (isPatternCOn_spec (isPatternCOn_aSet x 0)).1
    rcases t with _ | _ <;>
      simp [hev, hl, ht, htr_slot, blockOfB_a, tridFlag_def, macroOfB_a, macroOfA_inr_inr,
        macroOfTrid_inl, macroOfTrid_inr, isTridMacro_def, isQualMacro_def]
  · have hs := isPatternCOn_spec (isPatternCOn_bSet y)
    have hl : h.extLineages (embedB mode h (.inl (.inr (.inl (y, .inl k))))) =
        cUp h y.1 (nonOvSide mode h y.1) k := by
      rw [embedB_inl, h_extLineages_embedS, sLineage_bU]
    have hnt : isTrident h (extEventIdx h (embedB mode h (.inl (.inr (.inl (y, .inl k)))))) =
        false := by
      cases htr : isTrident h (extEventIdx h (embedB mode h (.inl (.inr (.inl (y, .inl k))))))
      · rfl
      · exact absurd (by simp [hl, extEventIdx_val]) (hs.2.2.1 _ htr k)
    simp [hnt, tridFlag_def, macroOfB_b, macroOfBSlot_inl, isTridMacro_def, isQualMacro_def]
  · have hl : h.extLineages (embedB mode h (.inl (.inr (.inl (y, .inr t))))) =
        (y.1.val, tridSlot mode t) := by
      rw [embedB_inl, h_extLineages_embedS, sLineage_bT]
    have hev : extEventIdx h (embedB mode h (.inl (.inr (.inl (y, .inr t))))) = y.1 :=
      Fin.ext (by simp [extEventIdx_val, hl])
    have ht := (isPatternCOn_spec (isPatternCOn_bSet y)).1
    rcases t with _ | _ <;>
      simp [hev, hl, ht, htr_slot, blockOfB_b, tridFlag_def, macroOfB_b, macroOfBSlot_inr,
        macroOfTrid_inl, macroOfTrid_inr, isTridMacro_def, isQualMacro_def]
  · have hl : h.extLineages (embedB mode h (.inl (.inr (.inr (z, t))))) =
        (z.1.val, tridSlot mode t) := by
      rw [embedB_inl, h_extLineages_embedS, sLineage_c]
    have hev : extEventIdx h (embedB mode h (.inl (.inr (.inr (z, t))))) = z.1 :=
      Fin.ext (by simp [extEventIdx_val, hl])
    have ht := isTrident_cSet z
    rcases t with _ | _ <;>
      simp [hev, hl, ht, htr_slot, blockOfB_c, tridFlag_def, macroOfB_c,
        macroOfTrid_inl, macroOfTrid_inr, isTridMacro_def, isQualMacro_def]
  · have hnt : isTrident h (extEventIdx h (embedB mode h (.inr d))) = false := by
      cases htr : isTrident h (extEventIdx h (embedB mode h (.inr d)))
      · rfl
      · exfalso
        have hlin : ∃ s : LineageSlot, (s = .o0 ∨ s = .mid ∨ s = .o1) ∧
            h.extLineages d.1 = ((extEventIdx h d.1).val, s) := by
          have hr := ((isTrident_eq_true_iff h _).mp htr).1
          have hv : (h.events (extEventIdx h d.1)).validSlot (h.extLineages d.1).2 = true := by
            have h1 := h.extLineages_validSlot d.1
            have h2 : (⟨(h.extLineages d.1).1, h.extLineages_fst_lt d.1⟩ : Fin (n - 1)) =
                extEventIdx h d.1 := Fin.ext (extEventIdx_val h d.1).symm
            rwa [h2] at h1
          rcases (validSlot_isRetic_iff hr).mp hv with hs | hs | hs
          · exact ⟨.o0, Or.inl rfl, Prod.ext (extEventIdx_val h d.1).symm hs⟩
          · exact ⟨.mid, Or.inr (Or.inl rfl), Prod.ext (extEventIdx_val h d.1).symm hs⟩
          · exact ⟨.o1, Or.inr (Or.inr rfl), Prod.ext (extEventIdx_val h d.1).symm hs⟩
        obtain ⟨s, hs, hEq⟩ := hlin
        exact avoid_trident_of_blockOfB_ne (u := .inr d) htr
          (by rw [blockOfB_eq_none_of_d]; simp) hs hEq
    simp [hnt, tridFlag_def, macroOfB_d, isTridMacro_def, isQualMacro_def]

private lemma deltaLast_embedB_ne (mode : CMode) (h : ForwardHistory n)
    {u1 u2 : BlockRole mode h} (hne : u1 ≠ u2) :
    deltaLast mode h (embedB mode h u1) (embedB mode h u2) =
      if (blockOfB u1 = blockOfB u2) ∧ (blockOfB u1).isSome then
        sameBlockLastDelta (macroOfB u1) (macroOfB u2)
      else newDelta (isQualMacro (macroOfB u1)) (isQualMacro (macroOfB u2)) := by
  have hij : embedB mode h u1 ≠ embedB mode h u2 := (embedB_bijective mode h).1.ne hne
  have hs1 := extEventIdx_embedB_spec mode h u1
  have hs2 := extEventIdx_embedB_spec mode h u2
  have htr_last : isTrident (h.step (embedB mode h u1, embedB mode h u2))
      ⟨n - 1, by have := h.two_le; omega⟩ = true := by
    rw [isTrident_step_last, decide_eq_true hij]
  have hp0 : isPatternCOn mode (h.step (embedB mode h u1, embedB mode h u2))
      ⟨n - 1, by have := h.two_le; omega⟩ 0 =
      (decide (extEventIdx h (embedB mode h u1) ≠ extEventIdx h (embedB mode h u2)) &&
        isQualMacro (macroOfB u1)) := by
    rw [isPatternCOn_step_last, decide_eq_true hij, Bool.true_and]
    simp only [↓reduceIte, Bool.and_assoc, hs1.2.1]
  have hp1 : isPatternCOn mode (h.step (embedB mode h u1, embedB mode h u2))
      ⟨n - 1, by have := h.two_le; omega⟩ 1 =
      (decide (extEventIdx h (embedB mode h u1) ≠ extEventIdx h (embedB mode h u2)) &&
        isQualMacro (macroOfB u2)) := by
    rw [isPatternCOn_step_last, decide_eq_true hij, Bool.true_and]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Bool.and_assoc, hs2.2.1]
  have hq_trid (u : BlockRole mode h) (hq : isQualMacro (macroOfB u) = true) :
      tridFlag u = true := by
    rw [tridFlag_def, isTridMacro_def]
    rw [isQualMacro_def] at hq
    cases hm : macroOfB u <;> rw [hm] at hq <;> simp_all
  have hev_qual (hq1 : isQualMacro (macroOfB u1) = true ∨ isQualMacro (macroOfB u2) = true) :
      (extEventIdx h (embedB mode h u1) = extEventIdx h (embedB mode h u2)) ↔
        (blockOfB u1 = blockOfB u2 ∧ (blockOfB u1).isSome = true ∧
          tridFlag u1 = true ∧ tridFlag u2 = true) := by
    constructor
    · intro hEq
      have ht_eq : tridFlag u1 = tridFlag u2 := by rw [← hs1.1, ← hs2.1, hEq]
      have ht1 : tridFlag u1 = true := by
        rcases hq1 with h1 | h2
        · exact hq_trid u1 h1
        · exact ht_eq.trans (hq_trid u2 h2)
      have ht2 : tridFlag u2 = true := ht_eq ▸ ht1
      have hb1 := hs1.2.2 ht1; have hb2 := hs2.2.2 ht2
      rw [hb1, hb2, hEq]; exact ⟨rfl, rfl, ht1, ht2⟩
    · rintro ⟨hb, _, ht1, ht2⟩
      have hb1 := hs1.2.2 ht1; have hb2 := hs2.2.2 ht2
      rw [← hb, hb1] at hb2; exact Option.some.inj hb2
  have hdl : deltaLast mode h (embedB mode h u1) (embedB mode h u2) =
      triBool true (decide (extEventIdx h (embedB mode h u1) ≠ extEventIdx h (embedB mode h u2)) &&
        isQualMacro (macroOfB u1))
        (decide (extEventIdx h (embedB mode h u1) ≠ extEventIdx h (embedB mode h u2)) &&
        isQualMacro (macroOfB u2)) := by
    simp only [deltaLast_def, htr_last, hp0, hp1]
  have hnd (a b : Bool) : newDelta a b = triBool true a b := by cases a <;> cases b <;> decide
  by_cases hsame : blockOfB u1 = blockOfB u2 ∧ (blockOfB u1).isSome = true
  · have hsome2 : (blockOfB u2).isSome = true := hsame.1 ▸ hsame.2
    rw [hdl, sameBlockLastDelta_eq_triBool]
    split_ifs
    by_cases hq12 : isQualMacro (macroOfB u1) = true ∨ isQualMacro (macroOfB u2) = true
    · have hiff := hev_qual hq12
      have hdec : decide (extEventIdx h (embedB mode h u1) ≠ extEventIdx h (embedB mode h u2)) =
          !(isTridMacro (macroOfB u1) && isTridMacro (macroOfB u2)) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, ne_eq, hiff]
        simp only [hsame.1, hsome2, true_and, tridFlag_def, Bool.not_and]
        cases isTridMacro (macroOfB u1) <;> cases isTridMacro (macroOfB u2) <;> simp
      rw [hdec]
    · simp only [not_or, Bool.not_eq_true] at hq12
      simp only [hq12.1, hq12.2, Bool.and_false]
  · rw [hdl, hnd]
    split_ifs
    by_cases hq12 : isQualMacro (macroOfB u1) = true ∨ isQualMacro (macroOfB u2) = true
    · have hne_ev : extEventIdx h (embedB mode h u1) ≠ extEventIdx h (embedB mode h u2) :=
        fun hEq ↦ hsame ⟨((hev_qual hq12).mp hEq).1, ((hev_qual hq12).mp hEq).2.1⟩
      simp [hne_ev]
    · simp only [not_or, Bool.not_eq_true] at hq12; simp [hq12.1, hq12.2]

/-- Exact one-step `(Δa, Δb, Δc)` vector for a branching (`i = j`) step at `embedB mode h u`. -/
theorem deltaABC_embedB_diag (mode : CMode) (h : ForwardHistory n) (u : BlockRole mode h) :
    deltaABC mode h (embedB mode h u) (embedB mode h u) = singleDelta (macroOfB u) := by
  rw [deltaABC_eq_sum]
  have hlast : deltaLast mode h (embedB mode h u) (embedB mode h u) = (0, 0, 0) := by
    rw [deltaLast_def, isTrident_step_last, isPatternCOn_step_last, isPatternCOn_step_last]
    rw [triBool_def]; simp
  rw [hlast]; change _ + (0 : ℤ × ℤ × ℤ) = _; rw [add_zero]
  cases hb : blockOfB u with
  | none =>
    have h0 : singleDelta (macroOfB u) = 0 := by
      rcases u with ⟨⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩⟩ | _
      · rw [blockOfB_a] at hb; cases hb
      · rw [blockOfB_b] at hb; cases hb
      · rw [blockOfB_c] at hb; cases hb
      · rw [macroOfB_d, singleDelta_def]; rfl
    rw [h0]
    exact Finset.sum_eq_zero fun e _ ↦ by
      rw [stepPatTriple_embedB_eq_patTriple (by simp [hb]) (by simp [hb]), sub_self]
  | some e0 =>
    rw [Finset.sum_eq_single e0]
    · rw [stepPatTriple_embedB_same mode h u u e0 hb hb, decide_eq_true rfl]
      cases macroOfB u <;> decide
    · intro e _ hne
      rw [stepPatTriple_embedB_eq_patTriple (by rw [hb]; simp [hne.symm])
        (by rw [hb]; simp [hne.symm]), sub_self]
    · intro hm; exact absurd (Finset.mem_univ e0) hm

private def blockOldDelta {mode : CMode} {h : ForwardHistory n} (u : BlockRole mode h)
    (e : Fin (n - 1)) : ℤ × ℤ × ℤ :=
  if blockOfB u = some e then singleDelta (macroOfB u) else 0

private lemma sum_blockOldDelta {mode : CMode} {h : ForwardHistory n} (u : BlockRole mode h) :
    (∑ e : Fin (n - 1), blockOldDelta u e) = singleDelta (macroOfB u) := by
  cases hb : blockOfB u with
  | none =>
    have h0 : singleDelta (macroOfB u) = 0 := by
      rcases u with ⟨⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩⟩ | _
      · rw [blockOfB_a] at hb; cases hb
      · rw [blockOfB_b] at hb; cases hb
      · rw [blockOfB_c] at hb; cases hb
      · rw [macroOfB_d, singleDelta_def]; rfl
    rw [h0]; exact Finset.sum_eq_zero fun e _ ↦ by simp [blockOldDelta, hb]
  | some e0 =>
    rw [Finset.sum_eq_single e0 (fun e _ hne ↦ by
      simp [blockOldDelta, hb, hne.symm]) (fun hm ↦ absurd (Finset.mem_univ e0) hm)]
    simp [blockOldDelta, hb]

/-- Exact one-step `(Δa, Δb, Δc)` vector for a reticulation (`u1 ≠ u2`) step at
`(embedB mode h u1, embedB mode h u2)`. -/
theorem deltaABC_embedB_ne (mode : CMode) (h : ForwardHistory n)
    {u1 u2 : BlockRole mode h} (hne : u1 ≠ u2) :
    deltaABC mode h (embedB mode h u1) (embedB mode h u2) =
      if (blockOfB u1 = blockOfB u2) ∧ (blockOfB u1).isSome then
        sameBlockDelta (macroOfB u1) (macroOfB u2) (decide (upSide u1 = upSide u2))
      else distDelta (macroOfB u1) (macroOfB u2) := by
  rw [deltaABC_eq_sum, deltaLast_embedB_ne mode h hne]
  by_cases hsame : blockOfB u1 = blockOfB u2 ∧ (blockOfB u1).isSome = true
  · split_ifs
    obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp hsame.2
    have he2 : blockOfB u2 = some e0 := hsame.1.symm.trans he0
    rw [Finset.sum_eq_single e0 (fun e _ hne' ↦ by
        rw [stepPatTriple_embedB_eq_patTriple (by rw [he0]; simp [hne'.symm])
          (by rw [he2]; simp [hne'.symm]), sub_self])
      (fun hm ↦ absurd (Finset.mem_univ e0) hm), stepPatTriple_embedB_same mode h u1 u2 e0 he0 he2]
    rfl
  · split_ifs
    have hold : (∑ e : Fin (n - 1),
          (stepPatTriple mode h (embedB mode h u1) (embedB mode h u2) e - patTriple mode h e)) =
        ∑ e : Fin (n - 1), (blockOldDelta u1 e + blockOldDelta u2 e) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases h1 : blockOfB u1 = some e <;> by_cases h2 : blockOfB u2 = some e
      · exact absurd ⟨h1.trans h2.symm, by simp [h1]⟩ hsame
      · simp [blockOldDelta, h1, h2, stepPatTriple_embedB_single h1 h2]
      · simp only [blockOldDelta, h1, h2, ↓reduceIte, zero_add]
        rw [stepPatTriple_embedB_comm]; exact stepPatTriple_embedB_single h2 h1
      · simp [blockOldDelta, h1, h2, stepPatTriple_embedB_eq_patTriple h1 h2]
    rw [hold, Finset.sum_add_distrib, sum_blockOldDelta, sum_blockOldDelta]
    rfl

end FreqPart

end Papers.arxiv_2204_07676
