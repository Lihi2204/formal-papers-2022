module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Delcourt, Reaz Huq, Pawel Pralat,
   "Almost All 9-Regular Graphs Have a Modulo-5 Orientation", arXiv:2210.12103,
   https://arxiv.org/abs/2210.12103, DOI: https://doi.org/10.37236/12513. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12103.CycleTiltedCounting

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Exact Edge-Orientation Fiber Count for Disjoint Cycle Tuples

This module proves the exact fiber sum over half-edge direction assignments compatible with a
fixed cycle edge orientation `b` on a vertex-disjoint consistent cycle tuple `C`
(Delcourt–Huq–Prałat, `arXiv:2210.12103`, Section 2, Equations `(695)`–`(706)`).

## Main declarations

* `Papers.arxiv_2210_12103.sum_validOrientationCount_edgeOrient_fiber`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Section 2,
Equations `(695)`–`(706)`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2210_12103

/-! ### Local Combinatorial Helpers -/

private lemma card_fin7_eq_zero :
    Fintype.card {d : Fin 7 → Bool // #{j : Fin 7 | d j = true} = 0} = 1 := by decide
private lemma card_fin7_eq_five :
    Fintype.card {d : Fin 7 → Bool // #{j : Fin 7 | d j = true} = 5} = 21 := by decide
private lemma card_fin7_eq_two :
    Fintype.card {d : Fin 7 → Bool // #{j : Fin 7 | d j = true} = 2} = 21 := by decide
private lemma card_fin7_eq_seven :
    Fintype.card {d : Fin 7 → Bool // #{j : Fin 7 | d j = true} = 7} = 1 := by decide
private lemma card_fin7_eq_one :
    Fintype.card {d : Fin 7 → Bool // #{j : Fin 7 | d j = true} = 1} = 7 := by decide
private lemma card_fin7_eq_six :
    Fintype.card {d : Fin 7 → Bool // #{j : Fin 7 | d j = true} = 6} = 7 := by decide
private lemma card_fin9_eq_two :
    Fintype.card {d : Fin 9 → Bool // #{j : Fin 9 | d j = true} = 2} = 36 := by decide
private lemma card_fin9_eq_seven :
    Fintype.card {d : Fin 9 → Bool // #{j : Fin 9 | d j = true} = 7} = 36 := by decide

private lemma card_fin9_rem_eq (j₁ j₂ : Fin 9) (hj : j₁ ≠ j₂) (t₁ t₂ : Bool) (c : ℕ) :
    Fintype.card {d : Fin 9 → Bool //
      d j₁ = t₁ ∧ d j₂ = t₂ ∧
      #{j : Fin 9 | j ≠ j₁ ∧ j ≠ j₂ ∧ d j = true} = c} =
    Fintype.card {d : Fin 7 → Bool // #{j : Fin 7 | d j = true} = c} := by
  classical
  let Rem := {j : Fin 9 // j ≠ j₁ ∧ j ≠ j₂}
  have hcard_rem : Fintype.card Rem = 7 := by
    dsimp only [Rem]
    have hset : (Finset.univ.filter fun j : Fin 9 ↦ j ≠ j₁ ∧ j ≠ j₂) =
        (Finset.univ.erase j₁).erase j₂ := by
      ext j; simp [and_comm]
    rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
      Finset.card_univ, Fintype.card_fin]
    · exact Finset.mem_univ j₁
    · exact Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j₂⟩
  let e_rem : Rem ≃ Fin 7 := Fintype.equivFinOfCardEq hcard_rem
  refine Fintype.card_congr
    { toFun := fun d ↦ ⟨fun u ↦ d.1 (e_rem.symm u).1, by
        refine (Finset.card_bij (fun u _ ↦ (e_rem.symm u).1) ?_ ?_ ?_).trans d.2.2.2
        · intro u hu
          rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, (e_rem.symm u).2.1, (e_rem.symm u).2.2, hu.2⟩
        · intro u₁ _ u₂ _ heq
          exact e_rem.symm.injective (Subtype.ext heq)
        · intro j hj_mem
          rw [Finset.mem_filter] at hj_mem
          refine ⟨e_rem ⟨j, hj_mem.2.1, hj_mem.2.2.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [hj_mem.2.2.2]
          · simp⟩
      invFun := fun g ↦
        ⟨fun j ↦ if h1 : j = j₁ then t₁ else if h2 : j = j₂ then t₂ else g.1 (e_rem ⟨j, h1, h2⟩),
          by
            refine ⟨?_, ?_, ?_⟩
            · simp
            · dsimp only
              rw [dite_eq_right_of_eq_false (eq_false hj.symm)]
              simp
            · refine (Finset.card_bij
                (fun j hj_mem ↦
                  have h := (Finset.mem_filter.mp hj_mem).2
                  e_rem ⟨j, h.1, h.2.1⟩) ?_ ?_ ?_).trans g.2
              · intro j hj_mem
                have h := (Finset.mem_filter.mp hj_mem).2
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                have hd := h.2.2
                dsimp only at hd
                rw [dite_eq_right_of_eq_false (eq_false h.1),
                  dite_eq_right_of_eq_false (eq_false h.2.1)] at hd
                exact hd
              · intro a₁ ha₁ a₂ ha₂ heq
                exact Subtype.mk.inj (e_rem.injective heq)
              · intro u hu
                have hu_t := (Finset.mem_filter.mp hu).2
                refine ⟨(e_rem.symm u).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (e_rem.symm u).2.1, (e_rem.symm u).2.2, ?_⟩, by simp⟩
                dsimp only
                rw [dite_eq_right_of_eq_false (eq_false (e_rem.symm u).2.1),
                  dite_eq_right_of_eq_false (eq_false (e_rem.symm u).2.2)]
                simpa using hu_t⟩
      left_inv := fun d ↦ Subtype.ext <| funext fun j ↦ by
        dsimp only
        by_cases h1 : j = j₁
        · subst h1; simp [d.2.1]
        · by_cases h2 : j = j₂
          · subst h2
            rw [dite_eq_right_of_eq_false (eq_false hj.symm), dite_eq_left_of_eq_true (eq_true rfl),
              d.2.2.1]
          · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
            simp
      right_inv := fun g ↦ Subtype.ext <| funext fun u ↦ by
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false (e_rem.symm u).2.1),
          dite_eq_right_of_eq_false (eq_false (e_rem.symm u).2.2)]
        simp }

/-! ### Cycle Position Partition and Direction Fiber Definitions -/

private abbrev CyclePos (K : ℕ) (j : Fin K → ℕ) : Type :=
  Σ s : CycleSlot K j, Fin (s.1.val + 1)

private lemma card_cyclePos (K : ℕ) (j : Fin K → ℕ) :
    Fintype.card (CyclePos K j) = totalCycleLen K j := by
  change Fintype.card (Σ s : CycleSlot K j, Fin (s.1.val + 1)) = ∑ s : CycleSlot K j, (s.1.val + 1)
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.card_fin]

private def cycleVertOf {n K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple n K j) (p : CyclePos K j) : Fin n :=
  (C p.1).1 p.2

private lemma cycleVertOf_injective {n K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple n K j} (hdisj : IsDisjointCycleTuple C) :
    Function.Injective (cycleVertOf C) := by
  classical
  have hunion : tupleVertexSet C = Finset.univ.image (cycleVertOf C) := by
    ext v
    simp only [mem_tupleVertexSet_iff, Finset.mem_image, Finset.mem_univ, true_and, cycleVertOf]
    constructor
    · rintro ⟨s, t, rfl⟩; exact ⟨⟨s, t⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, rfl⟩; exact ⟨s, t, rfl⟩
  change #(tupleVertexSet C) = totalCycleLen K j at hdisj
  rw [hunion] at hdisj
  have hcard_img :
      #(Finset.univ.image (cycleVertOf C)) = #(Finset.univ : Finset (CyclePos K j)) := by
    rw [hdisj, Finset.card_univ, card_cyclePos]
  exact fun p₁ p₂ h ↦
    (Finset.card_image_iff.mp hcard_img) (Finset.mem_univ p₁) (Finset.mem_univ p₂) h

private def cycleSinkCount {K : ℕ} {j : Fin K → ℕ}
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) : ℕ :=
  ∑ s : CycleSlot K j, #{t : Fin (s.1.val + 1) | isCycleSink (b s) t}

private def sinkPosSet {K : ℕ} {j : Fin K → ℕ}
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) : Finset (CyclePos K j) :=
  Finset.univ.filter fun p ↦ isCycleSink (b p.1) p.2

private def sourcePosSet {K : ℕ} {j : Fin K → ℕ}
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) : Finset (CyclePos K j) :=
  Finset.univ.filter fun p ↦ b p.1 (p.2 - 1) = false ∧ b p.1 p.2 = true

private def mixedPosSet {K : ℕ} {j : Fin K → ℕ}
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) : Finset (CyclePos K j) :=
  Finset.univ.filter fun p ↦ b p.1 (p.2 - 1) = b p.1 p.2

private lemma mem_sinkPosSet {K : ℕ} {j : Fin K → ℕ}
    {b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool} {p : CyclePos K j} :
    p ∈ sinkPosSet b ↔ b p.1 (p.2 - 1) = true ∧ b p.1 p.2 = false := by
  dsimp only [sinkPosSet]
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rfl

private lemma mem_sourcePosSet {K : ℕ} {j : Fin K → ℕ}
    {b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool} {p : CyclePos K j} :
    p ∈ sourcePosSet b ↔ b p.1 (p.2 - 1) = false ∧ b p.1 p.2 = true := by
  unfold sourcePosSet; simp

private lemma mem_mixedPosSet {K : ℕ} {j : Fin K → ℕ}
    {b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool} {p : CyclePos K j} :
    p ∈ mixedPosSet b ↔ b p.1 (p.2 - 1) = b p.1 p.2 := by
  unfold mixedPosSet; simp

private noncomputable def outVertSet {n K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple n K j) : Finset (Fin n) :=
  Finset.univ \ tupleVertexSet C

private lemma mem_outVertSet_iff_not_exists {n K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple n K j) (v : Fin n) :
    v ∈ outVertSet C ↔ ¬ ∃ p : CyclePos K j, cycleVertOf C p = v := by
  simp only [outVertSet, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_tupleVertexSet_iff,
    cycleVertOf]
  constructor
  · rintro h ⟨⟨s, t⟩, rfl⟩; exact h ⟨s, t, rfl⟩
  · rintro h ⟨s, t, rfl⟩; exact h ⟨⟨s, t⟩, rfl⟩

private lemma card_sinkPosSet {K : ℕ} {j : Fin K → ℕ}
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) :
    #(sinkPosSet b) = cycleSinkCount b := by
  dsimp only [sinkPosSet, cycleSinkCount]
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.card_filter]

private lemma card_sourcePosSet {K : ℕ} {j : Fin K → ℕ}
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) :
    #(sourcePosSet b) = cycleSinkCount b := by
  dsimp only [sourcePosSet, cycleSinkCount]
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hstep_z : ∀ t : Fin (s.1.val + 1),
      ((if b s t then (1 : ℤ) else 0) - (if b s (t - 1) then 1 else 0)) =
      (if b s (t - 1) = false ∧ b s t = true then 1 else 0) -
        (if b s (t - 1) = true ∧ b s t = false then 1 else 0) := by
    intro t; cases b s (t - 1) <;> cases b s t <;> decide
  have hsum0 : ∑ t : Fin (s.1.val + 1),
      ((if b s t then (1 : ℤ) else 0) - (if b s (t - 1) then 1 else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact (Fintype.sum_bijective (fun t : Fin (s.1.val + 1) ↦ t - 1)
      (Equiv.subRight (1 : Fin (s.1.val + 1))).bijective _ _ fun _ ↦ rfl).symm
  simp_rw [hstep_z, Finset.sum_sub_distrib, sub_eq_zero] at hsum0
  have hcast : ((∑ t : Fin (s.1.val + 1),
      if b s (t - 1) = false ∧ b s t = true then 1 else 0 : ℕ) : ℤ) =
      ((#{t : Fin (s.1.val + 1) | isCycleSink (b s) t} : ℕ) : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum, Nat.cast_sum]
    change (∑ x : Fin (s.1.val + 1),
        ((if b s (x - 1) = false ∧ b s x = true then 1 else 0 : ℕ) : ℤ)) =
      ∑ x : Fin (s.1.val + 1),
        ((if b s (x - 1) = true ∧ b s x = false then 1 else 0 : ℕ) : ℤ)
    simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hsum0
  exact Int.ofNat.inj hcast

private lemma disjoint_sink_source {K : ℕ} {j : Fin K → ℕ}
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) :
    Disjoint (sinkPosSet b) (sourcePosSet b) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  rw [mem_sinkPosSet] at h1; rw [mem_sourcePosSet] at h2
  rw [h1.1] at h2; exact absurd h2.1 (by decide)

private lemma disjoint_sink_mixed {K : ℕ} {j : Fin K → ℕ}
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) :
    Disjoint (sinkPosSet b) (mixedPosSet b) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  rw [mem_sinkPosSet] at h1; rw [mem_mixedPosSet] at h2
  rw [h1.1, h1.2] at h2; exact absurd h2 (by decide)

private lemma disjoint_source_mixed {K : ℕ} {j : Fin K → ℕ}
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) :
    Disjoint (sourcePosSet b) (mixedPosSet b) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  rw [mem_sourcePosSet] at h1; rw [mem_mixedPosSet] at h2
  rw [h1.1, h1.2] at h2; exact absurd h2 (by decide)

private lemma univ_eq_sink_union_source_union_mixed {K : ℕ} {j : Fin K → ℕ}
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) :
    (Finset.univ : Finset (CyclePos K j)) =
      sinkPosSet b ∪ sourcePosSet b ∪ mixedPosSet b := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_union, mem_sinkPosSet, mem_sourcePosSet,
    mem_mixedPosSet, true_iff]
  cases b p.1 (p.2 - 1) <;> cases b p.1 p.2 <;> decide

private lemma two_mul_cycleSinkCount_le {K : ℕ} {j : Fin K → ℕ}
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) :
    2 * cycleSinkCount b ≤ totalCycleLen K j := by
  have hle := Finset.card_le_univ (sinkPosSet b ∪ sourcePosSet b)
  rw [Finset.card_union_of_disjoint (disjoint_sink_source b),
    card_sinkPosSet, card_sourcePosSet, card_cyclePos] at hle
  omega

private lemma card_mixedPosSet {K : ℕ} {j : Fin K → ℕ}
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) :
    #(mixedPosSet b) = totalCycleLen K j - 2 * cycleSinkCount b := by
  have htot : #(Finset.univ : Finset (CyclePos K j)) = totalCycleLen K j := by
    rw [Finset.card_univ, card_cyclePos]
  rw [univ_eq_sink_union_source_union_mixed b,
    Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨disjoint_sink_mixed b, disjoint_source_mixed b⟩),
    Finset.card_union_of_disjoint (disjoint_sink_source b),
    card_sinkPosSet, card_sourcePosSet] at htot
  omega

private lemma card_outVertSet {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hdisj : IsDisjointCycleTuple C) :
    #(outVertSet C) = 2 * m - totalCycleLen K j := by
  change #(tupleVertexSet C) = totalCycleLen K j at hdisj
  dsimp only [outVertSet]
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hdisj]

private def validNineDirSet (m : ℕ) : Finset (NineHalfEdge (2 * m) → Bool) :=
  (Finset.univ : Finset (NineHalfEdge (2 * m) → Bool)).filter fun dir ↦
    ∀ v : Fin (2 * m),
      #{j : Fin 9 | dir ⟨v, j⟩ = true} = 2 ∨ #{j : Fin 9 | dir ⟨v, j⟩ = true} = 7

private def flipCycleDirSet {m K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple (2 * m) K j) : Finset (NineHalfEdge (2 * m) → Bool) :=
  (validNineDirSet m).filter fun dir ↦
    ∀ (s : CycleSlot K j) (t : Fin (s.1.val + 1)),
      dir ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩ = !dir ⟨(C s).1 t, (C s).2.2 t⟩

private def cycleOrientOfDir {m K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple (2 * m) K j) (dir : NineHalfEdge (2 * m) → Bool)
    (s : CycleSlot K j) (t : Fin (s.1.val + 1)) : Bool :=
  dir ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩

private noncomputable def outsideTupleHalfEdge {m K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple (2 * m) K j) (x : NineHalfEdge (2 * m)) : Bool := by
  classical
  exact decide (x ∉ tupleHalfEdges C)

@[simp] private lemma outsideTupleHalfEdge_eq_true_iff {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} {x : NineHalfEdge (2 * m)} :
    outsideTupleHalfEdge C x = true ↔ x ∉ tupleHalfEdges C := by
  classical
  unfold outsideTupleHalfEdge; simp

@[simp] private lemma outsideTupleHalfEdge_eq_false_iff {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} {x : NineHalfEdge (2 * m)} :
    outsideTupleHalfEdge C x = false ↔ x ∈ tupleHalfEdges C := by
  classical
  unfold outsideTupleHalfEdge; exact decide_eq_false_iff_not.trans not_not

private noncomputable def isHighBranch {m K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple (2 * m) K j) (dir : NineHalfEdge (2 * m) → Bool) (v : Fin (2 * m)) : Bool :=
  decide (5 ≤ #{i : Fin 9 | outsideTupleHalfEdge C ⟨v, i⟩ = true ∧ dir ⟨v, i⟩ = true})

private lemma isHighBranch_eq_true_iff {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} {dir : NineHalfEdge (2 * m) → Bool} {v : Fin (2 * m)} :
    isHighBranch C dir v = true ↔
      5 ≤ #{i : Fin 9 | outsideTupleHalfEdge C ⟨v, i⟩ = true ∧ dir ⟨v, i⟩ = true} := by
  rw [isHighBranch, decide_eq_true_eq]

private noncomputable def branchSinkSet {m K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple (2 * m) K j) (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool)
    (dir : NineHalfEdge (2 * m) → Bool) : Finset (CyclePos K j) :=
  (sinkPosSet b).filter fun p ↦ isHighBranch C dir (cycleVertOf C p) = true

@[simp] private lemma mem_branchSinkSet {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} {b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool}
    {dir : NineHalfEdge (2 * m) → Bool} {p : CyclePos K j} :
    p ∈ branchSinkSet C b dir ↔
      p ∈ sinkPosSet b ∧ isHighBranch C dir (cycleVertOf C p) = true := by
  classical
  unfold branchSinkSet; simp

private noncomputable def branchSourceSet {m K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple (2 * m) K j) (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool)
    (dir : NineHalfEdge (2 * m) → Bool) : Finset (CyclePos K j) :=
  (sourcePosSet b).filter fun p ↦ isHighBranch C dir (cycleVertOf C p) = false

@[simp] private lemma mem_branchSourceSet {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} {b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool}
    {dir : NineHalfEdge (2 * m) → Bool} {p : CyclePos K j} :
    p ∈ branchSourceSet C b dir ↔
      p ∈ sourcePosSet b ∧ isHighBranch C dir (cycleVertOf C p) = false := by
  classical
  unfold branchSourceSet; simp

private noncomputable def branchMixedSet {m K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple (2 * m) K j) (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool)
    (dir : NineHalfEdge (2 * m) → Bool) : Finset (CyclePos K j) :=
  (mixedPosSet b).filter fun p ↦ isHighBranch C dir (cycleVertOf C p) = true

@[simp] private lemma mem_branchMixedSet {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} {b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool}
    {dir : NineHalfEdge (2 * m) → Bool} {p : CyclePos K j} :
    p ∈ branchMixedSet C b dir ↔
      p ∈ mixedPosSet b ∧ isHighBranch C dir (cycleVertOf C p) = true := by
  classical
  unfold branchMixedSet; simp

private noncomputable def branchOutSet {m K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple (2 * m) K j) (dir : NineHalfEdge (2 * m) → Bool) : Finset (Fin (2 * m)) :=
  (outVertSet C).filter fun v ↦ isHighBranch C dir v = true

@[simp] private lemma mem_branchOutSet {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} {dir : NineHalfEdge (2 * m) → Bool} {v : Fin (2 * m)} :
    v ∈ branchOutSet C dir ↔
      v ∈ outVertSet C ∧ isHighBranch C dir v = true := by
  classical
  unfold branchOutSet; simp

private abbrev BranchQuad (m K : ℕ) (j : Fin K → ℕ) : Type :=
  Finset (CyclePos K j) × Finset (CyclePos K j) × Finset (CyclePos K j) × Finset (Fin (2 * m))

private noncomputable def branchQuadOf {m K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple (2 * m) K j) (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool)
    (dir : NineHalfEdge (2 * m) → Bool) : BranchQuad m K j :=
  (branchSinkSet C b dir, branchSourceSet C b dir, branchMixedSet C b dir, branchOutSet C dir)

private noncomputable def validBranchQuadSet {m K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple (2 * m) K j) (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) :
    Finset (BranchQuad m K j) := by
  classical
  exact Finset.univ.filter fun q ↦
    q.1 ⊆ sinkPosSet b ∧ q.2.1 ⊆ sourcePosSet b ∧
    q.2.2.1 ⊆ mixedPosSet b ∧ q.2.2.2 ⊆ outVertSet C ∧
    #q.2.2.1 + #q.2.2.2 = (m + #q.2.1) - (cycleSinkCount b + #q.1)

private noncomputable def goodCycleDirSet {m K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple (2 * m) K j) (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) :
    Finset (NineHalfEdge (2 * m) → Bool) := by
  classical
  exact ((flipCycleDirSet C).filter (fun dir ↦ cycleOrientOfDir C dir = b)).filter fun dir ↦
    #{x : NineHalfEdge (2 * m) | outsideTupleHalfEdge C x = true ∧ dir x = true} =
      9 * m - totalCycleLen K j

/-! ### Half-Edge Incidence and Local Degree Splitting -/

private lemma mem_tupleHalfEdges_at_pos {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hdisj : IsDisjointCycleTuple C)
    (p : CyclePos K j) (i : Fin 9) :
    (⟨cycleVertOf C p, i⟩ : NineHalfEdge (2 * m)) ∈ tupleHalfEdges C ↔
      i = (C p.1).2.1 p.2 ∨ i = (C p.1).2.2 p.2 := by
  rw [mem_tupleHalfEdges_iff]
  constructor
  · rintro ⟨s, t, heq | heq⟩
    · have hp_s : (⟨s, t⟩ : CyclePos K j) = p :=
        cycleVertOf_injective hdisj (congrArg Sigma.fst heq).symm
      rcases p with ⟨s', t'⟩
      cases hp_s
      simp only
      exact Or.inl (heq_iff_eq.mp (Sigma.mk.inj heq).2)
    · have hp_s : (⟨s, t⟩ : CyclePos K j) = p :=
        cycleVertOf_injective hdisj (congrArg Sigma.fst heq).symm
      rcases p with ⟨s', t'⟩
      cases hp_s
      simp only
      exact Or.inr (heq_iff_eq.mp (Sigma.mk.inj heq).2)
  · rintro (rfl | rfl)
    · exact ⟨p.1, p.2, Or.inl rfl⟩
    · exact ⟨p.1, p.2, Or.inr rfl⟩

private lemma notMem_tupleHalfEdges_of_not_exists {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} {v : Fin (2 * m)}
    (hv : ¬ ∃ p : CyclePos K j, cycleVertOf C p = v) (i : Fin 9) :
    (⟨v, i⟩ : NineHalfEdge (2 * m)) ∉ tupleHalfEdges C := by
  rw [mem_tupleHalfEdges_iff]
  rintro ⟨s, t, heq | heq⟩ <;> exact hv ⟨⟨s, t⟩, (congrArg Sigma.fst heq).symm⟩

private lemma dir_cycle_halfEdges_of_eq {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} {b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool}
    {dir : NineHalfEdge (2 * m) → Bool}
    (hflip : ∀ (s : CycleSlot K j) (t : Fin (s.1.val + 1)),
      dir ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩ = !dir ⟨(C s).1 t, (C s).2.2 t⟩)
    (hb : cycleOrientOfDir C dir = b) (p : CyclePos K j) :
    dir ⟨cycleVertOf C p, (C p.1).2.1 p.2⟩ = b p.1 (p.2 - 1) ∧
    dir ⟨cycleVertOf C p, (C p.1).2.2 p.2⟩ = !b p.1 p.2 := by
  refine ⟨?_, ?_⟩
  · have hb1 := congrFun (congrFun hb p.1) (p.2 - 1)
    have hsub : p.2 - 1 + 1 = p.2 := sub_add_cancel p.2 1
    dsimp only [cycleOrientOfDir] at hb1
    rw [hsub] at hb1
    exact hb1
  · have hb2 := congrFun (congrFun hb p.1) p.2
    have hf2 := hflip p.1 p.2
    dsimp only [cycleOrientOfDir] at hb2
    rw [hb2] at hf2
    cases h1 : b p.1 p.2 <;> cases h2 : dir ⟨(C p.1).1 p.2, (C p.1).2.2 p.2⟩ <;>
      simp_all [cycleVertOf]

private lemma card_dir_true_pos_split {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hdisj : IsDisjointCycleTuple C)
    {b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool}
    {dir : NineHalfEdge (2 * m) → Bool} (p : CyclePos K j)
    (hne_j : (C p.1).2.1 p.2 ≠ (C p.1).2.2 p.2)
    (hin_val : dir ⟨cycleVertOf C p, (C p.1).2.1 p.2⟩ = b p.1 (p.2 - 1))
    (hout_val : dir ⟨cycleVertOf C p, (C p.1).2.2 p.2⟩ = !b p.1 p.2) :
    #{i : Fin 9 | dir ⟨cycleVertOf C p, i⟩ = true} =
      #{i : Fin 9 | outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
        dir ⟨cycleVertOf C p, i⟩ = true} +
        ((if b p.1 (p.2 - 1) then 1 else 0) + (if !b p.1 p.2 then 1 else 0)) := by
  let S : Finset (Fin 9) := Finset.univ.filter fun i : Fin 9 ↦ dir ⟨cycleVertOf C p, i⟩ = true
  have hpart := Finset.card_filter_add_card_filter_not
    (s := S) (p := fun i : Fin 9 ↦ outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true)
  have hf1 : (S.filter fun i : Fin 9 ↦
      outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true) =
      Finset.univ.filter fun i : Fin 9 ↦
        outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
          dir ⟨cycleVertOf C p, i⟩ = true := by
    ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hf2 : (S.filter fun i : Fin 9 ↦
      ¬ outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true) =
      ({(C p.1).2.1 p.2, (C p.1).2.2 p.2} : Finset (Fin 9)).filter
        fun i : Fin 9 ↦ dir ⟨cycleVertOf C p, i⟩ = true := by
    ext i
    simp only [S, Bool.not_eq_true, outsideTupleHalfEdge_eq_false_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      mem_tupleHalfEdges_at_pos hdisj p i]
    tauto
  rw [hf1, hf2] at hpart
  rw [← hpart]
  congr 1
  cases hbp : b p.1 (p.2 - 1) <;> cases hbc : b p.1 p.2 <;>
    rw [Finset.filter_insert, Finset.filter_singleton] <;>
    simp only [hin_val, hout_val, hbp, hbc, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte,
      Finset.card_insert_of_notMem (Finset.notMem_empty _),
      Finset.card_singleton, Finset.card_empty, Finset.card_pair hne_j]

private lemma card_outside_true_pos_branch {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hdisj : IsDisjointCycleTuple C)
    {b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool}
    {dir : NineHalfEdge (2 * m) → Bool} (p : CyclePos K j)
    (hdeg : #{i : Fin 9 | dir ⟨cycleVertOf C p, i⟩ = true} = 2 ∨
      #{i : Fin 9 | dir ⟨cycleVertOf C p, i⟩ = true} = 7)
    (hne_j : (C p.1).2.1 p.2 ≠ (C p.1).2.2 p.2)
    (hin_val : dir ⟨cycleVertOf C p, (C p.1).2.1 p.2⟩ = b p.1 (p.2 - 1))
    (hout_val : dir ⟨cycleVertOf C p, (C p.1).2.2 p.2⟩ = !b p.1 p.2) :
    #{i : Fin 9 | outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
      dir ⟨cycleVertOf C p, i⟩ = true} =
      if p ∈ sinkPosSet b then (if isHighBranch C dir (cycleVertOf C p) then 5 else 0)
      else if p ∈ sourcePosSet b then (if isHighBranch C dir (cycleVertOf C p) then 7 else 2)
      else (if isHighBranch C dir (cycleVertOf C p) then 6 else 1) := by
  have hsplit := card_dir_true_pos_split hdisj p hne_j hin_val hout_val
  rw [hsplit] at hdeg
  simp only [mem_sinkPosSet, mem_sourcePosSet, isHighBranch_eq_true_iff]
  set x1 : Bool := b p.1 (p.2 - 1)
  set x2 : Bool := b p.1 p.2
  clear_value x1 x2
  cases x1 <;> cases x2
  · change #{i : Fin 9 | outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
        dir ⟨cycleVertOf C p, i⟩ = true} + 1 = 2 ∨
      #{i : Fin 9 | outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
        dir ⟨cycleVertOf C p, i⟩ = true} + 1 = 7 at hdeg
    have hc : ¬(false = true ∧ false = false) ∧ ¬(false = false ∧ false = true) := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hc.2)]
    split_ifs <;> omega
  · change #{i : Fin 9 | outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
        dir ⟨cycleVertOf C p, i⟩ = true} + 0 = 2 ∨
      #{i : Fin 9 | outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
        dir ⟨cycleVertOf C p, i⟩ = true} + 0 = 7 at hdeg
    have hc : ¬(false = true ∧ true = false) ∧ (false = false ∧ true = true) := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc.1),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hc.2 hn)]
    split_ifs <;> omega
  · change #{i : Fin 9 | outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
        dir ⟨cycleVertOf C p, i⟩ = true} + 2 = 2 ∨
      #{i : Fin 9 | outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
        dir ⟨cycleVertOf C p, i⟩ = true} + 2 = 7 at hdeg
    have hc : true = true ∧ false = false := by decide
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn)]
    split_ifs <;> omega
  · change #{i : Fin 9 | outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
        dir ⟨cycleVertOf C p, i⟩ = true} + 1 = 2 ∨
      #{i : Fin 9 | outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
        dir ⟨cycleVertOf C p, i⟩ = true} + 1 = 7 at hdeg
    have hc : ¬(true = true ∧ true = false) ∧ ¬(true = false ∧ true = true) := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hc.2)]
    split_ifs <;> omega

private lemma card_outside_true_out_branch {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} {dir : NineHalfEdge (2 * m) → Bool}
    {v : Fin (2 * m)} (hv : v ∈ outVertSet C)
    (hdeg : #{i : Fin 9 | dir ⟨v, i⟩ = true} = 2 ∨ #{i : Fin 9 | dir ⟨v, i⟩ = true} = 7) :
    #{i : Fin 9 | outsideTupleHalfEdge C ⟨v, i⟩ = true ∧
      dir ⟨v, i⟩ = true} =
      if isHighBranch C dir v then 7 else 2 := by
  have hnot_ex := (mem_outVertSet_iff_not_exists C v).mp hv
  have heq_f : (Finset.univ.filter fun i : Fin 9 ↦
      outsideTupleHalfEdge C ⟨v, i⟩ = true ∧ dir ⟨v, i⟩ = true) =
      Finset.univ.filter fun i : Fin 9 ↦ dir ⟨v, i⟩ = true := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, outsideTupleHalfEdge_eq_true_iff]
    exact ⟨And.right, fun h ↦ ⟨notMem_tupleHalfEdges_of_not_exists hnot_ex i, h⟩⟩
  dsimp only [isHighBranch]
  simp only [heq_f, decide_eq_true_eq]
  split_ifs <;> omega

private lemma card_outside_true_eq_sum_pos_out {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hdisj : IsDisjointCycleTuple C)
    (dir : NineHalfEdge (2 * m) → Bool) :
    #{x : NineHalfEdge (2 * m) | outsideTupleHalfEdge C x = true ∧ dir x = true} =
      (∑ p : CyclePos K j,
        #{i : Fin 9 | outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
          dir ⟨cycleVertOf C p, i⟩ = true}) +
      ∑ v ∈ outVertSet C,
        #{i : Fin 9 | outsideTupleHalfEdge C ⟨v, i⟩ = true ∧
          dir ⟨v, i⟩ = true} := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  have huniv_split :
      (∑ v : Fin (2 * m),
        ∑ i : Fin (nineDeg (2 * m) v), if outsideTupleHalfEdge C ⟨v, i⟩ = true ∧
          dir ⟨v, i⟩ = true then 1 else 0) =
      (∑ v ∈ tupleVertexSet C,
        ∑ i : Fin (nineDeg (2 * m) v), if outsideTupleHalfEdge C ⟨v, i⟩ = true ∧
          dir ⟨v, i⟩ = true then 1 else 0) +
      ∑ v ∈ outVertSet C,
        ∑ i : Fin (nineDeg (2 * m) v), if outsideTupleHalfEdge C ⟨v, i⟩ = true ∧
          dir ⟨v, i⟩ = true then 1 else 0 := by
    dsimp only [outVertSet]
    rw [← Finset.sum_union (Finset.disjoint_sdiff),
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  rw [huniv_split]
  simp_rw [← Finset.card_filter]
  congr 1
  symm
  refine Finset.sum_bij (fun p _ ↦ cycleVertOf C p)
    (fun p _ ↦ mem_tupleVertexSet_iff.mpr ⟨p.1, p.2, rfl⟩)
    (fun _ _ _ _ h ↦ cycleVertOf_injective hdisj h)
    (fun v hv ↦ by
      rw [mem_tupleVertexSet_iff] at hv
      rcases hv with ⟨s, t, rfl⟩
      exact ⟨⟨s, t⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_ite_const {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P]
    (a c : ℕ) :
    (∑ x ∈ S, if P x then a else c) = a * #(S.filter P) + c * (#S - #(S.filter P)) := by
  rw [← Finset.sum_filter_add_sum_filter_not S P]
  have h1 : (∑ x ∈ S.filter P, if P x then a else c) = a * #(S.filter P) := by
    rw [Finset.sum_congr rfl fun x hx ↦
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hx).2 h),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : (∑ x ∈ S.filter (fun x ↦ ¬ P x), if P x then a else c) =
      c * (#S - #(S.filter P)) := by
    have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := P)
    rw [Finset.sum_congr rfl fun x hx ↦
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_filter.mp hx).2),
      Finset.sum_const, smul_eq_mul, mul_comm,
      show #(S.filter fun x ↦ ¬ P x) = #S - #(S.filter P) by omega]
  rw [h1, h2]

private lemma sum_branch_counts_pos {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j}
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool)
    (dir : NineHalfEdge (2 * m) → Bool) :
    (∑ p : CyclePos K j,
      if p ∈ sinkPosSet b then (if isHighBranch C dir (cycleVertOf C p) then 5 else 0)
      else if p ∈ sourcePosSet b then (if isHighBranch C dir (cycleVertOf C p) then 7 else 2)
      else (if isHighBranch C dir (cycleVertOf C p) then 6 else 1)) =
    5 * #(branchSinkSet C b dir) + 2 * #(branchSourceSet C b dir) +
      7 * (cycleSinkCount b - #(branchSourceSet C b dir)) +
      6 * #(branchMixedSet C b dir) +
      1 * ((totalCycleLen K j - 2 * cycleSinkCount b) - #(branchMixedSet C b dir)) := by
  have hdisj12 := disjoint_sink_source b
  have hdisj13 := disjoint_sink_mixed b
  have hdisj23 := disjoint_source_mixed b
  rw [univ_eq_sink_union_source_union_mixed b,
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
    Finset.sum_union hdisj12]
  have hs1 : (∑ p ∈ sinkPosSet b,
      if p ∈ sinkPosSet b then (if isHighBranch C dir (cycleVertOf C p) then 5 else 0)
      else if p ∈ sourcePosSet b then (if isHighBranch C dir (cycleVertOf C p) then 7 else 2)
      else (if isHighBranch C dir (cycleVertOf C p) then 6 else 1)) =
      5 * #(branchSinkSet C b dir) := by
    rw [Finset.sum_congr rfl fun p hp ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
      sum_ite_const, zero_mul, add_zero]; rfl
  have hs2 : (∑ p ∈ sourcePosSet b,
      if p ∈ sinkPosSet b then (if isHighBranch C dir (cycleVertOf C p) then 5 else 0)
      else if p ∈ sourcePosSet b then (if isHighBranch C dir (cycleVertOf C p) then 7 else 2)
      else (if isHighBranch C dir (cycleVertOf C p) then 6 else 1)) =
      2 * #(branchSourceSet C b dir) + 7 * (cycleSinkCount b - #(branchSourceSet C b dir)) := by
    have h2 : ∀ p ∈ sourcePosSet b,
        (if p ∈ sinkPosSet b then (if isHighBranch C dir (cycleVertOf C p) then 5 else 0)
         else if p ∈ sourcePosSet b then (if isHighBranch C dir (cycleVertOf C p) then 7 else 2)
         else (if isHighBranch C dir (cycleVertOf C p) then 6 else 1)) =
        if isHighBranch C dir (cycleVertOf C p) = false then 2 else 7 := by
      intro p hp
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.disjoint_right.mp hdisj12 hp)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      cases isHighBranch C dir (cycleVertOf C p) <;> rfl
    rw [Finset.sum_congr rfl h2, sum_ite_const, card_sourcePosSet]; rfl
  have hs3 : (∑ p ∈ mixedPosSet b,
      if p ∈ sinkPosSet b then (if isHighBranch C dir (cycleVertOf C p) then 5 else 0)
      else if p ∈ sourcePosSet b then (if isHighBranch C dir (cycleVertOf C p) then 7 else 2)
      else (if isHighBranch C dir (cycleVertOf C p) then 6 else 1)) =
      6 * #(branchMixedSet C b dir) +
        1 * ((totalCycleLen K j - 2 * cycleSinkCount b) - #(branchMixedSet C b dir)) := by
    have h3 : ∀ p ∈ mixedPosSet b,
        (if p ∈ sinkPosSet b then (if isHighBranch C dir (cycleVertOf C p) then 5 else 0)
         else if p ∈ sourcePosSet b then (if isHighBranch C dir (cycleVertOf C p) then 7 else 2)
         else (if isHighBranch C dir (cycleVertOf C p) then 6 else 1)) =
        if isHighBranch C dir (cycleVertOf C p) = true then 6 else 1 := fun p hp ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.disjoint_right.mp hdisj13 hp)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.disjoint_right.mp hdisj23 hp))]
    rw [Finset.sum_congr rfl h3, sum_ite_const, card_mixedPosSet]; rfl
  rw [hs1, hs2, hs3]; ring

private lemma sum_branch_counts_out {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hdisj : IsDisjointCycleTuple C)
    (dir : NineHalfEdge (2 * m) → Bool) :
    (∑ v ∈ outVertSet C, if isHighBranch C dir v then 7 else 2) =
      7 * #(branchOutSet C dir) + 2 * ((2 * m - totalCycleLen K j) - #(branchOutSet C dir)) := by
  rw [sum_ite_const, card_outVertSet hdisj]; rfl

private lemma mem_validBranchQuadSet {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} {b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool}
    {q : BranchQuad m K j} :
    q ∈ validBranchQuadSet C b ↔
      q.1 ⊆ sinkPosSet b ∧ q.2.1 ⊆ sourcePosSet b ∧
      q.2.2.1 ⊆ mixedPosSet b ∧ q.2.2.2 ⊆ outVertSet C ∧
      #q.2.2.1 + #q.2.2.2 = (m + #q.2.1) - (cycleSinkCount b + #q.1) := by
  classical
  unfold validBranchQuadSet
  simp

private lemma mapsTo_branchQuadOf {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hC : IsConsistentCycleTuple C)
    (hdisj : IsDisjointCycleTuple C) (hmV : totalCycleLen K j ≤ m)
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) :
    Set.MapsTo (branchQuadOf C b) (goodCycleDirSet C b : Set _)
      (validBranchQuadSet C b : Set _) := by
  rcases hC with ⟨σ₀, _, hσ₀C⟩
  intro dir hdir
  rw [Finset.mem_coe] at hdir ⊢
  rw [mem_validBranchQuadSet]
  dsimp only [branchQuadOf]
  refine ⟨Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _, Finset.filter_subset _ _, ?_⟩
  have hdir1 := (Finset.mem_filter.mp hdir).1
  have htrue_tot := (Finset.mem_filter.mp hdir).2
  have hdir2 := (Finset.mem_filter.mp hdir1).1
  have hdir_b := (Finset.mem_filter.mp hdir1).2
  have hdeg := (Finset.mem_filter.mp (Finset.mem_filter.mp hdir2).1).2
  have hflip := (Finset.mem_filter.mp hdir2).2
  have hpos_eq : ∀ p : CyclePos K j,
      #{i : Fin 9 | outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
        dir ⟨cycleVertOf C p, i⟩ = true} =
      if p ∈ sinkPosSet b then (if isHighBranch C dir (cycleVertOf C p) then 5 else 0)
      else if p ∈ sourcePosSet b then (if isHighBranch C dir (cycleVertOf C p) then 7 else 2)
      else (if isHighBranch C dir (cycleVertOf C p) then 6 else 1) := by
    intro p
    have hvals := dir_cycle_halfEdges_of_eq hflip hdir_b p
    exact card_outside_true_pos_branch hdisj p (hdeg _) ((hσ₀C.1 p.1).2.1 p.2) hvals.1 hvals.2
  rw [card_outside_true_eq_sum_pos_out hdisj dir,
    Finset.sum_congr rfl fun p _ ↦ hpos_eq p,
    Finset.sum_congr rfl fun v hv ↦ card_outside_true_out_branch hv (hdeg v),
    sum_branch_counts_pos b dir, sum_branch_counts_out hdisj dir] at htrue_tot
  have hB_le : #(branchSinkSet C b dir) ≤ cycleSinkCount b :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_sinkPosSet b)
  have hC_le : #(branchSourceSet C b dir) ≤ cycleSinkCount b :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_sourcePosSet b)
  have hD_le : #(branchMixedSet C b dir) ≤ totalCycleLen K j - 2 * cycleSinkCount b :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_mixedPosSet b)
  have hE_le : #(branchOutSet C dir) ≤ 2 * m - totalCycleLen K j :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_outVertSet hdisj)
  have h2I_le := two_mul_cycleSinkCount_le b
  omega

/-! ### Local Vertex Decomposition of a Branch Fiber -/

private abbrev LocalCycleDir {m K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple (2 * m) K j) (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool)
    (q : BranchQuad m K j) (p : CyclePos K j) : Type :=
  {d : Fin 9 → Bool //
    d ((C p.1).2.1 p.2) = b p.1 (p.2 - 1) ∧
    d ((C p.1).2.2 p.2) = !b p.1 p.2 ∧
    #{i : Fin 9 | i ≠ (C p.1).2.1 p.2 ∧ i ≠ (C p.1).2.2 p.2 ∧ d i = true} =
      if p ∈ sinkPosSet b then (if p ∈ q.1 then 5 else 0)
      else if p ∈ sourcePosSet b then (if p ∈ q.2.1 then 2 else 7)
      else (if p ∈ q.2.2.1 then 6 else 1)}

private abbrev LocalOutDir {m K : ℕ} {j : Fin K → ℕ}
    (q : BranchQuad m K j) (v : Fin (2 * m)) : Type :=
  {d : Fin 9 → Bool // #{i : Fin 9 | d i = true} = if v ∈ q.2.2.2 then 7 else 2}

private lemma card_localCycleDir {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hC : IsConsistentCycleTuple C)
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool)
    (q : BranchQuad m K j) (p : CyclePos K j) :
    Fintype.card (LocalCycleDir C b q p) =
      if p ∈ sinkPosSet b then (if p ∈ q.1 then 21 else 1)
      else if p ∈ sourcePosSet b then (if p ∈ q.2.1 then 21 else 1)
      else 7 := by
  rcases hC with ⟨_, _, hσ₀C⟩
  dsimp only [LocalCycleDir]
  have hne_j : (C p.1).2.1 p.2 ≠ (C p.1).2.2 p.2 := (hσ₀C.1 p.1).2.1 p.2
  rw [card_fin9_rem_eq _ _ hne_j]
  split_ifs
  · exact card_fin7_eq_five
  · exact card_fin7_eq_zero
  · exact card_fin7_eq_two
  · exact card_fin7_eq_seven
  · exact card_fin7_eq_six
  · exact card_fin7_eq_one

private lemma card_localOutDir {m K : ℕ} {j : Fin K → ℕ}
    (q : BranchQuad m K j) (v : Fin (2 * m)) :
    Fintype.card (LocalOutDir q v) = 36 := by
  dsimp only [LocalOutDir]
  split_ifs
  · exact card_fin9_eq_seven
  · exact card_fin9_eq_two

private noncomputable def dirToLocalCycleDir {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hC : IsConsistentCycleTuple C)
    (hdisj : IsDisjointCycleTuple C)
    {b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool}
    {q : BranchQuad m K j}
    (dir : NineHalfEdge (2 * m) → Bool) (hdir : dir ∈ goodCycleDirSet C b)
    (hq_eq : branchQuadOf C b dir = q)
    (p : CyclePos K j) : LocalCycleDir C b q p := by
  have hne_j : (C p.1).2.1 p.2 ≠ (C p.1).2.2 p.2 := by
    rcases hC with ⟨_, _, hσ₀C⟩
    exact (hσ₀C.1 p.1).2.1 p.2
  have hdir_all := (Finset.mem_filter.mp hdir).1
  have hdir_flip := (Finset.mem_filter.mp (Finset.mem_filter.mp hdir_all).1).2
  have hdir_b := (Finset.mem_filter.mp hdir_all).2
  have hdeg := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hdir_all).1).1).2
  have hvals := dir_cycle_halfEdges_of_eq hdir_flip hdir_b p
  refine ⟨fun i : Fin 9 ↦ dir ⟨cycleVertOf C p, i⟩, hvals.1, hvals.2, ?_⟩
  have hrem_eq :
      #{i : Fin 9 | i ≠ (C p.1).2.1 p.2 ∧ i ≠ (C p.1).2.2 p.2 ∧
        dir ⟨cycleVertOf C p, i⟩ = true} =
      #{i : Fin 9 | outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
        dir ⟨cycleVertOf C p, i⟩ = true} := by
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, outsideTupleHalfEdge_eq_true_iff,
      mem_tupleHalfEdges_at_pos hdisj p i]
    tauto
  rw [hrem_eq, card_outside_true_pos_branch hdisj p (hdeg _) hne_j hvals.1 hvals.2]
  have hB_eq : branchSinkSet C b dir = q.1 := congrArg Prod.fst hq_eq
  have hC_eq : branchSourceSet C b dir = q.2.1 := congrArg (fun z ↦ z.2.1) hq_eq
  have hD_eq : branchMixedSet C b dir = q.2.2.1 := congrArg (fun z ↦ z.2.2.1) hq_eq
  by_cases hp1 : p ∈ sinkPosSet b
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp1 h), ite_eq_left_iff.mpr (fun h ↦ absurd hp1 h)]
    have hiff : p ∈ q.1 ↔ isHighBranch C dir (cycleVertOf C p) = true := by
      rw [← hB_eq, mem_branchSinkSet]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp1, h⟩⟩
    by_cases hq1 : p ∈ q.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hq1) h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq1),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mpr h) hq1)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hp1)]
    by_cases hp2 : p ∈ sourcePosSet b
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp2 h), ite_eq_left_iff.mpr (fun h ↦ absurd hp2 h)]
      have hiff : p ∈ q.2.1 ↔ isHighBranch C dir (cycleVertOf C p) = false := by
        rw [← hC_eq, mem_branchSourceSet]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp2, h⟩⟩
      by_cases hq2 : p ∈ q.2.1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq2 h)]
        have hf := hiff.mp hq2
        simp [hf]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq2)]
        have ht : isHighBranch C dir (cycleVertOf C p) = true := by
          cases hb : isHighBranch C dir (cycleVertOf C p)
          · exact absurd (hiff.mpr hb) hq2
          · rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hp2)]
      have hp3 : p ∈ mixedPosSet b := by
        have huniv := univ_eq_sink_union_source_union_mixed b
        have hmem : p ∈ sinkPosSet b ∪ sourcePosSet b ∪ mixedPosSet b := by
          rw [← huniv]; exact Finset.mem_univ p
        simp only [Finset.mem_union] at hmem
        tauto
      have hiff : p ∈ q.2.2.1 ↔ isHighBranch C dir (cycleVertOf C p) = true := by
        rw [← hD_eq, mem_branchMixedSet]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp3, h⟩⟩
      by_cases hq3 : p ∈ q.2.2.1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq3 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hq3) h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq3),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mpr h) hq3)]

private noncomputable def dirToLocalOutDir {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j}
    {b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool}
    {q : BranchQuad m K j}
    (dir : NineHalfEdge (2 * m) → Bool) (hdir : dir ∈ goodCycleDirSet C b)
    (hq_eq : branchQuadOf C b dir = q)
    (v : outVertSet C) : LocalOutDir q v.1 := by
  have hdir_all := (Finset.mem_filter.mp hdir).1
  have hdeg := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hdir_all).1).1).2
  have hE_eq : branchOutSet C dir = q.2.2.2 := congrArg (fun z ↦ z.2.2.2) hq_eq
  have hiff : v.1 ∈ q.2.2.2 ↔ isHighBranch C dir v.1 = true := by
    rw [← hE_eq, mem_branchOutSet]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨v.2, h⟩⟩
  refine ⟨fun i : Fin 9 ↦ dir ⟨v.1, i⟩, ?_⟩
  have hbr := card_outside_true_out_branch v.2 (hdeg v.1)
  have hv_not := (mem_outVertSet_iff_not_exists C v.1).mp v.2
  have heq_f :
      #{i : Fin 9 | outsideTupleHalfEdge C ⟨v.1, i⟩ = true ∧
        dir ⟨v.1, i⟩ = true} =
      #{i : Fin 9 | dir ⟨v.1, i⟩ = true} := by
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, outsideTupleHalfEdge_eq_true_iff]
    exact ⟨And.right, fun h ↦ ⟨notMem_tupleHalfEdges_of_not_exists hv_not i, h⟩⟩
  rw [← heq_f, hbr]
  by_cases hq4 : v.1 ∈ q.2.2.2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq4 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mp hq4) h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq4),
      ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mpr h) hq4)]

private noncomputable def localDirToRaw {m K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple (2 * m) K j) (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool)
    (q : BranchQuad m K j)
    (F_cyc : ∀ p : CyclePos K j, LocalCycleDir C b q p)
    (F_out : ∀ v : outVertSet C, LocalOutDir q v.1)
    (x : NineHalfEdge (2 * m)) : Bool :=
  let d : Fin 9 → Bool :=
    if hv : ∃ p : CyclePos K j, cycleVertOf C p = x.1 then
      (F_cyc (Classical.choose hv)).1
    else
      (F_out ⟨x.1, (mem_outVertSet_iff_not_exists C x.1).mpr hv⟩).1
  d (Fin.cast (nineDeg_apply (2 * m) x.1) x.2)

private lemma localDirToRaw_at_pos {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hdisj : IsDisjointCycleTuple C)
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool)
    (q : BranchQuad m K j)
    (F_cyc : ∀ p : CyclePos K j, LocalCycleDir C b q p)
    (F_out : ∀ v : outVertSet C, LocalOutDir q v.1)
    (p : CyclePos K j) (i : Fin 9) :
    localDirToRaw C b q F_cyc F_out ⟨cycleVertOf C p, i⟩ = (F_cyc p).1 i := by
  have hv : ∃ r : CyclePos K j, cycleVertOf C r = cycleVertOf C p := ⟨p, rfl⟩
  have hr : Classical.choose hv = p := cycleVertOf_injective hdisj (Classical.choose_spec hv)
  dsimp only [localDirToRaw]
  rw [dite_eq_left_of_eq_true (eq_true hv)]
  have hfun : (F_cyc (Classical.choose hv)).1 = (F_cyc p).1 :=
    congrArg (fun r ↦ (F_cyc r).1) hr
  rw [hfun]
  rfl

private lemma localDirToRaw_at_out {m K : ℕ} {j : Fin K → ℕ}
    (C : CycleTuple (2 * m) K j) (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool)
    (q : BranchQuad m K j)
    (F_cyc : ∀ p : CyclePos K j, LocalCycleDir C b q p)
    (F_out : ∀ v : outVertSet C, LocalOutDir q v.1)
    (v : outVertSet C) (i : Fin 9) :
    localDirToRaw C b q F_cyc F_out ⟨v.1, i⟩ = (F_out v).1 i := by
  have hv : ¬ ∃ r : CyclePos K j, cycleVertOf C r = v.1 :=
    (mem_outVertSet_iff_not_exists C v.1).mp v.2
  dsimp only [localDirToRaw]
  rw [dite_eq_right_of_eq_false (eq_false hv)]
  rfl

private lemma localDirToRaw_mem_fiber {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hC : IsConsistentCycleTuple C)
    (hdisj : IsDisjointCycleTuple C) (hmV : totalCycleLen K j ≤ m)
    {b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool}
    {q : BranchQuad m K j} (hq : q ∈ validBranchQuadSet C b)
    (F_cyc : ∀ p : CyclePos K j, LocalCycleDir C b q p)
    (F_out : ∀ v : outVertSet C, LocalOutDir q v.1)
    (inst : DecidablePred fun dir ↦ branchQuadOf C b dir = q) :
    localDirToRaw C b q F_cyc F_out ∈
      @Finset.filter _ (fun dir ↦ branchQuadOf C b dir = q) inst (goodCycleDirSet C b) := by
  classical
  rcases hC with ⟨_, _, hσ₀C⟩
  rw [mem_validBranchQuadSet] at hq
  rcases hq with ⟨hqB, hqC, hqD, hqE, hq_bal⟩
  let dir := localDirToRaw C b q F_cyc F_out
  have hdir_b_eq : cycleOrientOfDir C dir = b := by
    ext s t
    dsimp only [cycleOrientOfDir]
    have hpos := localDirToRaw_at_pos hdisj b q F_cyc F_out ⟨s, t + 1⟩ ((C s).2.1 (t + 1))
    dsimp only [cycleVertOf] at hpos
    rw [show dir ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩ = (F_cyc ⟨s, t + 1⟩).1 ((C s).2.1 (t + 1))
      from hpos]
    have h1 := (F_cyc ⟨s, t + 1⟩).2.1
    simpa [add_sub_cancel_right] using h1
  have hdir_flip_eq : ∀ (s : CycleSlot K j) (t : Fin (s.1.val + 1)),
      dir ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩ = !dir ⟨(C s).1 t, (C s).2.2 t⟩ := by
    intro s t
    have hb1 := congrFun (congrFun hdir_b_eq s) t
    dsimp only [cycleOrientOfDir] at hb1
    rw [hb1]
    have hpos := localDirToRaw_at_pos hdisj b q F_cyc F_out ⟨s, t⟩ ((C s).2.2 t)
    dsimp only [cycleVertOf] at hpos
    rw [show dir ⟨(C s).1 t, (C s).2.2 t⟩ = (F_cyc ⟨s, t⟩).1 ((C s).2.2 t) from hpos]
    have h2 := (F_cyc ⟨s, t⟩).2.2.1
    simp [h2]
  have hrem_pos : ∀ p : CyclePos K j,
      #{i : Fin 9 | outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
        dir ⟨cycleVertOf C p, i⟩ = true} =
      if p ∈ sinkPosSet b then (if p ∈ q.1 then 5 else 0)
      else if p ∈ sourcePosSet b then (if p ∈ q.2.1 then 2 else 7)
      else (if p ∈ q.2.2.1 then 6 else 1) := by
    intro p
    have heq_set :
        (Finset.univ.filter fun i : Fin 9 ↦
          outsideTupleHalfEdge C ⟨cycleVertOf C p, i⟩ = true ∧
            dir ⟨cycleVertOf C p, i⟩ = true) =
        Finset.univ.filter fun i : Fin 9 ↦
          i ≠ (C p.1).2.1 p.2 ∧ i ≠ (C p.1).2.2 p.2 ∧ (F_cyc p).1 i = true := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, outsideTupleHalfEdge_eq_true_iff,
        mem_tupleHalfEdges_at_pos hdisj p i]
      rw [show dir ⟨cycleVertOf C p, i⟩ = (F_cyc p).1 i from
        localDirToRaw_at_pos hdisj b q F_cyc F_out p i]
      tauto
    rw [heq_set]
    exact (F_cyc p).2.2.2
  have hrem_out : ∀ v ∈ outVertSet C,
      #{i : Fin 9 | outsideTupleHalfEdge C ⟨v, i⟩ = true ∧
        dir ⟨v, i⟩ = true} =
      if v ∈ q.2.2.2 then 7 else 2 := by
    intro v hvOut
    have hv := (mem_outVertSet_iff_not_exists C v).mp hvOut
    have heq_set :
        (Finset.univ.filter fun i : Fin 9 ↦
          outsideTupleHalfEdge C ⟨v, i⟩ = true ∧ dir ⟨v, i⟩ = true) =
        Finset.univ.filter fun i : Fin 9 ↦ (F_out ⟨v, hvOut⟩).1 i = true := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, outsideTupleHalfEdge_eq_true_iff]
      rw [show dir ⟨v, i⟩ = (F_out ⟨v, hvOut⟩).1 i from
        localDirToRaw_at_out C b q F_cyc F_out ⟨v, hvOut⟩ i]
      exact ⟨And.right, fun h ↦ ⟨notMem_tupleHalfEdges_of_not_exists hv i, h⟩⟩
    rw [heq_set]
    exact (F_out ⟨v, hvOut⟩).2
  have hdir_deg : dir ∈ validNineDirSet m := by
    simp only [validNineDirSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v
    by_cases hv : ∃ p : CyclePos K j, cycleVertOf C p = v
    · rcases hv with ⟨p, rfl⟩
      have hr := hrem_pos p
      have hvals := dir_cycle_halfEdges_of_eq hdir_flip_eq hdir_b_eq p
      have hsplit := card_dir_true_pos_split hdisj p ((hσ₀C.1 p.1).2.1 p.2) hvals.1 hvals.2
      by_cases hp1 : p ∈ sinkPosSet b
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp1 h)] at hr
        have hp_s := mem_sinkPosSet.mp hp1
        simp only [hp_s.1, hp_s.2, Bool.not_false, ite_true] at hsplit
        split_ifs at hr <;> omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp1)] at hr
        by_cases hp2 : p ∈ sourcePosSet b
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp2 h)] at hr
          have hp_s := mem_sourcePosSet.mp hp2
          simp only [hp_s.1, hp_s.2, Bool.not_true, Bool.false_eq_true, ite_false] at hsplit
          split_ifs at hr <;> omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp2)] at hr
          have hp3 : p ∈ mixedPosSet b := by
            have huniv := univ_eq_sink_union_source_union_mixed b
            have hmem : p ∈ sinkPosSet b ∪ sourcePosSet b ∪ mixedPosSet b := by
              rw [← huniv]; exact Finset.mem_univ p
            simp only [Finset.mem_union] at hmem
            tauto
          have hp_s := mem_mixedPosSet.mp hp3
          cases hbp : b p.1 (p.2 - 1)
          · rw [hbp] at hp_s
            simp only [hbp, hp_s.symm, Bool.not_false, Bool.false_eq_true,
              ite_true, ite_false] at hsplit
            split_ifs at hr <;> omega
          · rw [hbp] at hp_s
            simp only [hbp, hp_s.symm, Bool.not_true, Bool.false_eq_true,
              ite_true, ite_false] at hsplit
            split_ifs at hr <;> omega
    · have hvOut : v ∈ outVertSet C := (mem_outVertSet_iff_not_exists C v).mpr hv
      have hr := hrem_out v hvOut
      have heq_f : (Finset.univ.filter fun i : Fin 9 ↦
          outsideTupleHalfEdge C ⟨v, i⟩ = true ∧ dir ⟨v, i⟩ = true) =
          Finset.univ.filter fun i : Fin 9 ↦ dir ⟨v, i⟩ = true := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, outsideTupleHalfEdge_eq_true_iff]
        exact ⟨And.right, fun h ↦ ⟨notMem_tupleHalfEdges_of_not_exists hv i, h⟩⟩
      rw [heq_f] at hr
      split_ifs at hr <;> omega
  have hq_match : branchQuadOf C b dir = q := by
    dsimp only [branchQuadOf]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · ext p
      rw [mem_branchSinkSet, isHighBranch_eq_true_iff]
      constructor
      · rintro ⟨hpS, h5⟩
        have hr := hrem_pos p
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpS h)] at hr
        by_cases hq1 : p ∈ q.1
        · exact hq1
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq1)] at hr; omega
      · intro hq1
        have hpS := hqB hq1
        have hr := hrem_pos p
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpS h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hq1 h)] at hr
        exact ⟨hpS, by omega⟩
    · ext p
      rw [mem_branchSourceSet, Bool.eq_false_iff, ne_eq, isHighBranch_eq_true_iff]
      constructor
      · rintro ⟨hpS, h5⟩
        have hr := hrem_pos p
        have hnot1 : p ∉ sinkPosSet b := Finset.disjoint_right.mp (disjoint_sink_source b) hpS
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
          ite_eq_left_iff.mpr (fun h ↦ absurd hpS h)] at hr
        by_cases hq2 : p ∈ q.2.1
        · exact hq2
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq2)] at hr; omega
      · intro hq2
        have hpS := hqC hq2
        have hnot1 : p ∉ sinkPosSet b := Finset.disjoint_right.mp (disjoint_sink_source b) hpS
        have hr := hrem_pos p
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
          ite_eq_left_iff.mpr (fun h ↦ absurd hpS h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hq2 h)] at hr
        exact ⟨hpS, by omega⟩
    · ext p
      rw [mem_branchMixedSet, isHighBranch_eq_true_iff]
      constructor
      · rintro ⟨hpS, h5⟩
        have hr := hrem_pos p
        have hnot1 : p ∉ sinkPosSet b := Finset.disjoint_right.mp (disjoint_sink_mixed b) hpS
        have hnot2 : p ∉ sourcePosSet b := Finset.disjoint_right.mp (disjoint_source_mixed b) hpS
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)] at hr
        by_cases hq3 : p ∈ q.2.2.1
        · exact hq3
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq3)] at hr; omega
      · intro hq3
        have hpS := hqD hq3
        have hnot1 : p ∉ sinkPosSet b := Finset.disjoint_right.mp (disjoint_sink_mixed b) hpS
        have hnot2 : p ∉ sourcePosSet b := Finset.disjoint_right.mp (disjoint_source_mixed b) hpS
        have hr := hrem_pos p
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
          ite_eq_left_iff.mpr (fun h ↦ absurd hq3 h)] at hr
        exact ⟨hpS, by omega⟩
    · ext v
      rw [mem_branchOutSet, isHighBranch_eq_true_iff]
      constructor
      · rintro ⟨hvOut, h5⟩
        have hr := hrem_out v hvOut
        by_cases hq4 : v ∈ q.2.2.2
        · exact hq4
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq4)] at hr; omega
      · intro hq4
        have hvOut := hqE hq4
        have hr := hrem_out v hvOut
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq4 h)] at hr
        exact ⟨hvOut, by omega⟩
  have htrue_tot :
      #{x : NineHalfEdge (2 * m) | outsideTupleHalfEdge C x = true ∧ dir x = true} =
      9 * m - totalCycleLen K j := by
    rw [card_outside_true_eq_sum_pos_out hdisj dir,
      Finset.sum_congr rfl fun p _ ↦ hrem_pos p,
      Finset.sum_congr rfl hrem_out]
    have hdisj12 := disjoint_sink_source b
    have hdisj13 := disjoint_sink_mixed b
    have hdisj23 := disjoint_source_mixed b
    rw [univ_eq_sink_union_source_union_mixed b,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.sum_union hdisj12]
    have hs1 : (∑ p ∈ sinkPosSet b,
        if p ∈ sinkPosSet b then (if p ∈ q.1 then 5 else 0)
        else if p ∈ sourcePosSet b then (if p ∈ q.2.1 then 2 else 7)
        else (if p ∈ q.2.2.1 then 6 else 1)) = 5 * #q.1 := by
      rw [Finset.sum_congr rfl fun p hp ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
        sum_ite_const, zero_mul, add_zero, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hqB]
    have hs2 : (∑ p ∈ sourcePosSet b,
        if p ∈ sinkPosSet b then (if p ∈ q.1 then 5 else 0)
        else if p ∈ sourcePosSet b then (if p ∈ q.2.1 then 2 else 7)
        else (if p ∈ q.2.2.1 then 6 else 1)) =
        2 * #q.2.1 + 7 * (cycleSinkCount b - #q.2.1) := by
      have h2 : ∀ p ∈ sourcePosSet b,
          (if p ∈ sinkPosSet b then (if p ∈ q.1 then 5 else 0)
           else if p ∈ sourcePosSet b then (if p ∈ q.2.1 then 2 else 7)
           else (if p ∈ q.2.2.1 then 6 else 1)) =
          if p ∈ q.2.1 then 2 else 7 := fun p hp ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.disjoint_right.mp hdisj12 hp)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      rw [Finset.sum_congr rfl h2, sum_ite_const, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hqC, card_sourcePosSet]
    have hs3 : (∑ p ∈ mixedPosSet b,
        if p ∈ sinkPosSet b then (if p ∈ q.1 then 5 else 0)
        else if p ∈ sourcePosSet b then (if p ∈ q.2.1 then 2 else 7)
        else (if p ∈ q.2.2.1 then 6 else 1)) =
        6 * #q.2.2.1 + 1 * ((totalCycleLen K j - 2 * cycleSinkCount b) - #q.2.2.1) := by
      have h3 : ∀ p ∈ mixedPosSet b,
          (if p ∈ sinkPosSet b then (if p ∈ q.1 then 5 else 0)
           else if p ∈ sourcePosSet b then (if p ∈ q.2.1 then 2 else 7)
           else (if p ∈ q.2.2.1 then 6 else 1)) =
          if p ∈ q.2.2.1 then 6 else 1 := fun p hp ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.disjoint_right.mp hdisj13 hp)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.disjoint_right.mp hdisj23 hp))]
      rw [Finset.sum_congr rfl h3, sum_ite_const, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hqD, card_mixedPosSet]
    have hs4 : (∑ v ∈ outVertSet C, if v ∈ q.2.2.2 then 7 else 2) =
        7 * #q.2.2.2 + 2 * ((2 * m - totalCycleLen K j) - #q.2.2.2) := by
      rw [sum_ite_const, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hqE,
        card_outVertSet hdisj]
    have hB_le : #q.1 ≤ cycleSinkCount b := (Finset.card_le_card hqB).trans_eq (card_sinkPosSet b)
    have hC_le : #q.2.1 ≤ cycleSinkCount b :=
      (Finset.card_le_card hqC).trans_eq (card_sourcePosSet b)
    have hD_le : #q.2.2.1 ≤ totalCycleLen K j - 2 * cycleSinkCount b :=
      (Finset.card_le_card hqD).trans_eq (card_mixedPosSet b)
    have hE_le : #q.2.2.2 ≤ 2 * m - totalCycleLen K j :=
      (Finset.card_le_card hqE).trans_eq (card_outVertSet hdisj)
    have h2I_le := two_mul_cycleSinkCount_le b
    rw [hs1, hs2, hs3, hs4]
    omega
  rw [Finset.mem_filter, goodCycleDirSet, Finset.mem_filter, Finset.mem_filter,
    flipCycleDirSet, Finset.mem_filter]
  exact ⟨⟨⟨⟨hdir_deg, hdir_flip_eq⟩, hdir_b_eq⟩, htrue_tot⟩, hq_match⟩

private lemma card_fiber_branchQuadOf {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hC : IsConsistentCycleTuple C)
    (hdisj : IsDisjointCycleTuple C) (hmV : totalCycleLen K j ≤ m)
    {b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool}
    {q : BranchQuad m K j} (hq : q ∈ validBranchQuadSet C b)
    (inst : DecidablePred fun dir ↦ branchQuadOf C b dir = q) :
    #(@Finset.filter _ (fun dir ↦ branchQuadOf C b dir = q) inst (goodCycleDirSet C b)) =
      21 ^ (#q.1 + #q.2.1) * 7 ^ (totalCycleLen K j - 2 * cycleSinkCount b) *
        36 ^ (2 * m - totalCycleLen K j) := by
  classical
  have hbij :
      Fintype.card (@Finset.filter _ (fun dir ↦ branchQuadOf C b dir = q) inst
        (goodCycleDirSet C b)) =
      Fintype.card
        ((∀ p : CyclePos K j, LocalCycleDir C b q p) ×
          (∀ v : outVertSet C, LocalOutDir q v.1)) := by
    refine Fintype.card_congr
      { toFun := fun u ↦
          have hmem := Finset.mem_filter.mp u.2
          (dirToLocalCycleDir hC hdisj u.1 hmem.1 hmem.2,
           dirToLocalOutDir u.1 hmem.1 hmem.2)
        invFun := fun F ↦
          ⟨localDirToRaw C b q F.1 F.2,
           localDirToRaw_mem_fiber hC hdisj hmV hq F.1 F.2 inst⟩
        left_inv := fun ⟨dir, _⟩ ↦ Subtype.ext <| funext fun ⟨v, i⟩ ↦ by
          dsimp only
          by_cases hv : ∃ p : CyclePos K j, cycleVertOf C p = v
          · rcases hv with ⟨p, rfl⟩
            exact localDirToRaw_at_pos hdisj b q _ _ p i
          · have hvOut : v ∈ outVertSet C := (mem_outVertSet_iff_not_exists C v).mpr hv
            exact localDirToRaw_at_out C b q _ _ ⟨v, hvOut⟩ i
        right_inv := fun ⟨F_cyc, F_out⟩ ↦ Prod.ext
          (funext fun p ↦ Subtype.ext <| funext fun i ↦ by
            dsimp only
            exact localDirToRaw_at_pos hdisj b q F_cyc F_out p i)
          (funext fun v ↦ Subtype.ext <| funext fun i ↦ by
            dsimp only
            exact localDirToRaw_at_out C b q F_cyc F_out v i) }
  rw [← Fintype.card_coe, hbij, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp_rw [card_localCycleDir hC b q, card_localOutDir q]
  rw [mem_validBranchQuadSet] at hq
  rcases hq with ⟨hqB, hqC, _, _, _⟩
  have hdisj12 := disjoint_sink_source b
  have hdisj13 := disjoint_sink_mixed b
  have hdisj23 := disjoint_source_mixed b
  rw [univ_eq_sink_union_source_union_mixed b,
    Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
    Finset.prod_union hdisj12]
  have hp1 : (∏ p ∈ sinkPosSet b,
      if p ∈ sinkPosSet b then (if p ∈ q.1 then 21 else 1)
      else if p ∈ sourcePosSet b then (if p ∈ q.2.1 then 21 else 1) else 7) = 21 ^ #q.1 := by
    have h1 : ∀ p ∈ sinkPosSet b,
        (if p ∈ sinkPosSet b then (if p ∈ q.1 then 21 else 1)
         else if p ∈ sourcePosSet b then (if p ∈ q.2.1 then 21 else 1) else 7) =
        if p ∈ q.1 then 21 else 1 := fun p hp ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hp h)
    rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
      mul_one, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hqB]
  have hp2 : (∏ p ∈ sourcePosSet b,
      if p ∈ sinkPosSet b then (if p ∈ q.1 then 21 else 1)
      else if p ∈ sourcePosSet b then (if p ∈ q.2.1 then 21 else 1) else 7) = 21 ^ #q.2.1 := by
    have h2 : ∀ p ∈ sourcePosSet b,
        (if p ∈ sinkPosSet b then (if p ∈ q.1 then 21 else 1)
         else if p ∈ sourcePosSet b then (if p ∈ q.2.1 then 21 else 1) else 7) =
        if p ∈ q.2.1 then 21 else 1 := fun p hp ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.disjoint_right.mp hdisj12 hp)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
    rw [Finset.prod_congr rfl h2, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
      mul_one, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hqC]
  have hp3 : (∏ p ∈ mixedPosSet b,
      if p ∈ sinkPosSet b then (if p ∈ q.1 then 21 else 1)
      else if p ∈ sourcePosSet b then (if p ∈ q.2.1 then 21 else 1) else 7) =
      7 ^ (totalCycleLen K j - 2 * cycleSinkCount b) := by
    have h3 : ∀ p ∈ mixedPosSet b,
        (if p ∈ sinkPosSet b then (if p ∈ q.1 then 21 else 1)
         else if p ∈ sourcePosSet b then (if p ∈ q.2.1 then 21 else 1) else 7) = 7 := fun p hp ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.disjoint_right.mp hdisj13 hp)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.disjoint_right.mp hdisj23 hp))]
    rw [Finset.prod_congr rfl h3, Finset.prod_const, card_mixedPosSet]
  have hp4 : (∏ _ : outVertSet C, 36) = 36 ^ (2 * m - totalCycleLen K j) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, card_outVertSet hdisj]
  rw [hp1, hp2, hp3, hp4, ← pow_add]

/-! ### Vandermonde Fiber Summation over Sink/Source Subsets -/

private def branchQuadPairBC {m K : ℕ} {j : Fin K → ℕ}
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool)
    (q : BranchQuad m K j) : Fin (cycleSinkCount b + 1) × Fin (cycleSinkCount b + 1) :=
  (⟨min #q.1 (cycleSinkCount b), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
   ⟨min #q.2.1 (cycleSinkCount b), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)

private lemma card_validBranchQuadSet_fiber_bc {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hdisj : IsDisjointCycleTuple C)
    (hmV : totalCycleLen K j ≤ m)
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool)
    {b_cnt c_cnt : ℕ} (hb_lt : b_cnt < cycleSinkCount b + 1) (hc_lt : c_cnt < cycleSinkCount b + 1)
    (inst : DecidablePred fun q ↦ branchQuadPairBC b q = (⟨b_cnt, hb_lt⟩, ⟨c_cnt, hc_lt⟩)) :
    #(@Finset.filter _ (fun q ↦ branchQuadPairBC b q = (⟨b_cnt, hb_lt⟩, ⟨c_cnt, hc_lt⟩)) inst
        (validBranchQuadSet C b)) =
      (cycleSinkCount b).choose b_cnt * (cycleSinkCount b).choose c_cnt *
        (2 * m - 2 * cycleSinkCount b).choose ((m + c_cnt) - (cycleSinkCount b + b_cnt)) := by
  classical
  let target := (m + c_cnt) - (cycleSinkCount b + b_cnt)
  let Target :=
    ((sinkPosSet b).powersetCard b_cnt) ×ˢ ((sourcePosSet b).powersetCard c_cnt) ×ˢ
    ((Finset.range (target + 1)).biUnion fun d_cnt ↦
      ((mixedPosSet b).powersetCard d_cnt) ×ˢ ((outVertSet C).powersetCard (target - d_cnt)))
  have hset_eq :
      (@Finset.filter _ (fun q ↦ branchQuadPairBC b q = (⟨b_cnt, hb_lt⟩, ⟨c_cnt, hc_lt⟩)) inst
        (validBranchQuadSet C b)) = Target := by
    ext ⟨B, C_src, D, E⟩
    rw [Finset.mem_filter, mem_validBranchQuadSet]
    simp only [Target, branchQuadPairBC, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨hB, hC, hD, hE, hbal⟩, hpair⟩
      have hB_c : #B = b_cnt := by
        have := congrArg (fun z : Fin (cycleSinkCount b + 1) × Fin (cycleSinkCount b + 1) ↦
          z.1.val) hpair
        have hle : #B ≤ cycleSinkCount b := (Finset.card_le_card hB).trans_eq (card_sinkPosSet b)
        simpa [Nat.min_eq_left hle] using this
      have hC_c : #C_src = c_cnt := by
        have := congrArg (fun z : Fin (cycleSinkCount b + 1) × Fin (cycleSinkCount b + 1) ↦
          z.2.val) hpair
        have hle : #C_src ≤ cycleSinkCount b :=
          (Finset.card_le_card hC).trans_eq (card_sourcePosSet b)
        simpa [Nat.min_eq_left hle] using this
      rw [hB_c, hC_c] at hbal
      refine ⟨⟨hB, hB_c⟩, ⟨hC, hC_c⟩, #D, by omega, ⟨hD, rfl⟩, ⟨hE, by omega⟩⟩
    · rintro ⟨⟨hB, hB_c⟩, ⟨hC, hC_c⟩, d_cnt, hd_lt, ⟨hD, hD_c⟩, ⟨hE, hE_c⟩⟩
      have hB_le : #B ≤ cycleSinkCount b := by omega
      have hC_le : #C_src ≤ cycleSinkCount b := by omega
      refine ⟨⟨hB, hC, hD, hE, by omega⟩, ?_⟩
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · dsimp only
        rw [Nat.min_eq_left hB_le, hB_c]
      · dsimp only
        rw [Nat.min_eq_left hC_le, hC_c]
  rw [hset_eq, Finset.card_product, Finset.card_product, Finset.card_powersetCard,
    Finset.card_powersetCard, card_sinkPosSet, card_sourcePosSet, Finset.card_biUnion]
  · have hterm_d : ∀ d ∈ Finset.range (target + 1),
        #((mixedPosSet b).powersetCard d ×ˢ (outVertSet C).powersetCard (target - d)) =
        (totalCycleLen K j - 2 * cycleSinkCount b).choose d *
          (2 * m - totalCycleLen K j).choose (target - d) := by
      intro d _
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        card_mixedPosSet, card_outVertSet hdisj]
    rw [Finset.sum_congr rfl hterm_d,
      ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
        (fun ij : ℕ × ℕ ↦ (totalCycleLen K j - 2 * cycleSinkCount b).choose ij.1 *
          (2 * m - totalCycleLen K j).choose ij.2),
      ← Nat.add_choose_eq, ← mul_assoc]
    congr 2
    have h2I_le := two_mul_cycleSinkCount_le b
    omega
  · intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨D, E⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_powersetCard] at h1 h2
    exact hne (h1.1.2.symm.trans h2.1.2)

/-! ### Main Exact Fiber Theorem -/

/-- Exact sum over half-edge direction assignments compatible with a fixed cycle edge orientation
`b` on a vertex-disjoint consistent cycle tuple `C` (Section 2, Equations `(695)`–`(706)`). -/
theorem sum_validOrientationCount_edgeOrient_fiber {m K : ℕ} {j : Fin K → ℕ}
    {C : CycleTuple (2 * m) K j} (hC : IsConsistentCycleTuple C)
    (hdisj : IsDisjointCycleTuple C) (hmV : totalCycleLen K j ≤ m)
    (b : ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool) :
    let H := tupleHalfEdges C
    let DirSet := (Finset.univ : Finset (NineHalfEdge (2 * m) → Bool)).filter fun dir ↦
      ∀ v : Fin (2 * m),
        #{j : Fin 9 | dir ⟨v, j⟩ = true} = 2 ∨ #{j : Fin 9 | dir ⟨v, j⟩ = true} = 7
    let DirFlip := DirSet.filter fun dir ↦
      ∀ (s : CycleSlot K j) (t : Fin (s.1.val + 1)),
        dir ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩ = !dir ⟨(C s).1 t, (C s).2.2 t⟩
    let bOf (dir : NineHalfEdge (2 * m) → Bool) :
        ∀ s : CycleSlot K j, Fin (s.1.val + 1) → Bool :=
      fun s t ↦ dir ⟨(C s).1 (t + 1), (C s).2.1 (t + 1)⟩
    let I := ∑ s : CycleSlot K j, #{t : Fin (s.1.val + 1) | isCycleSink (b s) t}
    (∑ dir ∈ DirFlip.filter (fun dir ↦ bOf dir = b),
      if #{x : NineHalfEdge (2 * m) | x ∉ H ∧ dir x = true} =
        9 * m - totalCycleLen K j then
        (9 * m - totalCycleLen K j)!
      else 0) =
    (9 * m - totalCycleLen K j)! * 7 ^ (totalCycleLen K j - 2 * I) *
      36 ^ (2 * m - totalCycleLen K j) *
      ∑ b_cnt ∈ Finset.range (I + 1),
        ∑ c_cnt ∈ Finset.range (I + 1),
          I.choose b_cnt * I.choose c_cnt * 21 ^ (b_cnt + c_cnt) *
            (2 * m - 2 * I).choose ((m + c_cnt) - (I + b_cnt)) := by
  classical
  intro H DirSet DirFlip bOf I
  change (∑ dir ∈ (flipCycleDirSet C).filter (fun dir ↦ cycleOrientOfDir C dir = b),
      if #{x : NineHalfEdge (2 * m) | x ∉ tupleHalfEdges C ∧ dir x = true} =
        9 * m - totalCycleLen K j then
        (9 * m - totalCycleLen K j)!
      else 0) =
    (9 * m - totalCycleLen K j)! * 7 ^ (totalCycleLen K j - 2 * cycleSinkCount b) *
      36 ^ (2 * m - totalCycleLen K j) *
      ∑ b_cnt ∈ Finset.range (cycleSinkCount b + 1),
        ∑ c_cnt ∈ Finset.range (cycleSinkCount b + 1),
          (cycleSinkCount b).choose b_cnt * (cycleSinkCount b).choose c_cnt *
            21 ^ (b_cnt + c_cnt) *
            (2 * m - 2 * cycleSinkCount b).choose ((m + c_cnt) - (cycleSinkCount b + b_cnt))
  have hcard_out_eq : ∀ dir : NineHalfEdge (2 * m) → Bool,
      #{x : NineHalfEdge (2 * m) | x ∉ tupleHalfEdges C ∧ dir x = true} =
      #{x : NineHalfEdge (2 * m) | outsideTupleHalfEdge C x = true ∧ dir x = true} := by
    intro dir; congr 1
  have hsum_good :
      (∑ dir ∈ (flipCycleDirSet C).filter (fun dir ↦ cycleOrientOfDir C dir = b),
        if #{x : NineHalfEdge (2 * m) | x ∉ tupleHalfEdges C ∧ dir x = true} =
          9 * m - totalCycleLen K j then
          (9 * m - totalCycleLen K j)!
        else 0) =
      #(goodCycleDirSet C b) * (9 * m - totalCycleLen K j)! := by
    simp_rw [hcard_out_eq]
    dsimp only [goodCycleDirSet]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [hsum_good,
    Finset.card_eq_sum_card_fiberwise (mapsTo_branchQuadOf hC hdisj hmV b),
    Finset.sum_congr rfl fun q hq ↦ card_fiber_branchQuadOf hC hdisj hmV hq _,
    ← Finset.sum_fiberwise_of_maps_to (g := branchQuadPairBC b) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _),
    Finset.sum_mul]
  have hsum_bc :
      (∑ bc : Fin (cycleSinkCount b + 1) × Fin (cycleSinkCount b + 1),
        (∑ q ∈ (validBranchQuadSet C b).filter (fun q ↦ branchQuadPairBC b q = bc),
          21 ^ (#q.1 + #q.2.1) * 7 ^ (totalCycleLen K j - 2 * cycleSinkCount b) *
            36 ^ (2 * m - totalCycleLen K j)) *
        (9 * m - totalCycleLen K j)!) =
      ∑ b_cnt ∈ Finset.range (cycleSinkCount b + 1),
        ∑ c_cnt ∈ Finset.range (cycleSinkCount b + 1),
          (9 * m - totalCycleLen K j)! * 7 ^ (totalCycleLen K j - 2 * cycleSinkCount b) *
            36 ^ (2 * m - totalCycleLen K j) *
            ((cycleSinkCount b).choose b_cnt * (cycleSinkCount b).choose c_cnt *
              21 ^ (b_cnt + c_cnt) *
              (2 * m - 2 * cycleSinkCount b).choose
                ((m + c_cnt) - (cycleSinkCount b + b_cnt))) := by
    rw [Fintype.sum_prod_type, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun b_cnt hb ↦ ?_
    have hb_lt : b_cnt < cycleSinkCount b + 1 := Finset.mem_range.mp hb
    rw [dite_eq_left_of_eq_true (eq_true hb_lt), Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun c_cnt hc ↦ ?_
    have hc_lt : c_cnt < cycleSinkCount b + 1 := Finset.mem_range.mp hc
    rw [dite_eq_left_of_eq_true (eq_true hc_lt)]
    have hterm_q :
        ∀ q ∈ (validBranchQuadSet C b).filter
          (fun q ↦ branchQuadPairBC b q = (⟨b_cnt, hb_lt⟩, ⟨c_cnt, hc_lt⟩)),
        21 ^ (#q.1 + #q.2.1) * 7 ^ (totalCycleLen K j - 2 * cycleSinkCount b) *
          36 ^ (2 * m - totalCycleLen K j) =
        21 ^ (b_cnt + c_cnt) * 7 ^ (totalCycleLen K j - 2 * cycleSinkCount b) *
          36 ^ (2 * m - totalCycleLen K j) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqV, hpair⟩
      rw [mem_validBranchQuadSet] at hqV
      rcases hqV with ⟨hqB, hqC, _, _, _⟩
      have hB_c : #q.1 = b_cnt := by
        have := congrArg (fun z : Fin (cycleSinkCount b + 1) × Fin (cycleSinkCount b + 1) ↦
          z.1.val) hpair
        have hle : #q.1 ≤ cycleSinkCount b :=
          (Finset.card_le_card hqB).trans_eq (card_sinkPosSet b)
        simpa [branchQuadPairBC, Nat.min_eq_left hle] using this
      have hC_c : #q.2.1 = c_cnt := by
        have := congrArg (fun z : Fin (cycleSinkCount b + 1) × Fin (cycleSinkCount b + 1) ↦
          z.2.val) hpair
        have hle : #q.2.1 ≤ cycleSinkCount b :=
          (Finset.card_le_card hqC).trans_eq (card_sourcePosSet b)
        simpa [branchQuadPairBC, Nat.min_eq_left hle] using this
      rw [hB_c, hC_c]
    rw [Finset.sum_congr rfl hterm_q, Finset.sum_const, smul_eq_mul,
      card_validBranchQuadSet_fiber_bc hdisj hmV b hb_lt hc_lt _]
    ring
  rw [hsum_bc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b_cnt _ ↦ ?_
  rw [Finset.mul_sum]

end Papers.arxiv_2210_12103
