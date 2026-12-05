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

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Degenerate Height-2 Patterns `(a-i)` and `(a-ii)`: Mean Recurrence and `L¹` Convergence

This module formalizes the degenerate limit laws of Section 3 in Fuchs–Liu–Yu
(`arXiv:2204.07676v1`) for height-`2` patterns `(a-i)` and `(a-ii)`:
1. Exact one-step sums `sum_step_countA1_eq` and `sum_step_countA2_eq` over all `n ^ 2` forward
   transitions (corresponding to the first columns of Tables 1–2) and exact mean recurrences
   `meanA1_succ` (Lemma 5, ) and `meanA2_succ`.
2. Asymptotic mean `E[X_n] ~ 1 / (10 n)` (`asymptoticSim_meanA1`, `asymptoticSim_meanA2`).
3. Convergence to `0` in `L¹`, in probability, and in distribution (`tendsto_l1_a1_forward`,
   `tendsto_l1_a2_forward`, `tendsto_prob_a1_forward`, `tendsto_prob_a2_forward`,
   `tendstoInDistribution_a1_forward`, `tendstoInDistribution_a2_forward`, proving Theorem 2(A)).

## Main declarations

* `Papers.arxiv_2204_07676.meanA1`, `Papers.arxiv_2204_07676.meanA1_def`,
  `Papers.arxiv_2204_07676.meanA1_of_two_le`, `Papers.arxiv_2204_07676.meanA1_two`.
* `Papers.arxiv_2204_07676.meanA2`, `Papers.arxiv_2204_07676.meanA2_def`,
  `Papers.arxiv_2204_07676.meanA2_of_two_le`, `Papers.arxiv_2204_07676.meanA2_two`.
* `Papers.arxiv_2204_07676.sum_step_countA1_eq`,
  `Papers.arxiv_2204_07676.sum_step_countA2_eq`,
  `Papers.arxiv_2204_07676.meanA1_succ`, `Papers.arxiv_2204_07676.meanA2_succ`,
  `Papers.arxiv_2204_07676.asymptoticSim_meanA1`,
  `Papers.arxiv_2204_07676.asymptoticSim_meanA2`.
* `Papers.arxiv_2204_07676.tendsto_l1_a1_forward`,
  `Papers.arxiv_2204_07676.tendsto_l1_a2_forward`,
  `Papers.arxiv_2204_07676.tendsto_prob_a1_forward`,
  `Papers.arxiv_2204_07676.tendsto_prob_a2_forward`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_a1_forward`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_a2_forward`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`): Section 1
(, part `(A)`) and Section 3 Degenerate Limit Laws (Tables 1–2
, , Lemma 5 , and Theorem 2(A)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07676

open Asymptotics Filter Finset MeasureTheory PhylogeneticTree ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### 0. Structural Slot and Cherry Fiber Helpers -/

private lemma outSlots_initBranch : EventRecord.initBranch.outSlots = [.b0, .b1] := rfl
private lemma outSlots_branch (p : Lineage) : (EventRecord.branch p).outSlots = [.b0, .b1] := rfl
private lemma parents_branch (p : Lineage) : (EventRecord.branch p).parents = [p] := rfl
private lemma parents_retic (p1 p2 : Lineage) :
    (EventRecord.retic p1 p2).parents = [p1, p2] := rfl
private lemma outSlots_of_isBranch {ev : EventRecord} (hb : ev.isBranch = true) :
    ev.outSlots = [.b0, .b1] := by
  cases ev with
  | initBranch => exact outSlots_initBranch
  | branch q => exact outSlots_branch q
  | retic _ _ => simp at hb
private lemma mk_extLineages_eq_extEventIdx {n : ℕ} (h : ForwardHistory n) (i : Fin n) :
    (⟨(h.extLineages i).1, h.extLineages_fst_lt i⟩ : Fin (n - 1)) = extEventIdx h i :=
  Fin.ext (extEventIdx_val h i).symm

private lemma slot_mem_branch_of_isBranch {ev : EventRecord} (hb : ev.isBranch = true)
    {s : LineageSlot} (hv : ev.validSlot s = true) : s = .b0 ∨ s = .b1 := by
  cases ev with
  | initBranch | branch _ =>
    cases s with
    | b0 | b1 => simp
    | o0 | mid | o1 => exact False.elim (Bool.false_ne_true (Eq.trans rfl hv))
  | retic _ _ => simp at hb

private lemma card_fiber_cherry {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    (he : isCherry h e = true) :
    (Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e)).card = 2 := by
  obtain ⟨hb, hb0, hb1⟩ := (isCherry_eq_true_iff h e).mp he
  let i0 := extIndexOf h (e.val, .b0) hb0; let i1 := extIndexOf h (e.val, .b1) hb1
  have h01 : i0 ≠ i1 := fun hc ↦ by have hq := congrArg h.extLineages hc; simp [i0, i1] at hq
  have hset : Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e) = {i0, i1} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hi ↦ ?_, fun hi ↦ by rcases hi with rfl | rfl <;> simp [i0, i1]⟩
    have hv := h.extLineages_validSlot i; rw [mk_extLineages_eq_extEventIdx h i, hi] at hv
    have hval : (h.extLineages i).1 = e.val := by rw [← extEventIdx_val, hi]
    rcases slot_mem_branch_of_isBranch hb hv with hs | hs
    · exact Or.inl ((extIndexOf_eq_iff h _ hb0 i).mpr (Prod.ext hval hs)).symm
    · exact Or.inr ((extIndexOf_eq_iff h _ hb1 i).mpr (Prod.ext hval hs)).symm
  rw [hset, Finset.card_insert_of_notMem (by simp [h01]), Finset.card_singleton]

private lemma card_cherryExtIdx {n : ℕ} (h : ForwardHistory n) :
    (Finset.univ.filter (fun i : Fin n ↦ isCherry h (extEventIdx h i) = true)).card =
      2 * cherryCount h := by
  let S := Finset.univ.filter (fun e : Fin (n - 1) ↦ isCherry h e = true)
  have hbi : Finset.univ.filter (fun i : Fin n ↦ isCherry h (extEventIdx h i) = true) =
      S.biUnion (fun e ↦ Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e)) := by
    ext i; simp [S]
  rw [hbi, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun _ he ↦ card_fiber_cherry h (Finset.mem_filter.mp he).2,
      Finset.sum_const, smul_eq_mul, mul_comm,
      show S.card = cherryCount h by rw [cherryCount_def, Finset.card_filter]]
  · intro e₁ _ e₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    exact fun _ hi₁ hi₂ ↦ hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)

private lemma card_avoid_three {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((Finset.univ.filter (fun p : Fin n × Fin n ↦
        p.1 ≠ a ∧ p.1 ≠ b ∧ p.1 ≠ c ∧ p.2 ≠ a ∧ p.2 ≠ b ∧ p.2 ≠ c)).card : ℝ) =
      ((n : ℝ) - 3) ^ 2 := by
  let S : Finset (Fin n) := {a, b, c}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hle : 3 ≤ n := by
    have := Finset.card_le_univ S; rw [hScard, Fintype.card_fin] at this; exact this
  have hset : Finset.univ.filter (fun p : Fin n × Fin n ↦
        p.1 ≠ a ∧ p.1 ≠ b ∧ p.1 ≠ c ∧ p.2 ≠ a ∧ p.2 ≠ b ∧ p.2 ≠ c) =
      (Finset.univ \ S) ×ˢ (Finset.univ \ S) := by ext ⟨i, j⟩; simp [S, and_assoc]
  rw [hset, Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, Fintype.card_fin, hScard, Nat.cast_mul, Nat.cast_sub hle]; push_cast; ring

/-! ### 1. Degenerate Height-2 Patterns `(a-i)` and `(a-ii)` (Lemma 5, Theorem 2(A)) -/

/-- Expected count `E[X_n]` of degenerate height-`2` pattern `(a-i)` under `forwardMeasure`
(zero for `n < 2`). -/
noncomputable def meanA1 (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then ∫ h, (countA1 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) else 0
/-- Unfolding characterization of `meanA1`. -/
theorem meanA1_def (n : ℕ) : meanA1 n =
    if hn : 2 ≤ n then ∫ h, (countA1 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) else 0 := by rfl
@[simp] theorem meanA1_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    meanA1 n = ∫ h, (countA1 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) := by simp [meanA1_def, hn]
/-- Initial value `meanA1 2 = 0`. -/
theorem meanA1_two : meanA1 2 = 0 := by
  rw [meanA1_of_two_le le_rfl]
  simp [fun h : ForwardHistory 2 ↦ show countA1 h = 0 by
    rw [show h = .init from ForwardHistory.initEquiv.injective rfl]; exact countA1_init]

/-- Expected count `E[X_n]` of degenerate height-`2` pattern `(a-ii)` under `forwardMeasure`
(zero for `n < 2`). -/
noncomputable def meanA2 (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then ∫ h, (countA2 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) else 0
/-- Unfolding characterization of `meanA2`. -/
theorem meanA2_def (n : ℕ) : meanA2 n =
    if hn : 2 ≤ n then ∫ h, (countA2 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) else 0 := by rfl
@[simp] theorem meanA2_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    meanA2 n = ∫ h, (countA2 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) := by simp [meanA2_def, hn]
/-- Initial value `meanA2 2 = 0`. -/
theorem meanA2_two : meanA2 2 = 0 := by
  rw [meanA2_of_two_le le_rfl]
  simp [fun h : ForwardHistory 2 ↦ show countA2 h = 0 by
    rw [show h = .init from ForwardHistory.initEquiv.injective rfl]; exact countA2_init]

private lemma sum_step_count_deg_eq {n : ℕ} (h : ForwardHistory n)
    (pred : ∀ {k : ℕ}, ForwardHistory k → Fin (k - 1) → Bool)
    (cnt : ∀ {k : ℕ}, ForwardHistory k → ℕ)
    (hcnt : ∀ {k : ℕ} (hk : ForwardHistory k), cnt hk = ∑ e, if pred hk e then 1 else 0)
    (hold : ∀ (e : Fin (n - 1)), pred h e = true →
      ∃ (i0 i1 i2 : Fin n), i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
        ∀ i j : Fin n, pred (h.step (i, j)) ⟨e.val, by have := h.two_le; omega⟩ = true ↔
          i ≠ i0 ∧ i ≠ i1 ∧ i ≠ i2 ∧ j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2)
    (hnot : ∀ (e : Fin (n - 1)) (i j : Fin n), pred h e = false →
      pred (h.step (i, j)) ⟨e.val, by have := h.two_le; omega⟩ = false)
    (hlast : (∑ p : Fin n × Fin n,
      if pred (h.step p) ⟨n - 1, by have := h.two_le; omega⟩ then (1 : ℝ) else 0) =
        2 * (cherryCount h : ℝ)) :
    (∑ p : Fin n × Fin n, (cnt (h.step p) : ℝ)) =
      ((n : ℝ) - 3) ^ 2 * (cnt h : ℝ) + 2 * (cherryCount h : ℝ) := by
  have hn2 := h.two_le
  have hsplit (p : Fin n × Fin n) : (cnt (h.step p) : ℝ) =
      (∑ e : Fin (n - 1),
        if pred (h.step p) ⟨e.val, by omega⟩ then (1 : ℝ) else 0) +
      (if pred (h.step p) ⟨n - 1, by omega⟩ then (1 : ℝ) else 0) := by
    rw [hcnt, sum_fin_split_last (by omega),
      show (⟨n + 1 - 1 - 1, by omega⟩ : Fin (n + 1 - 1)) = ⟨n - 1, by omega⟩ from
        Fin.ext (by dsimp only; omega)]; push_cast; rfl
  simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_comm, hlast]; congr 1
  rw [hcnt, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  cases ha : pred h e
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero]
    exact Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ by simp [hnot e a b ha]
  · simp only [↓reduceIte, Nat.cast_one, mul_one, Finset.sum_boole]
    obtain ⟨i0, i1, i2, h01, h02, h12, hiff⟩ := hold e ha
    rw [show Finset.univ.filter (fun p : Fin n × Fin n ↦
        pred (h.step p) ⟨e.val, by omega⟩ = true) =
      Finset.univ.filter (fun p : Fin n × Fin n ↦
        p.1 ≠ i0 ∧ p.1 ≠ i1 ∧ p.1 ≠ i2 ∧ p.2 ≠ i0 ∧ p.2 ≠ i1 ∧ p.2 ≠ i2) by
      ext ⟨i, j⟩; simp [hiff], card_avoid_three i0 i1 i2 h01 h02 h12]

private lemma isPatternA1_step_lt {n : ℕ} (h : ForwardHistory n) (i j : Fin n) (e : Fin (n - 1)) :
    isPatternA1 (h.step (i, j)) ⟨e.val, by have := h.two_le; omega⟩ = true ↔
      ∃ (e1 : Fin (n - 1)) (s1 s1' : LineageSlot),
        h.events e = .branch (e1.val, s1) ∧ isPatternA1 h e = true ∧
        s1' = (if s1 = .b0 then .b1 else .b0) ∧
        h.extLineages i ≠ (e.val, .b0) ∧ h.extLineages i ≠ (e.val, .b1) ∧
        h.extLineages i ≠ (e1.val, s1') ∧ h.extLineages j ≠ (e.val, .b0) ∧
        h.extLineages j ≠ (e.val, .b1) ∧ h.extLineages j ≠ (e1.val, s1') := by
  have hn2 := h.two_le; have he_lt : e.val < n - 1 := e.isLt
  rw [isPatternA1_def, ForwardHistory.events_step_lt h i j ⟨e.val, by omega⟩ he_lt]
  cases hch : isCherry (h.step (i, j)) ⟨e.val, by omega⟩
  · refine ⟨by simp, ?_⟩
    rintro ⟨_, _, _, _, ha1, _, hi0, hi1, _, hj0, hj1, _⟩
    have hch_old : isCherry h e = true := by
      rw [isPatternA1_def] at ha1; cases hc : isCherry h e <;> simp [hc] at ha1; rfl
    rw [isCherry_step_lt h i j ⟨e.val, by omega⟩ he_lt, hch_old] at hch
    simp [hi0, hi1, hj0, hj1] at hch
  · rw [isCherry_step_lt h i j ⟨e.val, by omega⟩ he_lt, Bool.and_eq_true, decide_eq_true_eq] at hch
    obtain ⟨hch_old, hi0, hi1, hj0, hj1⟩ := hch
    cases hev : h.events e with
    | initBranch | retic _ _ => exact ⟨by simp, fun ⟨_, _, _, hEq, _⟩ ↦ by simp at hEq⟩
    | branch p =>
      rcases p with ⟨e1, s1⟩
      have hmem : (e1, s1) ∈ (h.events e).parents := by rw [hev, parents_branch]; simp
      have he1_lt : e1 < n - 1 := Nat.lt_trans (h.event_parent_lt e hmem) he_lt
      have he1_lt' : e1 < n + 1 - 1 := by omega
      have hval1 : (h.events ⟨e1, he1_lt⟩).validSlot s1 = true := h.event_parent_validSlot e hmem
      simp only [he1_lt', ↓reduceDIte, ForwardHistory.events_step_lt h i j ⟨e1, he1_lt'⟩ he1_lt,
        Bool.and_eq_true]
      constructor
      · rintro ⟨hb1, hre⟩
        rw [restExt_step_lt h i j ⟨e1, he1_lt'⟩ he1_lt [s1], Bool.and_eq_true,
          decide_eq_true_eq] at hre
        have hout := outSlots_of_isBranch hb1
        have ha1 : isPatternA1 h e = true := by
          rw [isPatternA1_def, hch_old, hev]; simp [he1_lt, hb1, hre.1]
        rcases slot_mem_branch_of_isBranch hb1 hval1 with rfl | rfl
        · obtain ⟨hi', hj'⟩ := hre.2 .b1 (by rw [hout]; simp) (by simp)
          exact ⟨⟨e1, he1_lt⟩, .b0, .b1, rfl, ha1, rfl, hi0, hi1, hi', hj0, hj1, hj'⟩
        · obtain ⟨hi', hj'⟩ := hre.2 .b0 (by rw [hout]; simp) (by simp)
          exact ⟨⟨e1, he1_lt⟩, .b1, .b0, rfl, ha1, rfl, hi0, hi1, hi', hj0, hj1, hj'⟩
      · rintro ⟨e1', s1', s1'', hEq, ha1, hs1'', _, _, hi', _, _, hj'⟩
        simp only [EventRecord.branch.injEq, Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
        rw [isPatternA1_def, hch_old, hev] at ha1
        simp only [he1_lt, ↓reduceDIte, Bool.and_eq_true] at ha1
        refine ⟨ha1.1, ?_⟩
        rw [restExt_step_lt h i j ⟨e1'.val, he1_lt'⟩ he1_lt [s1], Bool.and_eq_true,
          decide_eq_true_eq]
        refine ⟨ha1.2, fun s hs hnot ↦ ?_⟩
        rw [outSlots_of_isBranch ha1.1] at hs
        rcases slot_mem_branch_of_isBranch ha1.1 hval1 with rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs hnot <;>
          rcases hs with rfl | rfl
        · exact absurd rfl hnot
        · subst hs1''; exact ⟨hi', hj'⟩
        · subst hs1''; exact ⟨hi', hj'⟩
        · exact absurd rfl hnot

private lemma isPatternA1_step_last {n : ℕ} (h : ForwardHistory n) (i j : Fin n) :
    isPatternA1 (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩ = true ↔
      i = j ∧ isCherry h (extEventIdx h i) = true := by
  have hn2 := h.two_le
  rw [isPatternA1_def, isCherry_step_last, ForwardHistory.events_step_last]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, decide_true, true_and]
    have he1_lt : (h.extLineages i).1 < n - 1 := h.extLineages_fst_lt i
    have he1_lt' : (h.extLineages i).1 < n + 1 - 1 := by omega
    have hmk : (⟨(h.extLineages i).1, he1_lt⟩ : Fin (n - 1)) = extEventIdx h i :=
      mk_extLineages_eq_extEventIdx h i
    simp only [he1_lt', ↓reduceDIte,
      ForwardHistory.events_step_lt h i i ⟨(h.extLineages i).1, he1_lt'⟩ he1_lt, Bool.and_eq_true]
    rw [restExt_step_lt h i i ⟨(h.extLineages i).1, he1_lt'⟩ he1_lt [(h.extLineages i).2],
      Bool.and_eq_true, decide_eq_true_eq, hmk, isCherry_eq_true_iff]
    constructor
    · rintro ⟨hb1, hre, _⟩
      have hout := outSlots_of_isBranch hb1
      have hre' := (restExt_eq_true_iff h (extEventIdx h i) [(h.extLineages i).2]).mp hre
      have hi_ext : isExt h ((extEventIdx h i).val, (h.extLineages i).2) = true := by
        rw [extEventIdx_val]; exact isExt_extLineages h i
      have hval := h.extLineages_validSlot i; rw [hmk] at hval
      rcases slot_mem_branch_of_isBranch hb1 hval with hs1 | hs1
      · refine ⟨hb1, hs1 ▸ hi_ext, hre' .b1 (by rw [hout]; simp) (by simp [hs1])⟩
      · refine ⟨hb1, hre' .b0 (by rw [hout]; simp) (by simp [hs1]), hs1 ▸ hi_ext⟩
    · rintro ⟨hb1, hb0, hb1_ext⟩
      refine ⟨hb1, ?_, fun s _ hnot ↦ ?_⟩
      · rw [restExt_eq_true_iff]; intro s hs _
        rw [outSlots_of_isBranch hb1] at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact hb0
        · exact hb1_ext
      · have hne : h.extLineages i ≠ ((h.extLineages i).1, s) := fun hc ↦
          hnot (by simp [congrArg Prod.snd hc])
        exact ⟨hne, hne⟩
  · simp [hij]

/-- Exact one-step sum of `countA1` over all `n^2` transitions from `h : ForwardHistory n`. -/
theorem sum_step_countA1_eq {n : ℕ} (h : ForwardHistory n) :
    (∑ p : Fin n × Fin n, (countA1 (h.step p) : ℝ)) =
      ((n : ℝ) - 3) ^ 2 * (countA1 h : ℝ) + 2 * (cherryCount h : ℝ) := by
  refine sum_step_count_deg_eq h isPatternA1 countA1 (fun hk ↦ countA1_def hk) ?_ ?_ ?_
  · intro e ha
    have ha' := ha; rw [isPatternA1_def] at ha'
    cases hch : isCherry h e
    · simp [hch] at ha'
    · cases hev : h.events e with
      | initBranch | retic _ _ => simp [hch, hev] at ha'
      | branch q =>
        rcases q with ⟨e1, s1⟩
        have hmem : (e1, s1) ∈ (h.events e).parents := by rw [hev, parents_branch]; simp
        have hpar_lt : e1 < e.val := h.event_parent_lt e hmem
        have he1_lt : e1 < n - 1 := Nat.lt_trans hpar_lt e.isLt
        simp only [hch, hev, he1_lt, ↓reduceDIte, Bool.and_eq_true] at ha'
        obtain ⟨hb1, hre1⟩ := ha'
        obtain ⟨_, hb0, hb1_ext⟩ := (isCherry_eq_true_iff h e).mp hch
        let s1' : LineageSlot := if s1 = .b0 then .b1 else .b0
        have hs1'_ext : isExt h (e1, s1') = true := by
          have hout := outSlots_of_isBranch hb1
          rcases slot_mem_branch_of_isBranch hb1 (h.event_parent_validSlot e hmem) with rfl | rfl
          · exact (restExt_eq_true_iff h ⟨e1, he1_lt⟩ [.b0]).mp hre1 .b1
              (by rw [hout]; simp) (by simp)
          · exact (restExt_eq_true_iff h ⟨e1, he1_lt⟩ [.b1]).mp hre1 .b0
              (by rw [hout]; simp) (by simp)
        let i0 := extIndexOf h (e.val, .b0) hb0
        let i1 := extIndexOf h (e.val, .b1) hb1_ext
        let i2 := extIndexOf h (e1, s1') hs1'_ext
        refine ⟨i0, i1, i2,
          fun hc ↦ by have := congrArg h.extLineages hc; simp [i0, i1] at this,
          fun hc ↦ by have := congrArg (Prod.fst ∘ h.extLineages) hc; simp [i0, i2] at this; omega,
          fun hc ↦ by have := congrArg (Prod.fst ∘ h.extLineages) hc; simp [i1, i2] at this; omega,
          fun i j ↦ ?_⟩
        rw [isPatternA1_step_lt]
        refine ⟨?_, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦
          ⟨⟨e1, he1_lt⟩, s1, s1', hev, ha, rfl,
            fun h' ↦ h1 ((extIndexOf_eq_iff h _ hb0 i).mpr h').symm,
            fun h' ↦ h2 ((extIndexOf_eq_iff h _ hb1_ext i).mpr h').symm,
            fun h' ↦ h3 ((extIndexOf_eq_iff h _ hs1'_ext i).mpr h').symm,
            fun h' ↦ h4 ((extIndexOf_eq_iff h _ hb0 j).mpr h').symm,
            fun h' ↦ h5 ((extIndexOf_eq_iff h _ hb1_ext j).mpr h').symm,
            fun h' ↦ h6 ((extIndexOf_eq_iff h _ hs1'_ext j).mpr h').symm⟩⟩
        rintro ⟨e1', s1a, s1a', hEq, _, hs1a', hi0, hi1, hi2, hj0, hj1, hj2⟩
        rw [hev] at hEq; simp only [EventRecord.branch.injEq, Prod.mk.injEq] at hEq
        obtain ⟨he1_eq, rfl⟩ := hEq; rw [he1_eq.symm, hs1a'] at hi2 hj2
        exact ⟨fun h' ↦ hi0 (h' ▸ extLineages_extIndexOf h _ hb0),
          fun h' ↦ hi1 (h' ▸ extLineages_extIndexOf h _ hb1_ext),
          fun h' ↦ hi2 (h' ▸ extLineages_extIndexOf h _ hs1'_ext),
          fun h' ↦ hj0 (h' ▸ extLineages_extIndexOf h _ hb0),
          fun h' ↦ hj1 (h' ▸ extLineages_extIndexOf h _ hb1_ext),
          fun h' ↦ hj2 (h' ▸ extLineages_extIndexOf h _ hs1'_ext)⟩
  · intro e i j ha; cases hb : isPatternA1 (h.step (i, j)) ⟨e.val, by have := h.two_le; omega⟩
    · rfl
    · obtain ⟨_, _, _, _, ha1, _⟩ := (isPatternA1_step_lt h i j e).mp hb
      exact absurd ha1 (by simp [ha])
  · rw [Fintype.sum_prod_type]
    have hinner (i : Fin n) : (∑ j : Fin n,
          if isPatternA1 (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩ then (1 : ℝ) else 0) =
        if isCherry h (extEventIdx h i) then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · by_cases hc : isCherry h (extEventIdx h i) = true
        · simp [(isPatternA1_step_last h i i).mpr ⟨rfl, hc⟩, hc]
        · have hf : isPatternA1 (h.step (i, i)) ⟨n - 1, by have := h.two_le; omega⟩ = false := by
            cases hb : isPatternA1 (h.step (i, i)) ⟨n - 1, by have := h.two_le; omega⟩
            · rfl
            · exact absurd ((isPatternA1_step_last h i i).mp hb).2 hc
          simp [hf, hc]
      · intro j _ hji
        have hf : isPatternA1 (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩ = false := by
          cases hb : isPatternA1 (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩
          · rfl
          · exact absurd ((isPatternA1_step_last h i j).mp hb).1.symm hji
        simp [hf]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    simp_rw [hinner, Finset.sum_boole, card_cherryExtIdx]; push_cast; rfl

private lemma isPatternA2_step_lt {n : ℕ} (h : ForwardHistory n) (i j : Fin n) (e : Fin (n - 1)) :
    isPatternA2 (h.step (i, j)) ⟨e.val, by have := h.two_le; omega⟩ = true ↔
      isPatternA2 h e = true ∧
        h.extLineages i ≠ (e.val, .o0) ∧ h.extLineages i ≠ (e.val, .mid) ∧
        h.extLineages i ≠ (e.val, .o1) ∧ h.extLineages j ≠ (e.val, .o0) ∧
        h.extLineages j ≠ (e.val, .mid) ∧ h.extLineages j ≠ (e.val, .o1) := by
  have hn2 := h.two_le; have he_lt : e.val < n - 1 := e.isLt
  rw [isPatternA2_def, ForwardHistory.events_step_lt h i j ⟨e.val, by omega⟩ he_lt]
  cases ht : isTrident (h.step (i, j)) ⟨e.val, by omega⟩
  · refine ⟨by simp, fun ⟨ha2, hi0, him, hi1, hj0, hjm, hj1⟩ ↦ ?_⟩
    have ht_old : isTrident h e = true := by
      rw [isPatternA2_def] at ha2; cases hc : isTrident h e <;> simp [hc] at ha2; rfl
    rw [isTrident_step_lt h i j ⟨e.val, by omega⟩ he_lt, ht_old] at ht
    simp [hi0, him, hi1, hj0, hjm, hj1] at ht
  · rw [isTrident_step_lt h i j ⟨e.val, by omega⟩ he_lt, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨ht_old, hi0, him, hi1, hj0, hjm, hj1⟩ := ht
    cases hev : h.events e with
    | initBranch | branch _ => simp [isPatternA2_def, ht_old, hev]
    | retic p1 p2 =>
      rcases p1 with ⟨e1a, s1a⟩; rcases p2 with ⟨e1b, s1b⟩
      have hmem : (e1a, s1a) ∈ (h.events e).parents := by rw [hev, parents_retic]; simp
      have he1_lt : e1a < n - 1 := Nat.lt_trans (h.event_parent_lt e hmem) he_lt
      have he1_lt' : e1a < n := by omega
      have hev1 := ForwardHistory.events_step_lt h i j ⟨e1a, by omega⟩ he1_lt
      simp [isPatternA2_def, ht_old, hev, he1_lt, he1_lt', hev1, hi0, him, hi1, hj0, hjm, hj1]

private lemma isPatternA2_step_last {n : ℕ} (h : ForwardHistory n) (i j : Fin n) :
    isPatternA2 (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩ = true ↔
      i ≠ j ∧ extEventIdx h i = extEventIdx h j ∧ isCherry h (extEventIdx h i) = true := by
  have hn2 := h.two_le
  rw [isPatternA2_def, isTrident_step_last, ForwardHistory.events_step_last]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, true_and]
    have he1_lt : (h.extLineages i).1 < n - 1 := h.extLineages_fst_lt i
    have he1_lt' : (h.extLineages i).1 < n + 1 - 1 := by omega
    have hmki := mk_extLineages_eq_extEventIdx h i
    have hev1 := ForwardHistory.events_step_lt h i j ⟨(h.extLineages i).1, he1_lt'⟩ he1_lt
    simp only [he1_lt', ↓reduceDIte, hev1, Bool.and_eq_true, decide_eq_true_eq]
    rw [show (⟨(h.extLineages i).1, he1_lt⟩ : Fin (n - 1)) = extEventIdx h i from hmki]
    constructor
    · rintro ⟨heq, hb1⟩
      have hidx : extEventIdx h i = extEventIdx h j := Fin.ext (by simp [heq])
      have hne_s : (h.extLineages i).2 ≠ (h.extLineages j).2 := fun hc ↦
        hij (h.extLineages_injective (Prod.ext heq hc))
      have hvi := h.extLineages_validSlot i; rw [hmki] at hvi
      have hvj := h.extLineages_validSlot j; rw [mk_extLineages_eq_extEventIdx h j, ← hidx] at hvj
      have hj_fst : (h.extLineages j).1 = (extEventIdx h i).val := by rw [← extEventIdx_val, ← hidx]
      have hex_i : isExt h ((extEventIdx h i).val, (h.extLineages i).2) = true :=
        (isExt_eq_true_iff h _).mpr ⟨i, Prod.ext (extEventIdx_val h i).symm rfl⟩
      have hex_j : isExt h ((extEventIdx h i).val, (h.extLineages j).2) = true :=
        (isExt_eq_true_iff h _).mpr ⟨j, Prod.ext hj_fst rfl⟩
      rcases slot_mem_branch_of_isBranch hb1 hvi with hi_s | hi_s <;>
        rcases slot_mem_branch_of_isBranch hb1 hvj with hj_s | hj_s
      · exact absurd (hi_s.trans hj_s.symm) hne_s
      · exact ⟨hidx, (isCherry_eq_true_iff h _).mpr ⟨hb1, hi_s ▸ hex_i, hj_s ▸ hex_j⟩⟩
      · exact ⟨hidx, (isCherry_eq_true_iff h _).mpr ⟨hb1, hj_s ▸ hex_j, hi_s ▸ hex_i⟩⟩
      · exact absurd (hi_s.trans hj_s.symm) hne_s
    · rintro ⟨hidx, hch⟩
      exact ⟨by simpa [extEventIdx_val] using congrArg Fin.val hidx,
        ((isCherry_eq_true_iff h _).mp hch).1⟩

/-- Exact one-step sum of `countA2` over all `n^2` transitions from `h : ForwardHistory n`. -/
theorem sum_step_countA2_eq {n : ℕ} (h : ForwardHistory n) :
    (∑ p : Fin n × Fin n, (countA2 (h.step p) : ℝ)) =
      ((n : ℝ) - 3) ^ 2 * (countA2 h : ℝ) + 2 * (cherryCount h : ℝ) := by
  refine sum_step_count_deg_eq h isPatternA2 countA2 (fun hk ↦ countA2_def hk) ?_ ?_ ?_
  · intro e ha
    have ht : isTrident h e = true := by
      rw [isPatternA2_def] at ha; cases hc : isTrident h e <;> simp [hc] at ha; rfl
    obtain ⟨_, ho0, hmid, ho1⟩ := (isTrident_eq_true_iff h e).mp ht
    let i0 := extIndexOf h (e.val, .o0) ho0; let i1 := extIndexOf h (e.val, .mid) hmid
    let i2 := extIndexOf h (e.val, .o1) ho1
    refine ⟨i0, i1, i2,
      fun hc ↦ by have := congrArg h.extLineages hc; simp [i0, i1] at this,
      fun hc ↦ by have := congrArg h.extLineages hc; simp [i0, i2] at this,
      fun hc ↦ by have := congrArg h.extLineages hc; simp [i1, i2] at this,
      fun i j ↦ ?_⟩
    rw [isPatternA2_step_lt]
    exact ⟨fun ⟨_, h1, h2, h3, h4, h5, h6⟩ ↦
        ⟨fun hc ↦ h1 (hc ▸ extLineages_extIndexOf h _ ho0),
         fun hc ↦ h2 (hc ▸ extLineages_extIndexOf h _ hmid),
         fun hc ↦ h3 (hc ▸ extLineages_extIndexOf h _ ho1),
         fun hc ↦ h4 (hc ▸ extLineages_extIndexOf h _ ho0),
         fun hc ↦ h5 (hc ▸ extLineages_extIndexOf h _ hmid),
         fun hc ↦ h6 (hc ▸ extLineages_extIndexOf h _ ho1)⟩,
      fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦
        ⟨ha, fun hc ↦ h1 ((extIndexOf_eq_iff h _ ho0 i).mpr hc).symm,
         fun hc ↦ h2 ((extIndexOf_eq_iff h _ hmid i).mpr hc).symm,
         fun hc ↦ h3 ((extIndexOf_eq_iff h _ ho1 i).mpr hc).symm,
         fun hc ↦ h4 ((extIndexOf_eq_iff h _ ho0 j).mpr hc).symm,
         fun hc ↦ h5 ((extIndexOf_eq_iff h _ hmid j).mpr hc).symm,
         fun hc ↦ h6 ((extIndexOf_eq_iff h _ ho1 j).mpr hc).symm⟩⟩
  · intro e i j ha; cases hb : isPatternA2 (h.step (i, j)) ⟨e.val, by have := h.two_le; omega⟩
    · rfl
    · exact absurd ((isPatternA2_step_lt h i j e).mp hb).1 (by simp [ha])
  · rw [Fintype.sum_prod_type]
    have hinner (i : Fin n) : (∑ j : Fin n,
          if isPatternA2 (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩ then (1 : ℝ) else 0) =
        if isCherry h (extEventIdx h i) then 1 else 0 := by
      by_cases hc : isCherry h (extEventIdx h i) = true
      · simp only [hc, ↓reduceIte, Finset.sum_boole]
        have hfilt : Finset.univ.filter (fun j : Fin n ↦
              isPatternA2 (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩ = true) =
            (Finset.univ.filter (fun j : Fin n ↦ extEventIdx h j = extEventIdx h i)).erase i := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            isPatternA2_step_last, hc, and_true]; tauto
        rw [hfilt, Finset.card_erase_of_mem (by simp), card_fiber_cherry h hc]; norm_num
      · simp only [hc]
        exact Finset.sum_eq_zero fun j _ ↦ by
          have hf : isPatternA2 (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩ = false := by
            cases hb : isPatternA2 (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩
            · rfl
            · exact absurd ((isPatternA2_step_last h i j).mp hb).2.2 hc
          simp [hf]
    simp_rw [hinner, Finset.sum_boole, card_cherryExtIdx]; push_cast; rfl

private lemma mean_deg_succ_of_sum {cnt : ∀ {k : ℕ}, ForwardHistory k → ℕ}
    {m : ℕ → ℝ} (hm : ∀ {n : ℕ} (hn : 2 ≤ n), m n = ∫ h, (cnt h : ℝ) ∂(forwardMeasure ⟨n, hn⟩))
    (hsum : ∀ {n : ℕ} (h : ForwardHistory n), (∑ p : Fin n × Fin n, (cnt (h.step p) : ℝ)) =
      ((n : ℝ) - 3) ^ 2 * (cnt h : ℝ) + 2 * (cherryCount h : ℝ))
    {n : ℕ} (hn : 2 ≤ n) :
    m (n + 1) = (1 - 3 / (n : ℝ)) ^ 2 * m n +
      2 * cherryDescFactorialMoment n 1 / (n : ℝ) ^ 2 := by
  let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hm (by omega), hm hn, cherryDescFactorialMoment_of_two_le hn 1,
    integral_forwardMeasure_step hn]
  simp_rw [hsum, Nat.descFactorial_one]
  have hrew (h : ForwardHistory n) :
      (((n : ℝ) - 3) ^ 2 * (cnt h : ℝ) + 2 * (cherryCount h : ℝ)) / (n : ℝ) ^ 2 =
        (1 - 3 / (n : ℝ)) ^ 2 * (cnt h : ℝ) + (2 / (n : ℝ) ^ 2) * (cherryCount h : ℝ) := by
    field_simp [hn0]
  simp_rw [hrew]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul]; ring

/-- **Lemma 5**: exact mean recurrence for degenerate pattern `(a-i)`:
`E[X_{n+1}] = (1 - 3 / n)^2 E[X_n] + 2 E[C_n] / n^2`. -/
theorem meanA1_succ {n : ℕ} (hn : 2 ≤ n) :
    meanA1 (n + 1) = (1 - 3 / (n : ℝ)) ^ 2 * meanA1 n +
      2 * cherryDescFactorialMoment n 1 / (n : ℝ) ^ 2 :=
  mean_deg_succ_of_sum meanA1_of_two_le sum_step_countA1_eq hn

/-- Exact mean recurrence for degenerate pattern `(a-ii)`:
`E[X_{n+1}] = (1 - 3 / n)^2 E[X_n] + 2 E[C_n] / n^2`. -/
theorem meanA2_succ {n : ℕ} (hn : 2 ≤ n) :
    meanA2 (n + 1) = (1 - 3 / (n : ℝ)) ^ 2 * meanA2 n +
      2 * cherryDescFactorialMoment n 1 / (n : ℝ) ^ 2 :=
  mean_deg_succ_of_sum meanA2_of_two_le sum_step_countA2_eq hn

private lemma asymptoticSim_mean_deg_of_rec {f : ℕ → ℝ}
    (hrec : ∀ {n : ℕ}, 2 ≤ n → f (n + 1) = (1 - 3 / (n : ℝ)) ^ 2 * f n +
      2 * cherryDescFactorialMoment n 1 / (n : ℝ) ^ 2) :
    AsymptoticSim f (1 / 10) (fun n ↦ (n : ℝ) ^ (-1 : ℝ)) := by
  have hψ : AsymptoticSim (fun n ↦ 2 * cherryDescFactorialMoment n 1 / (n : ℝ) ^ 2)
      (1 / 2) (fun n ↦ (n : ℝ) ^ (-2 : ℝ)) := by
    have hch := asymptoticSim_cherryDescFactorialMoment 1; rw [pow_one] at hch
    have hinv : AsymptoticSim (fun n : ℕ ↦ 2 / (n : ℝ) ^ 2) 2
        (fun n ↦ (n : ℝ) ^ (-2 : ℝ)) := by
      rw [asymptoticSim_iff_tendsto_div ((eventually_ge_atTop 1).mono fun n hn ↦
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne')]
      refine tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ ?_
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg n),
        Real.rpow_natCast, div_inv_eq_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hn0)]
    have hmul := (hinv.mul hch).congr_eventually (f₂ := fun n ↦
        2 * cherryDescFactorialMoment n 1 / (n : ℝ) ^ 2) (Eventually.of_forall fun _ ↦ by ring)
    have hmul' := hmul.congr_eventually_right (Eventually.of_forall fun _ ↦ mul_one _)
    rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at hmul'; exact hmul'
  have htrans := asymptoticSim_of_recurrence (κ := 3) (α := -2) (c := 1 / 2) (by norm_num)
    (fun n hn ↦ by simpa using hrec (by omega)) hψ
  rw [show (1 / 2 : ℝ) / (2 * ((3 : ℕ) : ℝ) + (-2 : ℝ) + 1) = 1 / 10 by norm_num,
    show (-2 : ℝ) + 1 = -1 by norm_num] at htrans
  exact htrans

/-- First-order asymptotics of `meanA1`: `E[X_n] ~ 1 / (10 n)`. -/
theorem asymptoticSim_meanA1 : AsymptoticSim meanA1 (1 / 10) (fun n ↦ (n : ℝ) ^ (-1 : ℝ)) :=
  asymptoticSim_mean_deg_of_rec meanA1_succ
/-- First-order asymptotics of `meanA2`: `E[X_n] ~ 1 / (10 n)`. -/
theorem asymptoticSim_meanA2 : AsymptoticSim meanA2 (1 / 10) (fun n ↦ (n : ℝ) ^ (-1 : ℝ)) :=
  asymptoticSim_mean_deg_of_rec meanA2_succ

private lemma tendsto_zero_of_asymptoticSim_inv {f : ℕ → ℝ}
    (hf : AsymptoticSim f (1 / 10) (fun n ↦ (n : ℝ) ^ (-1 : ℝ))) :
    Tendsto f atTop (𝓝 0) := by
  have hdiv := (asymptoticSim_iff_tendsto_div ((eventually_ge_atTop 1).mono fun n hn ↦
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne')).mp hf
  have hmul := hdiv.mul ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at hmul
  exact hmul.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'

private lemma tendstoInDistribution_zero_forward :
    TendstoInDistribution (fun (n : NatGe2) (_ : ForwardHistory n.1) ↦ (0 : ℝ))
      atTop id forwardMeasure (Measure.dirac (0 : ℝ)) where
  forall_aemeasurable _ := measurable_const.aemeasurable
  aemeasurable_limit := measurable_id.aemeasurable
  tendsto := by
    have hconst (n : NatGe2) :
        (⟨(forwardMeasure n).map (fun _ : ForwardHistory n.1 ↦ (0 : ℝ)),
          (Measure.isProbabilityMeasure_map_iff measurable_const.aemeasurable).mpr
            inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(Measure.dirac (0 : ℝ)).map id,
          (Measure.isProbabilityMeasure_map_iff measurable_id.aemeasurable).mpr
            inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      change (forwardMeasure n).map (fun _ ↦ (0 : ℝ)) = (Measure.dirac (0 : ℝ)).map id
      rw [Measure.map_const, measure_univ, one_smul, Measure.map_id]
    simp_rw [hconst]; exact tendsto_const_nhds

/-- **Theorem 2(A) (`L¹` convergence)** for degenerate pattern `(a-i)`: `E[|X_n|] → 0`. -/
theorem tendsto_l1_a1_forward :
    Tendsto (fun n : NatGe2 ↦ ∫ h, |(countA1 h : ℝ)| ∂(forwardMeasure n)) atTop (𝓝 0) :=
  (tendsto_natGe2_atTop_iff.mpr (tendsto_zero_of_asymptoticSim_inv asymptoticSim_meanA1)).congr
    fun ⟨_, hv⟩ ↦ by simp only [meanA1_of_two_le hv, Nat.abs_cast]
/-- **Theorem 2(A) (`L¹` convergence)** for degenerate pattern `(a-ii)`: `E[|X_n|] → 0`. -/
theorem tendsto_l1_a2_forward :
    Tendsto (fun n : NatGe2 ↦ ∫ h, |(countA2 h : ℝ)| ∂(forwardMeasure n)) atTop (𝓝 0) :=
  (tendsto_natGe2_atTop_iff.mpr (tendsto_zero_of_asymptoticSim_inv asymptoticSim_meanA2)).congr
    fun ⟨_, hv⟩ ↦ by simp only [meanA2_of_two_le hv, Nat.abs_cast]
/-- **Theorem 2(A) (convergence in probability)** for degenerate pattern `(a-i)`. -/
theorem tendsto_prob_a1_forward {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : NatGe2 ↦ (forwardMeasure n).real
      {h : ForwardHistory n.1 | ε ≤ |(countA1 h : ℝ) - 0|}) atTop (𝓝 0) :=
  tendsto_measure_ge_of_tendsto_l1 (Eventually.of_forall fun _ ↦ Integrable.of_finite)
    (by simpa only [sub_zero] using tendsto_l1_a1_forward) hε
/-- **Theorem 2(A) (convergence in probability)** for degenerate pattern `(a-ii)`. -/
theorem tendsto_prob_a2_forward {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : NatGe2 ↦ (forwardMeasure n).real
      {h : ForwardHistory n.1 | ε ≤ |(countA2 h : ℝ) - 0|}) atTop (𝓝 0) :=
  tendsto_measure_ge_of_tendsto_l1 (Eventually.of_forall fun _ ↦ Integrable.of_finite)
    (by simpa only [sub_zero] using tendsto_l1_a2_forward) hε
/-- **Theorem 2(A) (convergence in distribution to `0`)** for degenerate pattern `(a-i)`. -/
theorem tendstoInDistribution_a1_forward :
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ (countA1 h : ℝ))
      atTop id forwardMeasure (Measure.dirac (0 : ℝ)) :=
  tendstoInDistribution_of_tendsto_integral_norm_sub_zero tendstoInDistribution_zero_forward
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (Eventually.of_forall fun _ ↦ Integrable.of_finite)
    (by simpa only [sub_zero, Real.norm_eq_abs] using tendsto_l1_a1_forward)
/-- **Theorem 2(A) (convergence in distribution to `0`)** for degenerate pattern `(a-ii)`. -/
theorem tendstoInDistribution_a2_forward :
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ (countA2 h : ℝ))
      atTop id forwardMeasure (Measure.dirac (0 : ℝ)) :=
  tendstoInDistribution_of_tendsto_integral_norm_sub_zero tendstoInDistribution_zero_forward
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (Eventually.of_forall fun _ ↦ Integrable.of_finite)
    (by simpa only [sub_zero, Real.norm_eq_abs] using tendsto_l1_a2_forward)

end Papers.arxiv_2204_07676
