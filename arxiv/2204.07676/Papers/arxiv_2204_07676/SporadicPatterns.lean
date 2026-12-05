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

import PaperLib.Probability.Distributions.PoissonFactorialLimit
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination

/-!
# Sporadic Height-2 Patterns `(b-ii)` and `(b-iii)`: Moment Recurrence and Poisson Limit Laws

This module formalizes Section 3 of Fuchs–Liu–Yu (`arXiv:2204.07676v1`) for the non-overlapping
sporadic height-`2` patterns `(b-ii)` and `(b-iii)` (`countB2` and `countB3`):
1. Exact two-type step-transition partition sum `sum_step_partition_family1` and falling-factorial
   algebraic reduction `sum_step_algebra_family1`.
2. Mixed falling-factorial/power moments `mixedB2Moment` and `mixedB3Moment` with exact one-step
   recurrences `rec_mixedB2Moment` and `rec_mixedB3Moment`.
3. Lexicographic moment pumping `asymptoticSim_mixedB2Moment` (`(1 / 28)^r (1 / 7)^s n^s`) and
   `asymptoticSim_mixedB3Moment` (`(1 / 56)^r (1 / 7)^s n^s`).
4. Poisson limit laws (Theorem 2(B)) for `countB2` (`Poisson(1 / 28)`) and `countB3`
   (`Poisson(1 / 56)`), both `ℕ`-valued (`tendstoInDistribution_b2_forward`,
   `tendstoInDistribution_b3_forward`) and `ℝ`-valued (`tendstoInDistribution_b2_forward_real`,
   `tendstoInDistribution_b3_forward_real`).

## Main declarations

* `Papers.arxiv_2204_07676.fam1Lam1`, `Papers.arxiv_2204_07676.fam1Lam2`.
* `Papers.arxiv_2204_07676.mixedB2Moment`, `Papers.arxiv_2204_07676.mixedB2Moment_def`,
  `Papers.arxiv_2204_07676.mixedB2Moment_of_two_le`,
  `Papers.arxiv_2204_07676.mixedB2Moment_zero_left`,
  `Papers.arxiv_2204_07676.rec_mixedB2Moment`,
  `Papers.arxiv_2204_07676.asymptoticSim_mixedB2Moment`.
* `Papers.arxiv_2204_07676.mixedB3Moment`, `Papers.arxiv_2204_07676.mixedB3Moment_def`,
  `Papers.arxiv_2204_07676.mixedB3Moment_of_two_le`,
  `Papers.arxiv_2204_07676.mixedB3Moment_zero_left`,
  `Papers.arxiv_2204_07676.rec_mixedB3Moment`,
  `Papers.arxiv_2204_07676.asymptoticSim_mixedB3Moment`.
* `Papers.arxiv_2204_07676.tendstoInDistribution_b2_forward`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_b2_forward_real`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_b3_forward`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_b3_forward_real`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`): Section 1
(, part `(B)`, cases `(b-ii)` and `(b-iii)`) and Section 3 Poisson Limit
Laws (, Theorem 2(B)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07676

open Asymptotics Filter Finset MeasureTheory PhylogeneticTree ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### 0. Structural, Cardinality, and Falling-Factorial Algebraic Helpers -/

private lemma outSlots_retic (p1 p2 : Lineage) :
    (EventRecord.retic p1 p2).outSlots = [.o0, .mid, .o1] := rfl
private lemma parents_initBranch : EventRecord.initBranch.parents = [] := rfl
private lemma parents_branch (p : Lineage) : (EventRecord.branch p).parents = [p] := rfl
private lemma parents_retic (p1 p2 : Lineage) :
    (EventRecord.retic p1 p2).parents = [p1, p2] := rfl

private lemma outSlots_of_isRetic {ev : EventRecord} (hr : ev.isRetic = true) :
    ev.outSlots = [.o0, .mid, .o1] := by
  cases ev with | initBranch | branch _ => simp at hr | retic _ _ => exact outSlots_retic _ _

private lemma mk_extLineages_eq_extEventIdx {n : ℕ} (h : ForwardHistory n) (i : Fin n) :
    (⟨(h.extLineages i).1, h.extLineages_fst_lt i⟩ : Fin (n - 1)) = extEventIdx h i :=
  Fin.ext (extEventIdx_val h i).symm

private lemma slot_mem_retic_of_isRetic {ev : EventRecord} (hr : ev.isRetic = true)
    {s : LineageSlot} (hv : ev.validSlot s = true) : s = .o0 ∨ s = .mid ∨ s = .o1 := by
  cases ev with
  | initBranch | branch _ => simp at hr
  | retic _ _ =>
    cases s with | b0 | b1 => exact False.elim (Bool.false_ne_true (Eq.trans rfl hv)) | _ => simp

private lemma slot_mem_branch_of_isBranch {ev : EventRecord} (hb : ev.isBranch = true)
    {s : LineageSlot} (hv : ev.validSlot s = true) : s = .b0 ∨ s = .b1 := by
  cases ev with
  | initBranch | branch _ =>
    cases s with | b0 | b1 => simp | _ => exact False.elim (Bool.false_ne_true (Eq.trans rfl hv))
  | retic _ _ => simp at hb

private lemma not_isExt_of_parent {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1))
    {l : Lineage} (hl : l ∈ (h.events e).parents) : isExt h l = false := by
  induction h with
  | init =>
    rw [show e = ⟨0, by omega⟩ from Fin.ext (by omega), ForwardHistory.events_init,
      parents_initBranch] at hl; simp at hl
  | @step k h p ih =>
    rcases p with ⟨i, j⟩; have hk := h.two_le
    by_cases he : e.val < k - 1
    · rw [ForwardHistory.events_step_lt h i j e he] at hl
      exact isExt_step_of_not_isExt h i j
        (Nat.lt_trans (h.event_parent_lt ⟨e.val, he⟩ hl) he) (ih ⟨e.val, he⟩ hl)
    · rw [show e = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp only; omega),
        ForwardHistory.events_step_last] at hl
      split_ifs at hl with hij
      · rw [parents_branch, List.mem_singleton] at hl; rw [hl, isExt_step_extLineages]; simp
      · rw [parents_retic, List.mem_cons, List.mem_singleton] at hl
        rcases hl with rfl | rfl <;> rw [isExt_step_extLineages] <;> simp

private lemma parent_unique_branch {n : ℕ} (h : ForwardHistory n) {e1 e2 : Fin (n - 1)}
    {l : Lineage} (h1 : h.events e1 = .branch l) (h2 : h.events e2 = .branch l) : e1 = e2 := by
  have hmem : l ∈ (h.events e1).parents := by rw [h1, parents_branch]; simp
  obtain ⟨_, _, huniq⟩ := h.lineage_unique_consumer
    ⟨l.1, Nat.lt_trans (h.event_parent_lt e1 hmem) e1.isLt⟩ l.2 (h.event_parent_validSlot e1 hmem)
  have hb1 : (h.events e1).isBranch = true := by rw [h1]; rfl
  have hb2 : (h.events e2).isBranch = true := by rw [h2]; rfl
  have hv := (huniq ⟨.branchNode e1, hb1⟩ h1).trans (huniq ⟨.branchNode e2, hb2⟩ h2).symm
  cases congrArg Subtype.val hv; rfl

private lemma integral_forwardMeasure_finset_sum {ι : Type*} (n : NatGe2) (s : Finset ι)
    (f : ι → ForwardHistory n.1 → ℝ) :
    ∫ h, (∑ i ∈ s, f i h) ∂(forwardMeasure n) = ∑ i ∈ s, ∫ h, f i h ∂(forwardMeasure n) := by
  simp only [integral_forwardMeasure_eq_sum]; rw [Finset.sum_comm, Finset.sum_div]

private lemma sum_eq_card_mul_of_eq {α : Type*} (s : Finset α) {f : α → ℝ} {c : ℝ}
    (hf : ∀ x ∈ s, f x = c) : (∑ x ∈ s, f x) = (s.card : ℝ) * c := by
  rw [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul]

private lemma card_erase1_cast {α : Type*} [DecidableEq α] {S : Finset α} {x : α} (hx : x ∈ S) :
    ((S.erase x).card : ℝ) = (S.card : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩), Nat.cast_one]

private lemma card_erase2_cast {α : Type*} [DecidableEq α] {S : Finset α} {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    (((S.erase x).erase y).card : ℝ) = (S.card : ℝ) - 2 := by
  have hym : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hne.symm, hy⟩
  have h2 : 2 ≤ S.card := by
    have hsub : {x, y} ⊆ S := by simp [Finset.insert_subset_iff, hx, hy]
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hym, Finset.card_erase_of_mem hx,
    Nat.cast_sub (by omega : 1 ≤ S.card - 1), Nat.cast_sub (by omega : 1 ≤ S.card)]
  push_cast; ring

private lemma card_erase_opt_pair {α : Type*} [DecidableEq α] (S : Finset α)
    (o1 o2 : Option α) :
    S.filter (fun e ↦ o1 ≠ some e ∧ o2 ≠ some e) =
      let S1 := match o1 with | none => S | some e1 => S.erase e1
      match o2 with | none => S1 | some e2 => S1.erase e2 := by
  rcases o1 with _ | e1 <;> rcases o2 with _ | e2 <;> ext e <;> simp [Finset.mem_erase] <;> tauto

private lemma card_filter_opt_mem {n k : ℕ} (S : Finset (Fin (n - 1)))
    (blk : Fin n → Option (Fin (n - 1))) (hmem : ∀ i e, blk i = some e → e ∈ S)
    (hfiber : ∀ e ∈ S, (Finset.univ.filter (fun i : Fin n ↦ blk i = some e)).card = k) :
    (Finset.univ.filter (fun i : Fin n ↦ blk i ≠ none)).card = k * S.card := by
  have hbi : Finset.univ.filter (fun i : Fin n ↦ blk i ≠ none) =
      S.biUnion (fun e ↦ Finset.univ.filter (fun i : Fin n ↦ blk i = some e)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Option.ne_none_iff_exists']
    exact ⟨fun ⟨e, he⟩ ↦ ⟨e, hmem i e he, he⟩, fun ⟨e, _, he⟩ ↦ ⟨e, he⟩⟩
  rw [hbi, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro _ _ _ _ hne; rw [Function.onFun, Finset.disjoint_left]
    exact fun _ h1 h2 ↦ hne (Option.some.inj
      ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))

private lemma mul_sub3_cast (c : ℕ) :
    (c : ℝ) * ((3 * c - 3 : ℕ) : ℝ) = 3 * (c : ℝ) * ((c : ℝ) - 1) := by
  rcases eq_or_ne c 0 with rfl | _
  · simp
  · rw [Nat.cast_sub (by omega : 3 ≤ 3 * c)]; push_cast; ring

private lemma sub_mul_sub_one_cast (n m : ℕ) (h : m ≤ n) :
    ((n : ℝ) - (m : ℝ)) * ((n - m - 1 : ℕ) : ℝ) =
      ((n : ℝ) - (m : ℝ)) * ((n : ℝ) - (m : ℝ) - 1) := by
  rcases eq_or_ne m n with rfl | _
  · simp
  · rw [Nat.cast_sub (by omega : 1 ≤ n - m), Nat.cast_sub h]; push_cast; ring

private lemma cast_succ_descFactorial (c r : ℕ) :
    ((c + 1).descFactorial r : ℝ) =
      (c.descFactorial r : ℝ) + (r : ℝ) * (c.descFactorial (r - 1) : ℝ) := by
  rcases r with _ | k; · simp
  by_cases hk : k ≤ c
  · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Nat.add_sub_cancel, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_sub hk]; push_cast; ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c < k + 1),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c + 1 < k + 1),
      Nat.add_sub_cancel, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c < k)]; simp

private lemma cast_mul_descFactorial (c r : ℕ) :
    (c : ℝ) * (c.descFactorial r : ℝ) =
      (c.descFactorial (r + 1) : ℝ) + (r : ℝ) * (c.descFactorial r : ℝ) := by
  by_cases hr : r ≤ c
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hr]; ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c < r),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c < r + 1)]; simp

private lemma cast_mul_pred_descFactorial (c r : ℕ) :
    (c : ℝ) * ((c - 1).descFactorial r : ℝ) = ((c : ℝ) - (r : ℝ)) * (c.descFactorial r : ℝ) := by
  rcases r with _ | k; · simp
  rcases c with _ | b
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 0 < k + 1)]; simp
  · have hsucc : ((b + 1 : ℕ) : ℝ) * (b.descFactorial (k + 1) : ℝ) =
        ((b + 1).descFactorial (k + 2) : ℝ) :=
      mod_cast (Nat.succ_descFactorial_succ b (k + 1)).symm
    have hmul := cast_mul_descFactorial (b + 1) (k + 1); rw [Nat.add_sub_cancel, hsucc]; linarith

private lemma cast_mul_sub_one_pred2_descFactorial (c r : ℕ) :
    (c : ℝ) * ((c : ℝ) - 1) * ((c - 2).descFactorial r : ℝ) =
      ((c : ℝ) - (r : ℝ)) * ((c : ℝ) - (r : ℝ) - 1) * (c.descFactorial r : ℝ) := by
  rcases r with _ | k; · simp
  rcases c with _ | _ | b
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 0 < k + 1)]; simp
  · rcases k with _ | j <;> simp
  · rw [show b + 1 + 1 = b + 2 by omega, Nat.add_sub_cancel]
    have h1 := cast_mul_pred_descFactorial (b + 1) (k + 1)
    have h2 := cast_mul_pred_descFactorial (b + 2) (k + 1)
    simp only [Nat.add_sub_cancel, show b + 2 - 1 = b + 1 by omega] at h1 h2
    have hlhs : ((b + 2 : ℕ) : ℝ) * (((b + 2 : ℕ) : ℝ) - 1) * (b.descFactorial (k + 1) : ℝ) =
        ((b + 2 : ℕ) : ℝ) * (((b + 1 : ℕ) : ℝ) * (b.descFactorial (k + 1) : ℝ)) := by
      push_cast; ring
    rw [hlhs, h1, mul_left_comm ((b + 2 : ℕ) : ℝ), h2]; push_cast; ring

private def quadShiftCoeff (δ A B C : ℝ) (s j : ℕ) : ℝ :=
  (s.choose j : ℝ) * δ ^ (s - j) * A +
    (if 1 ≤ j then (s.choose (j - 1) : ℝ) * δ ^ (s - (j - 1)) * B else 0) +
    (if 2 ≤ j then (s.choose (j - 2) : ℝ) * δ ^ (s - (j - 2)) * C else 0)

private lemma add_pow_mul_quad (T δ A B C : ℝ) (s : ℕ) :
    (T + δ) ^ s * (A + B * T + C * T ^ 2) =
      ∑ j ∈ Finset.range (s + 3), quadShiftCoeff δ A B C s j * T ^ j := by
  have hpow (k : ℕ) (hk : k ≤ 2) (c : ℝ) : (T + δ) ^ s * (c * T ^ k) =
      ∑ j ∈ Finset.range (s + 3),
        (if k ≤ j then (s.choose (j - k) : ℝ) * δ ^ (s - (j - k)) * c else 0) * T ^ j := by
    rw [show s + 3 = k + (s + 3 - k) by omega, Finset.sum_range_add]
    have hz : ∑ j ∈ Finset.range k,
        (if k ≤ j then (s.choose (j - k) : ℝ) * δ ^ (s - (j - k)) * c else 0) * T ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [show ¬(k ≤ j) from by have := Finset.mem_range.mp hj; omega]
    rw [hz, zero_add, show s + 3 - k = (s + 1) + (2 - k) by omega, Finset.sum_range_add]
    have hz2 : ∑ j ∈ Finset.range (2 - k),
        (if k ≤ k + (s + 1 + j) then (s.choose ((k + (s + 1 + j)) - k) : ℝ) *
          δ ^ (s - ((k + (s + 1 + j)) - k)) * c else 0) * T ^ (k + (s + 1 + j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [Nat.choose_eq_zero_of_lt (by omega : s < s + 1 + j)]
    rw [hz2, add_zero, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, pow_add]; ring
  rw [show (T + δ) ^ s * (A + B * T + C * T ^ 2) = (T + δ) ^ s * (A * T ^ 0) +
      (T + δ) ^ s * (B * T ^ 1) + (T + δ) ^ s * (C * T ^ 2) by ring,
    hpow 0 (by omega) A, hpow 1 (by omega) B, hpow 2 (by omega) C,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [quadShiftCoeff, Nat.zero_le, ↓reduceIte, Nat.sub_zero]; split_ifs <;> ring

private def triQuadCoeff (am bm cm a0 b0 c0 ap bp cp : ℝ) (s j : ℕ) : ℝ :=
  quadShiftCoeff (-1) am bm cm s j + quadShiftCoeff 0 a0 b0 c0 s j +
    quadShiftCoeff 1 ap bp cp s j

private lemma triQuad_expand {am bm cm a0 b0 c0 ap bp cp K T : ℝ} {s : ℕ}
    (hc2 : cm + c0 + cp = 0) (hc1 : bm - (s : ℝ) * cm + b0 + bp + (s : ℝ) * cp = 0)
    (hc0 : am - (s : ℝ) * bm + (s.choose 2 : ℝ) * cm + a0 + ap + (s : ℝ) * bp +
      (s.choose 2 : ℝ) * cp = K) :
    (T - 1) ^ s * (am + bm * T + cm * T ^ 2) + T ^ s * (a0 + b0 * T + c0 * T ^ 2) +
        (T + 1) ^ s * (ap + bp * T + cp * T ^ 2) =
      K * T ^ s + ∑ j ∈ Finset.range s, triQuadCoeff am bm cm a0 b0 c0 ap bp cp s j * T ^ j := by
  rw [show T - 1 = T + (-1) by ring, show T ^ s * (a0 + b0 * T + c0 * T ^ 2) =
    (T + 0) ^ s * (a0 + b0 * T + c0 * T ^ 2) by simp, add_pow_mul_quad T (-1),
    add_pow_mul_quad T 0, add_pow_mul_quad T 1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hcongr : (∑ j ∈ Finset.range (s + 3),
        (quadShiftCoeff (-1) am bm cm s j * T ^ j + quadShiftCoeff 0 a0 b0 c0 s j * T ^ j +
          quadShiftCoeff 1 ap bp cp s j * T ^ j)) =
      ∑ j ∈ Finset.range (s + 3), triQuadCoeff am bm cm a0 b0 c0 ap bp cp s j * T ^ j :=
    Finset.sum_congr rfl fun _ _ ↦ by dsimp only [triQuadCoeff]; ring
  rw [hcongr, show s + 3 = s + 2 + 1 by omega, Finset.sum_range_succ,
    show s + 2 = s + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
  have ht2 : triQuadCoeff am bm cm a0 b0 c0 ap bp cp s (s + 2) = 0 := by
    dsimp only [triQuadCoeff, quadShiftCoeff]
    simp only [Nat.choose_eq_zero_of_lt (by omega : s < s + 2),
      Nat.choose_eq_zero_of_lt (by omega : s < s + 2 - 1), show 1 ≤ s + 2 by omega,
      show 2 ≤ s + 2 by omega, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_self, Nat.sub_self,
      pow_zero]; linear_combination hc2
  have ht1 : triQuadCoeff am bm cm a0 b0 c0 ap bp cp s (s + 1) = 0 := by
    rcases s with _ | k <;> dsimp only [triQuadCoeff, quadShiftCoeff]
    · simp at hc1 ⊢; linear_combination hc1
    · have hch : ((k + 1).choose k : ℝ) = ((k + 1 : ℕ) : ℝ) := by rw [Nat.choose_succ_self_right]
      simp only [Nat.choose_eq_zero_of_lt (by omega : k + 1 < k + 2), show 1 ≤ k + 2 by omega,
        show 2 ≤ k + 2 by omega, ↓reduceIte, show k + 1 + 1 - 1 = k + 1 by omega,
        show k + 1 + 1 - 2 = k by omega, Nat.choose_self, Nat.sub_self, pow_zero,
        show k + 1 - k = 1 by omega, pow_one, hch]; linear_combination hc1
  have ht0 : triQuadCoeff am bm cm a0 b0 c0 ap bp cp s s = K := by
    rcases s with _ | _ | k <;> dsimp only [triQuadCoeff, quadShiftCoeff]
    · simp at hc0 ⊢; linear_combination hc0
    · simp only [show 1 ≤ 1 by omega, show ¬(2 ≤ 1) by omega, ↓reduceIte, Nat.choose_self,
        Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one]
      simp only [show (1 : ℕ).choose 2 = 0 by decide, Nat.cast_zero, zero_mul, add_zero] at hc0
      linear_combination hc0
    · have hch1 : ((k + 2).choose (k + 1) : ℝ) = ((k + 2 : ℕ) : ℝ) := by
        rw [Nat.choose_succ_self_right]
      have hch2 : ((k + 2).choose k : ℝ) = ((k + 2).choose 2 : ℝ) :=
        mod_cast Nat.choose_symm (by omega : 2 ≤ k + 2)
      simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ↓reduceIte, Nat.choose_self,
        Nat.sub_self, pow_zero, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
        show k + 2 - (k + 1) = 1 by omega, show k + 2 - k = 2 by omega, pow_one, hch1, hch2]
      linear_combination hc0
  rw [ht2, ht1, ht0]; ring

/-! ### 1. Mixed-Moment Partition Sum and Algebraic Reduction (Family 1) -/

/-- Coefficients `λ_{j, 1}` in the lower-order sum of the Family 1 (`(b-ii)`, `(b-iii)`)
mixed-moment recurrence. -/
def fam1Lam1 (r s j : ℕ) : ℝ :=
  triQuadCoeff 0 0 0 1 6 0 (-(8 * (r : ℝ) + 1)) (-6) 0 s j
/-- Coefficients `λ_{j, 2}` in the lower-order sum of the Family 1 (`(b-ii)`, `(b-iii)`)
mixed-moment recurrence. -/
def fam1Lam2 (r s j : ℕ) : ℝ :=
  triQuadCoeff 0 (-6) 9 (-4 * (r : ℝ)) (3 - 24 * (r : ℝ)) (-18)
    (16 * (r : ℝ) ^ 2 + 4 * (r : ℝ)) (24 * (r : ℝ) + 3) 9 s j

private def optPairDrop {n : ℕ} (o1 o2 : Option (Fin (n - 1))) : ℝ :=
  match o1, o2 with
  | none, none => 0
  | some _, none | none, some _ => 1
  | some e1, some e2 => if e1 = e2 then 1 else 2

private lemma card_erase_opt_pair_cast {n : ℕ} (S : Finset (Fin (n - 1)))
    {o1 o2 : Option (Fin (n - 1))}
    (h1 : ∀ e, o1 = some e → e ∈ S) (h2 : ∀ e, o2 = some e → e ∈ S) :
    ((S.filter (fun e ↦ o1 ≠ some e ∧ o2 ≠ some e)).card : ℝ) =
      (S.card : ℝ) - optPairDrop o1 o2 := by
  rw [card_erase_opt_pair]
  rcases o1 with _ | e1 <;> rcases o2 with _ | e2 <;> dsimp only [optPairDrop]
  · simp
  · rw [card_erase1_cast (h2 e2 rfl)]
  · rw [card_erase1_cast (h1 e1 rfl)]
  · by_cases heq : e1 = e2
    · subst heq; simp only [↓reduceIte, Finset.erase_idem, card_erase1_cast (h1 e1 rfl)]
    · simp only [heq, ↓reduceIte, card_erase2_cast (h1 e1 rfl) (h2 e2 rfl) heq]

@[simp] private lemma optPairDrop_none_none {n : ℕ} :
    optPairDrop (none : Option (Fin (n - 1))) none = 0 := rfl
@[simp] private lemma optPairDrop_some_none {n : ℕ} (e : Fin (n - 1)) :
    optPairDrop (some e) none = 1 := rfl
@[simp] private lemma optPairDrop_none_some {n : ℕ} (e : Fin (n - 1)) :
    optPairDrop none (some e) = 1 := rfl
@[simp] private lemma optPairDrop_some_some_self {n : ℕ} (e : Fin (n - 1)) :
    optPairDrop (some e) (some e) = 1 := by simp [optPairDrop]
private lemma optPairDrop_some_some_ne {n : ℕ} {e1 e2 : Fin (n - 1)} (h : e1 ≠ e2) :
    optPairDrop (some e1) (some e2) = 2 := by simp [optPairDrop, h]

private lemma g_descFac_eval_helpers (a_nat r s : ℕ) (g : ℝ → ℝ → ℝ)
    (hg : ∀ x t : ℝ, x = (a_nat : ℝ) ∨ x = (a_nat : ℝ) - 1 ∨ x = (a_nat : ℝ) - 2 ∨
      x = (a_nat : ℝ) + 1 →
      g x t = (if x = (a_nat : ℝ) then (a_nat.descFactorial r : ℝ) else
        if x = (a_nat : ℝ) - 1 then ((a_nat - 1).descFactorial r : ℝ) else
        if x = (a_nat : ℝ) - 2 then ((a_nat - 2).descFactorial r : ℝ) else
        ((a_nat + 1).descFactorial r : ℝ)) * t ^ s) :
    (∀ t : ℝ, g (a_nat : ℝ) t = (a_nat.descFactorial r : ℝ) * t ^ s) ∧
    (∀ t : ℝ, (a_nat : ℝ) * g ((a_nat : ℝ) - 1) t =
      ((a_nat : ℝ) - (r : ℝ)) * (a_nat.descFactorial r : ℝ) * t ^ s) ∧
    (∀ t : ℝ, (a_nat : ℝ) * ((a_nat : ℝ) - 1) * g ((a_nat : ℝ) - 2) t =
      ((a_nat : ℝ) - (r : ℝ)) * ((a_nat : ℝ) - (r : ℝ) - 1) *
        (a_nat.descFactorial r : ℝ) * t ^ s) ∧
    (∀ t : ℝ, g ((a_nat : ℝ) + 1) t =
      ((a_nat.descFactorial r : ℝ) + (r : ℝ) * (a_nat.descFactorial (r - 1) : ℝ)) * t ^ s) := by
  refine ⟨fun t ↦ by rw [hg _ t (.inl rfl)]; simp, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hg _ t (.inr (.inl rfl))]
    rcases eq_or_ne a_nat 0 with rfl | h0
    · rcases r with _ | k <;> simp
    · simp only [eq_false (by linarith : ¬((a_nat : ℝ) - 1 = (a_nat : ℝ))), ↓reduceIte]
      linear_combination (t ^ s) * cast_mul_pred_descFactorial a_nat r
  · rw [hg _ t (.inr (.inr (.inl rfl)))]
    rcases a_nat with _ | _ | k
    · rcases r with _ | j <;> simp
    · rcases r with _ | _ | j <;> simp
    · simp only [eq_false (by linarith : ¬(((k + 1 + 1 : ℕ) : ℝ) - 2 = ((k + 1 + 1 : ℕ) : ℝ))),
        eq_false (by linarith : ¬(((k + 1 + 1 : ℕ) : ℝ) - 2 = ((k + 1 + 1 : ℕ) : ℝ) - 1)),
        ↓reduceIte]
      have h := cast_mul_sub_one_pred2_descFactorial (k + 2) r
      rw [show k + 1 + 1 = k + 2 by omega] at *; push_cast at h ⊢; linear_combination (t ^ s) * h
  · rw [hg _ t (.inr (.inr (.inr rfl)))]
    simp only [eq_false (by linarith : ¬((a_nat : ℝ) + 1 = (a_nat : ℝ))),
      eq_false (by linarith : ¬((a_nat : ℝ) + 1 = (a_nat : ℝ) - 1)),
      eq_false (by linarith : ¬((a_nat : ℝ) + 1 = (a_nat : ℝ) - 2)),
      ↓reduceIte, cast_succ_descFactorial]

private lemma ne_of_opt_eq_none {α β : Type*} {f : α → Option β} {i j : α} {b : β}
    (h1 : f i = some b) (h2 : f j = none) : i ≠ j := fun hc ↦ by cases hc; cases h1.symm.trans h2

private lemma sum_step_partition_family1 {n c₂ : ℕ}
    (S_A S_B : Finset (Fin (n - 1))) (blkA blkB : Fin n → Option (Fin (n - 1)))
    (isCr : Fin n → Bool)
    (hA_mem : ∀ i e, blkA i = some e → e ∈ S_A)
    (hB_mem : ∀ i b, blkB i = some b → b ∈ S_B)
    (hdisj_AB : ∀ i, blkA i = none ∨ blkB i = none)
    (hfiberA : ∀ e ∈ S_A, (Finset.univ.filter (fun i ↦ blkA i = some e)).card = 4)
    (hfiberB : ∀ b ∈ S_B, (Finset.univ.filter (fun i ↦ blkB i = some b)).card = 3)
    (hcr_sub : ∀ i, isCr i = true → ∃ b ∈ S_B, blkB i = some b)
    (hcr_card : ∀ b ∈ S_B,
      (Finset.univ.filter (fun i ↦ blkB i = some b ∧ isCr i = true)).card = c₂)
    (g : ℝ → ℝ → ℝ) :
    let a : ℝ := S_A.card; let b : ℝ := S_B.card; let u : ℝ := (n : ℝ) - 4 * a - 3 * b
    (∑ p : Fin n × Fin n,
      g (((S_A.filter (fun e ↦ blkA p.1 ≠ some e ∧ blkA p.2 ≠ some e)).card : ℝ) +
            if p.1 = p.2 ∧ isCr p.1 then 1 else 0)
        (((S_B.filter (fun e ↦ blkB p.1 ≠ some e ∧ blkB p.2 ≠ some e)).card : ℝ) +
            if p.1 = p.2 then 0 else 1)) =
      16 * a * (a - 1) * g (a - 2) (b + 1) + (4 * a + 24 * a * b) * g (a - 1) b +
      (12 * a + 8 * a * u) * g (a - 1) (b + 1) +
      (3 * b + 9 * b * (b - 1) - (c₂ : ℝ) * b) * g a (b - 1) +
      (6 * b + 6 * b * u + u) * g a b + u * (u - 1) * g a (b + 1) +
      (c₂ : ℝ) * b * g (a + 1) (b - 1) := by
  intro a b u
  let lhsT (i j : Fin n) : ℝ :=
    g (((S_A.filter (fun e ↦ blkA i ≠ some e ∧ blkA j ≠ some e)).card : ℝ) +
          if i = j ∧ isCr i then 1 else 0)
      (((S_B.filter (fun e ↦ blkB i ≠ some e ∧ blkB j ≠ some e)).card : ℝ) +
          if i = j then 0 else 1)
  let base (i j : Fin n) : ℝ :=
    g (a - optPairDrop (blkA i) (blkA j))
      (b - optPairDrop (blkB i) (blkB j) + if i = j then 0 else 1)
  have hbase_eq (i j : Fin n) : base i j =
      g ((S_A.filter (fun e ↦ blkA i ≠ some e ∧ blkA j ≠ some e)).card : ℝ)
        (((S_B.filter (fun e ↦ blkB i ≠ some e ∧ blkB j ≠ some e)).card : ℝ) +
            if i = j then 0 else 1) := by
    dsimp only [base, a, b]
    rw [card_erase_opt_pair_cast S_A (hA_mem i) (hA_mem j),
      card_erase_opt_pair_cast S_B (hB_mem i) (hB_mem j)]
  let A_idx := Finset.univ.filter (fun i : Fin n ↦ blkA i ≠ none)
  let B_idx := Finset.univ.filter (fun i : Fin n ↦ blkB i ≠ none)
  let C_idx := Finset.univ.filter (fun i : Fin n ↦ blkA i = none ∧ blkB i = none)
  have hA_card : A_idx.card = 4 * S_A.card := card_filter_opt_mem S_A blkA hA_mem hfiberA
  have hB_card : B_idx.card = 3 * S_B.card := card_filter_opt_mem S_B blkB hB_mem hfiberB
  have hAB : Disjoint A_idx B_idx := Finset.disjoint_left.mpr fun i h1 h2 ↦
    (hdisj_AB i).elim (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hAC : Disjoint A_idx C_idx := Finset.disjoint_left.mpr fun i h1 h2 ↦
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
  have hBC : Disjoint B_idx C_idx := Finset.disjoint_left.mpr fun i h1 h2 ↦
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.2
  have huniv : (Finset.univ : Finset (Fin n)) = A_idx ∪ B_idx ∪ C_idx := by
    ext i; simp only [A_idx, B_idx, C_idx, Finset.mem_univ, Finset.mem_union,
      Finset.mem_filter, true_and, true_iff]; tauto
  have hcard_sum : A_idx.card + B_idx.card + C_idx.card = n := by
    have h := congrArg Finset.card huniv
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩), Finset.card_union_of_disjoint hAB] at h
    exact h.symm
  have h43 : 4 * S_A.card + 3 * S_B.card ≤ n := by omega
  have hC_card : C_idx.card = n - 4 * S_A.card - 3 * S_B.card := by omega
  have hsplit (f : Fin n → ℝ) : (∑ j : Fin n, f j) =
      (∑ j ∈ A_idx, f j) + (∑ j ∈ B_idx, f j) + (∑ j ∈ C_idx, f j) := by
    conv_lhs => rw [huniv]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩), Finset.sum_union hAB]
  have hcr_diff : (∑ i : Fin n, ∑ j : Fin n, (lhsT i j - base i j)) =
      (c₂ : ℝ) * b * (g (a + 1) (b - 1) - g a (b - 1)) := by
    have hdiag : (∑ i : Fin n, ∑ j : Fin n, (lhsT i j - base i j)) =
        ∑ i : Fin n, if isCr i then g (a + 1) (b - 1) - g a (b - 1) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i
        (fun j _ hji ↦ by dsimp only [lhsT]; rw [hbase_eq i j]; simp [hji.symm])
        (fun hnot ↦ absurd (Finset.mem_univ i) hnot) |>.trans ?_
      rw [hbase_eq i i]; dsimp only [lhsT]; cases hc : isCr i
      · simp
      · obtain ⟨bs, _, hbi⟩ := hcr_sub i hc
        have hiA : blkA i = none := (hdisj_AB i).resolve_right (by simp [hbi])
        rw [card_erase_opt_pair_cast S_A (hA_mem i) (hA_mem i),
          card_erase_opt_pair_cast S_B (hB_mem i) (hB_mem i), hiA, hbi]; simp [a, b]
    have hbi : Finset.univ.filter (fun i : Fin n ↦ isCr i = true) = S_B.biUnion fun bs ↦
        Finset.univ.filter (fun i : Fin n ↦ blkB i = some bs ∧ isCr i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun hc ↦ let ⟨bs, hbs, hb⟩ := hcr_sub i hc; ⟨bs, hbs, hb, hc⟩, fun ⟨_, _, _, hc⟩ ↦ hc⟩
    rw [hdiag, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hbi, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl hcr_card, Finset.sum_const, smul_eq_mul, mul_comm, Nat.cast_mul]
      ring
    · intro b₁ _ b₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      exact fun _ h1 h2 ↦ hne (Option.some.inj
        ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))
  have hbase_A (i : Fin n) (hi : i ∈ A_idx) : (∑ j : Fin n, base i j) =
      g (a - 1) b + 3 * g (a - 1) (b + 1) + ((4 * S_A.card - 4 : ℕ) : ℝ) * g (a - 2) (b + 1) +
      ((3 * S_B.card : ℕ) : ℝ) * g (a - 1) b +
      ((n - 4 * S_A.card - 3 * S_B.card : ℕ) : ℝ) * g (a - 1) (b + 1) := by
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hi).2
    have hiB : blkB i = none := (hdisj_AB i).resolve_left (by simp [he])
    let FA := Finset.univ.filter (fun j : Fin n ↦ blkA j = some e)
    have hFA_sub : FA ⊆ A_idx := fun j hj ↦ by simp [A_idx, (Finset.mem_filter.mp hj).2]
    have hiFA : i ∈ FA := by simp [FA, he]
    rw [hsplit, ← Finset.union_sdiff_of_subset hFA_sub, Finset.sum_union Finset.disjoint_sdiff,
      ← Finset.add_sum_erase FA _ hiFA, show base i i = g (a - 1) b by simp [base, he, hiB],
      sum_eq_card_mul_of_eq (FA.erase i) (c := g (a - 1) (b + 1)) (fun j hj ↦ by
        obtain ⟨hne, hjF⟩ := Finset.mem_erase.mp hj
        have hjB := (hdisj_AB j).resolve_left (by simp [(Finset.mem_filter.mp hjF).2])
        simp [base, he, (Finset.mem_filter.mp hjF).2, hiB, hjB, hne.symm]),
      sum_eq_card_mul_of_eq (A_idx \ FA) (c := g (a - 2) (b + 1)) (fun j hj ↦ by
        obtain ⟨hjA, hjF⟩ := Finset.mem_sdiff.mp hj
        obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hjA).2
        have hne_e : e ≠ e' := fun hc ↦ hjF (by simp [FA, he', hc])
        have hne_ij : i ≠ j := fun hc ↦ hne_e (Option.some.inj (he.symm.trans (hc ▸ he')))
        have hjB := (hdisj_AB j).resolve_left (by simp [he'])
        simp [base, he, he', hiB, hjB, hne_ij, optPairDrop_some_some_ne hne_e]),
      sum_eq_card_mul_of_eq B_idx (c := g (a - 1) b) (fun j hj ↦ by
        obtain ⟨_, hb⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hj).2
        have hjA := (hdisj_AB j).resolve_right (by simp [hb])
        simp [base, he, hjA, hiB, hb, ne_of_opt_eq_none he hjA]),
      sum_eq_card_mul_of_eq C_idx (c := g (a - 1) (b + 1)) (fun j hj ↦ by
        obtain ⟨hjA, hjB⟩ := (Finset.mem_filter.mp hj).2
        simp [base, he, hjA, hiB, hjB, ne_of_opt_eq_none he hjA]),
      Finset.card_erase_of_mem hiFA, Finset.card_sdiff_of_subset hFA_sub, hA_card,
      hfiberA e (hA_mem i e he), hB_card, hC_card]
    norm_num
  have hbase_B (i : Fin n) (hi : i ∈ B_idx) : (∑ j : Fin n, base i j) =
      g a (b - 1) + 2 * g a b + ((3 * S_B.card - 3 : ℕ) : ℝ) * g a (b - 1) +
      ((4 * S_A.card : ℕ) : ℝ) * g (a - 1) b +
      ((n - 4 * S_A.card - 3 * S_B.card : ℕ) : ℝ) * g a b := by
    obtain ⟨bs, hbs⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hi).2
    have hiA : blkA i = none := (hdisj_AB i).resolve_right (by simp [hbs])
    let FB := Finset.univ.filter (fun j : Fin n ↦ blkB j = some bs)
    have hFB_sub : FB ⊆ B_idx := fun j hj ↦ by simp [B_idx, (Finset.mem_filter.mp hj).2]
    have hiFB : i ∈ FB := by simp [FB, hbs]
    rw [hsplit, ← Finset.union_sdiff_of_subset hFB_sub, Finset.sum_union Finset.disjoint_sdiff,
      ← Finset.add_sum_erase FB _ hiFB, show base i i = g a (b - 1) by simp [base, hiA, hbs],
      sum_eq_card_mul_of_eq (FB.erase i) (c := g a b) (fun j hj ↦ by
        obtain ⟨hne, hjF⟩ := Finset.mem_erase.mp hj
        have hjA := (hdisj_AB j).resolve_right (by simp [(Finset.mem_filter.mp hjF).2])
        simp [base, hiA, hjA, hbs, (Finset.mem_filter.mp hjF).2, hne.symm]),
      sum_eq_card_mul_of_eq (B_idx \ FB) (c := g a (b - 1)) (fun j hj ↦ by
        obtain ⟨hjB, hjF⟩ := Finset.mem_sdiff.mp hj
        obtain ⟨bs', hbs'⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hjB).2
        have hne_b : bs ≠ bs' := fun hc ↦ hjF (by simp [FB, hbs', hc])
        have hne_ij : i ≠ j := fun hc ↦ hne_b (Option.some.inj (hbs.symm.trans (hc ▸ hbs')))
        have hjA := (hdisj_AB j).resolve_right (by simp [hbs'])
        simp only [base, hiA, hjA, hbs, hbs', hne_ij, ↓reduceIte, optPairDrop_none_none,
          optPairDrop_some_some_ne hne_b, sub_zero]; rw [show b - 2 + 1 = b - 1 by ring]),
      sum_eq_card_mul_of_eq A_idx (c := g (a - 1) b) (fun j hj ↦ by
        obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hj).2
        have hjB := (hdisj_AB j).resolve_left (by simp [he])
        simp [base, hiA, he, hbs, hjB, ne_of_opt_eq_none hbs hjB]),
      sum_eq_card_mul_of_eq C_idx (c := g a b) (fun j hj ↦ by
        obtain ⟨hjA, hjB⟩ := (Finset.mem_filter.mp hj).2
        simp [base, hiA, hjA, hbs, hjB, ne_of_opt_eq_none hbs hjB]),
      Finset.card_erase_of_mem hiFB, Finset.card_sdiff_of_subset hFB_sub, hB_card,
      hfiberB bs (hB_mem i bs hbs), hA_card, hC_card]
    norm_num; ring
  have hbase_C (i : Fin n) (hi : i ∈ C_idx) : (∑ j : Fin n, base i j) =
      g a b + ((4 * S_A.card : ℕ) : ℝ) * g (a - 1) (b + 1) + ((3 * S_B.card : ℕ) : ℝ) * g a b +
      ((n - 4 * S_A.card - 3 * S_B.card - 1 : ℕ) : ℝ) * g a (b + 1) := by
    obtain ⟨hiA, hiB⟩ := (Finset.mem_filter.mp hi).2
    rw [hsplit, ← Finset.add_sum_erase C_idx _ hi, show base i i = g a b by simp [base, hiA, hiB],
      sum_eq_card_mul_of_eq A_idx (c := g (a - 1) (b + 1)) (fun j hj ↦ by
        obtain ⟨_, he⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hj).2
        have hjB := (hdisj_AB j).resolve_left (by simp [he])
        simp [base, hiA, he, hiB, hjB, (ne_of_opt_eq_none he hiA).symm]),
      sum_eq_card_mul_of_eq B_idx (c := g a b) (fun j hj ↦ by
        obtain ⟨_, hbs⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hj).2
        have hjA := (hdisj_AB j).resolve_right (by simp [hbs])
        simp [base, hiA, hjA, hiB, hbs, (ne_of_opt_eq_none hbs hiB).symm]),
      sum_eq_card_mul_of_eq (C_idx.erase i) (c := g a (b + 1)) (fun j hj ↦ by
        obtain ⟨hne, hjC⟩ := Finset.mem_erase.mp hj
        obtain ⟨hjA, hjB⟩ := (Finset.mem_filter.mp hjC).2
        simp [base, hiA, hjA, hiB, hjB, hne.symm]),
      Finset.card_erase_of_mem hi, hA_card, hB_card, hC_card]; ring
  change (∑ p : Fin n × Fin n, lhsT p.1 p.2) = _
  rw [Fintype.sum_prod_type]
  have hdiff_split : (∑ i : Fin n, ∑ j : Fin n, lhsT i j) =
      (∑ i : Fin n, ∑ j : Fin n, base i j) + ∑ i : Fin n, ∑ j : Fin n, (lhsT i j - base i j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_add_distrib]; simp
  rw [hdiff_split, hcr_diff]
  conv_lhs =>
    arg 1; rw [hsplit, sum_eq_card_mul_of_eq A_idx hbase_A,
      sum_eq_card_mul_of_eq B_idx hbase_B, sum_eq_card_mul_of_eq C_idx hbase_C,
      hA_card, hB_card, hC_card]
  have hcu : ((n - 4 * S_A.card - 3 * S_B.card : ℕ) : ℝ) = u := by
    dsimp only [u, a, b]; rw [Nat.sub_sub, Nat.cast_sub h43]; push_cast; ring
  have hcA : (4 * a) * ((4 * S_A.card - 4 : ℕ) : ℝ) = 16 * a * (a - 1) := by
    rcases eq_or_ne S_A.card 0 with h0 | h0; · simp [a, h0]
    · dsimp only [a]; rw [Nat.cast_sub (by omega : 4 ≤ 4 * S_A.card)]; push_cast; ring
  have hcB : (3 * b) * ((3 * S_B.card - 3 : ℕ) : ℝ) = 9 * b * (b - 1) := by
    dsimp only [b]; linear_combination 3 * mul_sub3_cast S_B.card
  have hcU : u * ((n - 4 * S_A.card - 3 * S_B.card - 1 : ℕ) : ℝ) = u * (u - 1) := by
    have h := sub_mul_sub_one_cast n (4 * S_A.card + 3 * S_B.card) h43
    dsimp only [u, a, b] at h ⊢
    rw [show n - 4 * S_A.card - 3 * S_B.card - 1 = n - (4 * S_A.card + 3 * S_B.card) - 1 by omega]
    push_cast at h ⊢; linarith
  rw [hcu]; dsimp only [a, b]; push_cast
  linear_combination g (a - 2) (b + 1) * hcA + g a (b - 1) * hcB + g a (b + 1) * hcU

private lemma sum_step_algebra_family1 {n c₂ r s : ℕ} (a_nat b_nat : ℕ) (g : ℝ → ℝ → ℝ)
    (hg : ∀ x t : ℝ, x = (a_nat : ℝ) ∨ x = (a_nat : ℝ) - 1 ∨ x = (a_nat : ℝ) - 2 ∨
      x = (a_nat : ℝ) + 1 →
      g x t = (if x = (a_nat : ℝ) then (a_nat.descFactorial r : ℝ) else
        if x = (a_nat : ℝ) - 1 then ((a_nat - 1).descFactorial r : ℝ) else
        if x = (a_nat : ℝ) - 2 then ((a_nat - 2).descFactorial r : ℝ) else
        ((a_nat + 1).descFactorial r : ℝ)) * t ^ s) :
    let a : ℝ := a_nat; let b : ℝ := b_nat; let u : ℝ := (n : ℝ) - 4 * a - 3 * b
    16 * a * (a - 1) * g (a - 2) (b + 1) + (4 * a + 24 * a * b) * g (a - 1) b +
    (12 * a + 8 * a * u) * g (a - 1) (b + 1) +
    (3 * b + 9 * b * (b - 1) - (c₂ : ℝ) * b) * g a (b - 1) +
    (6 * b + 6 * b * u + u) * g a b + u * (u - 1) * g a (b + 1) +
    (c₂ : ℝ) * b * g (a + 1) (b - 1) =
      ((n : ℝ) - 4 * (r : ℝ) - 3 * (s : ℝ)) ^ 2 * ((a_nat.descFactorial r : ℝ) * b ^ s) +
      (c₂ : ℝ) * (r : ℝ) * (a_nat.descFactorial (r - 1) : ℝ) *
        (b ^ (s + 1) + ∑ j ∈ Finset.range s,
          ((-1 : ℝ) ^ (s - j) * (s.choose j : ℝ)) * b ^ (j + 1)) +
      ∑ j ∈ Finset.range s,
        ((s.choose j : ℝ) * (n : ℝ) ^ 2 + fam1Lam1 r s j * (n : ℝ) + fam1Lam2 r s j) *
          ((a_nat.descFactorial r : ℝ) * b ^ j) := by
  intro a b u
  obtain ⟨hg_0, hg_m1, hg_m2, hg_p1⟩ := g_descFac_eval_helpers a_nat r s g hg
  rw [hg_0 (b - 1), hg_0 b, hg_0 (b + 1), hg_p1 (b - 1),
    show 16 * a * (a - 1) * g (a - 2) (b + 1) = 16 * (a - (r : ℝ)) * (a - (r : ℝ) - 1) *
      (a_nat.descFactorial r : ℝ) * (b + 1) ^ s by linear_combination 16 * hg_m2 (b + 1),
    show (4 * a + 24 * a * b) * g (a - 1) b = (4 + 24 * b) * (a - (r : ℝ)) *
      (a_nat.descFactorial r : ℝ) * b ^ s by linear_combination (4 + 24 * b) * hg_m1 b,
    show (12 * a + 8 * a * u) * g (a - 1) (b + 1) = (12 + 8 * u) * (a - (r : ℝ)) *
      (a_nat.descFactorial r : ℝ) * (b + 1) ^ s by linear_combination (12 + 8 * u) * hg_m1 (b + 1)]
  let X0 : ℝ := a_nat.descFactorial r; let Xm1 : ℝ := a_nat.descFactorial (r - 1)
  let nr : ℝ := n; let rr : ℝ := r
  have hT_shift : b * (b - 1) ^ s = b ^ (s + 1) +
      ∑ j ∈ Finset.range s, ((-1 : ℝ) ^ (s - j) * (s.choose j : ℝ)) * b ^ (j + 1) := by
    rw [show b - 1 = b + (-1) by ring, add_pow, Finset.sum_range_succ, Nat.choose_self,
      Nat.sub_self, pow_zero, Nat.cast_one, mul_one, mul_one, mul_add,
      add_comm (b * ∑ _ ∈ _, _), pow_succ' b s]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ b j]; ring
  have hquad := triQuad_expand (am := (0 : ℝ)) (bm := -6) (cm := 9)
    (a0 := nr - 4 * rr) (b0 := 6 * nr - 24 * rr + 3) (c0 := -18)
    (ap := nr ^ 2 - (8 * rr + 1) * nr + 16 * rr ^ 2 + 4 * rr) (bp := -6 * nr + 24 * rr + 3)
    (cp := 9) (K := (nr - 4 * rr - 3 * (s : ℝ)) ^ 2) (T := b) (s := s) (by ring) (by ring) (by
      have hch2 : ((s.choose 2 : ℕ) : ℝ) * 2 = (s : ℝ) * ((s : ℝ) - 1) := by
        rw [Nat.cast_choose_two]; ring
      linear_combination 9 * hch2)
  have hcoeff (j : ℕ) : triQuadCoeff 0 (-6) 9 (nr - 4 * rr) (6 * nr - 24 * rr + 3) (-18)
        (nr ^ 2 - (8 * rr + 1) * nr + 16 * rr ^ 2 + 4 * rr) (-6 * nr + 24 * rr + 3) 9 s j =
      (s.choose j : ℝ) * nr ^ 2 + fam1Lam1 r s j * nr + fam1Lam2 r s j := by
    dsimp only [triQuadCoeff, fam1Lam1, fam1Lam2, nr, rr]
    by_cases h1 : 1 ≤ j <;> by_cases h2 : 2 ≤ j <;> simp [quadShiftCoeff, h1, h2] <;> ring
  have hsum_eq : (∑ j ∈ Finset.range s, triQuadCoeff 0 (-6) 9 (nr - 4 * rr) (6 * nr - 24 * rr + 3)
        (-18) (nr ^ 2 - (8 * rr + 1) * nr + 16 * rr ^ 2 + 4 * rr) (-6 * nr + 24 * rr + 3) 9 s j *
        b ^ j) * X0 =
      ∑ j ∈ Finset.range s,
        ((s.choose j : ℝ) * nr ^ 2 + fam1Lam1 r s j * nr + fam1Lam2 r s j) * (X0 * b ^ j) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j]; ring
  have hpoly : 16 * (a - rr) * (a - rr - 1) * X0 * (b + 1) ^ s +
      (4 + 24 * b) * (a - rr) * X0 * b ^ s + (12 + 8 * u) * (a - rr) * X0 * (b + 1) ^ s +
      (3 * b + 9 * b * (b - 1) - (c₂ : ℝ) * b) * (X0 * (b - 1) ^ s) +
      (6 * b + 6 * b * u + u) * (X0 * b ^ s) + u * (u - 1) * (X0 * (b + 1) ^ s) +
      (c₂ : ℝ) * b * ((X0 + rr * Xm1) * (b - 1) ^ s) =
      ((b - 1) ^ s * (0 + -6 * b + 9 * b ^ 2) +
        b ^ s * ((nr - 4 * rr) + (6 * nr - 24 * rr + 3) * b + -18 * b ^ 2) +
        (b + 1) ^ s * ((nr ^ 2 - (8 * rr + 1) * nr + 16 * rr ^ 2 + 4 * rr) +
          (-6 * nr + 24 * rr + 3) * b + 9 * b ^ 2)) * X0 +
      (c₂ : ℝ) * rr * Xm1 * (b * (b - 1) ^ s) := by dsimp only [u, nr]; ring
  rw [hpoly, hquad, add_mul, hsum_eq, hT_shift]; ring

/-! ### 2. Step-Survival Instantiation for Patterns `(b-ii)` and `(b-iii)` -/

private inductive Fam1Mode : Type | b2 | b3 deriving DecidableEq
private def fam1SlotOk : Fam1Mode → LineageSlot → Bool
  | .b2 => LineageSlot.isOuter | .b3 => LineageSlot.isMid
private def fam1C2 : Fam1Mode → ℕ | .b2 => 2 | .b3 => 1

private def isPatternFam1 (m : Fam1Mode) {n : ℕ} (h : ForwardHistory n)
    (e : Fin (n - 1)) : Bool :=
  match isCherry h e, h.events e with
  | true, .branch (e1, s1) =>
    if he1 : e1 < n - 1 then
      (h.events ⟨e1, he1⟩).isRetic && fam1SlotOk m s1 && restExt h ⟨e1, he1⟩ [s1]
    else false
  | _, _ => false

private def countFam1 (m : Fam1Mode) {n : ℕ} (h : ForwardHistory n) : ℕ :=
  ∑ e, if isPatternFam1 m h e then 1 else 0

private lemma isPatternFam1_b2 {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1)) :
    isPatternFam1 .b2 h e = isPatternB2 h e := by
  dsimp only [isPatternFam1]; rw [isPatternB2_def]; rfl
private lemma isPatternFam1_b3 {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1)) :
    isPatternFam1 .b3 h e = isPatternB3 h e := by
  dsimp only [isPatternFam1]; rw [isPatternB3_def]; rfl
private lemma countFam1_b2 {n : ℕ} (h : ForwardHistory n) : countFam1 .b2 h = countB2 h := by
  rw [countB2_def]; exact Finset.sum_congr rfl fun e _ ↦ by rw [isPatternFam1_b2]
private lemma countFam1_b3 {n : ℕ} (h : ForwardHistory n) : countFam1 .b3 h = countB3 h := by
  rw [countB3_def]; exact Finset.sum_congr rfl fun e _ ↦ by rw [isPatternFam1_b3]
private lemma isPatternFam1_def (m : Fam1Mode) {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1)) :
    isPatternFam1 m h e = match isCherry h e, h.events e with
      | true, .branch (e1, s1) =>
        if he1 : e1 < n - 1 then (h.events ⟨e1, he1⟩).isRetic && fam1SlotOk m s1 &&
          restExt h ⟨e1, he1⟩ [s1] else false
      | _, _ => false := rfl
private lemma not_isBranch_and_isRetic {ev : EventRecord} (hb : ev.isBranch = true)
    (hr : ev.isRetic = true) : False := by cases ev <;> simp at hb hr

private lemma isPatternFam1_spec {m : Fam1Mode} {n : ℕ} {h : ForwardHistory n}
    {e : Fin (n - 1)} (he : isPatternFam1 m h e = true) :
    ∃ (e1 : Fin (n - 1)) (s1 : LineageSlot),
      h.events e = .branch (e1.val, s1) ∧ isCherry h e = true ∧
      (h.events e1).isRetic = true ∧ fam1SlotOk m s1 = true ∧ restExt h e1 [s1] = true ∧
      e1.val < e.val ∧ (h.events e1).validSlot s1 = true ∧
      isExt h (e1.val, s1) = false := by
  rw [isPatternFam1_def] at he
  cases hc : isCherry h e <;> simp only [hc] at he
  · simp at he
  · cases hev : h.events e with
    | initBranch | retic _ _ => simp [hev] at he
    | branch p =>
      rcases p with ⟨e1, s1⟩
      have hmem : (e1, s1) ∈ (h.events e).parents := by rw [hev, parents_branch]; simp
      have hlt_e : e1 < e.val := h.event_parent_lt e hmem
      have he1_lt : e1 < n - 1 := Nat.lt_trans hlt_e e.isLt
      simp only [hev, he1_lt, ↓reduceDIte, Bool.and_eq_true] at he
      exact ⟨⟨e1, he1_lt⟩, s1, rfl, rfl, he.1.1, he.1.2, he.2, hlt_e,
        h.event_parent_validSlot e hmem, not_isExt_of_parent h e hmem⟩

private def ownsFam1 (m : Fam1Mode) {n : ℕ} (h : ForwardHistory n)
    (e : Fin (n - 1)) (l : Lineage) : Bool :=
  match isPatternFam1 m h e, h.events e with
  | true, .branch (e1, _) => decide (l.1 = e.val ∨ l.1 = e1)
  | _, _ => false

private lemma ownsFam1_def (m : Fam1Mode) {n : ℕ} (h : ForwardHistory n)
    (e : Fin (n - 1)) (l : Lineage) :
    ownsFam1 m h e l = match isPatternFam1 m h e, h.events e with
      | true, .branch (e1, _) => decide (l.1 = e.val ∨ l.1 = e1)
      | _, _ => false := rfl

private lemma ownsFam1_inj {m : Fam1Mode} {n : ℕ} {h : ForwardHistory n}
    {e e' : Fin (n - 1)} {i : Fin n}
    (he : isPatternFam1 m h e = true) (he' : isPatternFam1 m h e' = true)
    (h1 : ownsFam1 m h e (h.extLineages i) = true)
    (h2 : ownsFam1 m h e' (h.extLineages i) = true) : e = e' := by
  obtain ⟨e1, s1, hev, hc, hr1, _, hre, _, hv1, hnot1⟩ := isPatternFam1_spec he
  obtain ⟨e1', s1', hev', hc', hr1', _, hre', _, hv1', hnot1'⟩ := isPatternFam1_spec he'
  simp only [ownsFam1_def, he, he', hev, hev', decide_eq_true_eq] at h1 h2
  have hb := ((isCherry_eq_true_iff h e).mp hc).1
  have hb' := ((isCherry_eq_true_iff h e').mp hc').1
  rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
  · exact Fin.ext (h1a.symm.trans h2a)
  · have hEq : e = e1' := Fin.ext (h1a.symm.trans h2b)
    rw [← hEq] at hr1'; exact False.elim (not_isBranch_and_isRetic hb hr1')
  · have hEq : e1 = e' := Fin.ext (h1b.symm.trans h2a)
    rw [hEq] at hr1; exact False.elim (not_isBranch_and_isRetic hb' hr1)
  · have hEq : e1 = e1' := Fin.ext (h1b.symm.trans h2b)
    subst hEq
    have hs : s1 = s1' := by
      by_contra hne
      have hout := outSlots_of_isRetic hr1
      have hm : s1' ∈ (h.events e1).outSlots := by
        rcases slot_mem_retic_of_isRetic hr1 hv1' with rfl | rfl | rfl <;> rw [hout] <;> simp
      have hex := (restExt_eq_true_iff h e1 [s1]).mp hre s1' hm (by simp [Ne.symm hne])
      rw [hex] at hnot1'; cases hnot1'
    subst hs; exact parent_unique_branch h hev hev'

private lemma card_fiber_retic_rest {n : ℕ} (h : ForwardHistory n) {e1 : Fin (n - 1)}
    {s1 : LineageSlot} (hr : (h.events e1).isRetic = true)
    (hv : (h.events e1).validSlot s1 = true)
    (hre : restExt h e1 [s1] = true) (hnot : isExt h (e1.val, s1) = false) :
    (Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e1)).card = 2 := by
  have hout := outSlots_of_isRetic hr; have hre' := (restExt_eq_true_iff h e1 [s1]).mp hre
  have htwo (sA sB : LineageSlot) (hAB : sA ≠ sB) (hAs : sA ≠ s1) (hBs : sB ≠ s1)
      (hmA : sA ∈ (h.events e1).outSlots) (hmB : sB ∈ (h.events e1).outSlots)
      (h3 : ∀ s, s = .o0 ∨ s = .mid ∨ s = .o1 → s ≠ sA → s ≠ sB → s = s1) :
      (Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e1)).card = 2 := by
    have heA := hre' sA hmA (by simp [hAs]); have heB := hre' sB hmB (by simp [hBs])
    let iA := extIndexOf h (e1.val, sA) heA; let iB := extIndexOf h (e1.val, sB) heB
    have hiAB : iA ≠ iB := fun hc ↦ by
      have hq := congrArg h.extLineages hc; simp [iA, iB, hAB] at hq
    have hset : Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e1) = {iA, iB} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hi ↦ ?_, fun hi ↦ by rcases hi with rfl | rfl <;> simp [iA, iB]⟩
      have hvi := h.extLineages_validSlot i; rw [mk_extLineages_eq_extEventIdx h i, hi] at hvi
      have hfst : (h.extLineages i).1 = e1.val := by rw [← extEventIdx_val, hi]
      by_cases hA : (h.extLineages i).2 = sA
      · exact Or.inl ((extIndexOf_eq_iff h _ heA i).mpr (Prod.ext hfst hA)).symm
      · by_cases hB : (h.extLineages i).2 = sB
        · exact Or.inr ((extIndexOf_eq_iff h _ heB i).mpr (Prod.ext hfst hB)).symm
        · have hex : isExt h (e1.val, s1) = true := (isExt_eq_true_iff h _).mpr
            ⟨i, Prod.ext hfst (h3 _ (slot_mem_retic_of_isRetic hr hvi) hA hB)⟩
          rw [hex] at hnot; cases hnot
    rw [hset, Finset.card_pair hiAB]
  rcases slot_mem_retic_of_isRetic hr hv with rfl | rfl | rfl <;>
    first
    | exact htwo .mid .o1 (by decide) (by decide) (by decide)
        (by rw [hout]; simp) (by rw [hout]; simp) (by rintro _ (rfl | rfl | rfl) <;> simp)
    | exact htwo .o0 .o1 (by decide) (by decide) (by decide)
        (by rw [hout]; simp) (by rw [hout]; simp) (by rintro _ (rfl | rfl | rfl) <;> simp)
    | exact htwo .o0 .mid (by decide) (by decide) (by decide)
        (by rw [hout]; simp) (by rw [hout]; simp) (by rintro _ (rfl | rfl | rfl) <;> simp)

private lemma card_fiber_cherry' {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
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
  rw [hset, Finset.card_pair h01]

private lemma card_fiber_trident' {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    (he : isTrident h e = true) :
    (Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e)).card = 3 := by
  obtain ⟨hr, ho0, hmid, ho1⟩ := (isTrident_eq_true_iff h e).mp he
  let i0 := extIndexOf h (e.val, .o0) ho0; let i1 := extIndexOf h (e.val, .mid) hmid
  let i2 := extIndexOf h (e.val, .o1) ho1
  have h01 : i0 ≠ i1 := fun hc ↦ by have hq := congrArg h.extLineages hc; simp [i0, i1] at hq
  have h02 : i0 ≠ i2 := fun hc ↦ by have hq := congrArg h.extLineages hc; simp [i0, i2] at hq
  have h12 : i1 ≠ i2 := fun hc ↦ by have hq := congrArg h.extLineages hc; simp [i1, i2] at hq
  have hset : Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e) = {i0, i1, i2} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hi ↦ ?_, fun hi ↦ by rcases hi with rfl | rfl | rfl <;> simp [i0, i1, i2]⟩
    have hv := h.extLineages_validSlot i; rw [mk_extLineages_eq_extEventIdx h i, hi] at hv
    have hval : (h.extLineages i).1 = e.val := by rw [← extEventIdx_val, hi]
    rcases slot_mem_retic_of_isRetic hr hv with hs | hs | hs
    · exact Or.inl ((extIndexOf_eq_iff h _ ho0 i).mpr (Prod.ext hval hs)).symm
    · exact Or.inr <| Or.inl ((extIndexOf_eq_iff h _ hmid i).mpr (Prod.ext hval hs)).symm
    · exact Or.inr <| Or.inr ((extIndexOf_eq_iff h _ ho1 i).mpr (Prod.ext hval hs)).symm
  rw [hset, Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]

private lemma isPatternFam1_step_lt (m : Fam1Mode) {n : ℕ} (h : ForwardHistory n)
    (i j : Fin n) (e : Fin (n - 1)) :
    isPatternFam1 m (h.step (i, j)) ⟨e.val, by have := h.two_le; omega⟩ = true ↔
      isPatternFam1 m h e = true ∧ ownsFam1 m h e (h.extLineages i) = false ∧
        ownsFam1 m h e (h.extLineages j) = false := by
  have hn2 := h.two_le; have he_lt : e.val < n - 1 := e.isLt
  rw [isPatternFam1_def m (h.step (i, j)),
    ForwardHistory.events_step_lt h i j ⟨e.val, by omega⟩ he_lt]
  cases hc : isCherry (h.step (i, j)) ⟨e.val, by omega⟩
  · refine ⟨by simp, fun ⟨he, hi, hj⟩ ↦ ?_⟩
    obtain ⟨_, _, hev, hc_old, _⟩ := isPatternFam1_spec he
    simp only [ownsFam1_def, he, hev, decide_eq_false_iff_not, not_or] at hi hj
    rw [isCherry_step_lt h i j ⟨e.val, by omega⟩ he_lt, hc_old] at hc
    have hne (k : Fin n) (s : LineageSlot) (hk : (h.extLineages k).1 ≠ e.val) :
        h.extLineages k ≠ (e.val, s) := fun hEq ↦ hk (congrArg Prod.fst hEq)
    simp [hne i .b0 hi.1, hne i .b1 hi.1, hne j .b0 hj.1, hne j .b1 hj.1] at hc
  · rw [isCherry_step_lt h i j ⟨e.val, by omega⟩ he_lt, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hc_old, hi0, hi1, hj0, hj1⟩ := hc
    cases hev : h.events e with
    | initBranch | retic _ _ =>
      exact ⟨by simp, fun ⟨he, _⟩ ↦
        by obtain ⟨_, _, hev', _⟩ := isPatternFam1_spec he; simp [hev] at hev'⟩
    | branch p =>
      rcases p with ⟨e1, s1⟩
      have hmem : (e1, s1) ∈ (h.events e).parents := by rw [hev, parents_branch]; simp
      have he1_lt : e1 < n - 1 := Nat.lt_trans (h.event_parent_lt e hmem) he_lt
      have he1_lt' : e1 < n + 1 - 1 := by omega
      have hnot_s1 := not_isExt_of_parent h e hmem
      simp only [he1_lt', ↓reduceDIte,
        ForwardHistory.events_step_lt h i j ⟨e1, he1_lt'⟩ he1_lt, Bool.and_eq_true]
      rw [restExt_step_lt h i j ⟨e1, he1_lt'⟩ he1_lt [s1], Bool.and_eq_true, decide_eq_true_eq]
      have hfst_ne_e (k : Fin n) (hk0 : h.extLineages k ≠ (e.val, .b0))
          (hk1 : h.extLineages k ≠ (e.val, .b1)) : (h.extLineages k).1 ≠ e.val := fun hfst ↦ by
        have hvk := h.extLineages_validSlot k
        rw [show (⟨(h.extLineages k).1, h.extLineages_fst_lt k⟩ : Fin (n - 1)) = e from
          Fin.ext hfst] at hvk
        rcases slot_mem_branch_of_isBranch (by rw [hev]; rfl) hvk with hs | hs <;>
          [exact hk0 (Prod.ext hfst hs); exact hk1 (Prod.ext hfst hs)]
      constructor
      · rintro ⟨⟨hr1, hsok⟩, hre, havoid⟩
        have he_old : isPatternFam1 m h e = true := by
          rw [isPatternFam1_def, hc_old, hev]; simp [he1_lt, hr1, hsok, hre]
        have hout := outSlots_of_isRetic hr1
        have hfst_ne_e1 (k : Fin n)
            (hk : ∀ s ∈ (h.events ⟨e1, he1_lt⟩).outSlots, s ≠ s1 → h.extLineages k ≠ (e1, s)) :
            (h.extLineages k).1 ≠ e1 := fun hfst ↦ by
          have hvk := h.extLineages_validSlot k
          rw [show (⟨(h.extLineages k).1, h.extLineages_fst_lt k⟩ : Fin (n - 1)) = ⟨e1, he1_lt⟩
            from Fin.ext hfst] at hvk
          rcases eq_or_ne (h.extLineages k).2 s1 with hs_eq | hs_ne
          · have hex : isExt h (e1, s1) = true :=
              (isExt_eq_true_iff h _).mpr ⟨k, Prod.ext hfst hs_eq⟩
            rw [hex] at hnot_s1; cases hnot_s1
          · exact hk _ (by rcases slot_mem_retic_of_isRetic hr1 hvk with hs | hs | hs <;>
              rw [hout, hs] <;> simp) hs_ne (Prod.ext hfst rfl)
        refine ⟨he_old, ?_, ?_⟩ <;>
          simp only [ownsFam1_def, he_old, hev, decide_eq_false_iff_not, not_or]
        · exact ⟨hfst_ne_e i hi0 hi1, hfst_ne_e1 i fun s hm hne ↦ (havoid s hm (by simp [hne])).1⟩
        · exact ⟨hfst_ne_e j hj0 hj1, hfst_ne_e1 j fun s hm hne ↦ (havoid s hm (by simp [hne])).2⟩
      · rintro ⟨he_old, hi, hj⟩
        obtain ⟨e1', s1', hev', _, hr1, hsok, hre, _⟩ := isPatternFam1_spec he_old
        rw [hev] at hev'; simp only [EventRecord.branch.injEq, Prod.mk.injEq] at hev'
        obtain ⟨he1_eq, rfl⟩ := hev'
        rw [← show (⟨e1, he1_lt⟩ : Fin (n - 1)) = e1' from Fin.ext he1_eq] at hr1 hre
        simp only [ownsFam1_def, he_old, hev, decide_eq_false_iff_not, not_or] at hi hj
        exact ⟨⟨hr1, hsok⟩, hre, fun s _ _ ↦ ⟨fun hc ↦ hi.2 (congrArg Prod.fst hc),
          fun hc ↦ hj.2 (congrArg Prod.fst hc)⟩⟩

private lemma isPatternFam1_step_last (m : Fam1Mode) {n : ℕ} (h : ForwardHistory n)
    (i j : Fin n) :
    isPatternFam1 m (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩ = true ↔
      i = j ∧ isTrident h (extEventIdx h i) = true ∧ fam1SlotOk m (h.extLineages i).2 = true := by
  have hn2 := h.two_le; rw [isPatternFam1_def, isCherry_step_last, ForwardHistory.events_step_last]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, decide_true, true_and]
    have he1_lt : (h.extLineages i).1 < n - 1 := h.extLineages_fst_lt i
    have he1_lt' : (h.extLineages i).1 < n + 1 - 1 := by omega
    simp only [he1_lt', ↓reduceDIte,
      ForwardHistory.events_step_lt h i i ⟨(h.extLineages i).1, he1_lt'⟩ he1_lt, Bool.and_eq_true]
    rw [restExt_step_lt h i i ⟨(h.extLineages i).1, he1_lt'⟩ he1_lt [(h.extLineages i).2],
      Bool.and_eq_true, decide_eq_true_eq, mk_extLineages_eq_extEventIdx h i, isTrident_eq_true_iff]
    constructor
    · rintro ⟨⟨hr1, hsok⟩, hre, _⟩; have hout := outSlots_of_isRetic hr1
      have hre' := (restExt_eq_true_iff h (extEventIdx h i) [(h.extLineages i).2]).mp hre
      have hi_ext : isExt h ((extEventIdx h i).val, (h.extLineages i).2) = true := by
        rw [extEventIdx_val]; exact isExt_extLineages h i
      have hslot (s : LineageSlot) (hm : s ∈ (h.events (extEventIdx h i)).outSlots) :
          isExt h ((extEventIdx h i).val, s) = true :=
        if hEq : (h.extLineages i).2 = s then hEq ▸ hi_ext
        else hre' s hm (List.mem_singleton.not.mpr (Ne.symm hEq))
      exact ⟨⟨hr1, hslot .o0 (by rw [hout]; simp), hslot .mid (by rw [hout]; simp),
        hslot .o1 (by rw [hout]; simp)⟩, hsok⟩
    · rintro ⟨⟨hr1, ho0, hmid, ho1⟩, hsok⟩
      refine ⟨⟨hr1, hsok⟩, ?_, fun s _ hnot ↦ ?_⟩
      · rw [restExt_eq_true_iff]; intro s hs _; rw [outSlots_of_isRetic hr1] at hs
        rcases show s = .o0 ∨ s = .mid ∨ s = .o1 by simpa using hs with rfl | rfl | rfl <;>
          assumption
      · have hne : h.extLineages i ≠ ((h.extLineages i).1, s) := fun hc ↦
          hnot (by simp [congrArg Prod.snd hc])
        exact ⟨hne, hne⟩
  · simp [hij]

private lemma sum_step_descFac_fam1 (m : Fam1Mode) {n : ℕ} (h : ForwardHistory n) (r s : ℕ) :
    (∑ p : Fin n × Fin n,
      ((countFam1 m (h.step p)).descFactorial r : ℝ) *
        (tridentCount (h.step p) : ℝ) ^ s) =
      ((n : ℝ) - 4 * (r : ℝ) - 3 * (s : ℝ)) ^ 2 *
        (((countFam1 m h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ s) +
      (fam1C2 m : ℝ) * (r : ℝ) * ((countFam1 m h).descFactorial (r - 1) : ℝ) *
        ((tridentCount h : ℝ) ^ (s + 1) + ∑ j ∈ Finset.range s,
          ((-1 : ℝ) ^ (s - j) * (s.choose j : ℝ)) * (tridentCount h : ℝ) ^ (j + 1)) +
      ∑ j ∈ Finset.range s,
        ((s.choose j : ℝ) * (n : ℝ) ^ 2 + fam1Lam1 r s j * (n : ℝ) + fam1Lam2 r s j) *
          (((countFam1 m h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ j) := by
  classical
  have hn2 := h.two_le
  let S_A := Finset.univ.filter (fun e : Fin (n - 1) ↦ isPatternFam1 m h e = true)
  let S_B := Finset.univ.filter (fun e : Fin (n - 1) ↦ isTrident h e = true)
  let blkA : Fin n → Option (Fin (n - 1)) := fun i ↦
    if hEx : ∃ e ∈ S_A, ownsFam1 m h e (h.extLineages i) = true then some hEx.choose else none
  let blkB : Fin n → Option (Fin (n - 1)) := fun i ↦
    if isTrident h (extEventIdx h i) then some (extEventIdx h i) else none
  let isCr : Fin n → Bool := fun i ↦
    isTrident h (extEventIdx h i) && fam1SlotOk m (h.extLineages i).2
  have hblkA_iff (i : Fin n) (e : Fin (n - 1)) :
      blkA i = some e ↔ e ∈ S_A ∧ ownsFam1 m h e (h.extLineages i) = true := by
    dsimp only [blkA]; split_ifs with hEx
    · exact ⟨fun hc ↦ by cases Option.some.inj hc; exact hEx.choose_spec, fun ⟨heS, ho⟩ ↦
        congrArg some (ownsFam1_inj (Finset.mem_filter.mp hEx.choose_spec.1).2
          (Finset.mem_filter.mp heS).2 hEx.choose_spec.2 ho)⟩
    · exact ⟨fun hc ↦ (nomatch hc), fun hc ↦ absurd ⟨e, hc⟩ hEx⟩
  have hblkA_none (i : Fin n) :
      blkA i = none ↔ ∀ e ∈ S_A, ownsFam1 m h e (h.extLineages i) = false := by
    dsimp only [blkA]; split_ifs with hEx
    · exact ⟨fun h ↦ (nomatch h),
        fun h ↦ absurd (h _ hEx.choose_spec.1) (by simp [hEx.choose_spec.2])⟩
    · exact iff_of_true rfl fun e he ↦ Bool.eq_false_iff.mpr fun ho ↦ hEx ⟨e, he, ho⟩
  have hblkB_iff (i : Fin n) (b : Fin (n - 1)) :
      blkB i = some b ↔ isTrident h b = true ∧ extEventIdx h i = b := by
    dsimp only [blkB]; split_ifs with ht
    · exact ⟨fun hc ↦ by cases Option.some.inj hc; exact ⟨ht, rfl⟩, fun ⟨_, h⟩ ↦ congrArg some h⟩
    · exact ⟨fun hc ↦ (nomatch hc), fun ⟨htb, heq⟩ ↦ absurd (heq ▸ htb) ht⟩
  have hA_mem : ∀ i e, blkA i = some e → e ∈ S_A := fun i e h1 ↦ ((hblkA_iff i e).mp h1).1
  have hB_mem : ∀ i b, blkB i = some b → b ∈ S_B := fun i b h1 ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hblkB_iff i b).mp h1).1⟩
  have hdisj_AB : ∀ i, blkA i = none ∨ blkB i = none := fun i ↦ by
    by_cases ht : isTrident h (extEventIdx h i) = true
    · refine Or.inl ((hblkA_none i).mpr fun e he ↦ ?_)
      obtain ⟨e1, _, hev, hc, _, _, _, _, hv1, hnot⟩ :=
        isPatternFam1_spec (Finset.mem_filter.mp he).2
      simp only [ownsFam1_def, (Finset.mem_filter.mp he).2, hev, decide_eq_false_iff_not, not_or]
      refine ⟨fun hfst ↦ ?_, fun hfst ↦ ?_⟩
      · have hidx : extEventIdx h i = e := Fin.ext (by simpa [extEventIdx_val] using hfst)
        exact not_isBranch_and_isRetic ((isCherry_eq_true_iff h e).mp hc).1
          (hidx ▸ ((isTrident_eq_true_iff h _).mp ht).1)
      · rw [(Fin.ext (by simpa [extEventIdx_val] using hfst) : extEventIdx h i = e1)] at ht
        obtain ⟨hr1, ho0, hmid, ho1⟩ := (isTrident_eq_true_iff h e1).mp ht
        rcases slot_mem_retic_of_isRetic hr1 hv1 with rfl | rfl | rfl <;>
          [rw [ho0] at hnot; rw [hmid] at hnot; rw [ho1] at hnot] <;> cases hnot
    · right; dsimp only [blkB]; simp [ht]
  have hfiberA : ∀ e ∈ S_A, (Finset.univ.filter (fun i ↦ blkA i = some e)).card = 4 := by
    intro e he
    obtain ⟨e1, _, hev, hc, hr1, _, hre, _, hv1, hnot⟩ :=
      isPatternFam1_spec (Finset.mem_filter.mp he).2
    have hset : Finset.univ.filter (fun i : Fin n ↦ blkA i = some e) =
        Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e) ∪
        Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hblkA_iff,
        he, ownsFam1_def, (Finset.mem_filter.mp he).2, hev, decide_eq_true_eq, Fin.ext_iff,
        extEventIdx_val]
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e))
        (Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e1)) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        have hq := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
        have := congrArg Fin.val hq; omega
    rw [hset, Finset.card_union_of_disjoint hdisj, card_fiber_cherry' h hc,
      card_fiber_retic_rest h hr1 hv1 hre hnot]
  have hfiberB : ∀ b ∈ S_B, (Finset.univ.filter (fun i ↦ blkB i = some b)).card = 3 := fun b hb ↦ by
    have htb := (Finset.mem_filter.mp hb).2
    rw [show Finset.univ.filter (fun i : Fin n ↦ blkB i = some b) =
        Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = b) by ext i; simp [hblkB_iff, htb],
      card_fiber_trident' h htb]
  have hcr_sub : ∀ i, isCr i = true → ∃ b ∈ S_B, blkB i = some b := fun i hi ↦ by
    simp only [isCr, Bool.and_eq_true] at hi
    exact ⟨extEventIdx h i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩,
      (hblkB_iff i _).mpr ⟨hi.1, rfl⟩⟩
  have hcr_card : ∀ b ∈ S_B,
      (Finset.univ.filter (fun i ↦ blkB i = some b ∧ isCr i = true)).card = fam1C2 m := by
    intro b hb; have htb := (Finset.mem_filter.mp hb).2
    obtain ⟨_, ho0, hmid, ho1⟩ := (isTrident_eq_true_iff h b).mp htb
    have hmem (i : Fin n) : (blkB i = some b ∧ isCr i = true) ↔
        extEventIdx h i = b ∧ fam1SlotOk m (h.extLineages i).2 = true := by
      simp only [hblkB_iff, isCr, Bool.and_eq_true]
      exact ⟨fun ⟨⟨_, h1⟩, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨htb, h1⟩, h1.symm ▸ htb, h2⟩⟩
    cases m
    · let i0 := extIndexOf h (b.val, .o0) ho0; let i2 := extIndexOf h (b.val, .o1) ho1
      have h02 : i0 ≠ i2 := fun hc ↦ by have hq := congrArg h.extLineages hc; simp [i0, i2] at hq
      have hset : Finset.univ.filter (fun i ↦ blkB i = some b ∧ isCr i = true) = {i0, i2} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨heq, hsok⟩ ↦ ?_,
          fun hi ↦ by rcases hi with rfl | rfl <;> simp [i0, i2, fam1SlotOk]⟩
        have hfst : (h.extLineages i).1 = b.val := by rw [← extEventIdx_val, heq]
        cases hs : (h.extLineages i).2 <;> simp [fam1SlotOk, hs] at hsok
        · exact Or.inl ((extIndexOf_eq_iff h _ ho0 i).mpr (Prod.ext hfst hs)).symm
        · exact Or.inr ((extIndexOf_eq_iff h _ ho1 i).mpr (Prod.ext hfst hs)).symm
      rw [hset, Finset.card_pair h02]; rfl
    · let i1 := extIndexOf h (b.val, .mid) hmid
      have hset : Finset.univ.filter (fun i ↦ blkB i = some b ∧ isCr i = true) = {i1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_singleton]
        refine ⟨fun ⟨heq, hsok⟩ ↦ ?_, fun hi ↦ by subst hi; simp [i1, fam1SlotOk]⟩
        have hfst : (h.extLineages i).1 = b.val := by rw [← extEventIdx_val, heq]
        cases hs : (h.extLineages i).2 <;> simp [fam1SlotOk, hs] at hsok
        exact ((extIndexOf_eq_iff h _ hmid i).mpr (Prod.ext hfst hs)).symm
      rw [hset, Finset.card_singleton]; rfl
  let a_nat := countFam1 m h
  let g : ℝ → ℝ → ℝ := fun x t ↦
    (if x = (a_nat : ℝ) then (a_nat.descFactorial r : ℝ) else
      if x = (a_nat : ℝ) - 1 then ((a_nat - 1).descFactorial r : ℝ) else
      if x = (a_nat : ℝ) - 2 then ((a_nat - 2).descFactorial r : ℝ) else
      ((a_nat + 1).descFactorial r : ℝ)) * t ^ s
  have hSA_card : S_A.card = a_nat := by dsimp only [a_nat, countFam1, S_A]; simp
  have hSB_card : S_B.card = tridentCount h := by rw [tridentCount_def]; simp [S_B]
  have hpart := sum_step_partition_family1 S_A S_B blkA blkB isCr hA_mem hB_mem hdisj_AB
    hfiberA hfiberB hcr_sub hcr_card g
  have halg := sum_step_algebra_family1 (n := n) (c₂ := fam1C2 m) (r := r) (s := s)
    a_nat (tridentCount h) g (fun _ _ _ ↦ rfl)
  rw [hSA_card, hSB_card] at hpart
  have hA_step (p : Fin n × Fin n) : countFam1 m (h.step p) =
      (S_A.filter (fun e ↦ blkA p.1 ≠ some e ∧ blkA p.2 ≠ some e)).card +
        if p.1 = p.2 ∧ isCr p.1 then 1 else 0 := by
    rcases p with ⟨i, j⟩
    rw [countFam1, sum_fin_split_last (by omega),
      show (⟨n + 1 - 1 - 1, by omega⟩ : Fin (n + 1 - 1)) = ⟨n - 1, by omega⟩ from
        Fin.ext (by dsimp only; omega)]
    congr 1
    · rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPatternFam1_step_lt,
        ne_eq, hblkA_iff, S_A, not_and, Bool.not_eq_true]
      exact ⟨fun ⟨he, h1, h2⟩ ↦ ⟨he, fun _ ↦ h1, fun _ ↦ h2⟩,
        fun ⟨he, h1, h2⟩ ↦ ⟨he, h1 he, h2 he⟩⟩
    · simp only [isPatternFam1_step_last, isCr, Bool.and_eq_true]
  have hB_step (p : Fin n × Fin n) : tridentCount (h.step p) =
      (S_B.filter (fun e ↦ blkB p.1 ≠ some e ∧ blkB p.2 ≠ some e)).card +
        if p.1 = p.2 then 0 else 1 := by
    rcases p with ⟨i, j⟩
    rw [tridentCount_def, sum_fin_split_last (by omega),
      show (⟨n + 1 - 1 - 1, by omega⟩ : Fin (n + 1 - 1)) = ⟨n - 1, by omega⟩ from
        Fin.ext (by dsimp only; omega), isTrident_step_last]
    congr 1
    · rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_B,
        isTrident_step_lt h i j ⟨e.val, by omega⟩ e.isLt, Bool.and_eq_true, decide_eq_true_eq,
        ne_eq, hblkB_iff, not_and]
      have hnt (k : Fin n) (ht : isTrident h e = true) :
          (h.extLineages k ≠ (e.val, .o0) ∧ h.extLineages k ≠ (e.val, .mid) ∧
            h.extLineages k ≠ (e.val, .o1)) ↔ extEventIdx h k ≠ e := by
        refine ⟨fun ⟨h1, h2, h3⟩ hke ↦ ?_, fun hk ↦ ⟨?_, ?_, ?_⟩⟩
        · have hv := h.extLineages_validSlot k; rw [mk_extLineages_eq_extEventIdx h k, hke] at hv
          have hfst : (h.extLineages k).1 = e.val := by rw [← extEventIdx_val, hke]
          rcases slot_mem_retic_of_isRetic ((isTrident_eq_true_iff h e).mp ht).1 hv with
            hs | hs | hs <;> [exact h1 (Prod.ext hfst hs);
              exact h2 (Prod.ext hfst hs); exact h3 (Prod.ext hfst hs)]
        all_goals exact fun hc ↦ hk (Fin.ext (by simp [extEventIdx_val, hc]))
      exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, fun _ ↦ (hnt i ht).mp ⟨h.1, h.2.1, h.2.2.1⟩,
          fun _ ↦ (hnt j ht).mp ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩,
        fun ⟨ht, hi, hj⟩ ↦ ⟨ht, (hnt i ht).mpr (hi ht) |>.1, (hnt i ht).mpr (hi ht) |>.2.1,
          (hnt i ht).mpr (hi ht) |>.2.2, (hnt j ht).mpr (hj ht) |>.1,
          (hnt j ht).mpr (hj ht) |>.2.1, (hnt j ht).mpr (hj ht) |>.2.2⟩⟩
    · by_cases hij : i = j <;> simp [hij]
  have hsum_eq : (∑ p : Fin n × Fin n,
        ((countFam1 m (h.step p)).descFactorial r : ℝ) * (tridentCount (h.step p) : ℝ) ^ s) =
      ∑ p : Fin n × Fin n,
        g (((S_A.filter (fun e ↦ blkA p.1 ≠ some e ∧ blkA p.2 ≠ some e)).card : ℝ) +
              if p.1 = p.2 ∧ isCr p.1 then 1 else 0)
          (((S_B.filter (fun e ↦ blkB p.1 ≠ some e ∧ blkB p.2 ≠ some e)).card : ℝ) +
              if p.1 = p.2 then 0 else 1) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hA_step p, hB_step p]; dsimp only [g]; push_cast; congr 1
    set k := (S_A.filter (fun e ↦ blkA p.1 ≠ some e ∧ blkA p.2 ≠ some e)).card
    have hA_le : k ≤ a_nat := by rw [← hSA_card]; exact Finset.card_filter_le _ _
    have hA_diff : a_nat - k ≤ 2 := by
      have hfilt := Finset.card_filter_add_card_filter_not (s := S_A)
        (fun e ↦ blkA p.1 ≠ some e ∧ blkA p.2 ≠ some e)
      have hcard1 (o : Option (Fin (n - 1))) : o.toFinset.card ≤ 1 := by cases o <;> simp
      have hle2 : (S_A.filter (fun e ↦ ¬(blkA p.1 ≠ some e ∧ blkA p.2 ≠ some e))).card ≤ 2 := by
        refine (Finset.card_le_card (t := (blkA p.1).toFinset ∪ (blkA p.2).toFinset)
          fun e he ↦ ?_).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add (hcard1 _) (hcard1 _)))
        simp only [Finset.mem_filter, not_and, not_not, Finset.mem_union,
          Option.mem_toFinset] at he ⊢; tauto
      change _ + _ = _ at hfilt; omega
    have hcr_only : p.1 = p.2 ∧ isCr p.1 = true → k = a_nat := fun ⟨hp12, hc⟩ ↦ by
      obtain ⟨b, _, hbB⟩ := hcr_sub p.1 hc
      have hnone : blkA p.1 = none := (hdisj_AB p.1).resolve_right (by simp [hbB])
      have hnone2 : blkA p.2 = none := by rwa [← hp12]
      dsimp only [k]
      rw [Finset.filter_true_of_mem fun e _ ↦ ⟨by simp [hnone], by simp [hnone2]⟩, hSA_card]
    by_cases hc : p.1 = p.2 ∧ isCr p.1 = true
    · simp only [eq_true hc, ↓reduceIte, hcr_only hc]
      simp only [eq_false (by linarith : ¬((a_nat : ℝ) + 1 = (a_nat : ℝ))),
        eq_false (by linarith : ¬((a_nat : ℝ) + 1 = (a_nat : ℝ) - 1)),
        eq_false (by linarith : ¬((a_nat : ℝ) + 1 = (a_nat : ℝ) - 2)), ↓reduceIte]
    · simp only [eq_false hc, ↓reduceIte, add_zero]
      rcases (by omega : k = a_nat ∨ k + 1 = a_nat ∨ k + 2 = a_nat) with h0 | h1 | h2
      · rw [h0]; simp
      · have hk1 : k = a_nat - 1 := by omega
        rw [hk1, Nat.cast_sub (by omega : 1 ≤ a_nat), Nat.cast_one]
        simp only [eq_false (by linarith : ¬((a_nat : ℝ) - 1 = (a_nat : ℝ))), ↓reduceIte]
      · have hk2 : k = a_nat - 2 := by omega
        rw [hk2, Nat.cast_sub (by omega : 2 ≤ a_nat), Nat.cast_ofNat]
        simp only [eq_false (by linarith : ¬((a_nat : ℝ) - 2 = (a_nat : ℝ))),
          eq_false (by linarith : ¬((a_nat : ℝ) - 2 = (a_nat : ℝ) - 1)), ↓reduceIte]
  rw [hsum_eq, hpart, halg]

/-! ### 3. Mixed Moments, Recurrences, Moment Pumping, and Theorem 2(B) for `(b-ii)` & `(b-iii)` -/

/-- Joint falling-factorial/power moment `E[(X_n)_r T_n^s]` for `(b-ii)` (`0` for `n < 2`). -/
noncomputable def mixedB2Moment (n r s : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    ∫ h, ((countB2 h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ s ∂(forwardMeasure ⟨n, hn⟩)
  else 0
/-- Unfolding characterization of `mixedB2Moment`. -/
theorem mixedB2Moment_def (n r s : ℕ) : mixedB2Moment n r s = if hn : 2 ≤ n then
    ∫ h, ((countB2 h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ s ∂(forwardMeasure ⟨n, hn⟩)
  else 0 := by rfl
@[simp] theorem mixedB2Moment_of_two_le {n : ℕ} (hn : 2 ≤ n) (r s : ℕ) : mixedB2Moment n r s =
    ∫ h, ((countB2 h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ s
      ∂(forwardMeasure ⟨n, hn⟩) := by simp [mixedB2Moment_def, hn]
/-- At `r = 0`, `mixedB2Moment n 0 s` equals `tridentRawMoment n s`. -/
theorem mixedB2Moment_zero_left (n s : ℕ) : mixedB2Moment n 0 s = tridentRawMoment n s := by
  by_cases hn : 2 ≤ n <;> simp [mixedB2Moment_def, tridentRawMoment_def, hn]

/-- Joint falling-factorial/power moment `E[(X_n)_r T_n^s]` for `(b-iii)` (`0` for `n < 2`). -/
noncomputable def mixedB3Moment (n r s : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    ∫ h, ((countB3 h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ s ∂(forwardMeasure ⟨n, hn⟩)
  else 0
/-- Unfolding characterization of `mixedB3Moment`. -/
theorem mixedB3Moment_def (n r s : ℕ) : mixedB3Moment n r s = if hn : 2 ≤ n then
    ∫ h, ((countB3 h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ s ∂(forwardMeasure ⟨n, hn⟩)
  else 0 := by rfl
@[simp] theorem mixedB3Moment_of_two_le {n : ℕ} (hn : 2 ≤ n) (r s : ℕ) : mixedB3Moment n r s =
    ∫ h, ((countB3 h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ s
      ∂(forwardMeasure ⟨n, hn⟩) := by simp [mixedB3Moment_def, hn]
/-- At `r = 0`, `mixedB3Moment n 0 s` equals `tridentRawMoment n s`. -/
theorem mixedB3Moment_zero_left (n s : ℕ) : mixedB3Moment n 0 s = tridentRawMoment n s := by
  by_cases hn : 2 ≤ n <;> simp [mixedB3Moment_def, tridentRawMoment_def, hn]

private lemma rec_mixedFam1Moment (m : Fam1Mode) {n : ℕ} (hn : 2 ≤ n) (r s : ℕ) :
    let M (k r' s' : ℕ) : ℝ :=
      if hk : 2 ≤ k then
        ∫ h, ((countFam1 m h).descFactorial r' : ℝ) * (tridentCount h : ℝ) ^ s'
          ∂(forwardMeasure ⟨k, hk⟩)
      else 0
    M (n + 1) r s =
      (1 - (4 * (r : ℝ) + 3 * (s : ℝ)) / (n : ℝ)) ^ 2 * M n r s +
      ((fam1C2 m : ℝ) * (r : ℝ) / (n : ℝ) ^ 2) * M n (r - 1) (s + 1) +
      ∑ j ∈ Finset.range s,
        ((fam1C2 m : ℝ) * (r : ℝ) * (-1 : ℝ) ^ (s - j) * (s.choose j : ℝ) / (n : ℝ) ^ 2) *
          M n (r - 1) (j + 1) +
      ∑ j ∈ Finset.range s,
        ((s.choose j : ℝ) + fam1Lam1 r s j / (n : ℝ) + fam1Lam2 r s j / (n : ℝ) ^ 2) *
          M n r j := by
  intro M; let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let X (k r' s' : ℕ) (h : ForwardHistory k) : ℝ :=
    ((countFam1 m h).descFactorial r' : ℝ) * (tridentCount h : ℝ) ^ s'
  have hM (r' s' : ℕ) : M n r' s' = ∫ h, X n r' s' h ∂(forwardMeasure ⟨n, hn⟩) := by simp [M, X, hn]
  have hM1 : M (n + 1) r s = ∫ h, X (n + 1) r s h ∂(forwardMeasure ⟨n + 1, by omega⟩) := by
    simp [M, X, show 2 ≤ n + 1 by omega]
  rw [hM1, integral_forwardMeasure_step hn]
  have hpt (h : ForwardHistory n) :
      (∑ p : Fin n × Fin n, X (n + 1) r s (h.step p)) / (n : ℝ) ^ 2 =
        (1 - (4 * (r : ℝ) + 3 * (s : ℝ)) / (n : ℝ)) ^ 2 * X n r s h +
        ((fam1C2 m : ℝ) * (r : ℝ) / (n : ℝ) ^ 2) * X n (r - 1) (s + 1) h +
        ∑ j ∈ Finset.range s,
          ((fam1C2 m : ℝ) * (r : ℝ) * (-1 : ℝ) ^ (s - j) * (s.choose j : ℝ) / (n : ℝ) ^ 2) *
            X n (r - 1) (j + 1) h +
        ∑ j ∈ Finset.range s,
          ((s.choose j : ℝ) + fam1Lam1 r s j / (n : ℝ) + fam1Lam2 r s j / (n : ℝ) ^ 2) *
            X n r j h := by
    dsimp only [X]; rw [sum_step_descFac_fam1 m h r s, add_div, add_div]
    rw [show ((n : ℝ) - 4 * (r : ℝ) - 3 * (s : ℝ)) ^ 2 *
          (((countFam1 m h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ s) / (n : ℝ) ^ 2 =
        (1 - (4 * (r : ℝ) + 3 * (s : ℝ)) / (n : ℝ)) ^ 2 * X n r s h by
        dsimp only [X]; field_simp [hn0]; ring,
      show (fam1C2 m : ℝ) * (r : ℝ) * ((countFam1 m h).descFactorial (r - 1) : ℝ) *
          ((tridentCount h : ℝ) ^ (s + 1) + ∑ j ∈ Finset.range s,
            ((-1 : ℝ) ^ (s - j) * (s.choose j : ℝ)) * (tridentCount h : ℝ) ^ (j + 1)) /
          (n : ℝ) ^ 2 =
        ((fam1C2 m : ℝ) * (r : ℝ) / (n : ℝ) ^ 2) * X n (r - 1) (s + 1) h +
        ∑ j ∈ Finset.range s, ((fam1C2 m : ℝ) * (r : ℝ) * (-1 : ℝ) ^ (s - j) *
          (s.choose j : ℝ) / (n : ℝ) ^ 2) * X n (r - 1) (j + 1) h by
        dsimp only [X]; rw [mul_add, Finset.mul_sum, add_div, Finset.sum_div]
        exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring),
      show (∑ j ∈ Finset.range s, ((s.choose j : ℝ) * (n : ℝ) ^ 2 + fam1Lam1 r s j * (n : ℝ) +
          fam1Lam2 r s j) * (((countFam1 m h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ j)) /
          (n : ℝ) ^ 2 =
        ∑ j ∈ Finset.range s, ((s.choose j : ℝ) + fam1Lam1 r s j / (n : ℝ) +
          fam1Lam2 r s j / (n : ℝ) ^ 2) * X n r j h by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [X]; field_simp [hn0]]
    dsimp only [X]; ring
  simp_rw [hpt]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const_mul,
    integral_forwardMeasure_finset_sum ⟨n, hn⟩, integral_forwardMeasure_finset_sum ⟨n, hn⟩]
  simp_rw [integral_const_mul, ← hM]

/-- Exact one-step mixed falling-factorial/power moment recurrence for pattern `(b-ii)`. -/
theorem rec_mixedB2Moment {n : ℕ} (hn : 2 ≤ n) (r s : ℕ) :
    mixedB2Moment (n + 1) r s =
      (1 - (4 * (r : ℝ) + 3 * (s : ℝ)) / (n : ℝ)) ^ 2 * mixedB2Moment n r s +
      (2 * (r : ℝ) / (n : ℝ) ^ 2) * mixedB2Moment n (r - 1) (s + 1) +
      ∑ j ∈ Finset.range s,
        (2 * (r : ℝ) * (-1 : ℝ) ^ (s - j) * (s.choose j : ℝ) / (n : ℝ) ^ 2) *
          mixedB2Moment n (r - 1) (j + 1) +
      ∑ j ∈ Finset.range s,
        ((s.choose j : ℝ) + fam1Lam1 r s j / (n : ℝ) + fam1Lam2 r s j / (n : ℝ) ^ 2) *
          mixedB2Moment n r j := by
  have h := rec_mixedFam1Moment .b2 hn r s
  simp only [countFam1_b2, fam1C2, Nat.cast_ofNat] at h; simpa only [← mixedB2Moment_def] using h

/-- Exact one-step mixed falling-factorial/power moment recurrence for pattern `(b-iii)`. -/
theorem rec_mixedB3Moment {n : ℕ} (hn : 2 ≤ n) (r s : ℕ) :
    mixedB3Moment (n + 1) r s =
      (1 - (4 * (r : ℝ) + 3 * (s : ℝ)) / (n : ℝ)) ^ 2 * mixedB3Moment n r s +
      ((r : ℝ) / (n : ℝ) ^ 2) * mixedB3Moment n (r - 1) (s + 1) +
      ∑ j ∈ Finset.range s,
        ((r : ℝ) * (-1 : ℝ) ^ (s - j) * (s.choose j : ℝ) / (n : ℝ) ^ 2) *
          mixedB3Moment n (r - 1) (j + 1) +
      ∑ j ∈ Finset.range s,
        ((s.choose j : ℝ) + fam1Lam1 r s j / (n : ℝ) + fam1Lam2 r s j / (n : ℝ) ^ 2) *
          mixedB3Moment n r j := by
  have h := rec_mixedFam1Moment .b3 hn r s
  simp only [countFam1_b3, fam1C2, Nat.cast_one, one_mul] at h
  simpa only [← mixedB3Moment_def] using h

private lemma asymptoticSim_div_pow (c : ℝ) (p : ℕ) :
    AsymptoticSim (fun n : ℕ ↦ c / (n : ℝ) ^ p) c (fun n ↦ (n : ℝ) ^ (-(p : ℝ))) := by
  rw [asymptoticSim_def]
  exact (isLittleO_zero _ _).congr' ((eventually_ge_atTop 1).mono fun n _ ↦ by
    dsimp only; rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast, div_eq_mul_inv,
      sub_self]) EventuallyEq.rfl

private lemma isLittleO_div_pow_mul_of_lt {f : ℕ → ℝ} {c α β : ℝ} (p : ℕ)
    (hf : AsymptoticSim f c (fun n ↦ (n : ℝ) ^ α)) (hα : α - (p : ℝ) < β) :
    (fun n : ℕ ↦ (1 / (n : ℝ) ^ p) * f n) =o[atTop] (fun n ↦ (n : ℝ) ^ β) := by
  have hmul : AsymptoticSim (fun n ↦ (1 / (n : ℝ) ^ p) * f n) (1 * c)
      (fun n ↦ (n : ℝ) ^ (α - (p : ℝ))) :=
    ((asymptoticSim_div_pow 1 p).mul hf).congr_eventually_right <|
      (eventually_ge_atTop 1).mono fun n hn ↦ by
        dsimp only; rw [← Real.rpow_add (Nat.cast_pos.mpr hn), neg_add_eq_sub]
  rw [one_mul] at hmul; exact hmul.isLittleO_rpow_of_lt hα

private lemma asymptoticSim_fam1_pumping {M : ℕ → ℕ → ℕ → ℝ} (c₂ : ℕ) (hc₂ : 0 < c₂)
    (hzero : ∀ s : ℕ, AsymptoticSim (fun n ↦ M n 0 s) ((1 / 7 : ℝ) ^ s) (fun n ↦ (n : ℝ) ^ (s : ℝ)))
    (hrec : ∀ {n : ℕ}, 2 ≤ n → ∀ r s : ℕ,
      M (n + 1) r s =
        (1 - (4 * (r : ℝ) + 3 * (s : ℝ)) / (n : ℝ)) ^ 2 * M n r s +
        ((c₂ : ℝ) * (r : ℝ) / (n : ℝ) ^ 2) * M n (r - 1) (s + 1) +
        ∑ j ∈ Finset.range s,
          ((c₂ : ℝ) * (r : ℝ) * (-1 : ℝ) ^ (s - j) * (s.choose j : ℝ) / (n : ℝ) ^ 2) *
            M n (r - 1) (j + 1) +
        ∑ j ∈ Finset.range s,
          ((s.choose j : ℝ) + fam1Lam1 r s j / (n : ℝ) + fam1Lam2 r s j / (n : ℝ) ^ 2) *
            M n r j) :
    let lam : ℝ := (c₂ : ℝ) / 56
    ∀ r s : ℕ, AsymptoticSim (fun n ↦ M n r s)
      (lam ^ r * (1 / 7 : ℝ) ^ s) (fun n ↦ (n : ℝ) ^ (s : ℝ)) := by
  intro lam r s; have hc₂_ne : (c₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc₂.ne'
  induction r generalizing s with
  | zero => simpa using hzero s
  | succ r ih_r =>
    induction s using Nat.strong_induction_on with | _ s ih_s =>
    let κ : ℕ := 4 * (r + 1) + 3 * s; let L (r' s' : ℕ) : ℝ := lam ^ r' * (1 / 7 : ℝ) ^ s'
    let cr : ℝ := (c₂ : ℝ) * ((r + 1 : ℕ) : ℝ)
    have hmain : AsymptoticSim (fun n : ℕ ↦ (cr / (n : ℝ) ^ 2) * M n r (s + 1))
        (8 * ((r + 1 : ℕ) : ℝ) * L (r + 1) s) (fun n ↦ (n : ℝ) ^ ((s : ℝ) - 1)) := by
      have hmul : AsymptoticSim (fun n : ℕ ↦ (cr / (n : ℝ) ^ 2) * M n r (s + 1))
          (cr * L r (s + 1)) (fun n ↦ (n : ℝ) ^ ((s : ℝ) - 1)) :=
        ((asymptoticSim_div_pow cr 2).mul (ih_r (s + 1))).congr_eventually_right <|
          (eventually_ge_atTop 1).mono fun n hn ↦ by
            dsimp only; rw [← Real.rpow_add (Nat.cast_pos.mpr hn)]; congr 1; push_cast; ring
      have hc_eq : cr * L r (s + 1) = 8 * ((r + 1 : ℕ) : ℝ) * L (r + 1) s := by
        dsimp only [L, lam, cr]; rw [pow_succ _ r, pow_succ _ s]; field_simp [hc₂_ne]; ring
      rwa [hc_eq] at hmul
    have hlow1 :
        (fun n : ℕ ↦ ∑ j ∈ Finset.range s,
            (cr * (-1 : ℝ) ^ (s - j) * (s.choose j : ℝ) / (n : ℝ) ^ 2) * M n r (j + 1))
          =o[atTop] (fun n ↦ (n : ℝ) ^ ((s : ℝ) - 1)) := by
      refine IsLittleO.fun_sum fun j hj ↦ ?_
      have hjs : (j : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
      have ho := isLittleO_div_pow_mul_of_lt (β := (s : ℝ) - 1) 2
        (ih_r (j + 1)) (by push_cast; linarith)
      exact (ho.const_mul_left (cr * (-1 : ℝ) ^ (s - j) * (s.choose j : ℝ))).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
    have hlow2 : AsymptoticSim
        (fun n : ℕ ↦ ∑ j ∈ Finset.range s,
          ((s.choose j : ℝ) + fam1Lam1 (r + 1) s j / (n : ℝ) +
            fam1Lam2 (r + 1) s j / (n : ℝ) ^ 2) * M n (r + 1) j)
        (7 * (s : ℝ) * L (r + 1) s) (fun n ↦ (n : ℝ) ^ ((s : ℝ) - 1)) := by
      cases s with
      | zero => simp [asymptoticSim_zero_iff]
      | succ s' =>
        rw [asymptoticSim_def]
        have hlam_o (j : ℕ) (hj : j ≤ s') :
            (fun n : ℕ ↦ (fam1Lam1 (r + 1) (s' + 1) j / (n : ℝ) +
                fam1Lam2 (r + 1) (s' + 1) j / (n : ℝ) ^ 2) * M n (r + 1) j) =o[atTop]
              (fun n ↦ (n : ℝ) ^ (s' : ℝ)) := by
          have ihj := ih_s j (Nat.lt_succ_of_le hj)
          have hle : (j : ℝ) ≤ (s' : ℝ) := by exact_mod_cast hj
          have t1 := (isLittleO_div_pow_mul_of_lt (β := (s' : ℝ)) 1 ihj
            (by push_cast; linarith)).const_mul_left (fam1Lam1 (r + 1) (s' + 1) j)
          have t2 := (isLittleO_div_pow_mul_of_lt (β := (s' : ℝ)) 2 ihj
            (by push_cast; linarith)).const_mul_left (fam1Lam2 (r + 1) (s' + 1) j)
          exact (t1.add t2).congr'
            (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
        have hterm (j : ℕ) (hj : j ∈ Finset.range s') :
            (fun n : ℕ ↦ (((s' + 1).choose j : ℝ) + fam1Lam1 (r + 1) (s' + 1) j / (n : ℝ) +
                fam1Lam2 (r + 1) (s' + 1) j / (n : ℝ) ^ 2) * M n (r + 1) j) =o[atTop]
              (fun n ↦ (n : ℝ) ^ (s' : ℝ)) := by
          have hlt := Finset.mem_range.mp hj
          have t0 := ((ih_s j (by omega)).isLittleO_rpow_of_lt
            (Nat.cast_lt.mpr hlt)).const_mul_left (((s' + 1).choose j : ℝ))
          exact (t0.add (hlam_o j hlt.le)).congr'
            (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
        have htop_lead : (fun n : ℕ ↦ ((s' + 1 : ℕ) : ℝ) * M n (r + 1) s' -
              7 * ((s' + 1 : ℕ) : ℝ) * L (r + 1) (s' + 1) * (n : ℝ) ^ (s' : ℝ)) =o[atTop]
            (fun n ↦ (n : ℝ) ^ (s' : ℝ)) := by
          rw [show 7 * ((s' + 1 : ℕ) : ℝ) * L (r + 1) (s' + 1) =
              ((s' + 1 : ℕ) : ℝ) * L (r + 1) s' by dsimp only [L]; rw [pow_succ _ s']; ring]
          exact ((asymptoticSim_def _ _ _).mp
            ((ih_s s' (Nat.lt_succ_self s')).const_mul ((s' + 1 : ℕ) : ℝ))).congr'
            (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
        rw [show (((s' + 1 : ℕ) : ℝ) - 1) = (s' : ℝ) by push_cast; ring]
        refine (((IsLittleO.fun_sum hterm).add htop_lead).add (hlam_o s' le_rfl)).congr'
          (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
        dsimp only; rw [Finset.sum_range_succ, Nat.choose_succ_self_right]; ring
    have hψ : AsymptoticSim
        (fun n ↦ (cr / (n : ℝ) ^ 2) * M n r (s + 1) +
          ∑ j ∈ Finset.range s, (cr * (-1 : ℝ) ^ (s - j) * (s.choose j : ℝ) / (n : ℝ) ^ 2) *
            M n r (j + 1) +
          ∑ j ∈ Finset.range s, ((s.choose j : ℝ) + fam1Lam1 (r + 1) s j / (n : ℝ) +
            fam1Lam2 (r + 1) s j / (n : ℝ) ^ 2) * M n (r + 1) j)
        ((8 * ((r + 1 : ℕ) : ℝ) + 7 * (s : ℝ)) * L (r + 1) s)
        (fun n ↦ (n : ℝ) ^ ((s : ℝ) - 1)) := by
      have h12 := (hmain.add_isLittleO hlow1).add hlow2
      rwa [show 8 * ((r + 1 : ℕ) : ℝ) * L (r + 1) s + 7 * (s : ℝ) * L (r + 1) s =
        (8 * ((r + 1 : ℕ) : ℝ) + 7 * (s : ℝ)) * L (r + 1) s by ring] at h12
    have htrans := asymptoticSim_of_recurrence (φ := fun n ↦ M n (r + 1) s) (κ := κ)
      (by dsimp only [κ]; push_cast; linarith)
      (fun n hn ↦ by
        rw [hrec (by omega : 2 ≤ n) (r + 1) s]; simp only [Nat.add_sub_cancel]
        dsimp only [κ, cr]; push_cast; ring) hψ
    have hden_ne : 8 * ((r + 1 : ℕ) : ℝ) + 7 * (s : ℝ) ≠ 0 := by positivity
    rw [show 2 * (κ : ℝ) + ((s : ℝ) - 1) + 1 = 8 * ((r + 1 : ℕ) : ℝ) + 7 * (s : ℝ) by
        dsimp only [κ]; push_cast; ring,
      mul_div_cancel_left₀ _ hden_ne, show (s : ℝ) - 1 + 1 = (s : ℝ) by ring] at htrans
    exact htrans

/-- Joint falling-factorial/power moment asymptotics for sporadic pattern `(b-ii)`:
`E[(X_n)_r T_n^s] ~ (1 / 28)^r (1 / 7)^s n^s`. -/
theorem asymptoticSim_mixedB2Moment (r s : ℕ) :
    AsymptoticSim (fun n ↦ mixedB2Moment n r s)
      ((1 / 28 : ℝ) ^ r * (1 / 7 : ℝ) ^ s) (fun n ↦ (n : ℝ) ^ (s : ℝ)) := by
  have h := asymptoticSim_fam1_pumping
    (M := fun n r' s' ↦ mixedB2Moment n r' s') 2 (by norm_num)
    (fun s' ↦ (asymptoticSim_tridentRawMoment s').congr_eventually
      (Eventually.of_forall fun n ↦ (mixedB2Moment_zero_left n s').symm))
    (fun hn r' s' ↦ by simpa only [Nat.cast_ofNat] using rec_mixedB2Moment hn r' s') r s
  rwa [show ((2 : ℕ) : ℝ) / 56 = 1 / 28 by norm_num] at h

/-- Joint falling-factorial/power moment asymptotics for sporadic pattern `(b-iii)`:
`E[(X_n)_r T_n^s] ~ (1 / 56)^r (1 / 7)^s n^s`. -/
theorem asymptoticSim_mixedB3Moment (r s : ℕ) :
    AsymptoticSim (fun n ↦ mixedB3Moment n r s)
      ((1 / 56 : ℝ) ^ r * (1 / 7 : ℝ) ^ s) (fun n ↦ (n : ℝ) ^ (s : ℝ)) := by
  have h := asymptoticSim_fam1_pumping
    (M := fun n r' s' ↦ mixedB3Moment n r' s') 1 (by norm_num)
    (fun s' ↦ (asymptoticSim_tridentRawMoment s').congr_eventually
      (Eventually.of_forall fun n ↦ (mixedB3Moment_zero_left n s').symm))
    (fun hn r' s' ↦ by simpa only [Nat.cast_one, one_mul] using rec_mixedB3Moment hn r' s') r s
  rwa [show ((1 : ℕ) : ℝ) / 56 = 1 / 56 by norm_num] at h

private lemma tendstoInDistribution_poisson_pair_of_mixed {M : ℕ → ℕ → ℕ → ℝ}
    (cnt : ∀ {k : ℕ}, ForwardHistory k → ℕ) (lam : ℝ≥0)
    (hM : ∀ {n : ℕ} (hn : 2 ≤ n) (r : ℕ),
      M n r 0 = ∫ h, ((cnt h).descFactorial r : ℝ) ∂(forwardMeasure ⟨n, hn⟩))
    (hsim : ∀ r : ℕ, AsymptoticSim (fun n ↦ M n r 0) ((lam : ℝ) ^ r * (1 / 7 : ℝ) ^ 0)
      (fun n ↦ (n : ℝ) ^ ((0 : ℕ) : ℝ))) :
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ cnt h)
      atTop id forwardMeasure (ProbabilityTheory.poissonMeasure lam) ∧
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ (cnt h : ℝ))
      atTop id forwardMeasure ((ProbabilityTheory.poissonMeasure lam).map Nat.cast) := by
  have ht (r : ℕ) : Tendsto (fun n : NatGe2 ↦ ∫ h, ((cnt h).descFactorial r : ℝ)
        ∂(forwardMeasure n)) atTop (𝓝 ((lam : ℝ) ^ r)) := by
    have hdiv := (asymptoticSim_iff_tendsto_div ((eventually_ge_atTop 1).mono fun n hn ↦
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne')).mp (hsim r)
    simp only [pow_zero, mul_one, Nat.cast_zero, Real.rpow_zero, div_one] at hdiv
    exact (tendsto_natGe2_atTop_iff.mpr hdiv).congr fun ⟨_, hv⟩ ↦ hM hv r
  refine ⟨ProbabilityTheory.tendstoInDistribution_poissonMeasure_of_tendsto_factorialMoment
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
      (fun _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite) fun r ↦ (ht r).congr fun _ ↦ by
        rw [factorialMoment_def]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by
          simp [descPochhammer_eval_eq_descFactorial]),
    tendstoInDistribution_poissonMeasure_of_descFactorial
      (fun _ ↦ Measurable.of_discrete.aemeasurable) lam
      (fun _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite) ht⟩

/-- **Theorem 2(B)** for `(b-ii)` (`ℕ`-valued): `countB2` converges in law to `Poisson(1 / 28)`. -/
theorem tendstoInDistribution_b2_forward :
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ countB2 h)
      atTop id forwardMeasure (ProbabilityTheory.poissonMeasure (1 / 28)) :=
  (tendstoInDistribution_poisson_pair_of_mixed (M := mixedB2Moment) countB2 (1 / 28)
    (fun hn r' ↦ by simpa using mixedB2Moment_of_two_le hn r' 0)
    (fun r' ↦ by simpa using asymptoticSim_mixedB2Moment r' 0)).1

/-- **Theorem 2(B)** for `(b-ii)` (`ℝ`-valued): `countB2` converges in law to
`(poissonMeasure (1 / 28)).map Nat.cast`. -/
theorem tendstoInDistribution_b2_forward_real :
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ (countB2 h : ℝ))
      atTop id forwardMeasure ((ProbabilityTheory.poissonMeasure (1 / 28)).map Nat.cast) :=
  (tendstoInDistribution_poisson_pair_of_mixed (M := mixedB2Moment) countB2 (1 / 28)
    (fun hn r' ↦ by simpa using mixedB2Moment_of_two_le hn r' 0)
    (fun r' ↦ by simpa using asymptoticSim_mixedB2Moment r' 0)).2

/-- **Theorem 2(B)** for `(b-iii)` (`ℕ`-valued): `countB3` converges in law to `Poisson(1 / 56)`. -/
theorem tendstoInDistribution_b3_forward :
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ countB3 h)
      atTop id forwardMeasure (ProbabilityTheory.poissonMeasure (1 / 56)) :=
  (tendstoInDistribution_poisson_pair_of_mixed (M := mixedB3Moment) countB3 (1 / 56)
    (fun hn r' ↦ by simpa using mixedB3Moment_of_two_le hn r' 0)
    (fun r' ↦ by simpa using asymptoticSim_mixedB3Moment r' 0)).1

/-- **Theorem 2(B)** for `(b-iii)` (`ℝ`-valued): `countB3` converges in law to
`(poissonMeasure (1 / 56)).map Nat.cast`. -/
theorem tendstoInDistribution_b3_forward_real :
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ (countB3 h : ℝ))
      atTop id forwardMeasure ((ProbabilityTheory.poissonMeasure (1 / 56)).map Nat.cast) :=
  (tendstoInDistribution_poisson_pair_of_mixed (M := mixedB3Moment) countB3 (1 / 56)
    (fun hn r' ↦ by simpa using mixedB3Moment_of_two_le hn r' 0)
    (fun r' ↦ by simpa using asymptoticSim_mixedB3Moment r' 0)).2

end Papers.arxiv_2204_07676
