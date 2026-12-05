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
# Sporadic Height-2 Patterns `(b-iv)` and `(b-v)`: Moment Recurrence and Poisson Limit Laws

This module formalizes Section 3 of Fuchs–Liu–Yu (`arXiv:2204.07676v1`) for the non-overlapping
sporadic height-`2` patterns `(b-iv)` and `(b-v)` (`countB4` and `countB5`):
1. Exact two-type step-transition partition sum and falling-factorial reduction
   `sum_step_algebra_family2` (Tables 3–4, , ).
2. Mixed falling-factorial/power moments `mixedB4Moment` and `mixedB5Moment` with exact one-step
   recurrences `rec_mixedB4Moment` (Lemma 6) and `rec_mixedB5Moment`.
3. Lexicographic moment pumping `asymptoticSim_mixedB4Moment` (`(1 / 14)^r (1 / 7)^s n^s`) and
   `asymptoticSim_mixedB5Moment` (`(1 / 28)^r (1 / 7)^s n^s`).
4. Poisson limit laws (Theorem 2(B)) for `countB4` (`Poisson(1 / 14)`) and `countB5`
   (`Poisson(1 / 28)`), both `ℕ`-valued (`tendstoInDistribution_b4_forward`,
   `tendstoInDistribution_b5_forward`) and `ℝ`-valued (`tendstoInDistribution_b4_forward_real`,
   `tendstoInDistribution_b5_forward_real`).

## Main declarations

* `fam2Lam1`, `fam2Lam2`, `mixedB4Moment`, `mixedB4Moment_def`, `mixedB4Moment_of_two_le`,
  `mixedB4Moment_zero_left`, `rec_mixedB4Moment`, `asymptoticSim_mixedB4Moment`, `mixedB5Moment`,
  `mixedB5Moment_def`, `mixedB5Moment_of_two_le`, `mixedB5Moment_zero_left`, `rec_mixedB5Moment`,
  `asymptoticSim_mixedB5Moment`, `tendstoInDistribution_b4_forward`,
  `tendstoInDistribution_b4_forward_real`, `tendstoInDistribution_b5_forward`,
  `tendstoInDistribution_b5_forward_real`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`): Section 1
(, part `(B)`, cases `(b-iv)` and `(b-v)`) and Section 3 Poisson Limit Laws
(Tables 3–4 , , Lemma 6, , and
Theorem 2(B)).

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
private lemma parents_retic (p1 p2 : Lineage) : (EventRecord.retic p1 p2).parents = [p1, p2] := rfl
private lemma outSlots_of_isRetic {ev : EventRecord} (hr : ev.isRetic = true) :
    ev.outSlots = [.o0, .mid, .o1] := by
  cases ev with | initBranch | branch _ => simp at hr | retic _ _ => exact outSlots_retic _ _
private lemma mk_extLineages_eq_extEventIdx {n : ℕ} (h : ForwardHistory n) (i : Fin n) :
    (⟨(h.extLineages i).1, h.extLineages_fst_lt i⟩ : Fin (n - 1)) = extEventIdx h i :=
  Fin.ext (extEventIdx_val h i).symm
private lemma slot_mem_retic_of_isRetic {ev : EventRecord} (hr : ev.isRetic = true)
    {s : LineageSlot} (hv : ev.validSlot s = true) : s = .o0 ∨ s = .mid ∨ s = .o1 := by
  cases ev with | initBranch | branch _ => simp at hr | retic _ _ =>
    cases s with | b0 | b1 => exact False.elim (Bool.false_ne_true hv) | _ => simp

private lemma false_of_trident_valid_not_ext {n : ℕ} (h : ForwardHistory n) {e1 : Fin (n - 1)}
    {s : LineageSlot} (ht : isTrident h e1 = true) (hv : (h.events e1).validSlot s = true)
    (hn : isExt h (e1.val, s) = false) : False := by
  obtain ⟨hr, ho0, hmid, ho1⟩ := (isTrident_eq_true_iff h e1).mp ht
  rcases slot_mem_retic_of_isRetic hr hv with rfl | rfl | rfl <;>
    exact Bool.false_ne_true (hn.symm.trans (by assumption))

private lemma not_isExt_of_parent {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1))
    {l : Lineage} (hl : l ∈ (h.events e).parents) : isExt h l = false := by
  induction h with
  | init =>
    rw [show e = ⟨0, by omega⟩ from Fin.ext (by omega), ForwardHistory.events_init,
      parents_initBranch] at hl; simp at hl
  | @step k h p ih =>
    rcases p with ⟨i, j⟩; have hk := h.two_le; by_cases he : e.val < k - 1
    · rw [ForwardHistory.events_step_lt h i j e he] at hl
      exact isExt_step_of_not_isExt h i j
        (Nat.lt_trans (h.event_parent_lt ⟨e.val, he⟩ hl) he) (ih ⟨e.val, he⟩ hl)
    · rw [show e = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp only; omega),
        ForwardHistory.events_step_last] at hl
      split_ifs at hl with hij
      · rw [parents_branch, List.mem_singleton] at hl; rw [hl, isExt_step_extLineages]; simp
      · rw [parents_retic, List.mem_cons, List.mem_singleton] at hl
        rcases hl with rfl | rfl <;> rw [isExt_step_extLineages] <;> simp

private lemma parent_unique_retic {n : ℕ} (h : ForwardHistory n) {e1 e2 : Fin (n - 1)}
    {l a1 a2 b1 b2 : Lineage} (h1 : h.events e1 = .retic a1 a2) (hl1 : l = a1 ∨ l = a2)
    (h2 : h.events e2 = .retic b1 b2) (hl2 : l = b1 ∨ l = b2) : e1 = e2 := by
  have hmem : l ∈ (h.events e1).parents := by rw [h1, parents_retic]; simp [hl1]
  obtain ⟨_, _, huniq⟩ := h.lineage_unique_consumer
    ⟨l.1, Nat.lt_trans (h.event_parent_lt e1 hmem) e1.isLt⟩ l.2 (h.event_parent_validSlot e1 hmem)
  have hr1 : (h.events e1).isRetic = true := by rw [h1]; rfl
  have hr2 : (h.events e2).isRetic = true := by rw [h2]; rfl
  let mkV (e : Fin (n - 1)) (hr : (h.events e).isRetic = true) {u v : Lineage}
      (he : h.events e = .retic u v) (hl : l = u ∨ l = v) :
      {x : ForwardHistory.ForwardVertex h // h.consumes l x} :=
    if hlu : l = u then ⟨⟨.reticLeft e, hr⟩, ⟨v, hlu ▸ he⟩⟩
    else ⟨⟨.reticRight e, hr⟩, ⟨u, (hl.resolve_left hlu) ▸ he⟩⟩
  have hv := (huniq (mkV e1 hr1 h1 hl1).1 (mkV e1 hr1 h1 hl1).2).trans
    (huniq (mkV e2 hr2 h2 hl2).1 (mkV e2 hr2 h2 hl2).2).symm
  dsimp only [mkV] at hv; split_ifs at hv <;> cases congrArg Subtype.val hv <;> rfl

private lemma integral_forwardMeasure_finset_sum {ι : Type*} (n : NatGe2) (s : Finset ι)
    (f : ι → ForwardHistory n.1 → ℝ) :
    ∫ h, (∑ i ∈ s, f i h) ∂(forwardMeasure n) = ∑ i ∈ s, ∫ h, f i h ∂(forwardMeasure n) := by
  simp only [integral_forwardMeasure_eq_sum]; rw [Finset.sum_comm, Finset.sum_div]
private lemma sum_eq_card_mul_of_eq {α : Type*} (s : Finset α) {f : α → ℝ} {c : ℝ}
    (hf : ∀ x ∈ s, f x = c) : (∑ x ∈ s, f x) = (s.card : ℝ) * c := by
  rw [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul]

private lemma card_filter_eq_of_fiber {α β : Type*} [Fintype β]
    (S : Finset α) (P : α → β → Prop) [∀ a, DecidablePred (P a)] (A : Finset β) (c : ℕ)
    (hA : ∀ b, b ∈ A ↔ ∃ a ∈ S, P a b) (hdisj : ∀ a₁ a₂ b, P a₁ b → P a₂ b → a₁ = a₂)
    (hfiber : ∀ a ∈ S, (Finset.univ.filter (P a)).card = c) : A.card = c * S.card := by
  classical
  have hbi : A = S.biUnion fun a ↦ Finset.univ.filter (P a) := by
    ext b; simp only [hA, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hbi, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro a₁ _ a₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    exact fun b h1 h2 ↦ hne (hdisj a₁ a₂ b (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)

private lemma card_erase1_cast {α : Type*} [DecidableEq α] {S : Finset α} {x : α} (hx : x ∈ S) :
    ((S.erase x).card : ℝ) = (S.card : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩), Nat.cast_one]
private lemma card_erase2_cast {α : Type*} [DecidableEq α] {S : Finset α} {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    (((S.erase x).erase y).card : ℝ) = (S.card : ℝ) - 2 := by
  have h2 : 2 ≤ S.card := (Finset.card_pair hne).symm.trans_le
    (Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩))
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hy⟩), Finset.card_erase_of_mem hx,
    Nat.cast_sub (by omega : 1 ≤ S.card - 1), Nat.cast_sub (by omega : 1 ≤ S.card)]; push_cast; ring
private lemma card_erase_opt_pair {α : Type*} [DecidableEq α] (S : Finset α) (o1 o2 : Option α) :
    S.filter (fun e ↦ o1 ≠ some e ∧ o2 ≠ some e) =
      let S1 := match o1 with | none => S | some e1 => S.erase e1
      match o2 with | none => S1 | some e2 => S1.erase e2 := by
  rcases o1 with _ | e1 <;> rcases o2 with _ | e2 <;> ext e <;> simp [Finset.mem_erase] <;> tauto
private lemma mul_sub1_cast (c : ℕ) : (c : ℝ) * ((c - 1 : ℕ) : ℝ) = (c : ℝ) * ((c : ℝ) - 1) := by
  rcases eq_or_ne c 0 with rfl | _; · simp
  · rw [Nat.cast_sub (by omega : 1 ≤ c)]; push_cast; ring
private lemma mul_sub3_cast (c : ℕ) :
    (c : ℝ) * ((3 * c - 3 : ℕ) : ℝ) = 3 * (c : ℝ) * ((c : ℝ) - 1) := by
  rcases eq_or_ne c 0 with rfl | _; · simp
  · rw [Nat.cast_sub (by omega : 3 ≤ 3 * c)]; push_cast; ring
private lemma sub_mul_sub_one_cast (n m : ℕ) (h : m ≤ n) :
    ((n : ℝ) - (m : ℝ)) * ((n - m - 1 : ℕ) : ℝ) =
      ((n : ℝ) - (m : ℝ)) * ((n : ℝ) - (m : ℝ) - 1) := by
  rcases eq_or_ne m n with rfl | _; · simp
  · rw [Nat.cast_sub (by omega : 1 ≤ n - m), Nat.cast_sub h]; push_cast; ring
private lemma ne_of_opt_eq_none {α β : Type*} {f : α → Option β} {i j : α} {b : β}
    (h1 : f i = some b) (h2 : f j = none) : i ≠ j := fun hc ↦ by cases hc; cases h1.symm.trans h2

private lemma cast_succ_descFactorial (c r : ℕ) : ((c + 1).descFactorial r : ℝ) =
    (c.descFactorial r : ℝ) + (r : ℝ) * (c.descFactorial (r - 1) : ℝ) := by
  rcases r with _ | k; · simp
  by_cases hk : k ≤ c
  · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Nat.add_sub_cancel, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_sub hk]; push_cast; ring
  · rw [Nat.add_sub_cancel, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c < k + 1),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c + 1 < k + 1),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c < k)]; simp
private lemma cast_mul_descFactorial (c r : ℕ) : (c : ℝ) * (c.descFactorial r : ℝ) =
    (c.descFactorial (r + 1) : ℝ) + (r : ℝ) * (c.descFactorial r : ℝ) := by
  by_cases hr : r ≤ c
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hr]; ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c < r),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c < r + 1)]; simp
private lemma cast_mul_pred_mul_descFactorial (c r : ℕ) :
    (r : ℝ) * (c : ℝ) * (c.descFactorial (r - 1) : ℝ) =
      (r : ℝ) * (c.descFactorial r : ℝ) +
        (r : ℝ) * ((r : ℝ) - 1) * (c.descFactorial (r - 1) : ℝ) := by
  rcases r with _ | k; · simp
  have hm := cast_mul_descFactorial c k; rw [Nat.add_sub_cancel]; push_cast
  linear_combination ((k : ℝ) + 1) * hm
private lemma cast_mul_pred_descFactorial (c r : ℕ) :
    (c : ℝ) * ((c - 1).descFactorial r : ℝ) = ((c : ℝ) - (r : ℝ)) * (c.descFactorial r : ℝ) := by
  rcases r with _ | k; · simp
  rcases c with _ | b
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 0 < k + 1)]; simp
  · have hsucc : ((b + 1 : ℕ) : ℝ) * (b.descFactorial (k + 1) : ℝ) =
        ((b + 1).descFactorial (k + 2) : ℝ) := mod_cast (Nat.succ_descFactorial_succ b (k + 1)).symm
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
    rw [show ((b + 2 : ℕ) : ℝ) * (((b + 2 : ℕ) : ℝ) - 1) * (b.descFactorial (k + 1) : ℝ) =
      ((b + 2 : ℕ) : ℝ) * (((b + 1 : ℕ) : ℝ) * (b.descFactorial (k + 1) : ℝ)) by push_cast; ring,
      h1, mul_left_comm ((b + 2 : ℕ) : ℝ), h2]; push_cast; ring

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
    rw [show s + 3 = k + (s + 1) + (2 - k) by omega, Finset.sum_range_add, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s := Finset.range k) fun j hj ↦ by
        simp [show ¬(k ≤ j) from by have := Finset.mem_range.mp hj; omega],
      Finset.sum_eq_zero (s := Finset.range (2 - k)) fun j _ ↦ by
        simp only [show k ≤ k + (s + 1) + j by omega, ↓reduceIte,
          show k + (s + 1) + j - k = s + 1 + j by omega,
          Nat.choose_eq_zero_of_lt (by omega : s < s + 1 + j), Nat.cast_zero, zero_mul],
      zero_add, add_zero, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [show k ≤ k + j by omega, ↓reduceIte, Nat.add_sub_cancel_left, pow_add]; ring
  rw [show (T + δ) ^ s * (A + B * T + C * T ^ 2) = (T + δ) ^ s * (A * T ^ 0) +
      (T + δ) ^ s * (B * T ^ 1) + (T + δ) ^ s * (C * T ^ 2) by ring,
    hpow 0 (by omega) A, hpow 1 (by omega) B, hpow 2 (by omega) C,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [quadShiftCoeff, Nat.zero_le, ↓reduceIte, Nat.sub_zero]; split_ifs <;> ring

private def triQuadCoeff (am bm cm a0 b0 c0 ap bp cp : ℝ) (s j : ℕ) : ℝ :=
  quadShiftCoeff (-1) am bm cm s j + quadShiftCoeff 0 a0 b0 c0 s j + quadShiftCoeff 1 ap bp cp s j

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
  simp only [← add_mul]
  change (∑ j ∈ Finset.range (s + 3),
    triQuadCoeff am bm cm a0 b0 c0 ap bp cp s j * T ^ j) = _
  rw [show s + 3 = s + 2 + 1 by omega, Finset.sum_range_succ,
    show s + 2 = s + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    show triQuadCoeff am bm cm a0 b0 c0 ap bp cp s (s + 2) = 0 by
      dsimp only [triQuadCoeff, quadShiftCoeff]
      simp only [Nat.choose_eq_zero_of_lt (by omega : s < s + 2), show 1 ≤ s + 2 by omega,
        Nat.choose_eq_zero_of_lt (by omega : s < s + 2 - 1), show 2 ≤ s + 2 by omega, ↓reduceIte,
        Nat.add_sub_cancel, Nat.choose_self, Nat.sub_self, pow_zero]; linear_combination hc2,
    show triQuadCoeff am bm cm a0 b0 c0 ap bp cp s (s + 1) = 0 by
      rcases s with _ | k <;> dsimp only [triQuadCoeff, quadShiftCoeff]
      · simp at hc1 ⊢; linear_combination hc1
      · simp only [Nat.choose_eq_zero_of_lt (by omega : k + 1 < k + 2), show 1 ≤ k + 2 by omega,
          show 2 ≤ k + 2 by omega, ↓reduceIte, show k + 1 + 1 - 1 = k + 1 by omega,
          show k + 1 + 1 - 2 = k by omega, Nat.choose_self, Nat.sub_self, pow_zero,
          show k + 1 - k = 1 by omega, pow_one, Nat.choose_succ_self_right]
        linear_combination hc1,
    show triQuadCoeff am bm cm a0 b0 c0 ap bp cp s s = K by
      rcases s with _ | _ | k <;> dsimp only [triQuadCoeff, quadShiftCoeff]
      · simp at hc0 ⊢; linear_combination hc0
      · simp only [show 1 ≤ 1 by omega, show ¬(2 ≤ 1) by omega, ↓reduceIte, Nat.choose_self,
          Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one]
        simp only [show (1 : ℕ).choose 2 = 0 by decide, Nat.cast_zero, zero_mul, add_zero] at hc0
        linear_combination hc0
      · have hch2 : ((k + 2).choose k : ℝ) = ((k + 2).choose 2 : ℝ) :=
          mod_cast Nat.choose_symm (by omega : 2 ≤ k + 2)
        simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ↓reduceIte, Nat.choose_self,
          Nat.sub_self, pow_zero, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
          show k + 2 - (k + 1) = 1 by omega, show k + 2 - k = 2 by omega, pow_one,
          Nat.choose_succ_self_right, hch2]; linear_combination hc0]; ring

/-! ### 1. Mixed-Moment Coefficients, Falling-Factorial Algebra, and Family 2 Pattern Helpers -/

/-- Coefficients `λ_{j, 1}` in the lower-order sum of the Family 2 (`(b-iv)`, `(b-v)`)
mixed-moment recurrence (Lemma 6, `pattern-RTCN-sub.tex:422-431`). -/
def fam2Lam1 (r s j : ℕ) : ℝ :=
  triQuadCoeff 0 0 0 (1 - 6 * (r : ℝ)) 6 0 (-(2 * (r : ℝ) + 1)) (-6) 0 s j
/-- Coefficients `λ_{j, 2}` in the lower-order sum of the Family 2 (`(b-iv)`, `(b-v)`)
mixed-moment recurrence (Lemma 6, `pattern-RTCN-sub.tex:422-431`). -/
def fam2Lam2 (r s j : ℕ) : ℝ :=
  triQuadCoeff (9 * (r : ℝ) ^ 2 + 6 * (r : ℝ)) (-18 * (r : ℝ) - 6) 9
    (6 * (r : ℝ) ^ 2 - 7 * (r : ℝ)) (12 * (r : ℝ) + 3) (-18)
    ((r : ℝ) ^ 2 + (r : ℝ)) (6 * (r : ℝ) + 3) 9 s j

private def optPairDrop {n : ℕ} (o1 o2 : Option (Fin (n - 1))) : ℝ := match o1, o2 with
  | none, none => 0 | some _, none | none, some _ => 1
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

private noncomputable def stepG (a_nat r s : ℕ) (x t : ℝ) : ℝ :=
  (if x = (a_nat : ℝ) then (a_nat.descFactorial r : ℝ) else
    if x = (a_nat : ℝ) - 1 then ((a_nat - 1).descFactorial r : ℝ) else
    if x = (a_nat : ℝ) - 2 then ((a_nat - 2).descFactorial r : ℝ) else
    ((a_nat + 1).descFactorial r : ℝ)) * t ^ s

private lemma g_descFac_eval_helpers (a_nat r s : ℕ) :
    (∀ t : ℝ, stepG a_nat r s (a_nat : ℝ) t = (a_nat.descFactorial r : ℝ) * t ^ s) ∧
    (∀ t : ℝ, (a_nat : ℝ) * stepG a_nat r s ((a_nat : ℝ) - 1) t =
      ((a_nat : ℝ) - (r : ℝ)) * (a_nat.descFactorial r : ℝ) * t ^ s) ∧
    (∀ t : ℝ, (a_nat : ℝ) * ((a_nat : ℝ) - 1) * stepG a_nat r s ((a_nat : ℝ) - 2) t =
      ((a_nat : ℝ) - (r : ℝ)) * ((a_nat : ℝ) - (r : ℝ) - 1) *
        (a_nat.descFactorial r : ℝ) * t ^ s) ∧
    (∀ t : ℝ, stepG a_nat r s ((a_nat : ℝ) + 1) t =
      ((a_nat.descFactorial r : ℝ) + (r : ℝ) * (a_nat.descFactorial (r - 1) : ℝ)) * t ^ s) := by
  refine ⟨fun t ↦ by simp [stepG], fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [stepG, ite_eq_right (by linarith), ite_eq_left rfl]
    rcases eq_or_ne a_nat 0 with rfl | _
    · rcases r with _ | k <;> simp
    · linear_combination (t ^ s) * cast_mul_pred_descFactorial a_nat r
  · rw [stepG, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left rfl]
    rcases a_nat with _ | _ | k
    · rcases r with _ | j <;> simp
    · rcases r with _ | _ | j <;> simp
    · have h := cast_mul_sub_one_pred2_descFactorial (k + 2) r
      rw [show k + 1 + 1 = k + 2 by omega] at *; push_cast at h ⊢; linear_combination (t ^ s) * h
  · rw [stepG, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), cast_succ_descFactorial]

private lemma sum_step_algebra_family2 {n c₂ r s : ℕ} (a_nat b_nat : ℕ) :
    let a : ℝ := a_nat; let b : ℝ := b_nat; let T : ℝ := a + b; let u : ℝ := (n : ℝ) - 4 * a - 3 * b
    let g := stepG a_nat r s
    9 * a * (a - 1) * g (a - 2) (T - 1) + 6 * a * (a - 1) * g (a - 2) T +
    a * (a - 1) * g (a - 2) (T + 1) + (3 * a + 18 * a * b) * g (a - 1) (T - 1) +
    ((13 - (c₂ : ℝ)) * a + 6 * a * b + 6 * a * u) * g (a - 1) T + 2 * a * u * g (a - 1) (T + 1) +
    (3 * b + 9 * b * (b - 1)) * g a (T - 1) +
    ((6 - (c₂ : ℝ)) * b + 6 * b * u + u + (c₂ : ℝ) * a) * g a T +
    u * (u - 1) * g a (T + 1) + (c₂ : ℝ) * b * g (a + 1) T =
      ((n : ℝ) - 4 * (r : ℝ) - 3 * (s : ℝ)) ^ 2 * ((a_nat.descFactorial r : ℝ) * T ^ s) +
      (c₂ : ℝ) * (r : ℝ) * (a_nat.descFactorial (r - 1) : ℝ) * T ^ (s + 1) -
      (c₂ : ℝ) * (r : ℝ) * ((r : ℝ) - 1) * (a_nat.descFactorial (r - 1) : ℝ) * T ^ s +
      ∑ j ∈ Finset.range s,
        ((s.choose j : ℝ) * (n : ℝ) ^ 2 + fam2Lam1 r s j * (n : ℝ) + fam2Lam2 r s j) *
          ((a_nat.descFactorial r : ℝ) * T ^ j) := by
  intro a b T u g; obtain ⟨hg_0, hg_m1, hg_m2, hg_p1⟩ := g_descFac_eval_helpers a_nat r s
  let X0 : ℝ := a_nat.descFactorial r; let nr : ℝ := n; let rr : ℝ := r
  have hquad := triQuad_expand (am := 9 * rr ^ 2 + 6 * rr) (bm := -18 * rr - 6) (cm := 9)
    (a0 := (1 - 6 * rr) * nr + 6 * rr ^ 2 - 7 * rr) (b0 := 6 * nr + 12 * rr + 3) (c0 := -18)
    (ap := nr ^ 2 - (2 * rr + 1) * nr + rr ^ 2 + rr) (bp := -6 * nr + 6 * rr + 3) (cp := 9)
    (K := (nr - 4 * rr - 3 * (s : ℝ)) ^ 2) (T := T) (s := s) (by ring) (by ring) (by
      have hch2 : ((s.choose 2 : ℕ) : ℝ) * 2 = (s : ℝ) * ((s : ℝ) - 1) := by
        rw [Nat.cast_choose_two]; ring
      linear_combination 9 * hch2)
  have hsum_eq : (∑ j ∈ Finset.range s, triQuadCoeff (9 * rr ^ 2 + 6 * rr) (-18 * rr - 6) 9
        ((1 - 6 * rr) * nr + 6 * rr ^ 2 - 7 * rr) (6 * nr + 12 * rr + 3) (-18)
        (nr ^ 2 - (2 * rr + 1) * nr + rr ^ 2 + rr) (-6 * nr + 6 * rr + 3) 9 s j * T ^ j) * X0 =
      ∑ j ∈ Finset.range s,
        ((s.choose j : ℝ) * nr ^ 2 + fam2Lam1 r s j * nr + fam2Lam2 r s j) * (X0 * T ^ j) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [triQuadCoeff, fam2Lam1, fam2Lam2, nr, rr]
    by_cases h1 : 1 ≤ j <;> by_cases h2 : 2 ≤ j <;> simp [quadShiftCoeff, h1, h2] <;> ring
  have haXm1 := cast_mul_pred_mul_descFactorial a_nat r
  have hm2_1 := hg_m2 (T - 1); have hm2_0 := hg_m2 T; have hm2_p := hg_m2 (T + 1)
  have hm1_1 := hg_m1 (T - 1); have hm1_0 := hg_m1 T; have hm1_p := hg_m1 (T + 1)
  dsimp only [g]; rw [hg_0 (T - 1), hg_0 T, hg_0 (T + 1), hg_p1 T, pow_succ' T s]
  dsimp only [T, u, nr, rr, X0] at hquad hsum_eq hm2_1 hm2_0 hm2_p hm1_1 hm1_0 hm1_p ⊢
  linear_combination 9 * hm2_1 + 6 * hm2_0 + hm2_p + (3 + 18 * b) * hm1_1 +
    ((13 - (c₂ : ℝ)) + 6 * b + 6 * (n - 4 * a - 3 * b)) * hm1_0 +
    2 * (n - 4 * a - 3 * b) * hm1_p + (a_nat.descFactorial r : ℝ) * hquad + hsum_eq -
    (c₂ : ℝ) * (a + b) ^ s * haXm1

private inductive Fam2Mode : Type | b4 | b5 deriving DecidableEq
private def fam2SlotsOk : Fam2Mode → LineageSlot → LineageSlot → Bool
  | .b4, s1a, s1b => (s1a.isOuter && s1b.isMid) || (s1a.isMid && s1b.isOuter)
  | .b5, s1a, s1b => s1a.isOuter && s1b.isOuter
private def fam2C2 : Fam2Mode → ℕ | .b4 => 4 | .b5 => 2

private def isPatternFam2 (m : Fam2Mode) {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1)) : Bool :=
  match isTrident h e, h.events e with
  | true, .retic (e1a, s1a) (e1b, s1b) =>
    if he1 : e1a < n - 1 then decide (e1a = e1b) && (h.events ⟨e1a, he1⟩).isRetic &&
      fam2SlotsOk m s1a s1b && restExt h ⟨e1a, he1⟩ [s1a, s1b] else false
  | _, _ => false

private def countFam2 (m : Fam2Mode) {n : ℕ} (h : ForwardHistory n) : ℕ :=
  ∑ e, if isPatternFam2 m h e then 1 else 0

private lemma isPatternFam2_b4 {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1)) :
    isPatternFam2 .b4 h e = isPatternB4 h e := by
  dsimp only [isPatternFam2, fam2SlotsOk]; rw [isPatternB4_def]; rfl
private lemma isPatternFam2_b5 {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1)) :
    isPatternFam2 .b5 h e = isPatternB5 h e := by
  dsimp only [isPatternFam2, fam2SlotsOk]; rw [isPatternB5_def]; simp only [Bool.and_assoc]; rfl
private lemma countFam2_b4 {n : ℕ} (h : ForwardHistory n) : countFam2 .b4 h = countB4 h := by
  rw [countB4_def]; exact Finset.sum_congr rfl fun e _ ↦ by rw [isPatternFam2_b4]
private lemma countFam2_b5 {n : ℕ} (h : ForwardHistory n) : countFam2 .b5 h = countB5 h := by
  rw [countB5_def]; exact Finset.sum_congr rfl fun e _ ↦ by rw [isPatternFam2_b5]
private lemma isPatternFam2_def (m : Fam2Mode) {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1)) :
    isPatternFam2 m h e = match isTrident h e, h.events e with
      | true, .retic (e1a, s1a) (e1b, s1b) => if he1 : e1a < n - 1 then decide (e1a = e1b) &&
          (h.events ⟨e1a, he1⟩).isRetic && fam2SlotsOk m s1a s1b &&
          restExt h ⟨e1a, he1⟩ [s1a, s1b] else false
      | _, _ => false := rfl

private lemma isPatternFam2_spec {m : Fam2Mode} {n : ℕ} {h : ForwardHistory n}
    {e : Fin (n - 1)} (he : isPatternFam2 m h e = true) :
    ∃ (e1 : Fin (n - 1)) (s1a s1b : LineageSlot),
      h.events e = .retic (e1.val, s1a) (e1.val, s1b) ∧ s1a ≠ s1b ∧ isTrident h e = true ∧
      (h.events e1).isRetic = true ∧ fam2SlotsOk m s1a s1b = true ∧
      restExt h e1 [s1a, s1b] = true ∧ e1.val < e.val ∧
      (h.events e1).validSlot s1a = true ∧ (h.events e1).validSlot s1b = true ∧
      isExt h (e1.val, s1a) = false ∧ isExt h (e1.val, s1b) = false := by
  rw [isPatternFam2_def] at he
  cases ht : isTrident h e <;> simp only [ht] at he; · simp at he
  cases hev : h.events e with
  | initBranch | branch _ => simp [hev] at he
  | retic p1 p2 =>
    rcases p1 with ⟨e1a, s1a⟩; rcases p2 with ⟨e1b, s1b⟩
    have hm1 : (e1a, s1a) ∈ (h.events e).parents := by rw [hev, parents_retic]; simp
    have hm2 : (e1b, s1b) ∈ (h.events e).parents := by rw [hev, parents_retic]; simp
    have he1_lt : e1a < n - 1 := Nat.lt_trans (h.event_parent_lt e hm1) e.isLt
    simp only [hev, he1_lt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨⟨rfl, hr1⟩, hsok⟩, hre⟩ := he
    exact ⟨⟨e1a, he1_lt⟩, s1a, s1b, rfl, fun hc ↦ h.event_retic_parents_ne e hev (Prod.ext rfl hc),
      rfl, hr1, hsok, hre, h.event_parent_lt e hm1, h.event_parent_validSlot e hm1,
      h.event_parent_validSlot e hm2, not_isExt_of_parent h e hm1, not_isExt_of_parent h e hm2⟩

private def ownsFam2 (m : Fam2Mode) {n : ℕ} (h : ForwardHistory n)
    (e : Fin (n - 1)) (l : Lineage) : Bool := match isPatternFam2 m h e, h.events e with
  | true, .retic (e1a, _) _ => decide (l.1 = e.val ∨ l.1 = e1a) | _, _ => false
private lemma ownsFam2_def (m : Fam2Mode) {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1))
    (l : Lineage) : ownsFam2 m h e l = match isPatternFam2 m h e, h.events e with
      | true, .retic (e1a, _) _ => decide (l.1 = e.val ∨ l.1 = e1a) | _, _ => false := rfl

private lemma ownsFam2_inj {m : Fam2Mode} {n : ℕ} {h : ForwardHistory n}
    {e e' : Fin (n - 1)} {i : Fin n} (he : isPatternFam2 m h e = true)
    (he' : isPatternFam2 m h e' = true) (h1 : ownsFam2 m h e (h.extLineages i) = true)
    (h2 : ownsFam2 m h e' (h.extLineages i) = true) : e = e' := by
  obtain ⟨e1, s1a, s1b, hev, _, ht, hr1, _, hre, _, hva, _, hna, _⟩ := isPatternFam2_spec he
  obtain ⟨e1', s1a', _, hev', _, ht', _, _, _, _, hva', _, hna', _⟩ := isPatternFam2_spec he'
  simp only [ownsFam2_def, he, he', hev, hev', decide_eq_true_eq] at h1 h2
  rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
  · exact Fin.ext (h1a.symm.trans h2a)
  · exact False.elim (false_of_trident_valid_not_ext h
      ((Fin.ext (h1a.symm.trans h2b) : e = e1') ▸ ht) hva' hna')
  · exact False.elim (false_of_trident_valid_not_ext h
      ((Fin.ext (h1b.symm.trans h2a) : e1 = e') ▸ ht') hva hna)
  · have hEq : e1 = e1' := Fin.ext (h1b.symm.trans h2b); subst hEq
    have hmem : s1a' = s1a ∨ s1a' = s1b := by
      by_contra hnot; push Not at hnot
      have hm : s1a' ∈ (h.events e1).outSlots := by
        rw [outSlots_of_isRetic hr1]
        rcases slot_mem_retic_of_isRetic hr1 hva' with rfl | rfl | rfl <;> simp
      rw [(restExt_eq_true_iff h e1 [s1a, s1b]).mp hre s1a' hm (by simp [hnot.1, hnot.2])] at hna'
      cases hna'
    exact parent_unique_retic h hev (by rcases hmem with rfl | rfl <;> simp) hev' (Or.inl rfl)

private lemma ownsFam2_eq_false_of_not_pattern {m : Fam2Mode} {n : ℕ} {h : ForwardHistory n}
    {e : Fin (n - 1)} (he : isPatternFam2 m h e = true) {k : Fin n}
    (ht : isTrident h (extEventIdx h k) = true)
    (hnp : isPatternFam2 m h (extEventIdx h k) = false) :
    ownsFam2 m h e (h.extLineages k) = false := by
  obtain ⟨e1, _, _, hev, _, _, _, _, _, _, hva, _, hna, _⟩ := isPatternFam2_spec he
  simp only [ownsFam2_def, he, hev, decide_eq_false_iff_not, not_or]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · rw [(Fin.ext (by simpa [extEventIdx_val] using hf) : extEventIdx h k = e), he] at hnp; cases hnp
  · exact false_of_trident_valid_not_ext h
      ((Fin.ext (by simpa [extEventIdx_val] using hf) : extEventIdx h k = e1) ▸ ht) hva hna

private lemma card_fiber_retic_rest2 {n : ℕ} (h : ForwardHistory n) {e1 : Fin (n - 1)}
    {s1a s1b : LineageSlot} (hr : (h.events e1).isRetic = true) (hne : s1a ≠ s1b)
    (hva : (h.events e1).validSlot s1a = true) (hvb : (h.events e1).validSlot s1b = true)
    (hre : restExt h e1 [s1a, s1b] = true)
    (hna : isExt h (e1.val, s1a) = false) (hnb : isExt h (e1.val, s1b) = false) :
    (Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e1)).card = 1 := by
  have hout := outSlots_of_isRetic hr; have hre' := (restExt_eq_true_iff h e1 [s1a, s1b]).mp hre
  have hone (sC : LineageSlot) (hCa : sC ≠ s1a) (hCb : sC ≠ s1b) (hmC : sC ∈ (h.events e1).outSlots)
      (h3 : ∀ s, s = .o0 ∨ s = .mid ∨ s = .o1 → s ≠ sC → s = s1a ∨ s = s1b) :
      (Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e1)).card = 1 := by
    have heC := hre' sC hmC (by simp [hCa, hCb]); let iC := extIndexOf h (e1.val, sC) heC
    rw [show Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e1) = {iC} by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hi ↦ ?_, fun hi ↦ by rw [hi]; simp [iC]⟩
      have hvi := h.extLineages_validSlot i; rw [mk_extLineages_eq_extEventIdx h i, hi] at hvi
      have hfst : (h.extLineages i).1 = e1.val := by rw [← extEventIdx_val, hi]
      by_cases hC : (h.extLineages i).2 = sC
      · exact ((extIndexOf_eq_iff h _ heC i).mpr (Prod.ext hfst hC)).symm
      · rcases h3 _ (slot_mem_retic_of_isRetic hr hvi) hC with ha | hb
        · rw [(isExt_eq_true_iff h _).mpr ⟨i, Prod.ext hfst ha⟩] at hna; cases hna
        · rw [(isExt_eq_true_iff h _).mpr ⟨i, Prod.ext hfst hb⟩] at hnb; cases hnb]
    exact Finset.card_singleton iC
  rcases slot_mem_retic_of_isRetic hr hva with rfl | rfl | rfl <;>
    rcases slot_mem_retic_of_isRetic hr hvb with rfl | rfl | rfl <;> first
    | exact absurd rfl hne
    | exact hone .o1 (by decide) (by decide) (by rw [hout]; simp)
        (by rintro _ (rfl|rfl|rfl) <;> simp)
    | exact hone .mid (by decide) (by decide) (by rw [hout]; simp)
        (by rintro _ (rfl|rfl|rfl) <;> simp)
    | exact hone .o0 (by decide) (by decide) (by rw [hout]; simp)
        (by rintro _ (rfl|rfl|rfl) <;> simp)

private lemma trident_ext_triple {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    (ht : isTrident h e = true) :
    ∃ i0 i1 i2 : Fin n, i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
      extEventIdx h i0 = e ∧ extEventIdx h i1 = e ∧ extEventIdx h i2 = e ∧
      h.extLineages i0 = (e.val, .o0) ∧ h.extLineages i1 = (e.val, .mid) ∧
      h.extLineages i2 = (e.val, .o1) ∧
      ∀ k : Fin n, extEventIdx h k = e → k = i0 ∨ k = i1 ∨ k = i2 := by
  obtain ⟨hr, ho0, hmid, ho1⟩ := (isTrident_eq_true_iff h e).mp ht
  let i0 := extIndexOf h (e.val, .o0) ho0; let i1 := extIndexOf h (e.val, .mid) hmid
  let i2 := extIndexOf h (e.val, .o1) ho1
  have hi0 := extLineages_extIndexOf h _ ho0; have hi1 := extLineages_extIndexOf h _ hmid
  have hi2 := extLineages_extIndexOf h _ ho1
  refine ⟨i0, i1, i2,
    fun hc ↦ by have hq := congrArg h.extLineages hc; rw [hi0, hi1] at hq; simp at hq,
    fun hc ↦ by have hq := congrArg h.extLineages hc; rw [hi0, hi2] at hq; simp at hq,
    fun hc ↦ by have hq := congrArg h.extLineages hc; rw [hi1, hi2] at hq; simp at hq,
    Fin.ext (by rw [extEventIdx_val, hi0]), Fin.ext (by rw [extEventIdx_val, hi1]),
    Fin.ext (by rw [extEventIdx_val, hi2]), hi0, hi1, hi2, fun k hk ↦ ?_⟩
  have hv := h.extLineages_validSlot k; rw [mk_extLineages_eq_extEventIdx h k, hk] at hv
  have hval : (h.extLineages k).1 = e.val := by rw [← extEventIdx_val, hk]
  rcases slot_mem_retic_of_isRetic hr hv with hs | hs | hs
  · exact Or.inl ((extIndexOf_eq_iff h _ ho0 k).mpr (Prod.ext hval hs)).symm
  · exact Or.inr <| Or.inl ((extIndexOf_eq_iff h _ hmid k).mpr (Prod.ext hval hs)).symm
  · exact Or.inr <| Or.inr ((extIndexOf_eq_iff h _ ho1 k).mpr (Prod.ext hval hs)).symm

private lemma card_fiber_trident' {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
    (he : isTrident h e = true) :
    (Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e)).card = 3 := by
  obtain ⟨i0, i1, i2, h01, h02, h12, _, _, _, _, _, _, hmem⟩ := trident_ext_triple h he
  rw [show Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e) = {i0, i1, i2} by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨hmem i, fun hi ↦ by rcases hi with rfl | rfl | rfl <;> assumption⟩,
    Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]

private lemma isPatternFam2_step_lt (m : Fam2Mode) {n : ℕ} (h : ForwardHistory n)
    (i j : Fin n) (e : Fin (n - 1)) :
    isPatternFam2 m (h.step (i, j)) ⟨e.val, by have := h.two_le; omega⟩ = true ↔
      isPatternFam2 m h e = true ∧ ownsFam2 m h e (h.extLineages i) = false ∧
        ownsFam2 m h e (h.extLineages j) = false := by
  have hn2 := h.two_le; have he_lt : e.val < n - 1 := e.isLt
  rw [isPatternFam2_def m (h.step (i, j)),
    ForwardHistory.events_step_lt h i j ⟨e.val, by omega⟩ he_lt]
  cases ht : isTrident (h.step (i, j)) ⟨e.val, by omega⟩
  · refine ⟨by simp, fun ⟨he, hi, hj⟩ ↦ ?_⟩
    obtain ⟨_, _, _, hev, _, ht_old, _⟩ := isPatternFam2_spec he
    simp only [ownsFam2_def, he, hev, decide_eq_false_iff_not, not_or] at hi hj
    rw [isTrident_step_lt h i j ⟨e.val, by omega⟩ he_lt, ht_old] at ht
    have hne (k : Fin n) (s : LineageSlot) (hk : (h.extLineages k).1 ≠ e.val) :
        h.extLineages k ≠ (e.val, s) := fun hEq ↦ hk (congrArg Prod.fst hEq)
    simp [hne i .o0 hi.1, hne i .mid hi.1, hne i .o1 hi.1,
      hne j .o0 hj.1, hne j .mid hj.1, hne j .o1 hj.1] at ht
  · rw [isTrident_step_lt h i j ⟨e.val, by omega⟩ he_lt, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨ht_old, hi0, him, hi1, hj0, hjm, hj1⟩ := ht
    cases hev : h.events e with
    | initBranch | branch _ =>
      exact ⟨by simp, fun ⟨he, _⟩ ↦ by
        obtain ⟨_, _, _, hev', _⟩ := isPatternFam2_spec he; simp [hev] at hev'⟩
    | retic p1 p2 =>
      rcases p1 with ⟨e1a, s1a⟩; rcases p2 with ⟨e1b, s1b⟩
      have hm1 : (e1a, s1a) ∈ (h.events e).parents := by rw [hev, parents_retic]; simp
      have hm2 : (e1b, s1b) ∈ (h.events e).parents := by rw [hev, parents_retic]; simp
      have he1_lt : e1a < n - 1 := Nat.lt_trans (h.event_parent_lt e hm1) he_lt
      have he1_lt' : e1a < n + 1 - 1 := by omega
      have hna := not_isExt_of_parent h e hm1; have hnb := not_isExt_of_parent h e hm2
      simp only [he1_lt', ↓reduceDIte, ForwardHistory.events_step_lt h i j ⟨e1a, he1_lt'⟩ he1_lt,
        restExt_step_lt h i j ⟨e1a, he1_lt'⟩ he1_lt [s1a, s1b], Bool.and_eq_true, decide_eq_true_eq]
      have hfst_ne_e (k : Fin n) (hk0 : h.extLineages k ≠ (e.val, .o0))
          (hkm : h.extLineages k ≠ (e.val, .mid)) (hk1 : h.extLineages k ≠ (e.val, .o1)) :
          (h.extLineages k).1 ≠ e.val := fun hfst ↦ by
        have hvk := h.extLineages_validSlot k
        rw [show (⟨(h.extLineages k).1, h.extLineages_fst_lt k⟩ : Fin (n - 1)) = e from
          Fin.ext hfst] at hvk
        rcases slot_mem_retic_of_isRetic (by rw [hev]; rfl) hvk with hs | hs | hs <;>
          [exact hk0 (Prod.ext hfst hs); exact hkm (Prod.ext hfst hs); exact hk1 (Prod.ext hfst hs)]
      constructor
      · rintro ⟨⟨⟨rfl, hr1⟩, hsok⟩, hre, havoid⟩
        have he_old : isPatternFam2 m h e = true := by
          rw [isPatternFam2_def, ht_old, hev]; simp [he1_lt, hr1, hsok, hre]
        have hout := outSlots_of_isRetic hr1
        have hfst_ne_e1 (k : Fin n) (hk : ∀ s ∈ (h.events ⟨e1a, he1_lt⟩).outSlots,
              s ∉ [s1a, s1b] → h.extLineages k ≠ (e1a, s)) : (h.extLineages k).1 ≠ e1a :=
          fun hfst ↦ by
          have hvk := h.extLineages_validSlot k
          rw [show (⟨(h.extLineages k).1, h.extLineages_fst_lt k⟩ : Fin (n - 1)) = ⟨e1a, he1_lt⟩
            from Fin.ext hfst] at hvk
          have hns {s : LineageSlot} (hs : isExt h (e1a, s) = false) : (h.extLineages k).2 ≠ s :=
            fun hc ↦ by rw [(isExt_eq_true_iff h _).mpr ⟨k, Prod.ext hfst hc⟩] at hs; cases hs
          exact hk _ (by rw [hout]; rcases slot_mem_retic_of_isRetic hr1 hvk with hs|hs|hs <;>
            simp [hs]) (by simp [hns hna, hns hnb]) (Prod.ext hfst rfl)
        refine ⟨he_old, ?_, ?_⟩ <;>
          simp only [ownsFam2_def, he_old, hev, decide_eq_false_iff_not, not_or]
        · exact ⟨hfst_ne_e i hi0 him hi1, hfst_ne_e1 i fun s hm hnm ↦ (havoid s hm hnm).1⟩
        · exact ⟨hfst_ne_e j hj0 hjm hj1, hfst_ne_e1 j fun s hm hnm ↦ (havoid s hm hnm).2⟩
      · rintro ⟨he_old, hi, hj⟩
        obtain ⟨e1', _, _, hev', _, _, hr1, hsok, hre, _⟩ := isPatternFam2_spec he_old
        rw [hev] at hev'; simp only [EventRecord.retic.injEq, Prod.mk.injEq] at hev'
        obtain ⟨⟨he1_eq, rfl⟩, ⟨he1b_eq, rfl⟩⟩ := hev'
        rw [← show (⟨e1a, he1_lt⟩ : Fin (n - 1)) = e1' from Fin.ext he1_eq] at hr1 hre
        simp only [ownsFam2_def, he_old, hev, decide_eq_false_iff_not, not_or] at hi hj
        exact ⟨⟨⟨he1_eq.trans he1b_eq.symm, hr1⟩, hsok⟩, hre, fun s _ _ ↦
          ⟨fun hc ↦ hi.2 (congrArg Prod.fst hc), fun hc ↦ hj.2 (congrArg Prod.fst hc)⟩⟩

private lemma isPatternFam2_step_last (m : Fam2Mode) {n : ℕ} (h : ForwardHistory n)
    (i j : Fin n) :
    isPatternFam2 m (h.step (i, j)) ⟨n - 1, by have := h.two_le; omega⟩ = true ↔
      i ≠ j ∧ extEventIdx h i = extEventIdx h j ∧ isTrident h (extEventIdx h i) = true ∧
        fam2SlotsOk m (h.extLineages i).2 (h.extLineages j).2 = true := by
  have hn2 := h.two_le; rw [isPatternFam2_def, isTrident_step_last, ForwardHistory.events_step_last]
  by_cases hij : i = j
  · subst hij; simp
  · have he1_lt : (h.extLineages i).1 < n - 1 := h.extLineages_fst_lt i
    have he1_lt' : (h.extLineages i).1 < n + 1 - 1 := by omega
    simp only [hij, ↓reduceIte, decide_true, ne_eq, not_false_eq_true, true_and,
      he1_lt', ↓reduceDIte, ForwardHistory.events_step_lt h i j ⟨(h.extLineages i).1, he1_lt'⟩
        he1_lt, restExt_step_lt h i j ⟨(h.extLineages i).1, he1_lt'⟩ he1_lt
        [(h.extLineages i).2, (h.extLineages j).2],
      Bool.and_eq_true, decide_eq_true_eq, mk_extLineages_eq_extEventIdx h i, isTrident_eq_true_iff]
    constructor
    · rintro ⟨⟨⟨heq, hr1⟩, hsok⟩, hre, _⟩
      have hidx : extEventIdx h i = extEventIdx h j := Fin.ext (by simp [extEventIdx_val, heq])
      have hout := outSlots_of_isRetic hr1; have hre' := (restExt_eq_true_iff h (extEventIdx h i)
        [(h.extLineages i).2, (h.extLineages j).2]).mp hre
      have hslot (s : LineageSlot) (hm : s ∈ (h.events (extEventIdx h i)).outSlots) :
          isExt h ((extEventIdx h i).val, s) = true :=
        if hsi : (h.extLineages i).2 = s then by
          rw [← hsi, extEventIdx_val]; exact isExt_extLineages h i
        else if hsj : (h.extLineages j).2 = s then by
          rw [← hsj, hidx, extEventIdx_val]; exact isExt_extLineages h j
        else hre' s hm (by simp [Ne.symm hsi, Ne.symm hsj])
      exact ⟨hidx, ⟨hr1, hslot .o0 (by rw [hout]; simp), hslot .mid (by rw [hout]; simp),
        hslot .o1 (by rw [hout]; simp)⟩, hsok⟩
    · rintro ⟨hidx, ⟨hr1, ho0, hmid, ho1⟩, hsok⟩
      refine ⟨⟨⟨by simpa [extEventIdx_val] using congrArg Fin.val hidx, hr1⟩, hsok⟩,
        (restExt_eq_true_iff _ _ _).mpr fun s hs _ ↦ by
          rw [outSlots_of_isRetic hr1] at hs
          rcases show s = .o0 ∨ s = .mid ∨ s = .o1 by simpa using hs with
            rfl | rfl | rfl <;> assumption,
        fun s _ hnot ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
                          exact ⟨fun hc ↦ hnot.1 (congrArg Prod.snd hc).symm,
                            fun hc ↦ hnot.2 (congrArg Prod.snd hc).symm⟩⟩

private lemma card_trident_pairs_ok (m : Fam2Mode) {n : ℕ} (h : ForwardHistory n)
    {e : Fin (n - 1)} (ht : isTrident h e = true) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦
      extEventIdx h p.1 = e ∧ extEventIdx h p.2 = e ∧ p.1 ≠ p.2 ∧
        fam2SlotsOk m (h.extLineages p.1).2 (h.extLineages p.2).2 = true)).card = fam2C2 m := by
  obtain ⟨i0, i1, i2, h01, h02, h12, he0, he1, he2, hi0, hi1, hi2, hmem⟩ := trident_ext_triple h ht
  cases m
  · rw [show Finset.univ.filter (fun p : Fin n × Fin n ↦ extEventIdx h p.1 = e ∧
        extEventIdx h p.2 = e ∧ p.1 ≠ p.2 ∧
          fam2SlotsOk .b4 (h.extLineages p.1).2 (h.extLineages p.2).2 = true) =
        {(i0, i1), (i1, i0), (i2, i1), (i1, i2)} by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨ha, hb, hne, hs⟩ ↦ ?_, fun hq ↦ ?_⟩
      · rcases hmem a ha with rfl|rfl|rfl <;> rcases hmem b hb with rfl|rfl|rfl <;>
          simp [hi0, hi1, hi2, fam2SlotsOk] at hne hs ⊢
      · rcases hq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;>
          simp [he0, he1, he2, hi0, hi1, hi2, h01, h01.symm, h12, h12.symm, fam2SlotsOk],
      Finset.card_insert_of_notMem (by simp [h01, h01.symm, h02]),
      Finset.card_insert_of_notMem (by simp [h12, h02]), Finset.card_pair (by simp [h12])]; rfl
  · rw [show Finset.univ.filter (fun p : Fin n × Fin n ↦ extEventIdx h p.1 = e ∧
        extEventIdx h p.2 = e ∧ p.1 ≠ p.2 ∧
          fam2SlotsOk .b5 (h.extLineages p.1).2 (h.extLineages p.2).2 = true) =
        {(i0, i2), (i2, i0)} by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨ha, hb, hne, hs⟩ ↦ ?_, fun hq ↦ ?_⟩
      · rcases hmem a ha with rfl|rfl|rfl <;> rcases hmem b hb with rfl|rfl|rfl <;>
          simp [hi0, hi1, hi2, fam2SlotsOk] at hne hs ⊢
      · rcases hq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;>
          simp [he0, he2, hi0, hi2, h02, h02.symm, fam2SlotsOk],
      Finset.card_pair (by simp [h02])]; rfl

/-! ### 2. Direct Family 2 Step-Transition Partition and Falling-Factorial Reduction -/

private lemma sum_step_descFac_fam2 (m : Fam2Mode) {n : ℕ} (h : ForwardHistory n) (r s : ℕ) :
    (∑ p : Fin n × Fin n,
      ((countFam2 m (h.step p)).descFactorial r : ℝ) * (tridentCount (h.step p) : ℝ) ^ s) =
      ((n : ℝ) - 4 * (r : ℝ) - 3 * (s : ℝ)) ^ 2 *
        (((countFam2 m h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ s) +
      (fam2C2 m : ℝ) * (r : ℝ) * ((countFam2 m h).descFactorial (r - 1) : ℝ) *
        (tridentCount h : ℝ) ^ (s + 1) -
      (fam2C2 m : ℝ) * (r : ℝ) * ((r : ℝ) - 1) * ((countFam2 m h).descFactorial (r - 1) : ℝ) *
        (tridentCount h : ℝ) ^ s +
      ∑ j ∈ Finset.range s,
        ((s.choose j : ℝ) * (n : ℝ) ^ 2 + fam2Lam1 r s j * (n : ℝ) + fam2Lam2 r s j) *
          (((countFam2 m h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ j) := by
  classical
  have hn2 := h.two_le
  let S_A := Finset.univ.filter (fun e : Fin (n - 1) ↦ isPatternFam2 m h e = true)
  let S_B := Finset.univ.filter (fun e : Fin (n - 1) ↦
    isTrident h e = true ∧ isPatternFam2 m h e = false)
  let S_T := S_A ∪ S_B
  let blkA : Fin n → Option (Fin (n - 1)) := fun i ↦
    if hEx : ∃ e ∈ S_A, ownsFam2 m h e (h.extLineages i) = true then some hEx.choose else none
  let blkT : Fin n → Option (Fin (n - 1)) := fun i ↦
    if isTrident h (extEventIdx h i) then some (extEventIdx h i) else none
  let isNewA : Fin n → Fin n → Bool := fun i j ↦ decide (i ≠ j) &&
    decide (extEventIdx h i = extEventIdx h j) && isTrident h (extEventIdx h i) &&
    fam2SlotsOk m (h.extLineages i).2 (h.extLineages j).2
  have hblkA_iff (i : Fin n) (e : Fin (n - 1)) :
      blkA i = some e ↔ e ∈ S_A ∧ ownsFam2 m h e (h.extLineages i) = true := by
    dsimp only [blkA]; split_ifs with hEx
    · exact ⟨fun hc ↦ by cases Option.some.inj hc; exact hEx.choose_spec, fun ⟨heS, ho⟩ ↦
        congrArg some (ownsFam2_inj (Finset.mem_filter.mp hEx.choose_spec.1).2
          (Finset.mem_filter.mp heS).2 hEx.choose_spec.2 ho)⟩
    · exact ⟨fun hc ↦ (nomatch hc), fun hc ↦ absurd ⟨e, hc⟩ hEx⟩
  have hblkA_none (i : Fin n) :
      blkA i = none ↔ ∀ e ∈ S_A, ownsFam2 m h e (h.extLineages i) = false := by
    dsimp only [blkA]; split_ifs with hEx
    · exact ⟨fun h ↦ (nomatch h),
        fun h ↦ absurd (h _ hEx.choose_spec.1) (by simp [hEx.choose_spec.2])⟩
    · exact iff_of_true rfl fun e he ↦ Bool.eq_false_iff.mpr fun ho ↦ hEx ⟨e, he, ho⟩
  have hblkT_iff (i : Fin n) (e : Fin (n - 1)) :
      blkT i = some e ↔ isTrident h e = true ∧ extEventIdx h i = e := by
    dsimp only [blkT]; split_ifs with ht
    · exact ⟨fun hc ↦ by cases Option.some.inj hc; exact ⟨ht, rfl⟩, fun ⟨_, h⟩ ↦ congrArg some h⟩
    · exact ⟨fun hc ↦ (nomatch hc), fun ⟨htb, heq⟩ ↦ absurd (heq ▸ htb) ht⟩
  have hdisj_S : Disjoint S_A S_B := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    have h1' := (Finset.mem_filter.mp h1).2; rw [(Finset.mem_filter.mp h2).2.2] at h1'; cases h1'
  have hA_mem : ∀ i e, blkA i = some e → e ∈ S_A := fun i e h1 ↦ ((hblkA_iff i e).mp h1).1
  have hT_mem : ∀ i e, blkT i = some e → e ∈ S_T := fun i e h1 ↦ by
    obtain ⟨ht, _⟩ := (hblkT_iff i e).mp h1
    cases hp : isPatternFam2 m h e
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hp⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  let A1_idx := Finset.univ.filter (fun i : Fin n ↦ blkA i ≠ none ∧ blkT i ≠ none)
  let A0_idx := Finset.univ.filter (fun i : Fin n ↦ blkA i ≠ none ∧ blkT i = none)
  let B_idx := Finset.univ.filter (fun i : Fin n ↦ blkA i = none ∧ blkT i ≠ none)
  let C_idx := Finset.univ.filter (fun i : Fin n ↦ blkA i = none ∧ blkT i = none)
  let FA1 (e : Fin (n - 1)) := Finset.univ.filter (fun j ↦ blkA j = some e ∧ blkT j = some e)
  let FA0 (e : Fin (n - 1)) := Finset.univ.filter (fun j ↦ blkA j = some e ∧ blkT j = none)
  let FB (bs : Fin (n - 1)) := Finset.univ.filter (fun j ↦ blkA j = none ∧ blkT j = some bs)
  have hFA1_sub (e) : FA1 e ⊆ A1_idx := fun _ hj ↦ by simp [(Finset.mem_filter.mp hj).2, A1_idx]
  have hFA0_sub (e) : FA0 e ⊆ A0_idx := fun _ hj ↦ by simp [(Finset.mem_filter.mp hj).2, A0_idx]
  have hFB_sub (bs) : FB bs ⊆ B_idx := fun _ hj ↦ by simp [(Finset.mem_filter.mp hj).2, B_idx]
  have hA1_prop (k : Fin n) (hk : k ∈ A1_idx) : ∃ e ∈ S_A, blkA k = some e ∧ blkT k = some e := by
    obtain ⟨hAn, hTn⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨e, hAe⟩ := Option.ne_none_iff_exists'.mp hAn
    obtain ⟨t, hTt⟩ := Option.ne_none_iff_exists'.mp hTn
    obtain ⟨heS, ho⟩ := (hblkA_iff k e).mp hAe; obtain ⟨ht_t, hidx⟩ := (hblkT_iff k t).mp hTt
    obtain ⟨_, _, _, hev, _, _, _, _, _, _, hva, _, hna, _⟩ :=
      isPatternFam2_spec (Finset.mem_filter.mp heS).2
    simp only [ownsFam2_def, (Finset.mem_filter.mp heS).2, hev, decide_eq_true_eq] at ho
    rcases ho with hfst | hfst
    · exact ⟨e, heS, hAe, (hidx.symm.trans (Fin.ext (by simpa [extEventIdx_val] using hfst))) ▸ hTt⟩
    · exact False.elim (false_of_trident_valid_not_ext h
        ((hidx.symm.trans (Fin.ext (by simpa [extEventIdx_val] using hfst))) ▸ ht_t) hva hna)
  have hA0_prop (k : Fin n) (hk : k ∈ A0_idx) : ∃ e ∈ S_A, blkA k = some e ∧ blkT k = none := by
    obtain ⟨hAn, hTn⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨e, hAe⟩ := Option.ne_none_iff_exists'.mp hAn; exact ⟨e, hA_mem k e hAe, hAe, hTn⟩
  have hB_prop (k : Fin n) (hk : k ∈ B_idx) : ∃ bs ∈ S_B, blkA k = none ∧ blkT k = some bs := by
    obtain ⟨hAn, hTn⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨bs, hTbs⟩ := Option.ne_none_iff_exists'.mp hTn
    obtain ⟨htb, hidx⟩ := (hblkT_iff k bs).mp hTbs
    have hnp : isPatternFam2 m h bs = false := by
      cases hpt : isPatternFam2 m h bs; · rfl
      obtain ⟨_, _, _, hev, _⟩ := isPatternFam2_spec hpt
      have ho := (hblkA_none k).mp hAn bs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt⟩)
      rw [ownsFam2_def, hpt, hev, decide_eq_false_iff_not, not_or] at ho
      exact False.elim (ho.1 (by rw [← extEventIdx_val, hidx]))
    exact ⟨bs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htb, hnp⟩, hAn, hTbs⟩
  have hFA1_card (e : Fin (n - 1)) (he : e ∈ S_A) : (FA1 e).card = 3 := by
    obtain ⟨_, _, _, hev, _, ht_e, _⟩ := isPatternFam2_spec (Finset.mem_filter.mp he).2
    rw [show FA1 e = Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e) by
      ext i; simp only [FA1, Finset.mem_filter, Finset.mem_univ, true_and, hblkA_iff, hblkT_iff, he]
      exact ⟨fun ⟨_, _, hidx⟩ ↦ hidx, fun hidx ↦ ⟨by
        simp [ownsFam2_def, (Finset.mem_filter.mp he).2, hev, ← extEventIdx_val, hidx], ht_e,
        hidx⟩⟩]
    exact card_fiber_trident' h ht_e
  have hFA0_card (e : Fin (n - 1)) (he : e ∈ S_A) : (FA0 e).card = 1 := by
    obtain ⟨e1, s1a, s1b, hev, hne, ht_e, hr1, _, hre, _, hva, hvb, hna, hnb⟩ :=
      isPatternFam2_spec (Finset.mem_filter.mp he).2
    rw [show FA0 e = Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e1) by
      ext i; simp only [FA0, Finset.mem_filter, Finset.mem_univ, true_and, hblkA_iff, he,
        ownsFam2_def, (Finset.mem_filter.mp he).2, hev, decide_eq_true_eq]
      refine ⟨?_, fun hidx ↦ ⟨Or.inr (by rw [← extEventIdx_val, hidx]), ?_⟩⟩
      · rintro ⟨hfst | hfst, hTn⟩
        · rw [(hblkT_iff i e).mpr ⟨ht_e, Fin.ext (by simpa [extEventIdx_val] using hfst)⟩] at hTn
          cases hTn
        · exact Fin.ext (by simpa [extEventIdx_val] using hfst)
      · dsimp only [blkT]; rw [hidx]; exact ite_eq_right
          fun ht1 ↦ false_of_trident_valid_not_ext h ht1 hva hna]
    exact card_fiber_retic_rest2 h hr1 hne hva hvb hre hna hnb
  have hFB_card (bs : Fin (n - 1)) (hbs : bs ∈ S_B) : (FB bs).card = 3 := by
    obtain ⟨htb, hnp⟩ := (Finset.mem_filter.mp hbs).2
    rw [show FB bs = Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = bs) by
      ext i; simp only [FB, Finset.mem_filter, Finset.mem_univ, true_and, hblkT_iff, htb]
      exact ⟨fun ⟨_, hidx⟩ ↦ hidx, fun hidx ↦ ⟨(hblkA_none i).mpr fun e he ↦
        ownsFam2_eq_false_of_not_pattern (Finset.mem_filter.mp he).2 (hidx ▸ htb) (hidx ▸ hnp),
        hidx⟩⟩]
    exact card_fiber_trident' h htb
  have hA1_card : A1_idx.card = 3 * S_A.card :=
    card_filter_eq_of_fiber S_A (fun e i ↦ blkA i = some e ∧ blkT i = some e) A1_idx 3
      (fun i ↦ ⟨hA1_prop i, fun ⟨_, _, h1, h2⟩ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1], by simp [h2]⟩⟩)
      (fun _ _ _ h1 h2 ↦ Option.some.inj (h1.1.symm.trans h2.1)) hFA1_card
  have hA0_card : A0_idx.card = S_A.card :=
    (card_filter_eq_of_fiber S_A (fun e i ↦ blkA i = some e ∧ blkT i = none) A0_idx 1
      (fun i ↦ ⟨hA0_prop i, fun ⟨_, _, h1, h2⟩ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1], h2⟩⟩)
      (fun _ _ _ h1 h2 ↦ Option.some.inj (h1.1.symm.trans h2.1)) hFA0_card).trans (one_mul _)
  have hB_card : B_idx.card = 3 * S_B.card :=
    card_filter_eq_of_fiber S_B (fun bs i ↦ blkA i = none ∧ blkT i = some bs) B_idx 3
      (fun i ↦ ⟨hB_prop i, fun ⟨_, _, h1, h2⟩ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by simp [h2]⟩⟩)
      (fun _ _ _ h1 h2 ↦ Option.some.inj (h1.2.symm.trans h2.2)) hFB_card
  have disjF {P Q : Fin n → Prop} [DecidablePred P] [DecidablePred Q]
      (hPQ : ∀ i, P i → Q i → False) : Disjoint (Finset.univ.filter P) (Finset.univ.filter Q) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦
      hPQ i (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hA1A0 : Disjoint A1_idx A0_idx := disjF fun _ h1 h2 ↦ h1.2 h2.2
  have hd12 : Disjoint (A1_idx ∪ A0_idx) B_idx := Finset.disjoint_union_left.mpr
    ⟨disjF fun _ h1 h2 ↦ h1.1 h2.1, disjF fun _ h1 h2 ↦ h1.1 h2.1⟩
  have hd123 : Disjoint (A1_idx ∪ A0_idx ∪ B_idx) C_idx := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨disjF fun _ h1 h2 ↦ h1.1 h2.1, disjF fun _ h1 h2 ↦ h1.1 h2.1⟩,
      disjF fun _ h1 h2 ↦ h1.2 h2.2⟩
  have huniv : (Finset.univ : Finset (Fin n)) = A1_idx ∪ A0_idx ∪ B_idx ∪ C_idx := by
    ext i; simp only [A1_idx, A0_idx, B_idx, C_idx, Finset.mem_univ, Finset.mem_union,
      Finset.mem_filter, true_and, true_iff]; tauto
  have hcard_sum : A1_idx.card + A0_idx.card + B_idx.card + C_idx.card = n := by
    have h := congrArg Finset.card huniv
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hA1A0] at h; exact h.symm
  have h43 : 4 * S_A.card + 3 * S_B.card ≤ n := by omega
  have hC_card : C_idx.card = n - 4 * S_A.card - 3 * S_B.card := by omega
  have hsplit (f : Fin n → ℝ) : (∑ j : Fin n, f j) =
      (∑ j ∈ A1_idx, f j) + (∑ j ∈ A0_idx, f j) + (∑ j ∈ B_idx, f j) + (∑ j ∈ C_idx, f j) := by
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hd123, Finset.sum_union hd12, Finset.sum_union hA1A0]
  let a_nat := countFam2 m h; let g := stepG a_nat r s
  have hSA_card : S_A.card = a_nat := by dsimp only [a_nat, countFam2, S_A]; simp
  have htr_of (e : Fin (n - 1)) (hp : isPatternFam2 m h e = true) : isTrident h e = true := by
    obtain ⟨_, _, _, _, _, ht, _⟩ := isPatternFam2_spec hp; exact ht
  have htr_mem (e : Fin (n - 1)) : (e ∈ S_A ∨ e ∈ S_B) ↔ isTrident h e = true := by
    simp only [S_A, S_B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hm ↦ hm.elim (htr_of e) And.left,
      fun ht ↦ by
        cases isPatternFam2 m h e with
        | false => exact Or.inr ⟨ht, rfl⟩ | true => exact Or.inl rfl⟩
  have hT_nat : S_A.card + S_B.card = tridentCount h := by
    rw [← Finset.card_union_of_disjoint hdisj_S, tridentCount_def, Finset.sum_boole, Nat.cast_id]
    congr 1; ext e
    simpa only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] using htr_mem e
  let a : ℝ := S_A.card; let b : ℝ := S_B.card; let T : ℝ := a + b
  let u : ℝ := (n : ℝ) - 4 * a - 3 * b
  have hST_card : (S_T.card : ℝ) = T := by
    dsimp only [S_T, T, a, b]; rw [Finset.card_union_of_disjoint hdisj_S, Nat.cast_add]
  let lhsT (i j : Fin n) : ℝ := g (((S_A.filter (fun e ↦ blkA i ≠ some e ∧ blkA j ≠ some e)).card :
    ℝ) + if isNewA i j then 1 else 0) (((S_T.filter (fun e ↦ blkT i ≠ some e ∧
    blkT j ≠ some e)).card : ℝ) + if i = j then 0 else 1)
  let base (i j : Fin n) : ℝ := g (a - optPairDrop (blkA i) (blkA j))
    (T - optPairDrop (blkT i) (blkT j) + if i = j then 0 else 1)
  have hbase_eq (i j : Fin n) : base i j =
      g ((S_A.filter (fun e ↦ blkA i ≠ some e ∧ blkA j ≠ some e)).card : ℝ)
        (((S_T.filter (fun e ↦ blkT i ≠ some e ∧ blkT j ≠ some e)).card : ℝ) +
          if i = j then 0 else 1) := by
    dsimp only [base, a]; rw [card_erase_opt_pair_cast S_A (hA_mem i) (hA_mem j),
      card_erase_opt_pair_cast S_T (hT_mem i) (hT_mem j), hST_card]
  have hnew_diff : (∑ p : Fin n × Fin n, (lhsT p.1 p.2 - base p.1 p.2)) =
      (fam2C2 m : ℝ) * a * (g a T - g (a - 1) T) +
      (fam2C2 m : ℝ) * b * (g (a + 1) T - g a T) := by
    let P_of (e : Fin (n - 1)) := Finset.univ.filter (fun p : Fin n × Fin n ↦
      extEventIdx h p.1 = e ∧ extEventIdx h p.2 = e ∧ p.1 ≠ p.2 ∧
        fam2SlotsOk m (h.extLineages p.1).2 (h.extLineages p.2).2 = true)
    have hP_disj : ∀ e₁ ∈ S_T, ∀ e₂ ∈ S_T, e₁ ≠ e₂ → Disjoint (P_of e₁) (P_of e₂) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    have hzero : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)), p ∉ S_T.biUnion P_of →
        lhsT p.1 p.2 - base p.1 p.2 = 0 := fun p _ hp ↦ by
      have hnot : isNewA p.1 p.2 = false := by
        cases hct : isNewA p.1 p.2; · rfl
        simp only [isNewA, Bool.and_eq_true, decide_eq_true_eq] at hct
        obtain ⟨⟨⟨hne, hidx⟩, hti⟩, hsok⟩ := hct
        have hmem : extEventIdx h p.1 ∈ S_T :=
          hT_mem p.1 (extEventIdx h p.1) ((hblkT_iff p.1 _).mpr ⟨hti, rfl⟩)
        exact absurd (Finset.mem_biUnion.mpr ⟨extEventIdx h p.1, hmem,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hidx.symm, hne, hsok⟩⟩) hp
      rw [hbase_eq p.1 p.2]; dsimp only [lhsT]; simp [hnot]
    rw [← Finset.sum_subset (Finset.subset_univ (S_T.biUnion P_of)) hzero,
      Finset.sum_biUnion hP_disj, Finset.sum_union hdisj_S]
    have hterm_eq {e : Fin (n - 1)} (ht : isTrident h e = true) (o1 o2 : Option (Fin (n - 1)))
        (hA : ∀ p ∈ P_of e, blkA p.1 = o1 ∧ blkA p.2 = o2) (d : ℝ)
        (hd : (a : ℝ) - optPairDrop o1 o2 = d) :
        (∑ p ∈ P_of e, (lhsT p.1 p.2 - base p.1 p.2)) = (fam2C2 m : ℝ) * (g (d + 1) T - g d T) := by
      rw [sum_eq_card_mul_of_eq (P_of e) (c := g (d + 1) T - g d T) (fun p hp ↦ by
        obtain ⟨hp1, hp2, hne, hsok⟩ := (Finset.mem_filter.mp hp).2; have ⟨hA1, hA2⟩ := hA p hp
        rw [hbase_eq p.1 p.2]; dsimp only [lhsT]
        rw [card_erase_opt_pair_cast S_A (hA_mem p.1) (hA_mem p.2),
          card_erase_opt_pair_cast S_T (hT_mem p.1) (hT_mem p.2), hST_card, hA1, hA2,
          (hblkT_iff p.1 e).mpr ⟨ht, hp1⟩, (hblkT_iff p.2 e).mpr ⟨ht, hp2⟩, hd]
        simp [isNewA, hne, hp1, hp2, ht, hsok, T]), card_trident_pairs_ok m h ht]
    have hsumA : (∑ e ∈ S_A, ∑ p ∈ P_of e, (lhsT p.1 p.2 - base p.1 p.2)) =
        (fam2C2 m : ℝ) * a * (g a T - g (a - 1) T) := by
      rw [Finset.sum_congr rfl fun e he ↦ by
          obtain ⟨_, _, _, hev, _, ht_e, _⟩ := isPatternFam2_spec (Finset.mem_filter.mp he).2
          have hmk (k : Fin n) (hk : extEventIdx h k = e) : blkA k = some e :=
            (hblkA_iff k e).mpr ⟨he, by
              simp [ownsFam2_def, (Finset.mem_filter.mp he).2, hev, ← extEventIdx_val, hk]⟩
          rw [hterm_eq ht_e (some e) (some e) (fun p hp ↦
            let ⟨hp1, hp2, _⟩ := (Finset.mem_filter.mp hp).2; ⟨hmk p.1 hp1, hmk p.2 hp2⟩)
            (a - 1) (by simp), sub_add_cancel],
        Finset.sum_const, nsmul_eq_mul]; dsimp only [a]; ring
    have hsumB : (∑ bs ∈ S_B, ∑ p ∈ P_of bs, (lhsT p.1 p.2 - base p.1 p.2)) =
        (fam2C2 m : ℝ) * b * (g (a + 1) T - g a T) := by
      rw [Finset.sum_congr rfl fun bs hbs ↦ by
          obtain ⟨htb, hnp⟩ := (Finset.mem_filter.mp hbs).2
          have hn (k : Fin n) (hk : extEventIdx h k = bs) : blkA k = none :=
            (hblkA_none k).mpr fun e he ↦ ownsFam2_eq_false_of_not_pattern
              (Finset.mem_filter.mp he).2 (hk ▸ htb) (hk ▸ hnp)
          rw [hterm_eq htb none none (fun p hp ↦
            let ⟨hp1, hp2, _⟩ := (Finset.mem_filter.mp hp).2; ⟨hn p.1 hp1, hn p.2 hp2⟩)
            a (by simp)], Finset.sum_const, nsmul_eq_mul]; dsimp only [b]; ring
    rw [hsumA, hsumB]
  have hT21 : T - 2 + 1 = T - 1 := by ring
  have hne_S {e bs : Fin (n - 1)} (he : e ∈ S_A) (hbs : bs ∈ S_B) : e ≠ bs :=
    fun hc ↦ Finset.disjoint_left.mp hdisj_S he (hc ▸ hbs)
  have hne_some {x y : Fin n} {u v : Fin (n - 1)} {f : Fin n → Option (Fin (n - 1))}
      (hx : f x = some u) (hy : f y = some v) (hne : u ≠ v) : x ≠ y :=
    fun hc ↦ hne (Option.some.inj (hx.symm.trans (hc ▸ hy)))
  have hbase_A1 (i : Fin n) (hi : i ∈ A1_idx) : (∑ j : Fin n, base i j) =
      g (a - 1) (T - 1) + 3 * g (a - 1) T + ((3 * S_A.card - 3 : ℕ) : ℝ) * g (a - 2) (T - 1) +
      ((S_A.card - 1 : ℕ) : ℝ) * g (a - 2) T + ((3 * S_B.card : ℕ) : ℝ) * g (a - 1) (T - 1) +
      ((n - 4 * S_A.card - 3 * S_B.card : ℕ) : ℝ) * g (a - 1) T := by
    obtain ⟨e, heS, hAi, hTi⟩ := hA1_prop i hi
    have hiFA1 : i ∈ FA1 e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAi, hTi⟩
    rw [hsplit, ← Finset.union_sdiff_of_subset (hFA1_sub e), Finset.sum_union Finset.disjoint_sdiff,
      ← Finset.add_sum_erase (FA1 e) _ hiFA1, ← Finset.union_sdiff_of_subset (hFA0_sub e),
      Finset.sum_union Finset.disjoint_sdiff,
      show base i i = g (a - 1) (T - 1) by simp [base, hAi, hTi],
      sum_eq_card_mul_of_eq ((FA1 e).erase i) (c := g (a - 1) T) (fun j hj ↦ by
        simp [FA1] at hj; simp [base, hAi, hTi, Ne.symm hj.1, hj.2]),
      sum_eq_card_mul_of_eq (A1_idx \ FA1 e) (c := g (a - 2) (T - 1)) (fun j hj ↦ by
        obtain ⟨hjA1, hjF⟩ := Finset.mem_sdiff.mp hj; obtain ⟨e', _, hAj, hTj⟩ := hA1_prop j hjA1
        have hne_e : e ≠ e' := fun hc ↦ hjF (by subst hc; simp [FA1, hAj, hTj])
        simp [base, hAi, hAj, hTi, hTj, hne_some hAi hAj hne_e,
          optPairDrop_some_some_ne hne_e, hT21]),
      sum_eq_card_mul_of_eq (FA0 e) (c := g (a - 1) T) (fun j hj ↦ by
        simp [FA0] at hj; simp [base, hAi, hTi, hj, ne_of_opt_eq_none hTi hj.2]),
      sum_eq_card_mul_of_eq (A0_idx \ FA0 e) (c := g (a - 2) T) (fun j hj ↦ by
        obtain ⟨hjA0, hjF⟩ := Finset.mem_sdiff.mp hj; obtain ⟨e', _, hAj, hTj⟩ := hA0_prop j hjA0
        have hne_e : e ≠ e' := fun hc ↦ hjF (by subst hc; simp [FA0, hAj, hTj])
        simp [base, hAi, hAj, hTi, hTj, ne_of_opt_eq_none hTi hTj, optPairDrop_some_some_ne hne_e]),
      sum_eq_card_mul_of_eq B_idx (c := g (a - 1) (T - 1)) (fun j hj ↦ by
        obtain ⟨bs, hbs, hAj, hTj⟩ := hB_prop j hj
        simp [base, hAi, hAj, hTi, hTj, ne_of_opt_eq_none hAi hAj,
          optPairDrop_some_some_ne (hne_S heS hbs), hT21]),
      sum_eq_card_mul_of_eq C_idx (c := g (a - 1) T) (fun j hj ↦ by
        simp [C_idx] at hj; simp [base, hAi, hTi, hj, ne_of_opt_eq_none hAi hj.1]),
      Finset.card_erase_of_mem hiFA1, Finset.card_sdiff_of_subset (hFA1_sub e),
      Finset.card_sdiff_of_subset (hFA0_sub e), hA1_card, hA0_card, hFA1_card e heS,
      hFA0_card e heS, hB_card, hC_card]; norm_num; ring
  have hbase_A0 (i : Fin n) (hi : i ∈ A0_idx) : (∑ j : Fin n, base i j) =
      g (a - 1) T + 3 * g (a - 1) T + ((3 * S_A.card - 3 : ℕ) : ℝ) * g (a - 2) T +
      ((S_A.card - 1 : ℕ) : ℝ) * g (a - 2) (T + 1) + ((3 * S_B.card : ℕ) : ℝ) * g (a - 1) T +
      ((n - 4 * S_A.card - 3 * S_B.card : ℕ) : ℝ) * g (a - 1) (T + 1) := by
    obtain ⟨e, heS, hAi, hTi⟩ := hA0_prop i hi
    rw [hsplit, ← Finset.union_sdiff_of_subset (hFA1_sub e), Finset.sum_union Finset.disjoint_sdiff,
      ← Finset.add_sum_erase A0_idx _ hi, show base i i = g (a - 1) T by simp [base, hAi, hTi],
      sum_eq_card_mul_of_eq (FA1 e) (c := g (a - 1) T) (fun j hj ↦ by
        simp [FA1] at hj; simp [base, hAi, hTi, hj, (ne_of_opt_eq_none hj.2 hTi).symm]),
      sum_eq_card_mul_of_eq (A1_idx \ FA1 e) (c := g (a - 2) T) (fun j hj ↦ by
        obtain ⟨hjA1, hjF⟩ := Finset.mem_sdiff.mp hj; obtain ⟨e', _, hAj, hTj⟩ := hA1_prop j hjA1
        have hne_e : e ≠ e' := fun hc ↦ hjF (by subst hc; simp [FA1, hAj, hTj])
        simp [base, hAi, hAj, hTi, hTj, (ne_of_opt_eq_none hTj hTi).symm,
          optPairDrop_some_some_ne hne_e]),
      sum_eq_card_mul_of_eq (A0_idx.erase i) (c := g (a - 2) (T + 1)) (fun j hj ↦ by
        obtain ⟨hne, hjA0⟩ := Finset.mem_erase.mp hj; obtain ⟨e', _, hAj, hTj⟩ := hA0_prop j hjA0
        have hne_e : e ≠ e' := fun hc ↦ by
          have h2le := Finset.card_le_card (show ({i, j} : Finset (Fin n)) ⊆ FA0 e from by
            simp [FA0, Finset.insert_subset_iff, hAi, hTi, hc ▸ hAj, hTj])
          rw [Finset.card_pair hne.symm, hFA0_card e heS] at h2le; omega
        simp [base, hAi, hAj, hTi, hTj, hne.symm, optPairDrop_some_some_ne hne_e]),
      sum_eq_card_mul_of_eq B_idx (c := g (a - 1) T) (fun j hj ↦ by
        obtain ⟨_, _, hAj, hTj⟩ := hB_prop j hj
        simp [base, hAi, hAj, hTi, hTj, ne_of_opt_eq_none hAi hAj]),
      sum_eq_card_mul_of_eq C_idx (c := g (a - 1) (T + 1)) (fun j hj ↦ by
        simp [C_idx] at hj; simp [base, hAi, hTi, hj, ne_of_opt_eq_none hAi hj.1]),
      Finset.card_erase_of_mem hi, Finset.card_sdiff_of_subset (hFA1_sub e), hA1_card, hA0_card,
      hFA1_card e heS, hB_card, hC_card]; norm_num; ring
  have hbase_B (i : Fin n) (hi : i ∈ B_idx) : (∑ j : Fin n, base i j) =
      g a (T - 1) + 2 * g a T + ((3 * S_B.card - 3 : ℕ) : ℝ) * g a (T - 1) +
      ((3 * S_A.card : ℕ) : ℝ) * g (a - 1) (T - 1) + ((S_A.card : ℕ) : ℝ) * g (a - 1) T +
      ((n - 4 * S_A.card - 3 * S_B.card : ℕ) : ℝ) * g a T := by
    obtain ⟨bs, hbs, hAi, hTi⟩ := hB_prop i hi
    have hiFB : i ∈ FB bs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAi, hTi⟩
    rw [hsplit, ← Finset.union_sdiff_of_subset (hFB_sub bs), Finset.sum_union Finset.disjoint_sdiff,
      ← Finset.add_sum_erase (FB bs) _ hiFB, show base i i = g a (T - 1) by simp [base, hAi, hTi],
      sum_eq_card_mul_of_eq ((FB bs).erase i) (c := g a T) (fun j hj ↦ by
        simp [FB] at hj; simp [base, hAi, hTi, Ne.symm hj.1, hj.2]),
      sum_eq_card_mul_of_eq (B_idx \ FB bs) (c := g a (T - 1)) (fun j hj ↦ by
        obtain ⟨hjB, hjF⟩ := Finset.mem_sdiff.mp hj; obtain ⟨bs', _, hAj, hTj⟩ := hB_prop j hjB
        have hne_b : bs ≠ bs' := fun hc ↦ hjF (by subst hc; simp [FB, hAj, hTj])
        simp [base, hAi, hAj, hTi, hTj, hne_some hTi hTj hne_b,
          optPairDrop_some_some_ne hne_b, hT21]),
      sum_eq_card_mul_of_eq A1_idx (c := g (a - 1) (T - 1)) (fun j hj ↦ by
        obtain ⟨e, heS, hAj, hTj⟩ := hA1_prop j hj
        simp [base, hAi, hAj, hTi, hTj, (ne_of_opt_eq_none hAj hAi).symm,
          optPairDrop_some_some_ne (hne_S heS hbs).symm, hT21]),
      sum_eq_card_mul_of_eq A0_idx (c := g (a - 1) T) (fun j hj ↦ by
        obtain ⟨_, _, hAj, hTj⟩ := hA0_prop j hj
        simp [base, hAi, hAj, hTi, hTj, (ne_of_opt_eq_none hAj hAi).symm]),
      sum_eq_card_mul_of_eq C_idx (c := g a T) (fun j hj ↦ by
        simp [C_idx] at hj; simp [base, hAi, hTi, hj, ne_of_opt_eq_none hTi hj.2]),
      Finset.card_erase_of_mem hiFB, Finset.card_sdiff_of_subset (hFB_sub bs), hB_card,
      hFB_card bs hbs, hA1_card, hA0_card, hC_card]; norm_num; ring
  have hbase_C (i : Fin n) (hi : i ∈ C_idx) : (∑ j : Fin n, base i j) =
      g a T + ((3 * S_A.card : ℕ) : ℝ) * g (a - 1) T + ((S_A.card : ℕ) : ℝ) * g (a - 1) (T + 1) +
      ((3 * S_B.card : ℕ) : ℝ) * g a T +
      ((n - 4 * S_A.card - 3 * S_B.card - 1 : ℕ) : ℝ) * g a (T + 1) := by
    obtain ⟨hAi, hTi⟩ := (Finset.mem_filter.mp hi).2
    rw [hsplit, ← Finset.add_sum_erase C_idx _ hi, show base i i = g a T by simp [base, hAi, hTi],
      sum_eq_card_mul_of_eq A1_idx (c := g (a - 1) T) (fun j hj ↦ by
        obtain ⟨_, _, hAj, hTj⟩ := hA1_prop j hj
        simp [base, hAi, hAj, hTi, hTj, (ne_of_opt_eq_none hAj hAi).symm]),
      sum_eq_card_mul_of_eq A0_idx (c := g (a - 1) (T + 1)) (fun j hj ↦ by
        obtain ⟨_, _, hAj, hTj⟩ := hA0_prop j hj
        simp [base, hAi, hAj, hTi, hTj, (ne_of_opt_eq_none hAj hAi).symm]),
      sum_eq_card_mul_of_eq B_idx (c := g a T) (fun j hj ↦ by
        obtain ⟨_, _, hAj, hTj⟩ := hB_prop j hj
        simp [base, hAi, hAj, hTi, hTj, (ne_of_opt_eq_none hTj hTi).symm]),
      sum_eq_card_mul_of_eq (C_idx.erase i) (c := g a (T + 1)) (fun j hj ↦ by
        simp [C_idx] at hj; simp [base, hAi, hTi, Ne.symm hj.1, hj.2]),
      Finset.card_erase_of_mem hi, hA1_card, hA0_card, hB_card, hC_card]; ring
  have hpart : (∑ p : Fin n × Fin n, lhsT p.1 p.2) =
      9 * a * (a - 1) * g (a - 2) (T - 1) + 6 * a * (a - 1) * g (a - 2) T +
      a * (a - 1) * g (a - 2) (T + 1) + (3 * a + 18 * a * b) * g (a - 1) (T - 1) +
      ((13 - (fam2C2 m : ℝ)) * a + 6 * a * b + 6 * a * u) * g (a - 1) T +
      2 * a * u * g (a - 1) (T + 1) + (3 * b + 9 * b * (b - 1)) * g a (T - 1) +
      ((6 - (fam2C2 m : ℝ)) * b + 6 * b * u + u + (fam2C2 m : ℝ) * a) * g a T +
      u * (u - 1) * g a (T + 1) + (fam2C2 m : ℝ) * b * g (a + 1) T := by
    rw [show (∑ p : Fin n × Fin n, lhsT p.1 p.2) = (∑ p : Fin n × Fin n, base p.1 p.2) +
        ∑ p : Fin n × Fin n, (lhsT p.1 p.2 - base p.1 p.2) from by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hnew_diff, Fintype.sum_prod_type]
    conv_lhs => arg 1; rw [hsplit, sum_eq_card_mul_of_eq A1_idx hbase_A1,
      sum_eq_card_mul_of_eq A0_idx hbase_A0, sum_eq_card_mul_of_eq B_idx hbase_B,
      sum_eq_card_mul_of_eq C_idx hbase_C, hA1_card, hA0_card, hB_card, hC_card]
    have hcu : ((n - 4 * S_A.card - 3 * S_B.card : ℕ) : ℝ) = u := by
      dsimp only [u, a, b]; rw [Nat.sub_sub, Nat.cast_sub h43]; push_cast; ring
    have hcU : u * ((n - 4 * S_A.card - 3 * S_B.card - 1 : ℕ) : ℝ) = u * (u - 1) := by
      have hs := sub_mul_sub_one_cast n (4 * S_A.card + 3 * S_B.card) h43
      rw [← Nat.sub_sub] at hs; dsimp only [u, a, b] at hs ⊢; push_cast at hs ⊢; linarith
    rw [hcu]; dsimp only [a, b]; push_cast
    linear_combination 3 * g (a - 2) (T - 1) * mul_sub3_cast S_A.card +
      g (a - 2) T * (3 * mul_sub1_cast S_A.card + mul_sub3_cast S_A.card) +
      g (a - 2) (T + 1) * mul_sub1_cast S_A.card +
      3 * g a (T - 1) * mul_sub3_cast S_B.card + g a (T + 1) * hcU
  have hA_step (p : Fin n × Fin n) : countFam2 m (h.step p) =
      (S_A.filter (fun e ↦ blkA p.1 ≠ some e ∧ blkA p.2 ≠ some e)).card +
        if isNewA p.1 p.2 then 1 else 0 := by
    rcases p with ⟨i, j⟩
    rw [countFam2, sum_fin_split_last (by omega), show (⟨n + 1 - 1 - 1, by omega⟩ :
      Fin (n + 1 - 1)) = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
    refine congrArg₂ (· + ·) ?_ (by
      simp only [isPatternFam2_step_last, isNewA, Bool.and_eq_true, decide_eq_true_eq, and_assoc])
    rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPatternFam2_step_lt, ne_eq,
      hblkA_iff, S_A, not_and, Bool.not_eq_true]
    exact ⟨fun ⟨he, h1, h2⟩ ↦ ⟨he, fun _ ↦ h1, fun _ ↦ h2⟩, fun ⟨he, h1, h2⟩ ↦ ⟨he, h1 he, h2 he⟩⟩
  have hT_step (p : Fin n × Fin n) : tridentCount (h.step p) =
      (S_T.filter (fun e ↦ blkT p.1 ≠ some e ∧ blkT p.2 ≠ some e)).card +
        if p.1 = p.2 then 0 else 1 := by
    rcases p with ⟨i, j⟩
    rw [tridentCount_def, sum_fin_split_last (by omega), show (⟨n + 1 - 1 - 1, by omega⟩ :
      Fin (n + 1 - 1)) = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp only; omega), isTrident_step_last]
    refine congrArg₂ (· + ·) ?_ (by by_cases hij : i = j <;> simp [hij])
    rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_T, Finset.mem_union,
      isTrident_step_lt h i j ⟨e.val, by omega⟩ e.isLt, Bool.and_eq_true, decide_eq_true_eq,
      ne_eq, hblkT_iff, not_and]
    have hnt (k : Fin n) (ht : isTrident h e = true) : (h.extLineages k ≠ (e.val, .o0) ∧
        h.extLineages k ≠ (e.val, .mid) ∧ h.extLineages k ≠ (e.val, .o1)) ↔
        extEventIdx h k ≠ e := by
      refine ⟨fun ⟨h1, h2, h3⟩ hke ↦ ?_, fun hk ↦ ⟨?_, ?_, ?_⟩⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, hi0, hi1, hi2, hmem⟩ := trident_ext_triple h ht
        rcases hmem k hke with rfl | rfl | rfl <;> [exact h1 hi0; exact h2 hi1; exact h3 hi2]
      all_goals exact fun hc ↦ hk (Fin.ext (by simp [extEventIdx_val, hc]))
    exact ⟨fun ⟨ht, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨(htr_mem e).mpr ht,
        fun _ ↦ (hnt i ht).mp ⟨h1, h2, h3⟩, fun _ ↦ (hnt j ht).mp ⟨h4, h5, h6⟩⟩,
      fun ⟨hm, hi, hj⟩ ↦ let ht := (htr_mem e).mp hm; let qi := (hnt i ht).mpr (hi ht)
        let qj := (hnt j ht).mpr (hj ht); ⟨ht, qi.1, qi.2.1, qi.2.2, qj.1, qj.2.1, qj.2.2⟩⟩
  have hsum_eq : (∑ p : Fin n × Fin n,
        ((countFam2 m (h.step p)).descFactorial r : ℝ) * (tridentCount (h.step p) : ℝ) ^ s) =
      ∑ p : Fin n × Fin n, lhsT p.1 p.2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hA_step p, hT_step p]; dsimp only [lhsT, g, stepG]; push_cast; congr 1
    set k := (S_A.filter (fun e ↦ blkA p.1 ≠ some e ∧ blkA p.2 ≠ some e)).card
    have hA_le : k ≤ a_nat := hSA_card ▸ Finset.card_filter_le _ _
    have hA_diff : a_nat - k ≤ 2 := by
      have hfilt := Finset.card_filter_add_card_filter_not (s := S_A)
        (fun e ↦ blkA p.1 ≠ some e ∧ blkA p.2 ≠ some e)
      have hc1 (o : Option (Fin (n - 1))) : o.toFinset.card ≤ 1 := by cases o <;> simp
      have hle2 : (S_A.filter (fun e ↦ ¬(blkA p.1 ≠ some e ∧ blkA p.2 ≠ some e))).card ≤ 2 :=
        (Finset.card_le_card (t := (blkA p.1).toFinset ∪ (blkA p.2).toFinset) fun e he ↦ by
          simp only [Finset.mem_filter, not_and, not_not, Finset.mem_union,
            Option.mem_toFinset] at he ⊢; tauto).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (hc1 _) (hc1 _)))
      change _ + _ = _ at hfilt; omega
    by_cases hnew : isNewA p.1 p.2 = true
    · have hnew' := hnew; simp only [isNewA, Bool.and_eq_true, decide_eq_true_eq] at hnew'
      obtain ⟨⟨⟨_, hidx⟩, hti⟩, _⟩ := hnew'
      cases hp : isPatternFam2 m h (extEventIdx h p.1)
      · have hAn : ∀ q : Fin n, extEventIdx h q = extEventIdx h p.1 → blkA q = none := fun q hq ↦
          (hblkA_none q).mpr fun e he ↦ ownsFam2_eq_false_of_not_pattern
            (Finset.mem_filter.mp he).2 (hq ▸ hti) (hq ▸ hp)
        have hk0 : k = a_nat := by dsimp only [k]; rw [Finset.filter_true_of_mem fun e _ ↦
          ⟨by simp [hAn p.1 rfl], by simp [hAn p.2 hidx.symm]⟩, hSA_card]
        simp only [hnew, ↓reduceIte, hk0]
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
      · set e := extEventIdx h p.1
        have heS : e ∈ S_A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        obtain ⟨_, _, _, hev, _⟩ := isPatternFam2_spec hp
        have hA_of (q : Fin n) (hq : extEventIdx h q = e) : blkA q = some e := (hblkA_iff q e).mpr
          ⟨heS, by simp [ownsFam2_def, hp, hev, ← extEventIdx_val, hq]⟩
        have hk1 : k = a_nat - 1 := by
          dsimp only [k]; rw [← hSA_card, card_erase_opt_pair, hA_of p.1 rfl, hA_of p.2 hidx.symm]
          dsimp only; rw [Finset.erase_idem, Finset.card_erase_of_mem heS]
        have hpos : 1 ≤ a_nat := by rw [← hSA_card]; exact Finset.card_pos.mpr ⟨e, heS⟩
        simp only [hnew, ↓reduceIte, hk1, Nat.sub_add_cancel hpos, Nat.cast_sub hpos,
          Nat.cast_one, sub_add_cancel]
    · simp only [eq_false hnew, ↓reduceIte, add_zero]
      rcases (by omega : k = a_nat ∨ k + 1 = a_nat ∨ k + 2 = a_nat) with h0 | h1 | h2
      · rw [h0]; simp
      · rw [show k = a_nat - 1 by omega, Nat.cast_sub (by omega : 1 ≤ a_nat), Nat.cast_one,
          ite_eq_right (by linarith), ite_eq_left rfl]
      · rw [show k = a_nat - 2 by omega, Nat.cast_sub (by omega : 2 ≤ a_nat), Nat.cast_ofNat,
          ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left rfl]
  have halg := sum_step_algebra_family2 (n := n) (c₂ := fam2C2 m) (r := r) (s := s) a_nat S_B.card
  have hT_eq : (a_nat : ℝ) + (S_B.card : ℝ) = (tridentCount h : ℝ) := mod_cast hSA_card ▸ hT_nat
  dsimp only [a, b, T, u] at hpart halg; rw [hSA_card] at hpart; rw [hsum_eq, hpart, halg, hT_eq]

/-! ### 3. Mixed Moments, Lemma 6, Moment Pumping, and Theorem 2(B) for `(b-iv)` & `(b-v)` -/

/-- Joint falling-factorial/power moment `E[(X_n)_r T_n^s]` for `(b-iv)` (`0` for `n < 2`). -/
noncomputable def mixedB4Moment (n r s : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    ∫ h, ((countB4 h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ s ∂(forwardMeasure ⟨n, hn⟩)
  else 0
/-- Unfolding characterization of `mixedB4Moment`. -/
theorem mixedB4Moment_def (n r s : ℕ) : mixedB4Moment n r s = if hn : 2 ≤ n then
    ∫ h, ((countB4 h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ s ∂(forwardMeasure ⟨n, hn⟩)
  else 0 := by rfl
@[simp] theorem mixedB4Moment_of_two_le {n : ℕ} (hn : 2 ≤ n) (r s : ℕ) : mixedB4Moment n r s =
    ∫ h, ((countB4 h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ s
      ∂(forwardMeasure ⟨n, hn⟩) := by simp [mixedB4Moment_def, hn]
/-- At `r = 0`, `mixedB4Moment n 0 s` equals `tridentRawMoment n s`. -/
theorem mixedB4Moment_zero_left (n s : ℕ) : mixedB4Moment n 0 s = tridentRawMoment n s := by
  by_cases hn : 2 ≤ n <;> simp [mixedB4Moment_def, tridentRawMoment_def, hn]

/-- Joint falling-factorial/power moment `E[(X_n)_r T_n^s]` for `(b-v)` (`0` for `n < 2`). -/
noncomputable def mixedB5Moment (n r s : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    ∫ h, ((countB5 h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ s ∂(forwardMeasure ⟨n, hn⟩)
  else 0
/-- Unfolding characterization of `mixedB5Moment`. -/
theorem mixedB5Moment_def (n r s : ℕ) : mixedB5Moment n r s = if hn : 2 ≤ n then
    ∫ h, ((countB5 h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ s ∂(forwardMeasure ⟨n, hn⟩)
  else 0 := by rfl
@[simp] theorem mixedB5Moment_of_two_le {n : ℕ} (hn : 2 ≤ n) (r s : ℕ) : mixedB5Moment n r s =
    ∫ h, ((countB5 h).descFactorial r : ℝ) * (tridentCount h : ℝ) ^ s
      ∂(forwardMeasure ⟨n, hn⟩) := by simp [mixedB5Moment_def, hn]
/-- At `r = 0`, `mixedB5Moment n 0 s` equals `tridentRawMoment n s`. -/
theorem mixedB5Moment_zero_left (n s : ℕ) : mixedB5Moment n 0 s = tridentRawMoment n s := by
  by_cases hn : 2 ≤ n <;> simp [mixedB5Moment_def, tridentRawMoment_def, hn]

private lemma rec_mixedFam2Moment (m : Fam2Mode) {n : ℕ} (hn : 2 ≤ n) (r s : ℕ) :
    let M (k r' s' : ℕ) : ℝ := if hk : 2 ≤ k then
      ∫ h, ((countFam2 m h).descFactorial r' : ℝ) * (tridentCount h : ℝ) ^ s'
        ∂(forwardMeasure ⟨k, hk⟩) else 0
    M (n + 1) r s = (1 - (4 * (r : ℝ) + 3 * (s : ℝ)) / (n : ℝ)) ^ 2 * M n r s +
      ((fam2C2 m : ℝ) * (r : ℝ) / (n : ℝ) ^ 2) * M n (r - 1) (s + 1) -
      ((fam2C2 m : ℝ) * (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2) * M n (r - 1) s +
      ∑ j ∈ Finset.range s, ((s.choose j : ℝ) + fam2Lam1 r s j / (n : ℝ) +
        fam2Lam2 r s j / (n : ℝ) ^ 2) * M n r j := by
  intro M; let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let X (k r' s' : ℕ) (h : ForwardHistory k) : ℝ :=
    ((countFam2 m h).descFactorial r' : ℝ) * (tridentCount h : ℝ) ^ s'
  have hM (r' s' : ℕ) : M n r' s' = ∫ h, X n r' s' h ∂(forwardMeasure ⟨n, hn⟩) := by simp [M, X, hn]
  rw [show M (n + 1) r s = ∫ h, X (n + 1) r s h ∂(forwardMeasure ⟨n + 1, by omega⟩) by
      simp [M, X, show 2 ≤ n + 1 by omega], integral_forwardMeasure_step hn]
  have hpt (h : ForwardHistory n) : (∑ p : Fin n × Fin n, X (n + 1) r s (h.step p)) / (n : ℝ) ^ 2 =
      (1 - (4 * (r : ℝ) + 3 * (s : ℝ)) / (n : ℝ)) ^ 2 * X n r s h +
      ((fam2C2 m : ℝ) * (r : ℝ) / (n : ℝ) ^ 2) * X n (r - 1) (s + 1) h -
      ((fam2C2 m : ℝ) * (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2) * X n (r - 1) s h +
      ∑ j ∈ Finset.range s, ((s.choose j : ℝ) + fam2Lam1 r s j / (n : ℝ) +
        fam2Lam2 r s j / (n : ℝ) ^ 2) * X n r j h := by
    dsimp only [X]; rw [sum_step_descFac_fam2 m h r s, add_div, sub_div, add_div, Finset.sum_div]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
      (Finset.sum_congr rfl fun _ _ ↦ by field_simp [hn0]) <;>
      first | (field_simp [hn0]; ring) | ring
  simp_rw [hpt]; rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_forwardMeasure_finset_sum ⟨n, hn⟩]
  simp_rw [integral_const_mul, ← hM]

/-- **Lemma 6**: exact one-step mixed falling-factorial/power moment
recurrence for sporadic pattern `(b-iv)`. -/
theorem rec_mixedB4Moment {n : ℕ} (hn : 2 ≤ n) (r s : ℕ) :
    mixedB4Moment (n + 1) r s =
      (1 - (4 * (r : ℝ) + 3 * (s : ℝ)) / (n : ℝ)) ^ 2 * mixedB4Moment n r s +
      (4 * (r : ℝ) / (n : ℝ) ^ 2) * mixedB4Moment n (r - 1) (s + 1) -
      (4 * (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2) * mixedB4Moment n (r - 1) s +
      ∑ j ∈ Finset.range s,
        ((s.choose j : ℝ) + fam2Lam1 r s j / (n : ℝ) + fam2Lam2 r s j / (n : ℝ) ^ 2) *
          mixedB4Moment n r j := by
  have h := rec_mixedFam2Moment .b4 hn r s
  simp only [countFam2_b4, fam2C2, Nat.cast_ofNat] at h; simpa only [← mixedB4Moment_def] using h

/-- Exact one-step mixed falling-factorial/power moment recurrence for sporadic pattern `(b-v)`. -/
theorem rec_mixedB5Moment {n : ℕ} (hn : 2 ≤ n) (r s : ℕ) :
    mixedB5Moment (n + 1) r s =
      (1 - (4 * (r : ℝ) + 3 * (s : ℝ)) / (n : ℝ)) ^ 2 * mixedB5Moment n r s +
      (2 * (r : ℝ) / (n : ℝ) ^ 2) * mixedB5Moment n (r - 1) (s + 1) -
      (2 * (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2) * mixedB5Moment n (r - 1) s +
      ∑ j ∈ Finset.range s,
        ((s.choose j : ℝ) + fam2Lam1 r s j / (n : ℝ) + fam2Lam2 r s j / (n : ℝ) ^ 2) *
          mixedB5Moment n r j := by
  have h := rec_mixedFam2Moment .b5 hn r s
  simp only [countFam2_b5, fam2C2, Nat.cast_ofNat] at h; simpa only [← mixedB5Moment_def] using h

private lemma asymptoticSim_div_pow (c : ℝ) (p : ℕ) :
    AsymptoticSim (fun n : ℕ ↦ c / (n : ℝ) ^ p) c (fun n ↦ (n : ℝ) ^ (-(p : ℝ))) := by
  rw [asymptoticSim_def]
  exact (isLittleO_zero _ _).congr' ((eventually_ge_atTop 1).mono fun n _ ↦ by
    dsimp only; rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast, div_eq_mul_inv, sub_self])
    EventuallyEq.rfl

private lemma isLittleO_div_pow_mul_of_lt {f : ℕ → ℝ} {c α β : ℝ} (p : ℕ)
    (hf : AsymptoticSim f c (fun n ↦ (n : ℝ) ^ α)) (hα : α - (p : ℝ) < β) :
    (fun n : ℕ ↦ (1 / (n : ℝ) ^ p) * f n) =o[atTop] (fun n ↦ (n : ℝ) ^ β) := by
  have hmul : AsymptoticSim (fun n ↦ (1 / (n : ℝ) ^ p) * f n) (1 * c)
      (fun n ↦ (n : ℝ) ^ (α - (p : ℝ))) :=
    ((asymptoticSim_div_pow 1 p).mul hf).congr_eventually_right <|
      (eventually_ge_atTop 1).mono fun n hn ↦ by
        dsimp only; rw [← Real.rpow_add (Nat.cast_pos.mpr hn), neg_add_eq_sub]
  rw [one_mul] at hmul; exact hmul.isLittleO_rpow_of_lt hα

private lemma asymptoticSim_fam2_pumping {M : ℕ → ℕ → ℕ → ℝ} (c₂ : ℕ) (hc₂ : 0 < c₂)
    (hzero : ∀ s : ℕ, AsymptoticSim (fun n ↦ M n 0 s) ((1 / 7 : ℝ) ^ s) (fun n ↦ (n : ℝ) ^ (s : ℝ)))
    (hrec : ∀ {n : ℕ}, 2 ≤ n → ∀ r s : ℕ,
      M (n + 1) r s = (1 - (4 * (r : ℝ) + 3 * (s : ℝ)) / (n : ℝ)) ^ 2 * M n r s +
        ((c₂ : ℝ) * (r : ℝ) / (n : ℝ) ^ 2) * M n (r - 1) (s + 1) -
        ((c₂ : ℝ) * (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2) * M n (r - 1) s +
        ∑ j ∈ Finset.range s, ((s.choose j : ℝ) + fam2Lam1 r s j / (n : ℝ) +
          fam2Lam2 r s j / (n : ℝ) ^ 2) * M n r j) :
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
      rwa [show cr * L r (s + 1) = 8 * ((r + 1 : ℕ) : ℝ) * L (r + 1) s by
        dsimp only [L, lam, cr]; rw [pow_succ _ r, pow_succ _ s]; field_simp [hc₂_ne]; ring] at hmul
    have hlow1 : (fun n : ℕ ↦ -(cr * (((r + 1 : ℕ) : ℝ) - 1) / (n : ℝ) ^ 2) * M n r s) =o[atTop]
        (fun n ↦ (n : ℝ) ^ ((s : ℝ) - 1)) :=
      ((isLittleO_div_pow_mul_of_lt (β := (s : ℝ) - 1) 2 (ih_r s) (by push_cast; linarith)
        ).const_mul_left (-(cr * (((r + 1 : ℕ) : ℝ) - 1)))).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
    have hlow2 : AsymptoticSim (fun n : ℕ ↦ ∑ j ∈ Finset.range s, ((s.choose j : ℝ) +
          fam2Lam1 (r + 1) s j / (n : ℝ) + fam2Lam2 (r + 1) s j / (n : ℝ) ^ 2) * M n (r + 1) j)
        (7 * (s : ℝ) * L (r + 1) s) (fun n ↦ (n : ℝ) ^ ((s : ℝ) - 1)) := by
      cases s with
      | zero => simp [asymptoticSim_zero_iff]
      | succ s' =>
        rw [asymptoticSim_def]
        have hlam_o (j : ℕ) (hj : j ≤ s') : (fun n : ℕ ↦ (fam2Lam1 (r + 1) (s' + 1) j / (n : ℝ) +
            fam2Lam2 (r + 1) (s' + 1) j / (n : ℝ) ^ 2) * M n (r + 1) j) =o[atTop]
            (fun n ↦ (n : ℝ) ^ (s' : ℝ)) := by
          have ihj := ih_s j (Nat.lt_succ_of_le hj); have hle : (j : ℝ) ≤ (s' : ℝ) := mod_cast hj
          exact (((isLittleO_div_pow_mul_of_lt (β := (s' : ℝ)) 1 ihj (by push_cast; linarith)
              ).const_mul_left (fam2Lam1 (r + 1) (s' + 1) j)).add
            ((isLittleO_div_pow_mul_of_lt (β := (s' : ℝ)) 2 ihj (by push_cast; linarith)
              ).const_mul_left (fam2Lam2 (r + 1) (s' + 1) j))).congr'
            (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
        have hterm (j : ℕ) (hj : j ∈ Finset.range s') : (fun n : ℕ ↦ (((s' + 1).choose j : ℝ) +
            fam2Lam1 (r + 1) (s' + 1) j / (n : ℝ) + fam2Lam2 (r + 1) (s' + 1) j / (n : ℝ) ^ 2) *
            M n (r + 1) j) =o[atTop] (fun n ↦ (n : ℝ) ^ (s' : ℝ)) := by
          have hlt := Finset.mem_range.mp hj
          exact ((((ih_s j (by omega)).isLittleO_rpow_of_lt (Nat.cast_lt.mpr hlt)).const_mul_left
            ((s' + 1).choose j : ℝ)).add (hlam_o j hlt.le)).congr'
            (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
        have htop_lead : (fun n : ℕ ↦ ((s' + 1 : ℕ) : ℝ) * M n (r + 1) s' -
            7 * ((s' + 1 : ℕ) : ℝ) * L (r + 1) (s' + 1) * (n : ℝ) ^ (s' : ℝ)) =o[atTop]
            (fun n ↦ (n : ℝ) ^ (s' : ℝ)) := by
          rw [show 7 * ((s' + 1 : ℕ) : ℝ) * L (r + 1) (s' + 1) =
              ((s' + 1 : ℕ) : ℝ) * L (r + 1) s' by dsimp only [L]; rw [pow_succ _ s']; ring]
          exact ((asymptoticSim_def _ _ _).mp ((ih_s s' (Nat.lt_succ_self s')).const_mul
            ((s' + 1 : ℕ) : ℝ))).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
        rw [show (((s' + 1 : ℕ) : ℝ) - 1) = (s' : ℝ) by push_cast; ring]
        refine (((IsLittleO.fun_sum hterm).add htop_lead).add (hlam_o s' le_rfl)).congr'
          (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
        dsimp only; rw [Finset.sum_range_succ, Nat.choose_succ_self_right]; ring
    have hψ : AsymptoticSim
        (fun n ↦ (cr / (n : ℝ) ^ 2) * M n r (s + 1) -
          (cr * (((r + 1 : ℕ) : ℝ) - 1) / (n : ℝ) ^ 2) * M n r s +
          ∑ j ∈ Finset.range s, ((s.choose j : ℝ) + fam2Lam1 (r + 1) s j / (n : ℝ) +
            fam2Lam2 (r + 1) s j / (n : ℝ) ^ 2) * M n (r + 1) j)
        ((8 * ((r + 1 : ℕ) : ℝ) + 7 * (s : ℝ)) * L (r + 1) s)
        (fun n ↦ (n : ℝ) ^ ((s : ℝ) - 1)) := by
      have h12 := (hmain.add_isLittleO hlow1).add hlow2
      rw [show 8 * ((r + 1 : ℕ) : ℝ) * L (r + 1) s + 7 * (s : ℝ) * L (r + 1) s =
        (8 * ((r + 1 : ℕ) : ℝ) + 7 * (s : ℝ)) * L (r + 1) s by ring] at h12
      exact h12.congr_eventually (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
    have htrans := asymptoticSim_of_recurrence (φ := fun n ↦ M n (r + 1) s) (κ := κ)
      (by dsimp only [κ]; push_cast; linarith) (fun n hn ↦ by
        rw [hrec (by omega : 2 ≤ n) (r + 1) s]; simp only [Nat.add_sub_cancel]
        dsimp only [κ, cr]; push_cast; ring) hψ
    have hden_ne : 8 * ((r + 1 : ℕ) : ℝ) + 7 * (s : ℝ) ≠ 0 := by positivity
    rwa [show 2 * (κ : ℝ) + ((s : ℝ) - 1) + 1 = 8 * ((r + 1 : ℕ) : ℝ) + 7 * (s : ℝ) by
        dsimp only [κ]; push_cast; ring,
      mul_div_cancel_left₀ _ hden_ne, show (s : ℝ) - 1 + 1 = (s : ℝ) by ring] at htrans

/-- Joint falling-factorial/power moment asymptotics for sporadic pattern `(b-iv)`:
`E[(X_n)_r T_n^s] ~ (1 / 14)^r (1 / 7)^s n^s`. -/
theorem asymptoticSim_mixedB4Moment (r s : ℕ) :
    AsymptoticSim (fun n ↦ mixedB4Moment n r s)
      ((1 / 14 : ℝ) ^ r * (1 / 7 : ℝ) ^ s) (fun n ↦ (n : ℝ) ^ (s : ℝ)) := by
  have h := asymptoticSim_fam2_pumping (M := mixedB4Moment) 4 (by norm_num)
    (fun s' ↦ (asymptoticSim_tridentRawMoment s').congr_eventually
      (Eventually.of_forall fun n ↦ (mixedB4Moment_zero_left n s').symm))
    (fun hn r' s' ↦ by simpa only [Nat.cast_ofNat] using rec_mixedB4Moment hn r' s') r s
  rwa [show ((4 : ℕ) : ℝ) / 56 = 1 / 14 by norm_num] at h

/-- Joint falling-factorial/power moment asymptotics for sporadic pattern `(b-v)`:
`E[(X_n)_r T_n^s] ~ (1 / 28)^r (1 / 7)^s n^s`. -/
theorem asymptoticSim_mixedB5Moment (r s : ℕ) :
    AsymptoticSim (fun n ↦ mixedB5Moment n r s)
      ((1 / 28 : ℝ) ^ r * (1 / 7 : ℝ) ^ s) (fun n ↦ (n : ℝ) ^ (s : ℝ)) := by
  have h := asymptoticSim_fam2_pumping (M := mixedB5Moment) 2 (by norm_num)
    (fun s' ↦ (asymptoticSim_tridentRawMoment s').congr_eventually
      (Eventually.of_forall fun n ↦ (mixedB5Moment_zero_left n s').symm))
    (fun hn r' s' ↦ by simpa only [Nat.cast_ofNat] using rec_mixedB5Moment hn r' s') r s
  rwa [show ((2 : ℕ) : ℝ) / 56 = 1 / 28 by norm_num] at h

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

/-- **Theorem 2(B)** for `(b-iv)` (`ℕ`-valued): `countB4` converges in law to `Poisson(1 / 14)`. -/
theorem tendstoInDistribution_b4_forward :
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ countB4 h)
      atTop id forwardMeasure (ProbabilityTheory.poissonMeasure (1 / 14)) :=
  (tendstoInDistribution_poisson_pair_of_mixed (M := mixedB4Moment) countB4 (1 / 14)
    (fun hn r' ↦ by simpa using mixedB4Moment_of_two_le hn r' 0)
    (fun r' ↦ by simpa using asymptoticSim_mixedB4Moment r' 0)).1

/-- **Theorem 2(B)** for `(b-iv)` (`ℝ`-valued): `countB4` converges in law to
`(poissonMeasure (1 / 14)).map Nat.cast`. -/
theorem tendstoInDistribution_b4_forward_real :
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ (countB4 h : ℝ))
      atTop id forwardMeasure ((ProbabilityTheory.poissonMeasure (1 / 14)).map Nat.cast) :=
  (tendstoInDistribution_poisson_pair_of_mixed (M := mixedB4Moment) countB4 (1 / 14)
    (fun hn r' ↦ by simpa using mixedB4Moment_of_two_le hn r' 0)
    (fun r' ↦ by simpa using asymptoticSim_mixedB4Moment r' 0)).2

/-- **Theorem 2(B)** for `(b-v)` (`ℕ`-valued): `countB5` converges in law to `Poisson(1 / 28)`. -/
theorem tendstoInDistribution_b5_forward :
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ countB5 h)
      atTop id forwardMeasure (ProbabilityTheory.poissonMeasure (1 / 28)) :=
  (tendstoInDistribution_poisson_pair_of_mixed (M := mixedB5Moment) countB5 (1 / 28)
    (fun hn r' ↦ by simpa using mixedB5Moment_of_two_le hn r' 0)
    (fun r' ↦ by simpa using asymptoticSim_mixedB5Moment r' 0)).1

/-- **Theorem 2(B)** for `(b-v)` (`ℝ`-valued): `countB5` converges in law to
`(poissonMeasure (1 / 28)).map Nat.cast`. -/
theorem tendstoInDistribution_b5_forward_real :
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ (countB5 h : ℝ))
      atTop id forwardMeasure ((ProbabilityTheory.poissonMeasure (1 / 28)).map Nat.cast) :=
  (tendstoInDistribution_poisson_pair_of_mixed (M := mixedB5Moment) countB5 (1 / 28)
    (fun hn r' ↦ by simpa using mixedB5Moment_of_two_le hn r' 0)
    (fun r' ↦ by simpa using asymptoticSim_mixedB5Moment r' 0)).2

end Papers.arxiv_2204_07676
