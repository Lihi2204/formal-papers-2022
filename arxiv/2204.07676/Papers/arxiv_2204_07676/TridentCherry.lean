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

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2204_07676.Asymptotics
public import Papers.arxiv_2204_07676.Defs
public import Papers.arxiv_2204_07676.MomentLimits

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Trident Central Moments, Gaussian Limit Law, and Cherry Poisson Limit Law

This module formalizes the Markov chain transition structure, exact mean and second-moment closed
forms, central-moment recurrence, asymptotic Gaussian central moments, central limit theorem, weak
law of large numbers, and raw-moment asymptotics for tridents, together with the falling-factorial
recurrence and Poisson limit law for cherries on forward-construction histories.

## Main declarations
* `Papers.arxiv_2204_07676.isTridentExtIdx`, `Papers.arxiv_2204_07676.card_tridentExtIdx`,
  `Papers.arxiv_2204_07676.sum_step_tridentCount_eq`,
  `Papers.arxiv_2204_07676.tridentMarkov_eq_map_tridentCount`.
* `Papers.arxiv_2204_07676.tridentMean_eq_closedForm`,
  `Papers.arxiv_2204_07676.tridentSecondMoment_eq_closedForm`,
  `Papers.arxiv_2204_07676.tridentCentralMoment_succ`,
  `Papers.arxiv_2204_07676.asymptoticSim_tridentCentralMoment`.
* `Papers.arxiv_2204_07676.tendstoInDistribution_trident_forward`,
  `Papers.arxiv_2204_07676.tendsto_prob_trident_div_forward`,
  `Papers.arxiv_2204_07676.asymptoticSim_tridentRawMoment`,
  `Papers.arxiv_2204_07676.cherryDescFactorialMoment_succ`,
  `Papers.arxiv_2204_07676.tendstoInDistribution_cherry_forward`.

## Source correspondence
From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`): Section 1 and Section 2 Lemmas 1–3,
Proposition 1, and Section 3 equations.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2204_07676

open Asymptotics Filter Finset MeasureTheory PhylogeneticTree ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

private lemma integral_forwardMeasure_finset_sum {ι : Type*} (n : NatGe2) (s : Finset ι)
    (f : ι → ForwardHistory n.1 → ℝ) :
    ∫ h, (∑ i ∈ s, f i h) ∂(forwardMeasure n) = ∑ i ∈ s, ∫ h, f i h ∂(forwardMeasure n) := by
  simp only [integral_forwardMeasure_eq_sum]; rw [Finset.sum_comm, Finset.sum_div]

/-! ### 1. Exact Step Transition and Standalone Markov Chain for Tridents -/

/-- The originating event index in `Fin (n - 1)` of the `i`-th external lineage of `h`. -/
def extEventIdx {n : ℕ} (h : ForwardHistory n) (i : Fin n) : Fin (n - 1) :=
  ⟨(h.extLineages i).1, h.extLineages_fst_lt i⟩
@[simp, grind =] theorem extEventIdx_val {n : ℕ} (h : ForwardHistory n) (i : Fin n) :
    (extEventIdx h i).val = (h.extLineages i).1 := by rfl
@[simp] theorem extEventIdx_extIndexOf {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1))
    (s : LineageSlot) (hs : isExt h (e.val, s) = true) :
    extEventIdx h (extIndexOf h (e.val, s) hs) = e := by ext; simp [extEventIdx]

private lemma slot_mem_retic_of_isRetic {ev : EventRecord} (hr : ev.isRetic = true)
    {s : LineageSlot} (hv : ev.validSlot s = true) : s = .o0 ∨ s = .mid ∨ s = .o1 := by
  cases ev with
  | initBranch | branch _ => simp at hr
  | retic _ _ =>
    cases s with
    | b0 | b1 => exact False.elim (Bool.false_ne_true (Eq.trans rfl hv))
    | o0 | mid | o1 => simp
private lemma slot_mem_branch_of_isBranch {ev : EventRecord} (hb : ev.isBranch = true)
    {s : LineageSlot} (hv : ev.validSlot s = true) : s = .b0 ∨ s = .b1 := by
  cases ev with
  | initBranch | branch _ =>
    cases s with
    | b0 | b1 => simp
    | o0 | mid | o1 => exact False.elim (Bool.false_ne_true (Eq.trans rfl hv))
  | retic _ _ => simp at hb

/-- Decidable Boolean test whether the `i`-th external lineage of `h` belongs to a trident. -/
def isTridentExtIdx {n : ℕ} (h : ForwardHistory n) (i : Fin n) : Bool :=
  decide (∃ e : Fin (n - 1), isTrident h e = true ∧
    h.extLineages i ∈ [(e.val, .o0), (e.val, .mid), (e.val, .o1)])
/-- Unfolding characterization of `isTridentExtIdx`. -/
theorem isTridentExtIdx_def {n : ℕ} (h : ForwardHistory n) (i : Fin n) :
    isTridentExtIdx h i = decide (∃ e : Fin (n - 1), isTrident h e = true ∧
      h.extLineages i ∈ [(e.val, .o0), (e.val, .mid), (e.val, .o1)]) := by rfl

/-- An external lineage `i` belongs to a trident if and only if `extEventIdx h i` is a trident. -/
theorem isTridentExtIdx_eq_isTrident_extEventIdx {n : ℕ} (h : ForwardHistory n) (i : Fin n) :
    isTridentExtIdx h i = isTrident h (extEventIdx h i) := by
  apply Bool.eq_iff_iff.mpr; rw [isTridentExtIdx_def, decide_eq_true_eq]
  refine ⟨fun ⟨e, he, hm⟩ ↦ ?_, fun he ↦ ⟨extEventIdx h i, he, ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have hf : extEventIdx h i = e := by ext; rcases hm with h1 | h1 | h1 <;> simp [extEventIdx, h1]
    rwa [hf]
  · rcases slot_mem_retic_of_isRetic (((isTrident_eq_true_iff h _).mp he).1)
      (h.extLineages_validSlot i) with hs | hs | hs <;> simp [Prod.ext_iff, hs]

private lemma card_fiber_trident {n : ℕ} (h : ForwardHistory n) {e : Fin (n - 1)}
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
    have hv := h.extLineages_validSlot i
    rw [show (⟨(h.extLineages i).1, h.extLineages_fst_lt i⟩ : Fin (n - 1)) = e from hi] at hv
    rcases slot_mem_retic_of_isRetic hr hv with hs | hs | hs
    · exact Or.inl ((extIndexOf_eq_iff h _ ho0 i).mpr (Prod.ext (congrArg Fin.val hi) hs)).symm
    · exact Or.inr <| Or.inl
        ((extIndexOf_eq_iff h _ hmid i).mpr (Prod.ext (congrArg Fin.val hi) hs)).symm
    · exact Or.inr <| Or.inr
        ((extIndexOf_eq_iff h _ ho1 i).mpr (Prod.ext (congrArg Fin.val hi) hs)).symm
  rw [hset, Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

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
    have hv := h.extLineages_validSlot i
    rw [show (⟨(h.extLineages i).1, h.extLineages_fst_lt i⟩ : Fin (n - 1)) = e from hi] at hv
    rcases slot_mem_branch_of_isBranch hb hv with hs | hs
    · exact Or.inl ((extIndexOf_eq_iff h _ hb0 i).mpr (Prod.ext (congrArg Fin.val hi) hs)).symm
    · exact Or.inr ((extIndexOf_eq_iff h _ hb1 i).mpr (Prod.ext (congrArg Fin.val hi) hs)).symm
  rw [hset, Finset.card_insert_of_notMem (by simp [h01]), Finset.card_singleton]

private lemma card_filter_extEventIdx_mem {n r : ℕ} (h : ForwardHistory n)
    (S : Finset (Fin (n - 1)))
    (hfiber : ∀ e ∈ S, (Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e)).card = r) :
    (Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i ∈ S)).card = r * S.card := by
  have hbi : Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i ∈ S) =
      S.biUnion (fun e ↦ Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e)) := by ext i; simp
  rw [hbi, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e₁ _ e₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    exact fun _ hi₁ hi₂ ↦ hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)

private def tridentFinset {n : ℕ} (h : ForwardHistory n) : Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun e ↦ isTrident h e = true)
private lemma card_tridentFinset {n : ℕ} (h : ForwardHistory n) :
    (tridentFinset h).card = tridentCount h := by rw [tridentCount_def]; simp [tridentFinset]
private lemma mem_tridentFinset_iff {n : ℕ} (h : ForwardHistory n) (i : Fin n) :
    extEventIdx h i ∈ tridentFinset h ↔ isTridentExtIdx h i = true := by
  rw [tridentFinset, Finset.mem_filter, isTridentExtIdx_eq_isTrident_extEventIdx]; simp

/-- Exactly `3 * tridentCount h` external lineages of `h` belong to tridents. -/
theorem card_tridentExtIdx {n : ℕ} (h : ForwardHistory n) :
    (Finset.univ.filter (fun i : Fin n ↦ isTridentExtIdx h i = true)).card =
      3 * tridentCount h := by
  rw [← card_tridentFinset h, show Finset.univ.filter (fun i : Fin n ↦ isTridentExtIdx h i = true) =
    Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i ∈ tridentFinset h) by
      ext i; simp [mem_tridentFinset_iff]]
  exact card_filter_extEventIdx_mem h (tridentFinset h) fun _ he ↦
    card_fiber_trident h (Finset.mem_filter.mp he).2

/-- Exactly `n - 3 * tridentCount h` external lineages of `h` do not belong to tridents. -/
theorem card_not_tridentExtIdx {n : ℕ} (h : ForwardHistory n) :
    (Finset.univ.filter (fun i : Fin n ↦ isTridentExtIdx h i = false)).card =
      n - 3 * tridentCount h := by
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i ↦ isTridentExtIdx h i = true)
  rw [show Finset.univ.filter (fun i : Fin n ↦ ¬isTridentExtIdx h i = true) =
    Finset.univ.filter (fun i : Fin n ↦ isTridentExtIdx h i = false) by ext i; simp,
    card_tridentExtIdx, Finset.card_univ, Fintype.card_fin] at htot; omega

private lemma tridentCount_step_eq_erase {n : ℕ} (h : ForwardHistory n) (i k : Fin n) :
    tridentCount (h.step (i, k)) =
      (((tridentFinset h).erase (extEventIdx h i)).erase (extEventIdx h k)).card +
        (if i = k then 0 else 1) := by
  have hn2 := h.two_le; rw [tridentCount_def, sum_fin_split_last (by omega),
    show (⟨n + 1 - 1 - 1, by omega⟩ : Fin (n + 1 - 1)) = ⟨n - 1, by omega⟩ from
      Fin.ext (by dsimp only; omega)]
  have hsum : (∑ e : Fin (n - 1), if isTrident (h.step (i, k)) ⟨e.val, by omega⟩ then 1 else 0) =
      (((tridentFinset h).erase (extEventIdx h i)).erase (extEventIdx h k)).card := by
    rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext e
    simp only [tridentFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      isTrident_step_lt h i k ⟨e.val, by omega⟩ e.isLt, Bool.and_eq_true, decide_eq_true_eq]
    have hfwd {j : Fin n} (ht : isTrident h e = true) (h1 : h.extLineages j ≠ (e.val, .o0))
        (h2 : h.extLineages j ≠ (e.val, .mid)) (h3 : h.extLineages j ≠ (e.val, .o1))
        (hje : e = extEventIdx h j) : False := by
      have hv := h.extLineages_validSlot j
      rw [show (⟨(h.extLineages j).1, h.extLineages_fst_lt j⟩ : Fin (n - 1)) = e
        from hje.symm] at hv
      rcases slot_mem_retic_of_isRetic (((isTrident_eq_true_iff h e).mp ht).1) hv with hs | hs | hs
      · exact h1 (Prod.ext (congrArg Fin.val hje.symm) hs)
      · exact h2 (Prod.ext (congrArg Fin.val hje.symm) hs)
      · exact h3 (Prod.ext (congrArg Fin.val hje.symm) hs)
    have hrev {j : Fin n} (hj : e ≠ extEventIdx h j) {s : LineageSlot}
        (hc : h.extLineages j = (e.val, s)) : False := hj (Fin.ext (congrArg Prod.fst hc).symm)
    exact ⟨fun ⟨ht, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨hfwd ht h4 h5 h6, hfwd ht h1 h2 h3, ht⟩,
      fun ⟨hke, hie, ht⟩ ↦ ⟨ht, hrev hie, hrev hie, hrev hie, hrev hke, hrev hke, hrev hke⟩⟩
  change (∑ e : Fin (n - 1), if isTrident (h.step (i, k)) ⟨e.val, by omega⟩ then 1 else 0) +
    (if isTrident (h.step (i, k)) ⟨n - 1, by omega⟩ then 1 else 0) = _
  rw [hsum]; by_cases hik : i = k <;> simp [hik]

private lemma cherryCount_step_eq_erase {n : ℕ} (h : ForwardHistory n) (i k : Fin n) :
    cherryCount (h.step (i, k)) =
      (((Finset.univ.filter (fun e : Fin (n - 1) ↦ isCherry h e = true)).erase
        (extEventIdx h i)).erase (extEventIdx h k)).card + (if i = k then 1 else 0) := by
  have hn2 := h.two_le; rw [cherryCount_def, sum_fin_split_last (by omega),
    show (⟨n + 1 - 1 - 1, by omega⟩ : Fin (n + 1 - 1)) = ⟨n - 1, by omega⟩ from
      Fin.ext (by dsimp only; omega)]
  let S := Finset.univ.filter (fun e : Fin (n - 1) ↦ isCherry h e = true)
  have hsum : (∑ e : Fin (n - 1), if isCherry (h.step (i, k)) ⟨e.val, by omega⟩ then 1 else 0) =
      ((S.erase (extEventIdx h i)).erase (extEventIdx h k)).card := by
    rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S,
      isCherry_step_lt h i k ⟨e.val, by omega⟩ e.isLt, Bool.and_eq_true, decide_eq_true_eq]
    have hfwd {j : Fin n} (hc : isCherry h e = true) (h1 : h.extLineages j ≠ (e.val, .b0))
        (h2 : h.extLineages j ≠ (e.val, .b1)) (hje : e = extEventIdx h j) : False := by
      have hv := h.extLineages_validSlot j
      rw [show (⟨(h.extLineages j).1, h.extLineages_fst_lt j⟩ : Fin (n - 1)) = e
        from hje.symm] at hv
      rcases slot_mem_branch_of_isBranch (((isCherry_eq_true_iff h e).mp hc).1) hv with hs | hs
      · exact h1 (Prod.ext (congrArg Fin.val hje.symm) hs)
      · exact h2 (Prod.ext (congrArg Fin.val hje.symm) hs)
    have hrev {j : Fin n} (hj : e ≠ extEventIdx h j) {s : LineageSlot}
        (hc : h.extLineages j = (e.val, s)) : False := hj (Fin.ext (congrArg Prod.fst hc).symm)
    exact ⟨fun ⟨hc, h1, h2, h3, h4⟩ ↦ ⟨hfwd hc h3 h4, hfwd hc h1 h2, hc⟩,
      fun ⟨hke, hie, hc⟩ ↦ ⟨hc, hrev hie, hrev hie, hrev hke, hrev hke⟩⟩
  change (∑ e : Fin (n - 1), if isCherry (h.step (i, k)) ⟨e.val, by omega⟩ then 1 else 0) +
    (if isCherry (h.step (i, k)) ⟨n - 1, by omega⟩ then 1 else 0) = _
  rw [hsum]; dsimp only [S]
  by_cases hik : i = k <;> simp only [isCherry_step_last, decide_eq_true_eq, hik, ↓reduceIte]

/-- Branching on a trident external lineage decreases the trident count by `1`. -/
theorem tridentCount_step_eq_of_isTridentExtIdx {n : ℕ} (h : ForwardHistory n) {i k : Fin n}
    (hik : i = k) (hi : isTridentExtIdx h i = true) :
    tridentCount (h.step (i, k)) + 1 = tridentCount h ∧ 1 ≤ tridentCount h := by
  subst hik; have hmem := (mem_tridentFinset_iff h i).mpr hi
  rw [tridentCount_step_eq_erase, ← card_tridentFinset h,
    Finset.erase_eq_of_notMem (Finset.notMem_erase _ _), Finset.card_erase_of_mem hmem]
  simp only [↓reduceIte, add_zero]; have := Finset.card_pos.mpr ⟨_, hmem⟩; omega

/-- Branching on a non-trident external lineage preserves the trident count. -/
theorem tridentCount_step_eq_of_not_isTridentExtIdx {n : ℕ} (h : ForwardHistory n) {i k : Fin n}
    (hik : i = k) (hi : isTridentExtIdx h i = false) :
    tridentCount (h.step (i, k)) = tridentCount h := by
  subst hik
  have hnot : extEventIdx h i ∉ tridentFinset h := by rw [mem_tridentFinset_iff]; simp [hi]
  rw [tridentCount_step_eq_erase, ← card_tridentFinset h, Finset.erase_eq_of_notMem hnot,
    Finset.erase_eq_of_notMem hnot]; simp

/-- Reticulating two external lineages from distinct tridents decreases the trident count by `1`. -/
theorem tridentCount_step_ne_of_distinct_trident {n : ℕ} (h : ForwardHistory n) {i k : Fin n}
    (hik : i ≠ k) (hi : isTridentExtIdx h i = true) (hk : isTridentExtIdx h k = true)
    (hne : extEventIdx h i ≠ extEventIdx h k) :
    tridentCount (h.step (i, k)) + 1 = tridentCount h := by
  have hmi := (mem_tridentFinset_iff h i).mpr hi
  have hmk : extEventIdx h k ∈ (tridentFinset h).erase (extEventIdx h i) :=
    Finset.mem_erase.mpr ⟨hne.symm, (mem_tridentFinset_iff h k).mpr hk⟩
  have := Finset.card_pos.mpr ⟨_, hmk⟩; have := Finset.card_erase_of_mem hmi
  rw [tridentCount_step_eq_erase, ← card_tridentFinset h, Finset.card_erase_of_mem hmk]
  simp only [hik, ↓reduceIte]; omega

/-- Reticulating two external lineages from the same trident, or reticulating one trident lineage
with one non-trident lineage, preserves the trident count. -/
theorem tridentCount_step_ne_of_same_or_single_trident {n : ℕ} (h : ForwardHistory n)
    {i k : Fin n} (hik : i ≠ k)
    (hcase : (isTridentExtIdx h i = true ∧ extEventIdx h i = extEventIdx h k) ∨
      isTridentExtIdx h i ≠ isTridentExtIdx h k) :
    tridentCount (h.step (i, k)) = tridentCount h := by
  rw [tridentCount_step_eq_erase, ← card_tridentFinset h]; simp only [hik, ↓reduceIte]
  rcases hcase with ⟨hi, heq⟩ | hdiff
  · have hmi := (mem_tridentFinset_iff h i).mpr hi; have := Finset.card_pos.mpr ⟨_, hmi⟩
    rw [← heq, Finset.erase_eq_of_notMem (Finset.notMem_erase _ _), Finset.card_erase_of_mem hmi]
    omega
  · cases hi : isTridentExtIdx h i <;> cases hk : isTridentExtIdx h k
    · exact absurd (hi.trans hk.symm) hdiff
    · have hnoti : extEventIdx h i ∉ tridentFinset h := by rw [mem_tridentFinset_iff, hi]; simp
      have hmk := (mem_tridentFinset_iff h k).mpr hk; have := Finset.card_pos.mpr ⟨_, hmk⟩
      rw [Finset.erase_eq_of_notMem hnoti, Finset.card_erase_of_mem hmk]; omega
    · have hmi := (mem_tridentFinset_iff h i).mpr hi; have := Finset.card_pos.mpr ⟨_, hmi⟩
      have hnotk : extEventIdx h k ∉ (tridentFinset h).erase (extEventIdx h i) := fun hc ↦ by
        have hkS := (mem_tridentFinset_iff h k).mp (Finset.mem_of_mem_erase hc); simp [hk] at hkS
      rw [Finset.erase_eq_of_notMem hnotk, Finset.card_erase_of_mem hmi]; omega
    · exact absurd (hi.trans hk.symm) hdiff

/-- Reticulating two non-trident external lineages increases the trident count by `1`. -/
theorem tridentCount_step_ne_of_neither_trident {n : ℕ} (h : ForwardHistory n) {i k : Fin n}
    (hik : i ≠ k) (hi : isTridentExtIdx h i = false) (hk : isTridentExtIdx h k = false) :
    tridentCount (h.step (i, k)) = tridentCount h + 1 := by
  have hnoti : extEventIdx h i ∉ tridentFinset h := by rw [mem_tridentFinset_iff, hi]; simp
  have hnotk : extEventIdx h k ∉ tridentFinset h := by rw [mem_tridentFinset_iff, hk]; simp
  rw [tridentCount_step_eq_erase, ← card_tridentFinset h, Finset.erase_eq_of_notMem hnoti,
    Finset.erase_eq_of_notMem hnotk]; simp [hik]

private lemma sum_eq_card_mul_of_eq {α : Type*} (s : Finset α) {f : α → ℝ} {c : ℝ}
    (hf : ∀ x ∈ s, f x = c) : (∑ x ∈ s, f x) = (s.card : ℝ) * c := by
  rw [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul]

private lemma sum_prod_erase_extEventIdx {n r : ℕ} (hr : 1 ≤ r) (h : ForwardHistory n)
    (S : Finset (Fin (n - 1)))
    (hfiber : ∀ e ∈ S, (Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i = e)).card = r)
    (g_diag g_off : ℕ → ℝ) :
    (∑ p : Fin n × Fin n,
      if p.1 = p.2 then g_diag (((S.erase (extEventIdx h p.1)).erase (extEventIdx h p.2)).card)
      else g_off (((S.erase (extEventIdx h p.1)).erase (extEventIdx h p.2)).card)) =
      (r : ℝ) * (S.card : ℝ) * g_diag (S.card - 1) +
        ((n : ℝ) - (r : ℝ) * (S.card : ℝ)) * g_diag S.card +
        (r : ℝ) * (S.card : ℝ) * ((r : ℝ) * (S.card : ℝ) - (r : ℝ)) * g_off (S.card - 2) +
        ((r : ℝ) * (S.card : ℝ) * ((r : ℝ) - 1) +
          2 * (r : ℝ) * (S.card : ℝ) * ((n : ℝ) - (r : ℝ) * (S.card : ℝ))) * g_off (S.card - 1) +
        ((n : ℝ) - (r : ℝ) * (S.card : ℝ)) * ((n : ℝ) - (r : ℝ) * (S.card : ℝ) - 1) *
          g_off S.card := by
  let T := Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i ∈ S)
  let U := Finset.univ.filter (fun i : Fin n ↦ extEventIdx h i ∉ S)
  have hT_card : T.card = r * S.card := card_filter_extEventIdx_mem h S hfiber
  have hTU_card : T.card + U.card = n := by
    simpa [T, U] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i ↦ extEventIdx h i ∈ S)
  have hrj_le : r * S.card ≤ n := by omega
  have hU_card : U.card = n - r * S.card := by omega
  let term (i k : Fin n) : ℝ :=
    if i = k then g_diag (((S.erase (extEventIdx h i)).erase (extEventIdx h k)).card)
    else g_off (((S.erase (extEventIdx h i)).erase (extEventIdx h k)).card)
  have hinner_T (i : Fin n) (hi : i ∈ T) : (∑ k : Fin n, term i k) =
      g_diag (S.card - 1) + ((r - 1 : ℕ) : ℝ) * g_off (S.card - 1) +
        ((r * S.card - r : ℕ) : ℝ) * g_off (S.card - 2) +
        ((n - r * S.card : ℕ) : ℝ) * g_off (S.card - 1) := by
    have hei := (Finset.mem_filter.mp hi).2
    let F := Finset.univ.filter (fun k : Fin n ↦ extEventIdx h k = extEventIdx h i)
    have hiF : i ∈ F := by simp [F]
    have hFT : F ⊆ T := fun k hk ↦ by
      simp only [F, T, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk ▸ hei
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ extEventIdx h k ∈ S)]
    change (∑ k ∈ T, term i k) + (∑ k ∈ U, term i k) = _
    rw [← Finset.union_sdiff_of_subset hFT, Finset.sum_union Finset.disjoint_sdiff,
      ← Finset.add_sum_erase F (fun k ↦ term i k) hiF]
    have htii : term i i = g_diag (S.card - 1) := by simp [term, Finset.card_erase_of_mem hei]
    have hFe := sum_eq_card_mul_of_eq (F.erase i) (f := term i) (c := g_off (S.card - 1))
      fun k hk ↦ by
        obtain ⟨hne, hkF⟩ := Finset.mem_erase.mp hk
        simp [term, hne.symm, (Finset.mem_filter.mp hkF).2, Finset.card_erase_of_mem hei]
    have hTF := sum_eq_card_mul_of_eq (T \ F) (f := term i) (c := g_off (S.card - 2)) fun k hk ↦ by
      obtain ⟨hkT, hkF⟩ := Finset.mem_sdiff.mp hk
      have hkne : extEventIdx h k ≠ extEventIdx h i := by simpa [F] using hkF
      simp only [term, show i ≠ k from fun hc ↦ hkne (hc ▸ rfl), ↓reduceIte,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hkne, (Finset.mem_filter.mp hkT).2⟩),
        Finset.card_erase_of_mem hei]; rfl
    have hU := sum_eq_card_mul_of_eq U (f := term i) (c := g_off (S.card - 1)) fun k hk ↦ by
      have hkS := (Finset.mem_filter.mp hk).2
      simp [term, show i ≠ k from fun hc ↦ hkS (hc ▸ hei),
        Finset.erase_eq_of_notMem (fun hc ↦ hkS (Finset.mem_of_mem_erase hc)),
        Finset.card_erase_of_mem hei]
    rw [htii, hFe, hTF, hU, Finset.card_erase_of_mem hiF, Finset.card_sdiff_of_subset hFT,
      hT_card, hfiber _ hei, hU_card]
  have hinner_U (i : Fin n) (hi : i ∈ U) : (∑ k : Fin n, term i k) =
      ((r * S.card : ℕ) : ℝ) * g_off (S.card - 1) + g_diag S.card +
        ((n - r * S.card - 1 : ℕ) : ℝ) * g_off S.card := by
    have hei := (Finset.mem_filter.mp hi).2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ extEventIdx h k ∈ S)]
    change (∑ k ∈ T, term i k) + (∑ k ∈ U, term i k) = _
    rw [← Finset.add_sum_erase U (fun k ↦ term i k) hi]
    have hT := sum_eq_card_mul_of_eq T (f := term i) (c := g_off (S.card - 1)) fun k hk ↦ by
      have hkS := (Finset.mem_filter.mp hk).2
      simp [term, show i ≠ k from fun hc ↦ hei (hc ▸ hkS), Finset.erase_eq_of_notMem hei,
        Finset.card_erase_of_mem hkS]
    have htii : term i i = g_diag S.card := by simp [term, Finset.erase_eq_of_notMem hei]
    have hUe := sum_eq_card_mul_of_eq (U.erase i) (f := term i) (c := g_off S.card) fun k hk ↦ by
      obtain ⟨hne, hkU⟩ := Finset.mem_erase.mp hk
      simp [term, hne.symm, Finset.erase_eq_of_notMem hei,
        Finset.erase_eq_of_notMem (Finset.mem_filter.mp hkU).2]
    rw [hT, htii, hUe, Finset.card_erase_of_mem hi, hT_card, hU_card]; ring
  change (∑ p : Fin n × Fin n, term p.1 p.2) = _
  rw [Fintype.sum_prod_type,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ extEventIdx h i ∈ S)]
  change (∑ i ∈ T, ∑ k : Fin n, term i k) + (∑ i ∈ U, ∑ k : Fin n, term i k) = _
  rw [sum_eq_card_mul_of_eq T hinner_T, sum_eq_card_mul_of_eq U hinner_U, hT_card, hU_card]
  have hc_nrj : ((n - r * S.card : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) * (S.card : ℝ) := by
    rw [Nat.cast_sub hrj_le, Nat.cast_mul]
  have hc_rjr : (r : ℝ) * (S.card : ℝ) * ((r * S.card - r : ℕ) : ℝ) =
      (r : ℝ) * (S.card : ℝ) * ((r : ℝ) * (S.card : ℝ) - (r : ℝ)) := by
    rcases eq_or_ne S.card 0 with hj0 | hj0
    · simp [hj0]
    · rw [Nat.cast_sub (Nat.le_mul_of_pos_right r (Nat.pos_of_ne_zero hj0)), Nat.cast_mul]
  have hc_u : ((n : ℝ) - (r : ℝ) * (S.card : ℝ)) * ((n - r * S.card - 1 : ℕ) : ℝ) =
      ((n : ℝ) - (r : ℝ) * (S.card : ℝ)) * ((n : ℝ) - (r : ℝ) * (S.card : ℝ) - 1) := by
    rcases eq_or_ne (n - r * S.card) 0 with hu | hu
    · simp [← hc_nrj, hu]
    · rw [Nat.cast_sub (Nat.pos_of_ne_zero hu), Nat.cast_one, hc_nrj]
  rw [Nat.cast_sub hr, Nat.cast_one, hc_nrj, Nat.cast_mul]
  linear_combination g_off (S.card - 2) * hc_rjr + g_off S.card * hc_u

/-- Exact one-step conditional expectation formula for arbitrary functions of the trident count:
given `h : ForwardHistory n` with `j = tridentCount h`, the uniform average of
`g (tridentCount (h.step p))` over `p : Fin n × Fin n` depends only on `j` and `n`. -/
theorem sum_step_tridentCount_eq {n : ℕ} (h : ForwardHistory n) (g : ℤ → ℝ) :
    let j : ℝ := tridentCount h
    (∑ p : Fin n × Fin n, g (tridentCount (h.step p) : ℤ)) / (n : ℝ) ^ 2 =
      g ((tridentCount h : ℤ) - 1) * (3 * j * (3 * j - 2) / (n : ℝ) ^ 2) +
        g (tridentCount h : ℤ) *
          (1 - (3 * j * (3 * j - 2) + ((n : ℝ) - 3 * j) * ((n : ℝ) - 3 * j - 1)) / (n : ℝ) ^ 2) +
        g ((tridentCount h : ℤ) + 1) *
          (((n : ℝ) - 3 * j) * ((n : ℝ) - 3 * j - 1) / (n : ℝ) ^ 2) := by
  intro j; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.two_le; omega)
  have hrew : (∑ p : Fin n × Fin n, g (tridentCount (h.step p) : ℤ)) =
      ∑ p : Fin n × Fin n,
        if p.1 = p.2 then
          g ((((tridentFinset h).erase (extEventIdx h p.1)).erase (extEventIdx h p.2)).card : ℤ)
        else g (((((tridentFinset h).erase (extEventIdx h p.1)).erase
          (extEventIdx h p.2)).card : ℤ) + 1) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [tridentCount_step_eq_erase h p.1 p.2]; split_ifs with hp <;> simp [hp]
  have hprod := sum_prod_erase_extEventIdx (by norm_num : 1 ≤ 3) h (tridentFinset h)
    (fun _ he ↦ card_fiber_trident h (Finset.mem_filter.mp he).2)
    (fun k ↦ g (k : ℤ)) (fun k ↦ g ((k : ℤ) + 1))
  rw [hrew, hprod, card_tridentFinset]; dsimp only [j]
  rcases tridentCount h with _ | _ | k
  · push_cast; field_simp [hn_ne]; ring
  · norm_num; field_simp [hn_ne]; ring
  · rw [show (((k + 2 - 1 : ℕ) : ℤ)) = ((k + 2 : ℕ) : ℤ) - 1 by omega,
      show (((k + 2 - 2 : ℕ) : ℤ)) + 1 = ((k + 2 : ℕ) : ℤ) - 1 by omega,
      show (((k + 2 : ℕ) : ℤ) - 1) + 1 = ((k + 2 : ℕ) : ℤ) by omega]
    push_cast; field_simp [hn_ne]; ring_nf

private noncomputable def tridentProbMinus (n j : ℕ) : ℝ :=
  3 * (j : ℝ) * (3 * (j : ℝ) - 2) / (n : ℝ) ^ 2
private noncomputable def tridentProbPlus (n j : ℕ) : ℝ :=
  ((n : ℝ) - 3 * (j : ℝ)) * ((n : ℝ) - 3 * (j : ℝ) - 1) / (n : ℝ) ^ 2
private noncomputable def tridentProbStay (n j : ℕ) : ℝ :=
  1 - (3 * (j : ℝ) * (3 * (j : ℝ) - 2) +
    ((n : ℝ) - 3 * (j : ℝ)) * ((n : ℝ) - 3 * (j : ℝ) - 1)) / (n : ℝ) ^ 2

private lemma tridentProb_nonneg {n j : ℕ} (hn : 2 ≤ n) (hj : 3 * j ≤ n) :
    0 ≤ tridentProbMinus n j ∧ 0 ≤ tridentProbStay n j ∧ 0 ≤ tridentProbPlus n j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  have hj_le : 3 * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
  refine ⟨div_nonneg ?_ hn_pos.le, ?_, div_nonneg ?_ hn_pos.le⟩
  · rcases eq_or_ne j 0 with rfl | hj0
    · norm_num
    · have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
      nlinarith
  · dsimp only [tridentProbStay]; rw [sub_nonneg, div_le_one hn_pos]; nlinarith
  · rcases eq_or_ne (n - 3 * j) 0 with hu | hu
    · rw [show n = 3 * j by omega]; push_cast; norm_num
    · have : 3 * (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 * j + 1 ≤ n)
      nlinarith

private noncomputable def tridentStepWeights (n j : ℕ) : Fin 3 → ℝ≥0∞
  | 0 => ENNReal.ofReal (tridentProbMinus n j)
  | 1 => ENNReal.ofReal (tridentProbStay n j)
  | 2 => ENNReal.ofReal (tridentProbPlus n j)
private def tridentStepTarget (j : ℕ) : Fin 3 → ℕ
  | 0 => j - 1
  | 1 => j
  | 2 => j + 1

/-- One-step transition kernel `PMF ℕ` of the trident Markov chain from rank `n` to rank `n + 1`
at state `j` (guarded by `2 ≤ n ∧ 3 * j ≤ n`, defaulting to `PMF.pure j` outside that range). -/
noncomputable def tridentStepPMF (n j : ℕ) : PMF ℕ :=
  if h : 2 ≤ n ∧ 3 * j ≤ n then
    (PMF.ofFintype (tridentStepWeights n j) (by
      obtain ⟨hm_nn, hs_nn, hp_nn⟩ := tridentProb_nonneg h.1 h.2
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Fin.sum_univ_three]; dsimp only [tridentStepWeights]
      rw [← ENNReal.ofReal_add hm_nn hs_nn, ← ENNReal.ofReal_add (add_nonneg hm_nn hs_nn) hp_nn]
      have hsum1 : tridentProbMinus n j + tridentProbStay n j + tridentProbPlus n j = 1 := by
        dsimp only [tridentProbMinus, tridentProbStay, tridentProbPlus]; field_simp [hn0]; ring
      rw [hsum1, ENNReal.ofReal_one])).map (tridentStepTarget j)
  else PMF.pure j

private noncomputable def tridentMarkovPMFAux : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | m + 1 => (tridentMarkovPMFAux m).bind (tridentStepPMF (m + 2))

/-- Standalone one-dimensional Markov chain distribution of the trident count `T_n` on `NatGe2`,
initialized at `T_2 = 0` and evolving via `tridentStepPMF`. -/
noncomputable def tridentMarkovPMF (n : NatGe2) : PMF ℕ := tridentMarkovPMFAux (n.1 - 2)
@[simp] theorem tridentMarkovPMF_two : tridentMarkovPMF ⟨2, le_rfl⟩ = PMF.pure 0 := by rfl
/-- One-step Markov recursion for `tridentMarkovPMF`. -/
theorem tridentMarkovPMF_succ (n : NatGe2) :
    tridentMarkovPMF ⟨n.1 + 1, by have := n.2; omega⟩ =
      (tridentMarkovPMF n).bind (tridentStepPMF n.1) := by
  have hsub : n.1 + 1 - 2 = (n.1 - 2) + 1 := by have := n.2; omega
  simp only [tridentMarkovPMF, hsub, tridentMarkovPMFAux]; congr 2; have := n.2; omega
private lemma ite_ofReal_ne_top (P : Prop) {dP : Decidable P} (x : ℝ) :
    @ite ℝ≥0∞ P dP (ENNReal.ofReal x) 0 ≠ ⊤ := by by_cases h : P <;> simp [h]
private lemma toReal_ite_ofReal_congr (P Q : Prop) {dP : Decidable P} [Decidable Q] {x : ℝ}
    (hx : 0 ≤ x) (hPQ : (P → Q) ∧ (Q → P) ∨ x = 0) :
    (@ite ℝ≥0∞ P dP (ENNReal.ofReal x) 0).toReal = (if Q then 1 else 0) * x := by
  rcases hPQ with ⟨hpq, hqp⟩ | rfl
  · by_cases hP : P
    · simp [hP, hpq hP, hx]
    · simp [hP, show ¬Q from fun hq ↦ hP (hqp hq)]
  · by_cases hP : P <;> simp [hP]
private lemma tridentStepPMF_toReal_eq {n j k : ℕ} (hn : 2 ≤ n) (hj : 3 * j ≤ n) :
    (tridentStepPMF n j k).toReal =
      (if ((j : ℤ) - 1) = (k : ℤ) then 1 else 0) * tridentProbMinus n j +
        (if (j : ℤ) = (k : ℤ) then 1 else 0) * tridentProbStay n j +
        (if ((j : ℤ) + 1) = (k : ℤ) then 1 else 0) * tridentProbPlus n j := by
  obtain ⟨hm_nn, hs_nn, hp_nn⟩ := tridentProb_nonneg hn hj
  simp only [tridentStepPMF, hn, hj, and_self, ↓reduceDIte]
  rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
  simp only [PMF.ofFintype_apply, tridentStepWeights]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ite_ofReal_ne_top _ _, ite_ofReal_ne_top _ _⟩)
      (ite_ofReal_ne_top _ _), ENNReal.toReal_add (ite_ofReal_ne_top _ _) (ite_ofReal_ne_top _ _),
    toReal_ite_ofReal_congr _ ((j : ℤ) - 1 = (k : ℤ)) hm_nn (by
      rcases eq_or_ne j 0 with rfl | hj0
      · exact Or.inr (by simp [tridentProbMinus])
      · exact Or.inl ⟨fun h ↦ by dsimp [tridentStepTarget] at h; omega,
          fun h ↦ by dsimp [tridentStepTarget]; omega⟩),
    toReal_ite_ofReal_congr _ ((j : ℤ) = (k : ℤ)) hs_nn (Or.inl
      ⟨fun h ↦ by dsimp [tridentStepTarget] at h; omega,
        fun h ↦ by dsimp [tridentStepTarget]; omega⟩),
    toReal_ite_ofReal_congr _ ((j : ℤ) + 1 = (k : ℤ)) hp_nn (Or.inl
      ⟨fun h ↦ by dsimp [tridentStepTarget] at h; omega,
        fun h ↦ by dsimp [tridentStepTarget]; omega⟩)]
private lemma map_tridentCount_real_singleton (n : NatGe2) (k : ℕ) :
    ((forwardMeasure n).map tridentCount).real {k} =
      ∫ h, (if (tridentCount h : ℤ) = (k : ℤ) then (1 : ℝ) else 0) ∂(forwardMeasure n) := by
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
  have hind : ∫ h, (if (tridentCount h : ℤ) = (k : ℤ) then (1 : ℝ) else 0) ∂(forwardMeasure n) =
      ∫ h, (tridentCount ⁻¹' ({k} : Set ℕ)).indicator (fun _ ↦ (1 : ℝ)) h ∂(forwardMeasure n) :=
    integral_congr_ae (ae_of_all _ fun h ↦ by
      by_cases hk : tridentCount h = k <;> simp [Set.indicator, hk])
  rw [hind, integral_indicator (Measurable.of_discrete (measurableSet_singleton k)),
    setIntegral_const, smul_eq_mul, mul_one, Measure.real]

/-- The law of `tridentCount` under `forwardMeasure n` coincides with `tridentMarkovPMF n`. -/
theorem tridentMarkov_eq_map_tridentCount (n : NatGe2) :
    (tridentMarkovPMF n).toMeasure = (forwardMeasure n).map tridentCount := by
  suffices haux : ∀ m : ℕ, (tridentMarkovPMFAux m).toMeasure =
      (forwardMeasure ⟨m + 2, by omega⟩).map tridentCount by
    rcases n with ⟨v, hv⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hv
    simpa [tridentMarkovPMF] using haux m
  intro m; induction m with
  | zero =>
    apply Measure.ext_of_singleton; intro k
    rw [tridentMarkovPMFAux, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton k), PMF.pure_apply]
    have hzero (h : ForwardHistory 2) : tridentCount h = 0 := by
      have := three_mul_tridentCount_le h; omega
    let _ := instIsProbabilityMeasureForwardMeasure ⟨2, le_rfl⟩
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte, show (tridentCount (n := 2)) ⁻¹' {0} = Set.univ by
        ext h; simp [hzero h], measure_univ]
    · simp only [hk, ↓reduceIte, show (tridentCount (n := 2)) ⁻¹' {k} = ∅ by
        ext h; simp [hzero h, Ne.symm hk], measure_empty]
  | succ m ih =>
    let N : ℕ := m + 2
    have hN : 2 ≤ N := by omega
    have hN1 : 2 ≤ m + 1 + 2 := by omega
    let _ := instIsProbabilityMeasureForwardMeasure ⟨N, hN⟩
    let _ := instIsProbabilityMeasureForwardMeasure ⟨m + 1 + 2, hN1⟩
    apply Measure.ext_of_singleton; intro k
    have hmap_ne : ((forwardMeasure ⟨m + 1 + 2, hN1⟩).map tridentCount) {k} ≠ ⊤ := by
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
      exact measure_ne_top _ _
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hmap_ne).mp ?_
    change ((tridentMarkovPMFAux (m + 1)).toMeasure {k}).toReal =
      ((forwardMeasure ⟨N + 1, by omega⟩).map tridentCount).real {k}
    rw [PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
      map_tridentCount_real_singleton, integral_forwardMeasure_step hN]
    have hstep_int (h : ForwardHistory N) :
        (∑ p : Fin N × Fin N,
            if (tridentCount (h.step p) : ℤ) = (k : ℤ) then (1 : ℝ) else 0) / (N : ℝ) ^ 2 =
          (tridentStepPMF N (tridentCount h) k).toReal := by
      rw [sum_step_tridentCount_eq h (fun z ↦ if z = (k : ℤ) then 1 else 0),
        tridentStepPMF_toReal_eq hN (three_mul_tridentCount_le h)]; rfl
    have hpoint (h : ForwardHistory N) : (tridentStepPMF N (tridentCount h) k).toReal =
        ∑ j ∈ Finset.range (N + 1), (if (tridentCount h : ℤ) = (j : ℤ) then (1 : ℝ) else 0) *
          (tridentStepPMF N j k).toReal := by
      rw [Finset.sum_eq_single (tridentCount h)]
      · simp
      · intro b _ hb; simp [show (tridentCount h : ℤ) ≠ (b : ℤ) by omega]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (tridentCount_le h))) hnot
    simp_rw [hstep_int, hpoint]; rw [integral_forwardMeasure_finset_sum ⟨N, hN⟩]
    have hsupp : ∀ j ∉ Finset.range (N + 1), tridentMarkovPMFAux m j = 0 := fun j hj ↦ by
      rw [← PMF.toMeasure_apply_singleton _ j (measurableSet_singleton j), ih,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton j),
        show (tridentCount (n := N)) ⁻¹' {j} = ∅ by
          ext h; simp only [Finset.mem_range, not_lt] at hj
          simp [show tridentCount h ≠ j by have := tridentCount_le h; omega], measure_empty]
    have hbind : tridentMarkovPMFAux (m + 1) k =
        ∑ j ∈ Finset.range (N + 1), tridentMarkovPMFAux m j * tridentStepPMF N j k := by
      change (tridentMarkovPMFAux m).bind (tridentStepPMF N) k = _
      rw [PMF.bind_apply, tsum_eq_sum fun j hj ↦ by rw [hsupp j hj, zero_mul]]
    rw [hbind, ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [ENNReal.toReal_mul, ← PMF.toMeasure_apply_singleton _ j (measurableSet_singleton j), ih,
        ← Measure.real_def, map_tridentCount_real_singleton ⟨N, hN⟩ j, integral_mul_const]
/-! ### 2. Exact Mean and Second Moment of `tridentCount` -/
/-- Expected number of tridents `μ_n = E[T_n]` under `forwardMeasure` (zero for `n < 2`). -/
noncomputable def tridentMean (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then ∫ h, (tridentCount h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) else 0
/-- Unfolding characterization of `tridentMean`. -/
theorem tridentMean_def (n : ℕ) : tridentMean n =
    if hn : 2 ≤ n then ∫ h, (tridentCount h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) else 0 := by rfl
@[simp] theorem tridentMean_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    tridentMean n = ∫ h, (tridentCount h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) := by
  simp [tridentMean_def, hn]
/-- Initial value `tridentMean 2 = 0`. -/
theorem tridentMean_two : tridentMean 2 = 0 := by
  rw [tridentMean_of_two_le le_rfl]; simp [fun h : ForwardHistory 2 ↦ show tridentCount h = 0 by
    have := three_mul_tridentCount_le h; omega]
/-- First-order recurrence for the mean trident count `μ_{n+1} = (1 - 3/n)^2 μ_n + 1 - 1/n`. -/
theorem tridentMean_succ {n : ℕ} (hn : 2 ≤ n) :
    tridentMean (n + 1) = (1 - 3 / (n : ℝ)) ^ 2 * tridentMean n + 1 - 1 / (n : ℝ) := by
  let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [tridentMean_of_two_le (by omega), tridentMean_of_two_le hn,
    integral_forwardMeasure_step hn (fun h' ↦ (tridentCount h' : ℝ))]
  have hstep (h : ForwardHistory n) :
      (∑ p : Fin n × Fin n, (tridentCount (h.step p) : ℝ)) / (n : ℝ) ^ 2 =
        (1 - 3 / (n : ℝ)) ^ 2 * (tridentCount h : ℝ) + (1 - 1 / (n : ℝ)) := by
    have hsum := sum_step_tridentCount_eq h (fun z : ℤ ↦ (z : ℝ))
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_one, Int.cast_add] at hsum
    rw [hsum]; field_simp [hn_ne]; ring
  simp_rw [hstep]
  rw [integral_add Integrable.of_finite (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]; ring
/-- Exact value `tridentMean 3 = 1 / 2`. -/
theorem tridentMean_three : tridentMean 3 = 1 / 2 := by
  rw [tridentMean_succ le_rfl, tridentMean_two]; norm_num
/-- Exact value `tridentMean 4 = 2 / 3`. -/
theorem tridentMean_four : tridentMean 4 = 2 / 3 := by
  rw [tridentMean_succ (by omega), tridentMean_three]; norm_num
/-- Closed-form rational formula for `tridentMean n` for all `n ≥ 4`. -/
theorem tridentMean_eq_closedForm {n : ℕ} (hn : 4 ≤ n) :
    tridentMean n = ((15 * (n : ℝ) ^ 3 - 85 * (n : ℝ) ^ 2 + 144 * (n : ℝ) - 71) * (n : ℝ)) /
      (105 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; induction k with
  | zero => rw [Nat.zero_add, tridentMean_four]; norm_num
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, tridentMean_succ (by omega), ih (by omega)]
    push_cast; have hx : (0 : ℝ) ≤ k := Nat.cast_nonneg k; generalize (k : ℝ) = x at hx ⊢
    rw [show x + 4 - 1 = x + 3 by ring, show x + 4 - 2 = x + 2 by ring,
      show x + 4 - 3 = x + 1 by ring, show x + 4 + 1 - 1 = x + 4 by ring,
      show x + 4 + 1 - 2 = x + 3 by ring, show x + 4 + 1 - 3 = x + 2 by ring]; field_simp; ring

/-- `tridentMean n / n` admits a complete inverse-power expansion with leading term `1 / 7`. -/
theorem exists_hasCompleteAsymptoticExpansion_tridentMean_div :
    ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ tridentMean n / (n : ℝ)) lam ∧
      lam 0 = 1 / 7 := by
  have hp := (((hasCompleteAsymptoticExpansion_const 15).sub
    ((hasCompleteAsymptoticExpansion_inv_pow 1).const_mul 85)).add
    ((hasCompleteAsymptoticExpansion_inv_pow 2).const_mul 144)).sub
    ((hasCompleteAsymptoticExpansion_inv_pow 3).const_mul 71)
  obtain ⟨l1, hl1, hl1_0⟩ := exists_hasCompleteAsymptoticExpansion_div_sub 0 1
  obtain ⟨l2, hl2, hl2_0⟩ := exists_hasCompleteAsymptoticExpansion_div_sub 0 2
  obtain ⟨l3, hl3, hl3_0⟩ := exists_hasCompleteAsymptoticExpansion_div_sub 0 3
  refine ⟨_, ((((hp.mul hl1).mul hl2).mul hl3).const_mul (1 / 105)).congr_eventually ?_,
    by simp [hl1_0, hl2_0, hl3_0]; norm_num⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  rw [tridentMean_eq_closedForm hn]; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; push_cast
  rw [show (k : ℝ) + 4 - 0 = (k : ℝ) + 4 by ring, show (k : ℝ) + 4 - 1 = (k : ℝ) + 3 by ring,
    show (k : ℝ) + 4 - 2 = (k : ℝ) + 2 by ring, show (k : ℝ) + 4 - 3 = (k : ℝ) + 1 by ring]
  field_simp

/-- First-order asymptotic equivalence `tridentMean n ~ (1 / 7) n`. -/
theorem asymptoticSim_tridentMean : AsymptoticSim tridentMean (1 / 7) (fun n ↦ (n : ℝ)) := by
  obtain ⟨lam, hlam, hlam0⟩ := exists_hasCompleteAsymptoticExpansion_tridentMean_div
  rw [asymptoticSim_iff_tendsto_div ((eventually_ge_atTop 1).mono fun _ hn ↦
    Nat.cast_ne_zero.mpr (by omega))]
  exact hlam0 ▸ hlam.tendsto_atTop

/-- `tridentMean n - tridentMean (n + 1)` has complete expansion with leading term `-1 / 7`. -/
theorem exists_hasCompleteAsymptoticExpansion_tridentMean_diff :
    ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ tridentMean n - tridentMean (n + 1)) lam ∧
      lam 0 = -1 / 7 := by
  obtain ⟨lu, hlu, hlu0⟩ := exists_hasCompleteAsymptoticExpansion_tridentMean_div
  have hlin := (hasCompleteAsymptoticExpansion_const 6).sub
    ((hasCompleteAsymptoticExpansion_inv_pow 1).const_mul 9)
  have hcomb := ((hlin.mul hlu).sub (hasCompleteAsymptoticExpansion_const 1)).add
    (hasCompleteAsymptoticExpansion_inv_pow 1)
  refine ⟨_, hcomb.congr_eventually ?_, by simp [hlu0]; norm_num⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [tridentMean_succ hn, pow_one]; field_simp [hn0]; ring

/-- Second raw moment `E[T_n^2]` of the trident count under `forwardMeasure` (zero for `n < 2`). -/
noncomputable def tridentSecondMoment (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then ∫ h, (tridentCount h : ℝ) ^ 2 ∂(forwardMeasure ⟨n, hn⟩) else 0
/-- Unfolding characterization of `tridentSecondMoment`. -/
theorem tridentSecondMoment_def (n : ℕ) : tridentSecondMoment n =
    if hn : 2 ≤ n then ∫ h, (tridentCount h : ℝ) ^ 2 ∂(forwardMeasure ⟨n, hn⟩) else 0 := by rfl
@[simp] theorem tridentSecondMoment_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    tridentSecondMoment n = ∫ h, (tridentCount h : ℝ) ^ 2 ∂(forwardMeasure ⟨n, hn⟩) := by
  simp [tridentSecondMoment_def, hn]
/-- Initial value `tridentSecondMoment 2 = 0`. -/
theorem tridentSecondMoment_two : tridentSecondMoment 2 = 0 := by
  rw [tridentSecondMoment_of_two_le le_rfl]
  simp [fun h : ForwardHistory 2 ↦ show tridentCount h = 0 by
    have := three_mul_tridentCount_le h; omega]

/-- First-order recurrence for the second raw moment `tridentSecondMoment`. -/
theorem tridentSecondMoment_succ {n : ℕ} (hn : 2 ≤ n) :
    tridentSecondMoment (n + 1) = (1 - 6 / (n : ℝ)) ^ 2 * tridentSecondMoment n +
      (2 * (n : ℝ) ^ 2 - 8 * (n : ℝ) - 3) / (n : ℝ) ^ 2 * tridentMean n +
      ((n : ℝ) - 1) / (n : ℝ) := by
  let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [tridentSecondMoment_of_two_le (by omega), tridentSecondMoment_of_two_le hn,
    tridentMean_of_two_le hn, integral_forwardMeasure_step hn (fun h' ↦ (tridentCount h' : ℝ) ^ 2)]
  have hstep (h : ForwardHistory n) :
      (∑ p : Fin n × Fin n, (tridentCount (h.step p) : ℝ) ^ 2) / (n : ℝ) ^ 2 =
        (1 - 6 / (n : ℝ)) ^ 2 * (tridentCount h : ℝ) ^ 2 +
          (2 * (n : ℝ) ^ 2 - 8 * (n : ℝ) - 3) / (n : ℝ) ^ 2 * (tridentCount h : ℝ) +
          ((n : ℝ) - 1) / (n : ℝ) := by
    have hsum := sum_step_tridentCount_eq h (fun z : ℤ ↦ (z : ℝ) ^ 2)
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_one, Int.cast_add] at hsum
    rw [hsum]; field_simp [hn_ne]; ring
  simp_rw [hstep]
  rw [integral_add Integrable.of_finite (integrable_const _),
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]
/-- Exact value `tridentSecondMoment 3 = 1 / 2`. -/
theorem tridentSecondMoment_three : tridentSecondMoment 3 = 1 / 2 := by
  rw [tridentSecondMoment_succ le_rfl, tridentSecondMoment_two, tridentMean_two]; norm_num
/-- Exact value `tridentSecondMoment 4 = 2 / 3`. -/
theorem tridentSecondMoment_four : tridentSecondMoment 4 = 2 / 3 := by
  rw [tridentSecondMoment_succ (by omega), tridentSecondMoment_three, tridentMean_three]; norm_num
/-- Exact value `tridentSecondMoment 5 = 19 / 24`. -/
theorem tridentSecondMoment_five : tridentSecondMoment 5 = 19 / 24 := by
  rw [tridentSecondMoment_succ (by omega), tridentSecondMoment_four, tridentMean_four]; norm_num
/-- Exact value `tridentSecondMoment 6 = 79 / 75`. -/
theorem tridentSecondMoment_six : tridentSecondMoment 6 = 79 / 75 := by
  rw [tridentSecondMoment_succ (by omega), tridentSecondMoment_five,
    tridentMean_eq_closedForm (by omega)]; norm_num
/-- Exact value `tridentSecondMoment 7 = 2473 / 1800`. -/
theorem tridentSecondMoment_seven : tridentSecondMoment 7 = 2473 / 1800 := by
  rw [tridentSecondMoment_succ (by omega), tridentSecondMoment_six,
    tridentMean_eq_closedForm (by omega)]; norm_num
/-- Closed-form rational formula for `tridentSecondMoment n` for all `n ≥ 7`. -/
theorem tridentSecondMoment_eq_closedForm {n : ℕ} (hn : 7 ≤ n) :
    tridentSecondMoment n =
      (n : ℝ) * (32175 * (n : ℝ) ^ 7 - 594825 * (n : ℝ) ^ 6 + 3960110 * (n : ℝ) ^ 5 -
        10054065 * (n : ℝ) ^ 4 - 2875852 * (n : ℝ) ^ 3 + 58833733 * (n : ℝ) ^ 2 -
        92961907 * (n : ℝ) + 42401933) /
        (1576575 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) *
          ((n : ℝ) - 5) * ((n : ℝ) - 6)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; induction k with
  | zero => rw [Nat.zero_add, tridentSecondMoment_seven]; norm_num
  | succ k ih =>
    rw [show k + 1 + 7 = (k + 7) + 1 by omega, tridentSecondMoment_succ (by omega), ih (by omega),
      tridentMean_eq_closedForm (by omega : 4 ≤ k + 7)]; push_cast
    have hx : (0 : ℝ) ≤ k := Nat.cast_nonneg k; generalize (k : ℝ) = x at hx ⊢
    rw [show x + 7 - 1 = x + 6 by ring, show x + 7 - 2 = x + 5 by ring,
      show x + 7 - 3 = x + 4 by ring, show x + 7 - 4 = x + 3 by ring,
      show x + 7 - 5 = x + 2 by ring, show x + 7 - 6 = x + 1 by ring,
      show x + 7 + 1 - 1 = x + 7 by ring, show x + 7 + 1 - 2 = x + 6 by ring,
      show x + 7 + 1 - 3 = x + 5 by ring, show x + 7 + 1 - 4 = x + 4 by ring,
      show x + 7 + 1 - 5 = x + 3 by ring, show x + 7 + 1 - 6 = x + 2 by ring]; field_simp; ring
/-! ### 3. Central Moment Recurrence for `tridentCount` -/
/-- The `m`-th central moment `E[(T_n - μ_n)^m]` of `tridentCount` under `forwardMeasure`
(zero for `n < 2`). -/
noncomputable def tridentCentralMoment (n m : ℕ) : ℝ :=
  if hn : 2 ≤ n then ∫ h, ((tridentCount h : ℝ) - tridentMean n) ^ m ∂(forwardMeasure ⟨n, hn⟩)
  else 0
/-- Unfolding characterization of `tridentCentralMoment`. -/
theorem tridentCentralMoment_def (n m : ℕ) : tridentCentralMoment n m =
    if hn : 2 ≤ n then ∫ h, ((tridentCount h : ℝ) - tridentMean n) ^ m ∂(forwardMeasure ⟨n, hn⟩)
    else 0 := by rfl
@[simp] theorem tridentCentralMoment_of_two_le {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    tridentCentralMoment n m =
      ∫ h, ((tridentCount h : ℝ) - tridentMean n) ^ m ∂(forwardMeasure ⟨n, hn⟩) := by
  simp [tridentCentralMoment_def, hn]
/-- Zeroth central moment `tridentCentralMoment n 0 = 1` for `2 ≤ n`. -/
theorem tridentCentralMoment_zero {n : ℕ} (hn : 2 ≤ n) : tridentCentralMoment n 0 = 1 := by
  let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩; simp [tridentCentralMoment_of_two_le hn]
@[simp] theorem tridentCentralMoment_one (n : ℕ) : tridentCentralMoment n 1 = 0 := by
  by_cases hn : 2 ≤ n
  · let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩
    simp only [tridentCentralMoment_of_two_le hn, pow_one]
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      one_smul, tridentMean_of_two_le hn, sub_self]
  · simp [tridentCentralMoment_def, hn]

private def quadBinomCoeff (a A B C : ℝ) (m j : ℕ) : ℝ :=
  (m.choose j : ℝ) * a ^ (m - j) * A +
    (if 1 ≤ j then (m.choose (j - 1) : ℝ) * a ^ (m - (j - 1)) * B else 0) +
    (if 2 ≤ j then (m.choose (j - 2) : ℝ) * a ^ (m - (j - 2)) * C else 0)

private lemma add_pow_mul_quad (x a A B C : ℝ) (m : ℕ) :
    (x + a) ^ m * (A + B * x + C * x ^ 2) =
      ∑ j ∈ Finset.range (m + 3), quadBinomCoeff a A B C m j * x ^ j := by
  have hbinom : (x + a) ^ m =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * a ^ (m - k) * x ^ k := by
    rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs0 : (x + a) ^ m * A =
      ∑ j ∈ Finset.range (m + 3), ((m.choose j : ℝ) * a ^ (m - j) * A) * x ^ j := by
    rw [hbinom, Finset.sum_mul]
    conv_rhs =>
      rw [show m + 3 = (m + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [Nat.choose_eq_zero_of_lt (by omega : m < m + 1),
      Nat.choose_eq_zero_of_lt (by omega : m < (m + 1) + 1)]
    simp only [Nat.cast_zero, zero_mul, add_zero]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs1 : (x + a) ^ m * (B * x) = ∑ j ∈ Finset.range (m + 3),
      (if 1 ≤ j then (m.choose (j - 1) : ℝ) * a ^ (m - (j - 1)) * B else 0) * x ^ j := by
    rw [hbinom, Finset.sum_mul]
    conv_rhs => rw [show m + 3 = (m + 2) + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.not_le_of_lt zero_lt_one, ↓reduceIte, zero_mul, add_zero]
    conv_rhs => rw [show m + 2 = (m + 1) + 1 by omega, Finset.sum_range_succ]
    simp only [Nat.le_add_left 1 (m + 1), ↓reduceIte, Nat.add_sub_cancel,
      Nat.choose_eq_zero_of_lt (by omega : m < m + 1), Nat.cast_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Nat.le_add_left 1 k, ↓reduceIte, pow_succ]; ring
  have hs2 : (x + a) ^ m * (C * x ^ 2) = ∑ j ∈ Finset.range (m + 3),
      (if 2 ≤ j then (m.choose (j - 2) : ℝ) * a ^ (m - (j - 2)) * C else 0) * x ^ j := by
    rw [hbinom, Finset.sum_mul]
    conv_rhs => rw [show m + 3 = (m + 2) + 1 by omega, Finset.sum_range_succ']
    simp only [show ¬(2 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero]
    conv_rhs => rw [show m + 2 = (m + 1) + 1 by omega, Finset.sum_range_succ']
    simp only [show ¬(2 ≤ 0 + 1) by omega, ↓reduceIte, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [show 2 ≤ k + 1 + 1 by omega, ↓reduceIte, show k + 1 + 1 - 2 = k by omega]
      rw [show k + 1 + 1 = k + 2 by omega, pow_add]; ring
  rw [show (x + a) ^ m * (A + B * x + C * x ^ 2) =
    (x + a) ^ m * A + (x + a) ^ m * (B * x) + (x + a) ^ m * (C * x ^ 2) by ring,
    hs0, hs1, hs2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [quadBinomCoeff]; ring

private noncomputable def tollU (n : ℕ) : ℝ := tridentMean n / (n : ℝ)
private noncomputable def tollD (n : ℕ) : ℝ := tridentMean n - tridentMean (n + 1)
private noncomputable def tollAm (n : ℕ) : ℝ := 3 * tollU n * (3 * tollU n - 2 * (1 / (n : ℝ)))
private noncomputable def tollAp (n : ℕ) : ℝ := (1 - 3 * tollU n) * (1 - 3 * tollU n - 1 / (n : ℝ))
private noncomputable def tollA0 (n : ℕ) : ℝ := 1 - tollAm n - tollAp n
private noncomputable def tollBm (n : ℕ) : ℝ := (18 * tollU n - 6 * (1 / (n : ℝ))) * (1 / (n : ℝ))
private noncomputable def tollBp (n : ℕ) : ℝ :=
  (18 * tollU n - 6 + 3 * (1 / (n : ℝ))) * (1 / (n : ℝ))
private noncomputable def tollB0 (n : ℕ) : ℝ := -tollBm n - tollBp n
private noncomputable def tollCm (n : ℕ) : ℝ := 9 * (1 / (n : ℝ) ^ 2)
private noncomputable def tollC0 (n : ℕ) : ℝ := -18 * (1 / (n : ℝ) ^ 2)

/-- Coefficient `Λ_{m, j}(n)` of the `j`-th lower central moment in Lemma 3's recurrence. -/
noncomputable def tridentTollCoeff (m j n : ℕ) : ℝ :=
  quadBinomCoeff (tollD n - 1) (tollAm n) (tollBm n) (tollCm n) m j +
    quadBinomCoeff (tollD n) (tollA0 n) (tollB0 n) (tollC0 n) m j +
    quadBinomCoeff (tollD n + 1) (tollAp n) (tollBp n) (tollCm n) m j

/-- Central moment recurrence for `tridentCount` (`n ≥ 2`, `m ≥ 2`):
`μ_{n+1, m} = (1 - 3m / n)^2 μ_{n, m} + ∑_{j < m} μ_{n, j} Λ_{m, j}(n)`. -/
theorem tridentCentralMoment_succ {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    tridentCentralMoment (n + 1) m = (1 - 3 * (m : ℝ) / (n : ℝ)) ^ 2 * tridentCentralMoment n m +
      ∑ j ∈ Finset.range m, tridentCentralMoment n j * tridentTollCoeff m j n := by
  let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [tridentCentralMoment_of_two_le (by omega), tridentCentralMoment_of_two_le hn,
    integral_forwardMeasure_step hn]
  have hpoint (h : ForwardHistory n) :
      (∑ p : Fin n × Fin n, ((tridentCount (h.step p) : ℝ) - tridentMean (n + 1)) ^ m) /
          (n : ℝ) ^ 2 =
        (1 - 3 * (m : ℝ) / (n : ℝ)) ^ 2 * ((tridentCount h : ℝ) - tridentMean n) ^ m +
          ∑ j ∈ Finset.range m,
            ((tridentCount h : ℝ) - tridentMean n) ^ j * tridentTollCoeff m j n := by
    let x := (tridentCount h : ℝ) - tridentMean n
    have hsum := sum_step_tridentCount_eq h (fun z : ℤ ↦ ((z : ℝ) - tridentMean (n + 1)) ^ m)
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_one, Int.cast_add] at hsum
    have hrew : (∑ p : Fin n × Fin n, ((tridentCount (h.step p) : ℝ) - tridentMean (n + 1)) ^ m) /
          (n : ℝ) ^ 2 =
        (x + (tollD n - 1)) ^ m * (tollAm n + tollBm n * x + tollCm n * x ^ 2) +
          (x + tollD n) ^ m * (tollA0 n + tollB0 n * x + tollC0 n * x ^ 2) +
          (x + (tollD n + 1)) ^ m * (tollAp n + tollBp n * x + tollCm n * x ^ 2) := by
      rw [hsum]
      dsimp only [x, tollU, tollD, tollAm, tollAp, tollA0, tollBm, tollBp, tollB0, tollCm, tollC0]
      field_simp [hn_ne]; ring
    rw [hrew, add_pow_mul_quad, add_pow_mul_quad, add_pow_mul_quad,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcongr : (∑ j ∈ Finset.range (m + 3),
          (quadBinomCoeff (tollD n - 1) (tollAm n) (tollBm n) (tollCm n) m j * x ^ j +
            quadBinomCoeff (tollD n) (tollA0 n) (tollB0 n) (tollC0 n) m j * x ^ j +
            quadBinomCoeff (tollD n + 1) (tollAp n) (tollBp n) (tollCm n) m j * x ^ j)) =
        ∑ j ∈ Finset.range (m + 3), tridentTollCoeff m j n * x ^ j :=
      Finset.sum_congr rfl fun _ _ ↦ by dsimp only [tridentTollCoeff]; ring
    rw [hcongr, show m + 3 = m + 2 + 1 by omega, Finset.sum_range_succ,
      show m + 2 = m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have hc_m2 : tridentTollCoeff m (m + 2) n = 0 := by
      dsimp only [tridentTollCoeff, quadBinomCoeff, tollA0, tollB0, tollC0, tollCm]
      simp only [Nat.choose_eq_zero_of_lt (by omega : m < m + 2),
        Nat.choose_eq_zero_of_lt (by omega : m < m + 2 - 1), show 1 ≤ m + 2 by omega,
        show 2 ≤ m + 2 by omega, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_self, Nat.sub_self,
        pow_zero]; ring
    have hc_m1 : tridentTollCoeff m (m + 1) n = 0 := by
      dsimp only [tridentTollCoeff, quadBinomCoeff, tollA0, tollB0, tollC0, tollCm]
      simp only [Nat.choose_eq_zero_of_lt (by omega : m < m + 1), show 1 ≤ m + 1 by omega,
        show 2 ≤ m + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_self, Nat.sub_self,
        pow_zero, show m + 1 - 2 = m - 1 by omega, show m - (m - 1) = 1 by omega, pow_one]; ring
    have hc_m0 : tridentTollCoeff m m n = (1 - 3 * (m : ℝ) / (n : ℝ)) ^ 2 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
      dsimp only [tridentTollCoeff, quadBinomCoeff, tollA0, tollB0, tollBm, tollBp, tollC0, tollCm]
      have hch1 : ((r + 2).choose (r + 2 - 1) : ℝ) = ((r + 2 : ℕ) : ℝ) := by
        rw [show r + 2 - 1 = r + 1 by omega, Nat.choose_succ_self_right]
      have hch2 : ((r + 2).choose (r + 2 - 2) : ℝ) =
          ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1) / 2 := by
        rw [Nat.choose_symm (by omega : 2 ≤ r + 2), Nat.cast_choose_two]
      simp only [show 1 ≤ r + 2 by omega, show 2 ≤ r + 2 by omega, ↓reduceIte, Nat.choose_self,
        Nat.sub_self, pow_zero, hch1, hch2, show r + 2 - (r + 2 - 1) = 1 by omega,
        show r + 2 - (r + 2 - 2) = 2 by omega, pow_one]; field_simp [hn_ne]; ring
    rw [hc_m2, hc_m1, hc_m0]; simp only [zero_mul, add_zero]; rw [add_comm]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp_rw [hpoint]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_forwardMeasure_finset_sum ⟨n, hn⟩]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [integral_mul_const, tridentCentralMoment_of_two_le hn]

private lemma exists_hasCompleteAsymptoticExpansion_ite (P : Prop) [Decidable P] {f lf : ℕ → ℝ}
    (hf : HasCompleteAsymptoticExpansion f lf) (hf0 : lf 0 = 0) :
    ∃ lt, HasCompleteAsymptoticExpansion (fun n ↦ if P then f n else 0) lt ∧ lt 0 = 0 := by
  by_cases hP : P
  · exact ⟨lf, hf.congr_eventually (Eventually.of_forall fun _ ↦ by simp [hP]), hf0⟩
  · exact ⟨_, (hasCompleteAsymptoticExpansion_const 0).congr_eventually
      (Eventually.of_forall fun _ ↦ by simp [hP]), rfl⟩

/-- Complete inverse-power asymptotic expansion of `tridentTollCoeff m j`. -/
theorem exists_hasCompleteAsymptoticExpansion_tridentTollCoeff (m j : ℕ) :
    ∃ lam : ℕ → ℝ, HasCompleteAsymptoticExpansion (tridentTollCoeff m j) lam ∧
      lam 0 = (m.choose j : ℝ) * ((-8 / 7 : ℝ) ^ (m - j) * (9 / 49) +
        (-1 / 7 : ℝ) ^ (m - j) * (24 / 49) + (6 / 7 : ℝ) ^ (m - j) * (16 / 49)) := by
  obtain ⟨lu, hlu, hlu0⟩ := exists_hasCompleteAsymptoticExpansion_tridentMean_div
  obtain ⟨ld, hld, hld0⟩ := exists_hasCompleteAsymptoticExpansion_tridentMean_diff
  have hinv1 := hasCompleteAsymptoticExpansion_inv_pow 1
  have hinv2 := hasCompleteAsymptoticExpansion_inv_pow 2
  have hAm := (hlu.const_mul 3).mul ((hlu.const_mul 3).sub (hinv1.const_mul 2))
  have hAp := ((hasCompleteAsymptoticExpansion_const 1).sub (hlu.const_mul 3)).mul
    (((hasCompleteAsymptoticExpansion_const 1).sub (hlu.const_mul 3)).sub hinv1)
  have hA0 := ((hasCompleteAsymptoticExpansion_const 1).sub hAm).sub hAp
  have hBm := ((hlu.const_mul 18).sub (hinv1.const_mul 6)).mul hinv1
  have hBp := (((hlu.const_mul 18).sub (hasCompleteAsymptoticExpansion_const 6)).add
    (hinv1.const_mul 3)).mul hinv1
  have hB0 := (hBm.const_mul (-1)).sub hBp
  have hCm := hinv2.const_mul 9; have hC0 := hinv2.const_mul (-18)
  have hquad {a A B C la lA lB lC : ℕ → ℝ} (ha : HasCompleteAsymptoticExpansion a la)
      (hA : HasCompleteAsymptoticExpansion A lA) (hB : HasCompleteAsymptoticExpansion B lB)
      (hB0_eq : lB 0 = 0) (hC : HasCompleteAsymptoticExpansion C lC) (hC0_eq : lC 0 = 0) :
      ∃ lq : ℕ → ℝ,
        HasCompleteAsymptoticExpansion (fun n ↦ quadBinomCoeff (a n) (A n) (B n) (C n) m j) lq ∧
          lq 0 = (m.choose j : ℝ) * la 0 ^ (m - j) * lA 0 := by
    obtain ⟨lp0, hlp0, hlp0_0⟩ := ha.pow (m - j)
    obtain ⟨lp1, hlp1, _⟩ := ha.pow (m - (j - 1)); obtain ⟨lp2, hlp2, _⟩ := ha.pow (m - (j - 2))
    have ht0 := (hlp0.mul hA).const_mul (m.choose j : ℝ)
    obtain ⟨lt1, hlt1, hlt1_0⟩ := exists_hasCompleteAsymptoticExpansion_ite (1 ≤ j)
      ((hlp1.const_mul (m.choose (j - 1) : ℝ)).mul hB) (by simp [hB0_eq])
    obtain ⟨lt2, hlt2, hlt2_0⟩ := exists_hasCompleteAsymptoticExpansion_ite (2 ≤ j)
      ((hlp2.const_mul (m.choose (j - 2) : ℝ)).mul hC) (by simp [hC0_eq])
    exact ⟨_, ((ht0.add hlt1).add hlt2).congr_eventually
      (Eventually.of_forall fun _ ↦ by simp only [quadBinomCoeff, mul_assoc]),
      by simp [hlp0_0, hlt1_0, hlt2_0, mul_assoc]⟩
  obtain ⟨lq1, hlq1, hlq1_0⟩ := hquad (hld.sub (hasCompleteAsymptoticExpansion_const 1))
    hAm hBm (by simp) hCm (by simp)
  obtain ⟨lq0, hlq0, hlq0_0⟩ := hquad hld hA0 hB0 (by simp) hC0 (by simp)
  obtain ⟨lq2, hlq2, hlq2_0⟩ := hquad (hld.add (hasCompleteAsymptoticExpansion_const 1))
    hAp hBp (by simp) hCm (by simp)
  refine ⟨_, ((hlq1.add hlq0).add hlq2).congr_eventually (Eventually.of_forall fun n ↦ by
    by_cases h1 : 1 ≤ j <;> by_cases h2 : 2 ≤ j <;>
      simp only [tridentTollCoeff, quadBinomCoeff, h1, h2, ↓reduceIte, tollU, tollD, tollAm,
        tollAp, tollA0, tollBm, tollBp, tollB0, tollCm, tollC0, pow_one] <;> ring1), ?_⟩
  rw [hlq1_0, hlq0_0, hlq2_0]; simp [hlu0, hld0]; ring
/-- `tridentTollCoeff m (m - 1)` has leading inverse-power coefficient `0` (`O(1 / n)`). -/
theorem exists_hasCompleteAsymptoticExpansion_tridentTollCoeff_sub_one {m : ℕ} (hm : 1 ≤ m) :
    ∃ lam, HasCompleteAsymptoticExpansion (tridentTollCoeff m (m - 1)) lam ∧ lam 0 = 0 := by
  obtain ⟨lam, hlam, hlam0⟩ := exists_hasCompleteAsymptoticExpansion_tridentTollCoeff m (m - 1)
  exact ⟨lam, hlam, by rw [hlam0, show m - (m - 1) = 1 by omega]; norm_num⟩
/-- `tridentTollCoeff m (m - 2)` has leading coefficient `(m.choose 2 : ℝ) * (24 / 49)`. -/
theorem exists_hasCompleteAsymptoticExpansion_tridentTollCoeff_sub_two {m : ℕ} (hm : 2 ≤ m) :
    ∃ lam, HasCompleteAsymptoticExpansion (tridentTollCoeff m (m - 2)) lam ∧
      lam 0 = (m.choose 2 : ℝ) * (24 / 49) := by
  obtain ⟨lam, hlam, hlam0⟩ := exists_hasCompleteAsymptoticExpansion_tridentTollCoeff m (m - 2)
  exact ⟨lam, hlam, by rw [hlam0, show m - (m - 2) = 2 by omega, Nat.choose_symm hm]; ring⟩

/-! ### 4. Gaussian Central Limit Theorem, WLLN, Raw Moments, and Cherry Poisson Limit -/

/-- Asymptotics of all central moments of `tridentCount`:
`E[(T_n - μ_n)^m] ~ stdNormalMoment m * (24 / 637)^(m / 2) * n^(m / 2)`. -/
theorem asymptoticSim_tridentCentralMoment (m : ℕ) :
    AsymptoticSim (fun n ↦ tridentCentralMoment n m)
      (stdNormalMoment m * (24 / 637 : ℝ) ^ ((m : ℝ) / 2)) (fun n ↦ (n : ℝ) ^ ((m : ℝ) / 2)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp only [stdNormalMoment_zero, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
      refine AsymptoticSim.congr_eventually (f₁ := fun _ ↦ (1 : ℝ))
        (by rw [asymptoticSim_def]; simp) ?_
      filter_upwards [eventually_ge_atTop 2] with n hn; exact (tridentCentralMoment_zero hn).symm
    · rw [Nat.zero_add]; simp only [Nat.cast_one, stdNormalMoment_one, zero_mul,
        asymptoticSim_zero_iff]
      rw [show (fun n ↦ tridentCentralMoment n 1) = fun _ ↦ 0 from funext tridentCentralMoment_one]
      exact isLittleO_zero _ _
    · let m := k + 2; have hm : 2 ≤ m := by omega
      let κ : ℕ := 3 * m; let α : ℝ := (k : ℝ) / 2
      let c_main : ℝ := stdNormalMoment k * (24 / 637 : ℝ) ^ α * ((m.choose 2 : ℝ) * (24 / 49))
      let ψ (n : ℕ) : ℝ := ∑ j ∈ Finset.range m, tridentCentralMoment n j * tridentTollCoeff m j n
      have hrec : ∀ n : ℕ, κ + 1 ≤ n → tridentCentralMoment (n + 1) m =
          (1 - (κ : ℝ) / (n : ℝ)) ^ 2 * tridentCentralMoment n m + ψ n := fun n hn ↦ by
        rw [tridentCentralMoment_succ (by omega) hm]; congr 3; dsimp only [κ]; push_cast; ring
      have hterm (j : ℕ) (hj : j ∈ Finset.range m) :
          AsymptoticSim (fun n ↦ tridentCentralMoment n j * tridentTollCoeff m j n)
            (if j = k then c_main else 0) (fun n ↦ (n : ℝ) ^ α) := by
        have hj_lt : j < m := Finset.mem_range.mp hj
        by_cases hjk : j < k
        · simp only [show j ≠ k by omega, ↓reduceIte, asymptoticSim_zero_iff]
          have hlo := (ih j hj_lt).isLittleO_rpow_of_lt
            (div_lt_div_of_pos_right (Nat.cast_lt.mpr hjk) zero_lt_two)
          obtain ⟨lt, hlt, _⟩ := exists_hasCompleteAsymptoticExpansion_tridentTollCoeff m j
          exact (hlo.mul_isBigO hlt.isBigO_one).congr' EventuallyEq.rfl
            (Eventually.of_forall fun _ ↦ mul_one _)
        · by_cases hjeq : j = k
          · subst hjeq; simp only [↓reduceIte]
            obtain ⟨lt, hlt, hlt0⟩ :=
              exists_hasCompleteAsymptoticExpansion_tridentTollCoeff_sub_two hm
            rw [show m - 2 = j by omega] at hlt
            have ht_sim : AsymptoticSim (tridentTollCoeff m j) ((m.choose 2 : ℝ) * (24 / 49))
                (fun _ ↦ 1) := by
              rw [asymptoticSim_iff_tendsto_div (Eventually.of_forall fun _ ↦ one_ne_zero)]
              simpa [div_one, hlt0] using hlt.tendsto_atTop
            exact ((ih j hj_lt).mul ht_sim).congr_eventually_right
              (Eventually.of_forall fun _ ↦ mul_one _)
          · have hj1 : j = k + 1 := by omega
            subst hj1; simp only [show k + 1 ≠ k by omega, ↓reduceIte, asymptoticSim_zero_iff]
            obtain ⟨lt, hlt, hlt0⟩ :=
              exists_hasCompleteAsymptoticExpansion_tridentTollCoeff_sub_one (m := m) (by omega)
            rw [show m - 1 = k + 1 by omega] at hlt
            have h1 := (hasCompleteAsymptoticExpansion_def _ _).mp hlt 1
            simp only [Finset.range_one, Finset.sum_singleton, pow_zero, div_one, hlt0,
              sub_zero, pow_one] at h1
            have hsim : AsymptoticSim (fun n : ℕ ↦ (n : ℝ) ^ (((k : ℝ) - 1) / 2)) 1
                (fun n : ℕ ↦ (n : ℝ) ^ (((k : ℝ) - 1) / 2)) := by rw [asymptoticSim_def]; simp
            have hscale : (fun n : ℕ ↦ (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) * (1 / (n : ℝ))) =o[atTop]
                (fun n : ℕ ↦ (n : ℝ) ^ α) := by
              refine (hsim.isLittleO_rpow_of_lt (by dsimp [α]; linarith)).congr' ?_ EventuallyEq.rfl
              filter_upwards [eventually_ge_atTop 1] with n hn
              rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add (Nat.cast_pos.mpr hn)]
              congr 1; push_cast; ring
            exact ((ih (k + 1) hj_lt).isBigO_right.mul h1).trans_isLittleO hscale
      have hψ : AsymptoticSim ψ c_main (fun n ↦ (n : ℝ) ^ α) := by
        have hsum := AsymptoticSim.finset_sum (Finset.range m) hterm
        rw [Finset.sum_eq_single k (fun _ _ hb ↦ by simp [hb])
          (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega : k < m)) hnot)] at hsum
        simpa using hsum
      have hα_gt : -(2 * (κ : ℝ)) - 1 < α := by
        dsimp only [α]; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) κ]
      have htrans := asymptoticSim_of_recurrence (φ := fun n ↦ tridentCentralMoment n m) hα_gt
        hrec hψ
      have hexp : α + 1 = ((k + 2 : ℕ) : ℝ) / 2 := by dsimp only [α]; push_cast; ring
      have hconst : c_main / (2 * (κ : ℝ) + α + 1) =
          stdNormalMoment (k + 2) * (24 / 637 : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) := by
        have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
        have hden_ne : 2 * (κ : ℝ) + α + 1 ≠ 0 := by dsimp only [κ, m, α]; push_cast; positivity
        rw [stdNormalMoment_add_two k, ← hexp, Real.rpow_add_one (by norm_num)]
        dsimp only [c_main, κ, m, α]; rw [Nat.cast_choose_two]; push_cast
        field_simp [hden_ne, hk2_ne]; ring
      rwa [hexp, hconst] at htrans

private lemma sqrt_pow_eq_rpow_div_two {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    Real.sqrt x ^ r = x ^ ((r : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; ring

/-- **Central limit theorem for tridents on `ForwardHistory`**:
`((tridentCount h : ℝ) - n / 7) / √(24 n / 637)` converges in distribution to `N(0, 1)`. -/
theorem tendstoInDistribution_trident_forward :
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦
      ((tridentCount h : ℝ) - (n.1 : ℝ) / 7) / Real.sqrt (24 * (n.1 : ℝ) / 637))
      atTop id forwardMeasure (ProbabilityTheory.gaussianReal 0 1) := by
  let σ : ℝ := Real.sqrt (24 / 637); have hσ : 0 < σ := Real.sqrt_pos.mpr (by norm_num)
  have hclt := tendstoInDistribution_gaussian_of_centralMoments (μ := forwardMeasure)
    (X := fun (n : NatGe2) (h : ForwardHistory n.1) ↦ (tridentCount h : ℝ))
    (m := fun n : NatGe2 ↦ tridentMean n.1) (s := fun n : NatGe2 ↦ σ * Real.sqrt (n.1 : ℝ))
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (fun _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite) fun r ↦ by
      have hsim := (asymptoticSim_iff_tendsto_div ((eventually_ge_atTop 1).mono fun n hn ↦
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne')).mp
        (asymptoticSim_tridentCentralMoment r)
      have hdiv := hsim.div_const ((24 / 637 : ℝ) ^ ((r : ℝ) / 2))
      rw [mul_div_cancel_right₀ _ ((Real.rpow_pos_of_pos (by norm_num) _).ne')] at hdiv
      have hlim : Tendsto (fun n : ℕ ↦ tridentCentralMoment n r / (σ * Real.sqrt (n : ℝ)) ^ r)
          atTop (𝓝 (stdNormalMoment r)) :=
        hdiv.congr' <| (eventually_ge_atTop 1).mono fun n _ ↦ by
          dsimp only [σ]
          rw [div_div, mul_pow, sqrt_pow_eq_rpow_div_two (by norm_num : (0 : ℝ) ≤ 24 / 637) r,
            sqrt_pow_eq_rpow_div_two (Nat.cast_nonneg n) r, mul_comm ((n : ℝ) ^ ((r : ℝ) / 2))]
      refine (tendsto_natGe2_atTop_iff.mpr hlim).congr fun ⟨v, hv⟩ ↦ ?_
      dsimp only; rw [tridentCentralMoment_of_two_le hv r]
  have hshift : Tendsto (fun n : NatGe2 ↦ (tridentMean n.1 - (n.1 : ℝ) / 7) / Real.sqrt (n.1 : ℝ))
      atTop (𝓝 0) := by
    obtain ⟨lam, hlam, hlam0⟩ := exists_hasCompleteAsymptoticExpansion_tridentMean_div
    have hbdd := hlam0 ▸ hlam.tendsto_mul_sub_lam_zero
    have hinv : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
      dsimp only [Function.comp_def]
      rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow, inv_eq_one_div]
    have hmul := hbdd.mul hinv; rw [mul_zero] at hmul
    have hlim : Tendsto (fun k : ℕ ↦ (tridentMean k - (k : ℝ) / 7) / Real.sqrt (k : ℝ))
        atTop (𝓝 0) := hmul.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); dsimp only; field_simp [hn0]
    exact tendsto_natGe2_atTop_iff.mpr hlim
  have hres := tendstoInDistribution_shift_mean_real hσ hclt hshift
  have hscale_eq : (fun (n : NatGe2) (h : ForwardHistory n.1) ↦
        ((tridentCount h : ℝ) - (n.1 : ℝ) / 7) / (σ * Real.sqrt (n.1 : ℝ))) =
      fun (n : NatGe2) (h : ForwardHistory n.1) ↦
        ((tridentCount h : ℝ) - (n.1 : ℝ) / 7) / Real.sqrt (24 * (n.1 : ℝ) / 637) := by
    ext n h; dsimp only [σ]
    rw [show 24 * (n.1 : ℝ) / 637 = (24 / 637 : ℝ) * (n.1 : ℝ) by ring, Real.sqrt_mul (by norm_num)]
  rwa [hscale_eq] at hres

/-- **Weak law of large numbers for `tridentCount / n`**: for every `ε > 0`,
`P(|T_n / n - 1 / 7| ≥ ε) → 0` as `n → ∞`. -/
theorem tendsto_prob_trident_div_forward {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : NatGe2 ↦ (forwardMeasure n).real
      {h : ForwardHistory n.1 | ε ≤ |(tridentCount h : ℝ) / (n.1 : ℝ) - 1 / 7|}) atTop (𝓝 0) := by
  refine tendsto_measure_ge_of_tendsto_l2 (Eventually.of_forall fun _ ↦ Integrable.of_finite) ?_ hε
  have hl2_eq (n : NatGe2) :
      (∫ h, ((tridentCount h : ℝ) / (n.1 : ℝ) - 1 / 7) ^ 2 ∂(forwardMeasure n)) =
        tridentCentralMoment n.1 2 / (n.1 : ℝ) ^ 2 + (tridentMean n.1 / (n.1 : ℝ) - 1 / 7) ^ 2 := by
    rcases n with ⟨v, hv⟩; let _ := instIsProbabilityMeasureForwardMeasure ⟨v, hv⟩
    have hn0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hid (h : ForwardHistory v) : ((tridentCount h : ℝ) / (v : ℝ) - 1 / 7) ^ 2 =
        (1 / (v : ℝ) ^ 2) * ((tridentCount h : ℝ) - tridentMean v) ^ 2 +
          (2 * (tridentMean v / (v : ℝ) - 1 / 7) / (v : ℝ)) *
            ((tridentCount h : ℝ) - tridentMean v) ^ 1 +
          (tridentMean v / (v : ℝ) - 1 / 7) ^ 2 := by field_simp [hn0]; ring
    dsimp only; simp_rw [hid]
    rw [integral_add Integrable.of_finite (integrable_const _),
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul,
      ← tridentCentralMoment_of_two_le hv 2, ← tridentCentralMoment_of_two_le hv 1,
      tridentCentralMoment_one]; ring
  have hvar : Tendsto (fun n : ℕ ↦ tridentCentralMoment n 2 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hsim := (asymptoticSim_iff_tendsto_div ((eventually_ge_atTop 1).mono fun n hn ↦
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne')).mp (asymptoticSim_tridentCentralMoment 2)
    have hmul := hsim.mul (tendsto_one_div_natCast_pow_atTop_zero (K := 1) le_rfl)
    rw [mul_zero] at hmul; refine hmul.congr' <| (eventually_ge_atTop 1).mono fun n _ ↦ ?_
    dsimp only; rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, pow_one, sq,
      div_mul_div_comm, mul_one]
  obtain ⟨lam, hlam, hlam0⟩ := exists_hasCompleteAsymptoticExpansion_tridentMean_div
  have hmean0 : Tendsto (fun n : ℕ ↦ (tridentMean n / (n : ℝ) - 1 / 7) ^ 2) atTop (𝓝 0) := by
    have hsub := (hlam0 ▸ hlam.tendsto_atTop).sub_const (1 / 7)
    rw [sub_self] at hsub; simpa using hsub.pow 2
  have hlim : Tendsto (fun k : ℕ ↦ tridentCentralMoment k 2 / (k : ℝ) ^ 2 +
      (tridentMean k / (k : ℝ) - 1 / 7) ^ 2) atTop (𝓝 0) := by simpa using hvar.add hmean0
  exact (tendsto_natGe2_atTop_iff.mpr hlim).congr fun n ↦ (hl2_eq n).symm

/-- The `s`-th raw moment `E[T_n^s]` of `tridentCount` under `forwardMeasure` (zero for `n < 2`). -/
noncomputable def tridentRawMoment (n s : ℕ) : ℝ :=
  if hn : 2 ≤ n then ∫ h, (tridentCount h : ℝ) ^ s ∂(forwardMeasure ⟨n, hn⟩) else 0
/-- Unfolding characterization of `tridentRawMoment`. -/
theorem tridentRawMoment_def (n s : ℕ) : tridentRawMoment n s =
    if hn : 2 ≤ n then ∫ h, (tridentCount h : ℝ) ^ s ∂(forwardMeasure ⟨n, hn⟩) else 0 := by rfl
@[simp] theorem tridentRawMoment_of_two_le {n : ℕ} (hn : 2 ≤ n) (s : ℕ) :
    tridentRawMoment n s = ∫ h, (tridentCount h : ℝ) ^ s ∂(forwardMeasure ⟨n, hn⟩) := by
  simp [tridentRawMoment_def, hn]

private lemma asymptoticSim_tridentMean_pow (k : ℕ) :
    AsymptoticSim (fun n ↦ tridentMean n ^ k) ((1 / 7 : ℝ) ^ k) (fun n ↦ (n : ℝ) ^ (k : ℝ)) := by
  induction k with
  | zero => simp only [pow_zero, Nat.cast_zero, Real.rpow_zero]; rw [asymptoticSim_def]; simp
  | succ k ih =>
    have hmul := ih.mul asymptoticSim_tridentMean; rw [← pow_succ] at hmul
    refine (hmul.congr_eventually
      (Eventually.of_forall fun _ ↦ (pow_succ _ k).symm)).congr_eventually_right ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Nat.cast_succ, Real.rpow_add_one (Nat.cast_pos.mpr hn).ne']

/-- Asymptotics of raw moments of `tridentCount`: `E[T_n^s] ~ (1 / 7)^s * n^s`. -/
theorem asymptoticSim_tridentRawMoment (s : ℕ) :
    AsymptoticSim (fun n ↦ tridentRawMoment n s) ((1 / 7 : ℝ) ^ s) (fun n ↦ (n : ℝ) ^ (s : ℝ)) := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range (s + 1)) :
      AsymptoticSim (fun n ↦ (s.choose j : ℝ) * tridentCentralMoment n j * tridentMean n ^ (s - j))
        (if j = 0 then (1 / 7 : ℝ) ^ s else 0) (fun n ↦ (n : ℝ) ^ (s : ℝ)) := by
    have hj_le : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
      refine (asymptoticSim_tridentMean_pow s).congr_eventually ?_
      filter_upwards [eventually_ge_atTop 2] with n hn; simp [tridentCentralMoment_zero hn]
    · simp only [hj0, ↓reduceIte, asymptoticSim_zero_iff]
      have hbig1 := ((asymptoticSim_tridentCentralMoment j).const_mul (s.choose j : ℝ)).isBigO_right
      have hbig2 := (asymptoticSim_tridentMean_pow (s - j)).isBigO_right
      let β : ℝ := (j : ℝ) / 2 + ((s - j : ℕ) : ℝ)
      have hβ_lt : β < (s : ℝ) := by
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
        dsimp only [β]; rw [Nat.cast_sub hj_le]; linarith
      have hsim : AsymptoticSim (fun n : ℕ ↦ (n : ℝ) ^ β) 1 (fun n : ℕ ↦ (n : ℝ) ^ β) := by
        rw [asymptoticSim_def]; simp
      have hscale := (hsim.isLittleO_rpow_of_lt hβ_lt).congr'
        ((eventually_ge_atTop 1).mono fun n hn ↦
          Real.rpow_add (Nat.cast_pos.mpr hn) ((j : ℝ) / 2) ((s - j : ℕ) : ℝ)) EventuallyEq.rfl
      exact (hbig1.mul hbig2).trans_isLittleO hscale
  have hsum := AsymptoticSim.finset_sum (Finset.range (s + 1)) hterm
  rw [Finset.sum_eq_single 0 (fun _ _ hb ↦ by simp [hb]) (by simp)] at hsum
  simp only [↓reduceIte] at hsum; refine hsum.congr_eventually ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩; rw [tridentRawMoment_of_two_le hn]
  have hpow (h : ForwardHistory n) : (tridentCount h : ℝ) ^ s = ∑ j ∈ Finset.range (s + 1),
      ((s.choose j : ℝ) * tridentMean n ^ (s - j)) *
        ((tridentCount h : ℝ) - tridentMean n) ^ j := by
    conv_lhs => rw [show (tridentCount h : ℝ) =
      ((tridentCount h : ℝ) - tridentMean n) + tridentMean n by ring, add_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hpow]; rw [integral_forwardMeasure_finset_sum ⟨n, hn⟩]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm
  rw [integral_const_mul, tridentCentralMoment_of_two_le hn]; ring

/-- The `m`-th falling-factorial moment `E[(C_n)_m]` of `cherryCount` under `forwardMeasure`
(zero for `n < 2`). -/
noncomputable def cherryDescFactorialMoment (n m : ℕ) : ℝ :=
  if hn : 2 ≤ n then ∫ h, ((cherryCount h).descFactorial m : ℝ) ∂(forwardMeasure ⟨n, hn⟩) else 0
/-- Unfolding characterization of `cherryDescFactorialMoment`. -/
theorem cherryDescFactorialMoment_def (n m : ℕ) : cherryDescFactorialMoment n m =
    if hn : 2 ≤ n then ∫ h, ((cherryCount h).descFactorial m : ℝ) ∂(forwardMeasure ⟨n, hn⟩)
    else 0 := by rfl
@[simp] theorem cherryDescFactorialMoment_of_two_le {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    cherryDescFactorialMoment n m =
      ∫ h, ((cherryCount h).descFactorial m : ℝ) ∂(forwardMeasure ⟨n, hn⟩) := by
  simp [cherryDescFactorialMoment_def, hn]
/-- Zeroth falling-factorial moment `cherryDescFactorialMoment n 0 = 1` for `2 ≤ n`. -/
theorem cherryDescFactorialMoment_zero {n : ℕ} (hn : 2 ≤ n) :
    cherryDescFactorialMoment n 0 = 1 := by
  let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩
  simp [cherryDescFactorialMoment_of_two_le hn]

private lemma cast_succ_descFactorial_succ (c k : ℕ) :
    ((c + 1).descFactorial (k + 1) : ℝ) =
      (c.descFactorial (k + 1) : ℝ) + ((k + 1 : ℕ) : ℝ) * (c.descFactorial k : ℝ) := by
  by_cases hk : k ≤ c
  · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hk]; push_cast; ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c < k),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c < k + 1),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c + 1 < k + 1)]; simp
private lemma cast_mul_descFactorial (c k : ℕ) :
    (c : ℝ) * (c.descFactorial k : ℝ) =
      (c.descFactorial (k + 1) : ℝ) + (k : ℝ) * (c.descFactorial k : ℝ) := by
  by_cases hk : k ≤ c
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk]; ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c < k),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : c < k + 1)]; simp
private lemma cast_mul_pred_descFactorial (c : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (c : ℝ) * ((c - 1).descFactorial m : ℝ) = ((c : ℝ) - (m : ℝ)) * (c.descFactorial m : ℝ) := by
  rcases c with _ | b
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 0 < m)]; simp
  · have hsucc : ((b + 1 : ℕ) : ℝ) * (b.descFactorial m : ℝ) =
        ((b + 1).descFactorial (m + 1) : ℝ) := by
      exact_mod_cast (Nat.succ_descFactorial_succ b m).symm
    have hmul := cast_mul_descFactorial (b + 1) m; rw [Nat.add_sub_cancel, hsucc]; linarith
private lemma cast_mul_sub_one_pred2_descFactorial (c : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (c : ℝ) * ((c : ℝ) - 1) * ((c - 2).descFactorial m : ℝ) =
      ((c : ℝ) - (m : ℝ)) * ((c : ℝ) - (m : ℝ) - 1) * (c.descFactorial m : ℝ) := by
  rcases c with _ | _ | b
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 0 < m)]; simp
  · rcases eq_or_ne m 1 with rfl | hm1; · simp
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 1 < m)]; simp
  · have h1 := cast_mul_pred_descFactorial (b + 1) hm
    have h2 := cast_mul_pred_descFactorial (b + 2) hm
    simp only [Nat.add_sub_cancel] at h1; simp only [show b + 2 - 1 = b + 1 by omega] at h2
    calc ((b + 2 : ℕ) : ℝ) * (((b + 2 : ℕ) : ℝ) - 1) * (b.descFactorial m : ℝ)
      _ = ((b + 2 : ℕ) : ℝ) * (((b + 1 : ℕ) : ℝ) * (b.descFactorial m : ℝ)) := by push_cast; ring
      _ = (((b + 1 : ℕ) : ℝ) - (m : ℝ)) *
            (((b + 2 : ℕ) : ℝ) * ((b + 1).descFactorial m : ℝ)) := by rw [h1]; ring
      _ = (((b + 2 : ℕ) : ℝ) - (m : ℝ)) * (((b + 2 : ℕ) : ℝ) - (m : ℝ) - 1) *
            ((b + 2).descFactorial m : ℝ) := by rw [h2]; push_cast; ring

/-- Exact first-order recurrence for the falling-factorial moments of `cherryCount`
(`n ≥ 2`, `m ≥ 1`). -/
theorem cherryDescFactorialMoment_succ {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    cherryDescFactorialMoment (n + 1) m =
      (1 - 2 * (m : ℝ) / (n : ℝ)) ^ 2 * cherryDescFactorialMoment n m +
        ((m : ℝ) / (n : ℝ) + (m : ℝ) * (2 - 2 * (m : ℝ)) / (n : ℝ) ^ 2) *
          cherryDescFactorialMoment n (m - 1) := by
  let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [cherryDescFactorialMoment_of_two_le (by omega), cherryDescFactorialMoment_of_two_le hn,
    cherryDescFactorialMoment_of_two_le hn, Nat.add_sub_cancel, integral_forwardMeasure_step hn]
  have hpoint (h : ForwardHistory n) :
      (∑ p : Fin n × Fin n, ((cherryCount (h.step p)).descFactorial (k + 1) : ℝ)) / (n : ℝ) ^ 2 =
        (1 - 2 * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 * ((cherryCount h).descFactorial (k + 1) : ℝ) +
          (((k + 1 : ℕ) : ℝ) / (n : ℝ) +
            ((k + 1 : ℕ) : ℝ) * (2 - 2 * ((k + 1 : ℕ) : ℝ)) / (n : ℝ) ^ 2) *
            ((cherryCount h).descFactorial k : ℝ) := by
    let S := Finset.univ.filter (fun e : Fin (n - 1) ↦ isCherry h e = true)
    let c := cherryCount h
    have hS : S.card = c := by dsimp only [c]; rw [cherryCount_def]; simp [S]
    have hrew : (∑ p : Fin n × Fin n, ((cherryCount (h.step p)).descFactorial (k + 1) : ℝ)) =
        ∑ p : Fin n × Fin n,
          if p.1 = p.2 then
            ((((S.erase (extEventIdx h p.1)).erase (extEventIdx h p.2)).card + 1).descFactorial
              (k + 1) : ℝ)
          else (((S.erase (extEventIdx h p.1)).erase (extEventIdx h p.2)).card.descFactorial
            (k + 1) : ℝ) := Finset.sum_congr rfl fun p _ ↦ by
      rw [cherryCount_step_eq_erase h p.1 p.2]; split_ifs with hp <;> simp [hp, S]
    have hprod := sum_prod_erase_extEventIdx (by norm_num : 1 ≤ 2) h S
      (fun _ he ↦ card_fiber_cherry h (Finset.mem_filter.mp he).2)
      (fun j ↦ ((j + 1).descFactorial (k + 1) : ℝ)) (fun j ↦ (j.descFactorial (k + 1) : ℝ))
    rw [hrew, hprod, hS]; simp only [Nat.cast_ofNat]
    have hdiag_m1 : 2 * (c : ℝ) * (((c - 1) + 1).descFactorial (k + 1) : ℝ) =
        2 * (c : ℝ) * (c.descFactorial (k + 1) : ℝ) := by
      rcases eq_or_ne c 0 with hc0 | hc0
      · simp [hc0]
      · rw [show c - 1 + 1 = c by omega]
    have hoff_m2 : 2 * (c : ℝ) * (2 * (c : ℝ) - 2) * ((c - 2).descFactorial (k + 1) : ℝ) =
        4 * ((c : ℝ) - ((k + 1 : ℕ) : ℝ)) * ((c : ℝ) - ((k + 1 : ℕ) : ℝ) - 1) *
          (c.descFactorial (k + 1) : ℝ) := by
      linear_combination 4 * cast_mul_sub_one_pred2_descFactorial c (m := k + 1) (by omega)
    have hoff_m1 : (2 * (c : ℝ) * (2 - 1) + 2 * 2 * (c : ℝ) * ((n : ℝ) - 2 * (c : ℝ))) *
          ((c - 1).descFactorial (k + 1) : ℝ) =
        2 * (2 * (n : ℝ) - 4 * (c : ℝ) + 1) * ((c : ℝ) - ((k + 1 : ℕ) : ℝ)) *
          (c.descFactorial (k + 1) : ℝ) := by
      linear_combination 2 * (2 * (n : ℝ) - 4 * (c : ℝ) + 1) *
        cast_mul_pred_descFactorial c (m := k + 1) (by omega)
    have hdiag_0 : ((n : ℝ) - 2 * (c : ℝ)) * ((c + 1).descFactorial (k + 1) : ℝ) =
        ((n : ℝ) - 2 * (c : ℝ)) * (c.descFactorial (k + 1) : ℝ) +
          ((k + 1 : ℕ) : ℝ) * (n : ℝ) * (c.descFactorial k : ℝ) -
          2 * ((k + 1 : ℕ) : ℝ) * (c.descFactorial (k + 1) : ℝ) -
          2 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) * (c.descFactorial k : ℝ) := by
      rw [cast_succ_descFactorial_succ c k]
      linear_combination -2 * ((k + 1 : ℕ) : ℝ) * cast_mul_descFactorial c k
    rw [hdiag_m1, hoff_m2, hoff_m1, hdiag_0]; dsimp only [c]; push_cast; field_simp [hn_ne]; ring
  simp_rw [hpoint]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul]

/-- Asymptotics of falling-factorial moments of `cherryCount`: `E[(C_n)_m] ~ (1 / 4)^m`. -/
theorem asymptoticSim_cherryDescFactorialMoment (m : ℕ) :
    AsymptoticSim (fun n ↦ cherryDescFactorialMoment n m) ((1 / 4 : ℝ) ^ m) (fun _ ↦ 1) := by
  induction m with
  | zero =>
    rw [pow_zero]; refine AsymptoticSim.congr_eventually (f₁ := fun _ ↦ (1 : ℝ))
      (by rw [asymptoticSim_def]; simp) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn; exact (cherryDescFactorialMoment_zero hn).symm
  | succ m ih =>
    let κ : ℕ := 2 * (m + 1)
    let ψ (n : ℕ) : ℝ := (((m + 1 : ℕ) : ℝ) / (n : ℝ) +
      ((m + 1 : ℕ) : ℝ) * (2 - 2 * ((m + 1 : ℕ) : ℝ)) / (n : ℝ) ^ 2) *
        cherryDescFactorialMoment n m
    have hrec : ∀ n : ℕ, κ + 1 ≤ n → cherryDescFactorialMoment (n + 1) (m + 1) =
        (1 - (κ : ℝ) / (n : ℝ)) ^ 2 * cherryDescFactorialMoment n (m + 1) + ψ n := fun n hn ↦ by
      rw [cherryDescFactorialMoment_succ (by omega) (by omega)]; congr 3; dsimp [κ]; push_cast; ring
    have hpref : AsymptoticSim (fun n : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (n : ℝ) +
          ((m + 1 : ℕ) : ℝ) * (2 - 2 * ((m + 1 : ℕ) : ℝ)) / (n : ℝ) ^ 2)
        ((m + 1 : ℕ) : ℝ) (fun n ↦ (n : ℝ) ^ (-1 : ℝ)) := by
      rw [asymptoticSim_iff_tendsto_div ((eventually_ge_atTop 1).mono fun n hn ↦
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne')]
      have hinv := (tendsto_one_div_natCast_pow_atTop_zero (K := 1) le_rfl).const_mul
        (((m + 1 : ℕ) : ℝ) * (2 - 2 * ((m + 1 : ℕ) : ℝ)))
      rw [mul_zero] at hinv
      have hlim := tendsto_const_nhds (x := ((m + 1 : ℕ) : ℝ)).add hinv; rw [add_zero] at hlim
      refine hlim.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ ?_
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only; rw [Real.rpow_neg_one, pow_one]; field_simp [hn0]
    have hψ := (hpref.mul ih).congr_eventually_right (Eventually.of_forall fun _ ↦ mul_one _)
    have hα_gt : -(2 * (κ : ℝ)) - 1 < (-1 : ℝ) := by dsimp only [κ]; push_cast; linarith
    have htrans := asymptoticSim_of_recurrence
      (φ := fun n ↦ cherryDescFactorialMoment n (m + 1)) hα_gt hrec hψ
    have hconst : (((m + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ m) / (2 * (κ : ℝ) + (-1 : ℝ) + 1) =
        (1 / 4 : ℝ) ^ (m + 1) := by
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [κ]; rw [pow_succ]; push_cast; field_simp [hm1_ne]; ring
    rw [neg_add_cancel, hconst] at htrans
    exact htrans.congr_eventually_right (Eventually.of_forall fun _ ↦ Real.rpow_zero _)

/-- **Poisson limit theorem for cherries on `ForwardHistory`**:
`(cherryCount h : ℝ)` converges in distribution to `Poisson(1 / 4)`. -/
theorem tendstoInDistribution_cherry_forward :
    TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ (cherryCount h : ℝ))
      atTop id forwardMeasure ((ProbabilityTheory.poissonMeasure (1 / 4)).map Nat.cast) := by
  refine tendstoInDistribution_poissonMeasure_of_descFactorial
    (fun _ ↦ Measurable.of_discrete.aemeasurable) (1 / 4 : ℝ≥0)
    (fun _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite) fun r ↦ ?_
  rw [show (((1 / 4 : ℝ≥0) : ℝ) ^ r) = (1 / 4 : ℝ) ^ r by norm_num]
  have hsim := (asymptoticSim_iff_tendsto_div (Eventually.of_forall fun _ ↦ one_ne_zero)).mp
    (asymptoticSim_cherryDescFactorialMoment r)
  simp only [div_one] at hsim; exact (tendsto_natGe2_atTop_iff.mpr hsim).congr fun ⟨v, hv⟩ ↦
    cherryDescFactorialMoment_of_two_le hv r

end Papers.arxiv_2204_07676
