module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Pritchard, Mark C. Wilson,
   "Asymptotic welfare performance of Boston assignment algorithms", arXiv:2205.15418 (v1),
   https://arxiv.org/abs/2205.15418. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# First-Claim Stochastic Bidding Lemmas

This module formalizes Lemmas 2.1 and 2.2 of Pritchard and Wilson (`arXiv:2205.15418v1`,
Section 2.2): expectation formulas and variance-to-mean bounds for the number of items (or blue
items) first claimed by a subset of agents under independent uniform bidding, both for finite
prefixes `Fin N` (`lem_A`, `lem_Aprime`) and for infinite agent sequences `ℕ → Fin m` under the
infinite product measure (`lem_A_inf`, `lem_Aprime_inf`).

## Main declarations

- `Papers.arxiv_2205_15418.BiddingSample`, `Papers.arxiv_2205_15418.biddingMeasure`:
  Independent uniform item choices by `N` agents among `m` items.
- `Papers.arxiv_2205_15418.firstBlueCount`, `Papers.arxiv_2205_15418.firstChoiceCount`:
  Counts of blue items / all items first claimed by a finite subset of agents `A : Finset (Fin N)`.
- `Papers.arxiv_2205_15418.lem_Aprime`, `Papers.arxiv_2205_15418.lem_A`:
  Finite-horizon expectation and variance bounds (`Var ≤ E`) for `m ≥ 2` items (together with the
  degenerate `m ≥ 1` extensions `lem_Aprime_of_pos` and `lem_A_of_pos`).
- `Papers.arxiv_2205_15418.BiddingSeq`, `Papers.arxiv_2205_15418.biddingSeqMeasure`,
  `Papers.arxiv_2205_15418.firstBlueCountSeq`,
  `Papers.arxiv_2205_15418.firstChoiceCountSeq`:
  Infinite-sequence (`ℕ → Fin m`) independent uniform bidding space and first-claim counts for
  arbitrary `A : Set ℕ`.
- `Papers.arxiv_2205_15418.lem_Aprime_inf`, `Papers.arxiv_2205_15418.lem_A_inf`:
  Full infinite-sequence expectation series and variance bounds (`Var ≤ E`) of Lemmas 2.1–2.2.

## Source correspondence

- `arxiv.tex`, Section 2.2:
  - First-claim bidding mean and variance bounds: ,

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15418

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

/-- Sample space of `N` agents independently choosing among `m` items. -/
abbrev BiddingSample (N m : ℕ) : Type := Fin N → Fin m

/-- Uniform probability measure on `BiddingSample N m`. -/
noncomputable def biddingMeasure (N m : ℕ) : Measure (BiddingSample N m) :=
  ProbabilityTheory.uniformOn Set.univ

instance instIsProbabilityMeasureBiddingMeasure (N m : ℕ) [NeZero m] :
    IsProbabilityMeasure (biddingMeasure N m) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  dsimp [biddingMeasure]; infer_instance

/-- Agent `a` chooses a blue item `ω a ∈ B` that no earlier agent `b < a` has chosen. -/
def isFirstBlueChoice {N m : ℕ} (B : Finset (Fin m)) (ω : BiddingSample N m) (a : Fin N) :
    Prop :=
  ω a ∈ B ∧ ∀ b : Fin N, b < a → ω b ≠ ω a

instance instDecidablePredIsFirstBlueChoice {N m : ℕ} (B : Finset (Fin m))
    (ω : BiddingSample N m) : DecidablePred (isFirstBlueChoice B ω) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Subset of agents in `A` who choose a blue item in `B` that no previous agent has chosen. -/
def firstBlueAgents {N m : ℕ} (B : Finset (Fin m)) (A : Finset (Fin N))
    (ω : BiddingSample N m) : Finset (Fin N) :=
  A.filter (isFirstBlueChoice B ω)

/-- Subset of blue items in `B` that are first chosen by a member of `A`. -/
def firstBlueItems {N m : ℕ} (B : Finset (Fin m)) (A : Finset (Fin N))
    (ω : BiddingSample N m) : Finset (Fin m) :=
  B.filter (fun i ↦ ∃ a ∈ A, ω a = i ∧ ∀ b : Fin N, b < a → ω b ≠ i)

/-- The number of blue items first chosen by a member of `A` equals the number of members of `A`
who choose a blue item that no previous agent has chosen. -/
theorem card_firstBlueItems_eq_card_firstBlueAgents {N m : ℕ} (B : Finset (Fin m))
    (A : Finset (Fin N)) (ω : BiddingSample N m) :
    (firstBlueItems B A ω).card = (firstBlueAgents B A ω).card := by
  symm
  refine Finset.card_bij (fun a _ ↦ ω a) ?_ ?_ ?_
  · intro a ha
    rw [firstBlueAgents, Finset.mem_filter, isFirstBlueChoice] at ha
    exact Finset.mem_filter.mpr ⟨ha.2.1, a, ha.1, rfl, ha.2.2⟩
  · intro a₁ ha₁ a₂ ha₂ h_eq
    rw [firstBlueAgents, Finset.mem_filter, isFirstBlueChoice] at ha₁ ha₂
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact absurd h_eq (ha₂.2.2 a₁ hlt)
    · rfl
    · exact absurd h_eq.symm (ha₁.2.2 a₂ hgt)
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiB, a, haA, rfl, hfirst⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨haA, hiB, hfirst⟩, rfl⟩

/-- Real-valued random variable counting the number of blue items in `B` first chosen by a member
of `A` (equivalently, the number of members of `A` who first claim a blue item in `B`). -/
def firstBlueCount {N m : ℕ} (B : Finset (Fin m)) (A : Finset (Fin N))
    (ω : BiddingSample N m) : ℝ :=
  ((firstBlueAgents B A ω).card : ℝ)

/-- Real-valued random variable counting the number of items first chosen by a member of `A`. -/
def firstChoiceCount (m : ℕ) {N : ℕ} (A : Finset (Fin N)) (ω : BiddingSample N m) : ℝ :=
  firstBlueCount Finset.univ A ω

private def firstClaimInd {N m : ℕ} (i : Fin m) (a : Fin N) (ω : BiddingSample N m) : ℝ :=
  if ω a = i ∧ ∀ b : Fin N, b < a → ω b ≠ i then 1 else 0

private lemma firstBlueCount_eq_sum_firstClaimInd {N m : ℕ} (B : Finset (Fin m))
    (A : Finset (Fin N)) (ω : BiddingSample N m) :
    firstBlueCount B A ω = ∑ i ∈ B, ∑ a ∈ A, firstClaimInd i a ω := by
  rw [Finset.sum_comm, firstBlueCount, firstBlueAgents, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : isFirstBlueChoice B ω a
  · rw [ite_eq_left h, Nat.cast_one]
    rcases h with ⟨h1, h2⟩
    rw [Finset.sum_eq_single (ω a)]
    · exact (ite_eq_left ⟨rfl, h2⟩).symm
    · exact fun x _ hx ↦ ite_eq_right (by rintro ⟨rfl, _⟩; exact hx rfl)
    · exact fun hnot ↦ absurd h1 hnot
  · rw [ite_eq_right h, Nat.cast_zero]
    exact (Finset.sum_eq_zero fun x hx ↦ ite_eq_right (by rintro ⟨rfl, h2⟩; exact h ⟨hx, h2⟩)).symm

private lemma integral_biddingMeasure_eq_sum {N m : ℕ} [NeZero m]
    (f : BiddingSample N m → ℝ) :
    ∫ ω, f ω ∂(biddingMeasure N m) =
      ((m : ℝ) ^ N)⁻¹ * ∑ ω : BiddingSample N m, f ω := by
  rw [integral_fintype (Integrable.of_finite)]
  have hcard : (Fintype.card (BiddingSample N m) : ℝ) = (m : ℝ) ^ N := by simp [BiddingSample]
  have hmeas : ∀ ω : BiddingSample N m, (biddingMeasure N m).real {ω} = ((m : ℝ) ^ N)⁻¹ := by
    intro ω; dsimp [biddingMeasure, Measure.real]
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast, hcard, one_div]
  simp_rw [smul_eq_mul, hmeas, ← Finset.mul_sum]

private lemma integral_biddingMeasure_piFinset {N m : ℕ} [NeZero m]
    (S : Fin N → Finset (Fin m)) (P : BiddingSample N m → Prop) [DecidablePred P]
    (hP : ∀ ω : BiddingSample N m, P ω ↔ ∀ k : Fin N, ω k ∈ S k) :
    ∫ ω, (if P ω then (1 : ℝ) else 0) ∂(biddingMeasure N m) =
      ((m : ℝ) ^ N)⁻¹ * ∏ k : Fin N, ((S k).card : ℝ) := by
  rw [integral_biddingMeasure_eq_sum]
  congr 1
  have h_eq : ∑ ω : BiddingSample N m, (if P ω then (1 : ℝ) else 0) =
      ((Fintype.piFinset S).card : ℝ) := by
    have h_cast : ∑ ω : BiddingSample N m, (if P ω then (1 : ℝ) else 0) =
        ((Finset.univ.filter P).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp
    rw [h_cast]; congr 2; ext ω; simp [Fintype.mem_piFinset, hP ω]
  rw [h_eq, Fintype.card_piFinset, Nat.cast_prod]

private lemma card_filter_lt_fin {N : ℕ} (a : Fin N) :
    (Finset.univ.filter (fun k : Fin N ↦ k < a)).card = (a : ℕ) := by
  convert Fin.card_Iio a; ext k; simp

private lemma card_filter_Ioo_fin {N : ℕ} {a b : Fin N} (hab : a < b) :
    (Finset.univ.filter (fun k : Fin N ↦ a < k ∧ k < b)).card = (b : ℕ) - (a : ℕ) - 1 := by
  have h_disj : Disjoint (Finset.univ.filter (fun k : Fin N ↦ k ≤ a))
      (Finset.univ.filter (fun k : Fin N ↦ a < k ∧ k < b)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2.1
  have h_union : Finset.univ.filter (fun k : Fin N ↦ k ≤ a) ∪
      Finset.univ.filter (fun k : Fin N ↦ a < k ∧ k < b) =
      Finset.univ.filter (fun k : Fin N ↦ k < b) := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ lt_of_le_of_lt h1 hab) And.right,
      fun hkb ↦ (le_or_gt k a).imp id (fun hgt ↦ ⟨hgt, hkb⟩)⟩
  have h_le : (Finset.univ.filter (fun k : Fin N ↦ k ≤ a)).card = (a : ℕ) + 1 := by
    have h_ins : Finset.univ.filter (fun k : Fin N ↦ k ≤ a) =
        insert a (Finset.univ.filter (fun k : Fin N ↦ k < a)) := by
      ext k; simp [le_iff_lt_or_eq, or_comm]
    rw [h_ins, Finset.card_insert_of_notMem (by simp), card_filter_lt_fin]
  have h_card := Finset.card_union_of_disjoint h_disj
  rw [h_union, card_filter_lt_fin b, h_le] at h_card; omega

private lemma integral_firstClaimInd {N m : ℕ} (hm : 1 ≤ m) (i : Fin m) (a : Fin N) :
    ∫ ω, firstClaimInd i a ω ∂(biddingMeasure N m) =
      (1 / (m : ℝ)) * (1 - 1 / (m : ℝ)) ^ (a : ℕ) := by
  have : NeZero m := ⟨by omega⟩
  let S : Fin N → Finset (Fin m) := fun k ↦
    if k < a then Finset.univ.erase i else if k = a then {i} else Finset.univ
  have hP : ∀ ω : BiddingSample N m,
      (ω a = i ∧ ∀ b : Fin N, b < a → ω b ≠ i) ↔ ∀ k : Fin N, ω k ∈ S k := fun ω ↦
    ⟨fun ⟨ha, hlt⟩ k ↦ by
      dsimp [S]; split_ifs with h1 h2
      · exact Finset.mem_erase.mpr ⟨hlt k h1, Finset.mem_univ _⟩
      · exact Finset.mem_singleton.mpr (h2 ▸ ha)
      · exact Finset.mem_univ _,
     fun h ↦ ⟨by simpa [S] using h a, fun b hb ↦ by simpa [S, hb] using h b⟩⟩
  dsimp [firstClaimInd]
  rw [integral_biddingMeasure_piFinset S _ hP]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have h_inv_pow : ((m : ℝ) ^ N)⁻¹ = ∏ _k : Fin N, (m : ℝ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [h_inv_pow, ← Finset.prod_mul_distrib]
  have h_factor : ∀ k : Fin N, (m : ℝ)⁻¹ * ((S k).card : ℝ) =
      if k < a then 1 - 1 / (m : ℝ) else if k = a then 1 / (m : ℝ) else 1 := by
    intro k; dsimp [S]; split_ifs with h1 h2
    · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hm, Nat.cast_one]; field_simp
    · simp [one_div]
    · rw [Finset.card_univ, Fintype.card_fin, inv_mul_cancel₀ hm_ne]
  simp_rw [h_factor]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin N ↦ k < a)]
  have h_lt : ∏ x ∈ Finset.univ.filter (fun k : Fin N ↦ k < a),
      (if x < a then 1 - 1 / (m : ℝ) else if x = a then 1 / (m : ℝ) else 1) =
      (1 - 1 / (m : ℝ)) ^ (a : ℕ) := by
    trans ∏ _x ∈ Finset.univ.filter (fun k : Fin N ↦ k < a), (1 - 1 / (m : ℝ))
    · exact Finset.prod_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    · rw [Finset.prod_const, card_filter_lt_fin]
  have h_ge : ∏ x ∈ Finset.univ.filter (fun k : Fin N ↦ ¬k < a),
      (if x < a then 1 - 1 / (m : ℝ) else if x = a then 1 / (m : ℝ) else 1) =
      1 / (m : ℝ) := by
    rw [Finset.prod_eq_single a]
    · simp
    · intro k hk hka; simp [(Finset.mem_filter.mp hk).2, hka]
    · intro ha; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, lt_irrefl a⟩) ha
  rw [h_lt, h_ge, mul_comm]

private lemma firstClaimInd_mul_self {N m : ℕ} (i : Fin m) (a : Fin N) (ω : BiddingSample N m) :
    firstClaimInd i a ω * firstClaimInd i a ω = firstClaimInd i a ω := by
  dsimp [firstClaimInd]; split_ifs <;> ring

private lemma firstClaimInd_mul_eq_zero_of_ne_item {N m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (a : Fin N) (ω : BiddingSample N m) :
    firstClaimInd i a ω * firstClaimInd j a ω = 0 := by
  dsimp [firstClaimInd]; split_ifs with h1 h2
  · exact absurd (h1.1.symm.trans h2.1) hij
  all_goals ring

private lemma firstClaimInd_mul_eq_zero_of_ne_agent {N m : ℕ} (i : Fin m) {a b : Fin N}
    (hab : a ≠ b) (ω : BiddingSample N m) :
    firstClaimInd i a ω * firstClaimInd i b ω = 0 := by
  dsimp [firstClaimInd]; split_ifs with h1 h2
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact absurd h1.1 (h2.2 a hlt)
    · exact absurd h2.1 (h1.2 b hgt)
  all_goals ring

private lemma integral_firstClaimInd_mul_of_lt {N m : ℕ} (hm : 2 ≤ m) {i j : Fin m} (hij : i ≠ j)
    {a b : Fin N} (hab : a < b) :
    ∫ ω, (firstClaimInd i a ω * firstClaimInd j b ω) ∂(biddingMeasure N m) =
      (1 - 2 / (m : ℝ)) ^ (a : ℕ) * (1 / (m : ℝ)) *
        (1 - 1 / (m : ℝ)) ^ ((b : ℕ) - (a : ℕ) - 1) * (1 / (m : ℝ)) := by
  have : NeZero m := ⟨by omega⟩
  let S : Fin N → Finset (Fin m) := fun k ↦
    if k < a then (Finset.univ.erase i).erase j
    else if k = a then {i}
    else if k < b then Finset.univ.erase j
    else if k = b then {j}
    else Finset.univ
  let P : BiddingSample N m → Prop := fun ω ↦
    (ω a = i ∧ ∀ c < a, ω c ≠ i) ∧ (ω b = j ∧ ∀ c < b, ω c ≠ j)
  have h_ind : ∀ ω : BiddingSample N m,
      firstClaimInd i a ω * firstClaimInd j b ω = if P ω then 1 else 0 := by
    intro ω; dsimp [firstClaimInd, P]
    by_cases h1 : ω a = i ∧ ∀ c < a, ω c ≠ i
    · rw [ite_eq_left h1, one_mul]
      by_cases h2 : ω b = j ∧ ∀ c < b, ω c ≠ j
      · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2)]
    · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h ↦ h1 h.1)]
  simp_rw [h_ind]
  have hP : ∀ ω : BiddingSample N m, P ω ↔ ∀ k : Fin N, ω k ∈ S k := by
    intro ω; dsimp [P, S]
    constructor
    · rintro ⟨⟨ha, hlta⟩, ⟨hb, hltb⟩⟩ k
      split_ifs with h1 h2 h3 h4
      · exact Finset.mem_erase.mpr ⟨hltb k (lt_trans h1 hab),
          Finset.mem_erase.mpr ⟨hlta k h1, Finset.mem_univ _⟩⟩
      · exact Finset.mem_singleton.mpr (h2 ▸ ha)
      · exact Finset.mem_erase.mpr ⟨hltb k h3, Finset.mem_univ _⟩
      · exact Finset.mem_singleton.mpr (h4 ▸ hb)
      · exact Finset.mem_univ _
    · intro h
      have ha : ω a = i := by simpa using h a
      have hb : ω b = j := by simpa [not_lt.mpr hab.le, hab.ne'] using h b
      refine ⟨⟨ha, fun c hc ↦ ?_⟩, ⟨hb, fun c hc ↦ ?_⟩⟩
      · have hkc : ω c ∈ (Finset.univ.erase i).erase j := by simpa [hc] using h c
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hkc).2).1
      · rcases lt_trichotomy c a with hca | rfl | hac
        · have hkc : ω c ∈ (Finset.univ.erase i).erase j := by simpa [hca] using h c
          exact (Finset.mem_erase.mp hkc).1
        · exact ha ▸ hij
        · have hkc : ω c ∈ Finset.univ.erase j := by
            simpa [not_lt.mpr hac.le, hac.ne', hc] using h c
          exact (Finset.mem_erase.mp hkc).1
  rw [integral_biddingMeasure_piFinset S P hP]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have h_inv_pow : ((m : ℝ) ^ N)⁻¹ = ∏ _k : Fin N, (m : ℝ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [h_inv_pow, ← Finset.prod_mul_distrib]
  have h_card2 : ((Finset.univ.erase i).erase j).card = m - 2 := by
    have hj_mem : j ∈ (Finset.univ : Finset (Fin m)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]; omega
  have h_factor : ∀ k : Fin N, (m : ℝ)⁻¹ * ((S k).card : ℝ) =
      if k < a then 1 - 2 / (m : ℝ)
      else if k = a then 1 / (m : ℝ)
      else if k < b then 1 - 1 / (m : ℝ)
      else if k = b then 1 / (m : ℝ)
      else 1 := by
    intro k; dsimp [S]; split_ifs with h1 h2 h3 h4
    · rw [h_card2, Nat.cast_sub hm, Nat.cast_ofNat]; field_simp
    · simp [one_div]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; field_simp
    · simp [one_div]
    · rw [Finset.card_univ, Fintype.card_fin, inv_mul_cancel₀ hm_ne]
  simp_rw [h_factor]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin N ↦ k < a)]
  have h_lt_a : ∏ x ∈ Finset.univ.filter (fun k : Fin N ↦ k < a),
      (if x < a then 1 - 2 / (m : ℝ) else if x = a then 1 / (m : ℝ)
       else if x < b then 1 - 1 / (m : ℝ) else if x = b then 1 / (m : ℝ) else 1) =
      (1 - 2 / (m : ℝ)) ^ (a : ℕ) := by
    trans ∏ _x ∈ Finset.univ.filter (fun k : Fin N ↦ k < a), (1 - 2 / (m : ℝ))
    · exact Finset.prod_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    · rw [Finset.prod_const, card_filter_lt_fin]
  rw [h_lt_a]
  let S_ge_a := Finset.univ.filter (fun k : Fin N ↦ ¬k < a)
  have ha_mem : a ∈ S_ge_a := Finset.mem_filter.mpr ⟨Finset.mem_univ a, lt_irrefl a⟩
  rw [← Finset.mul_prod_erase S_ge_a _ ha_mem]
  have h_at_a : (if a < a then 1 - 2 / (m : ℝ) else if a = a then 1 / (m : ℝ)
      else if a < b then 1 - 1 / (m : ℝ) else if a = b then 1 / (m : ℝ) else 1) =
      1 / (m : ℝ) := by simp
  rw [h_at_a]
  have h_erase_a : S_ge_a.erase a = Finset.univ.filter (fun k : Fin N ↦ a < k) := by
    ext k
    simp only [S_ge_a, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    omega
  rw [h_erase_a, ← Finset.prod_filter_mul_prod_filter_not
    (Finset.univ.filter (fun k : Fin N ↦ a < k)) (fun k : Fin N ↦ k < b)]
  have h_mid_set : (Finset.univ.filter (fun k : Fin N ↦ a < k)).filter (fun k : Fin N ↦ k < b) =
      Finset.univ.filter (fun k : Fin N ↦ a < k ∧ k < b) := by ext k; simp
  rw [h_mid_set]
  have h_mid : ∏ x ∈ Finset.univ.filter (fun k : Fin N ↦ a < k ∧ k < b),
      (if x < a then 1 - 2 / (m : ℝ) else if x = a then 1 / (m : ℝ)
       else if x < b then 1 - 1 / (m : ℝ) else if x = b then 1 / (m : ℝ) else 1) =
      (1 - 1 / (m : ℝ)) ^ ((b : ℕ) - (a : ℕ) - 1) := by
    trans ∏ _x ∈ Finset.univ.filter (fun k : Fin N ↦ a < k ∧ k < b), (1 - 1 / (m : ℝ))
    · refine Finset.prod_congr rfl fun x hx ↦ ?_
      rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
      simp [not_lt.mpr h1.le, h1.ne', h2]
    · rw [Finset.prod_const, card_filter_Ioo_fin hab]
  rw [h_mid]
  have h_tail : ∏ x ∈ (Finset.univ.filter (fun k : Fin N ↦ a < k)).filter (fun k : Fin N ↦ ¬k < b),
      (if x < a then 1 - 2 / (m : ℝ) else if x = a then 1 / (m : ℝ)
       else if x < b then 1 - 1 / (m : ℝ) else if x = b then 1 / (m : ℝ) else 1) =
      1 / (m : ℝ) := by
    rw [Finset.prod_eq_single b]
    · simp [not_lt.mpr hab.le, hab.ne']
    · intro k hk hkb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [not_lt.mpr hk.1.le, hk.1.ne', hk.2, hkb]
    · intro hb_not; exact absurd (by simp [hab]) hb_not
  rw [h_tail]; ring

private lemma integral_firstClaimInd_mul_le {N m : ℕ} (hm : 2 ≤ m) {i j : Fin m} (hij : i ≠ j)
    {a b : Fin N} (hab : a ≠ b) :
    ∫ ω, (firstClaimInd i a ω * firstClaimInd j b ω) ∂(biddingMeasure N m) ≤
      (1 / (m : ℝ) ^ 2) * (1 - 1 / (m : ℝ)) ^ ((a : ℕ) + (b : ℕ) - 1) := by
  have h_aux : ∀ {i' j' : Fin m}, i' ≠ j' → ∀ {a' b' : Fin N}, a' < b' →
      ∫ ω, (firstClaimInd i' a' ω * firstClaimInd j' b' ω) ∂(biddingMeasure N m) ≤
        (1 / (m : ℝ) ^ 2) * (1 - 1 / (m : ℝ)) ^ ((a' : ℕ) + (b' : ℕ) - 1) := by
    intro i' j' hij' a' b' hab'
    rw [integral_firstClaimInd_mul_of_lt hm hij' hab']
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h1 : 0 ≤ 1 - 2 / (m : ℝ) := by rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast hm
    have h2 : 1 - 2 / (m : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ 2 := by
      have : (1 - 1 / (m : ℝ)) ^ 2 - (1 - 2 / (m : ℝ)) = (1 / (m : ℝ)) ^ 2 := by ring
      linarith [sq_nonneg (1 / (m : ℝ))]
    have h3 : 0 ≤ 1 - 1 / (m : ℝ) := by
      rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast (by omega : 1 ≤ m)
    have h_pow : (1 - 2 / (m : ℝ)) ^ (a' : ℕ) ≤ (1 - 1 / (m : ℝ)) ^ (2 * (a' : ℕ)) := by
      rw [pow_mul]; exact pow_le_pow_left₀ h1 h2 (a' : ℕ)
    have h_exp : 2 * (a' : ℕ) + ((b' : ℕ) - (a' : ℕ) - 1) = (a' : ℕ) + (b' : ℕ) - 1 := by
      have : (a' : ℕ) < (b' : ℕ) := hab'; omega
    calc
      (1 - 2 / (m : ℝ)) ^ (a' : ℕ) * (1 / (m : ℝ)) *
          (1 - 1 / (m : ℝ)) ^ ((b' : ℕ) - (a' : ℕ) - 1) * (1 / (m : ℝ))
        ≤ (1 - 1 / (m : ℝ)) ^ (2 * (a' : ℕ)) * (1 / (m : ℝ)) *
          (1 - 1 / (m : ℝ)) ^ ((b' : ℕ) - (a' : ℕ) - 1) * (1 / (m : ℝ)) := by gcongr
      _ = (1 / (m : ℝ) ^ 2) *
          ((1 - 1 / (m : ℝ)) ^ (2 * (a' : ℕ)) *
            (1 - 1 / (m : ℝ)) ^ ((b' : ℕ) - (a' : ℕ) - 1)) := by ring
      _ = (1 / (m : ℝ) ^ 2) * (1 - 1 / (m : ℝ)) ^ ((a' : ℕ) + (b' : ℕ) - 1) := by
        rw [← pow_add, h_exp]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact h_aux hij hlt
  · have h_comm : (fun ω ↦ firstClaimInd i a ω * firstClaimInd j b ω) =
        (fun ω ↦ firstClaimInd j b ω * firstClaimInd i a ω) := by ext ω; ring
    rw [h_comm, add_comm (a : ℕ) (b : ℕ)]
    exact h_aux hij.symm hgt

/-- The expected number of blue items in `B` first chosen by a member of `A` equals
`(|B| / m) * ∑ a ∈ A, (1 - 1 / m)^a`. -/
theorem integral_firstBlueCount {N m : ℕ} (hm : 1 ≤ m) (B : Finset (Fin m))
    (A : Finset (Fin N)) :
    ∫ ω, firstBlueCount B A ω ∂(biddingMeasure N m) =
      ((B.card : ℝ) / (m : ℝ)) * ∑ a ∈ A, (1 - 1 / (m : ℝ)) ^ (a : ℕ) := by
  have : NeZero m := ⟨by omega⟩
  simp_rw [firstBlueCount_eq_sum_firstClaimInd]
  rw [integral_finsetSum B (fun _ _ ↦ Integrable.of_finite)]
  have h_inner : ∀ i ∈ B,
      ∫ ω, (∑ a ∈ A, firstClaimInd i a ω) ∂(biddingMeasure N m) =
        (1 / (m : ℝ)) * ∑ a ∈ A, (1 - 1 / (m : ℝ)) ^ (a : ℕ) := by
    intro i _
    rw [integral_finsetSum A (fun _ _ ↦ Integrable.of_finite)]
    simp_rw [integral_firstClaimInd hm, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl h_inner, Finset.sum_const, nsmul_eq_mul]; ring

/-- For an initial segment of `k` agents (`k ≤ N`), the expected number of blue items in `B`
first chosen by one of these `k` agents equals `|B| * (1 - (1 - 1 / m)^k)`. -/
theorem integral_firstBlueCount_filter_lt {N m : ℕ} (hm : 1 ≤ m) (B : Finset (Fin m))
    {k : ℕ} (hk : k ≤ N) :
    ∫ ω, firstBlueCount B (Finset.univ.filter (fun a : Fin N ↦ (a : ℕ) < k)) ω
      ∂(biddingMeasure N m) = (B.card : ℝ) * (1 - (1 - 1 / (m : ℝ)) ^ k) := by
  rw [integral_firstBlueCount hm]
  have h_bij : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ (a : ℕ) < k),
      (1 - 1 / (m : ℝ)) ^ (a : ℕ) = ∑ j ∈ Finset.range k, (1 - 1 / (m : ℝ)) ^ j := by
    refine Finset.sum_bij (fun a _ ↦ (a : ℕ)) ?_ ?_ ?_ ?_
    · exact fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    · exact fun _ _ _ _ h ↦ Fin.ext h
    · exact fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
    · exact fun _ _ ↦ rfl
  rw [h_bij]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have h_ne : 1 - 1 / (m : ℝ) ≠ 1 := fun h ↦ one_div_ne_zero hm_ne (by linarith)
  rw [geom_sum_eq h_ne, show 1 - 1 / (m : ℝ) - 1 = -(1 / (m : ℝ)) by ring]
  field_simp; ring

/-- The variance of the number of blue items in `B` first chosen by a member of `A` is bounded
above by its expectation. -/
theorem variance_firstBlueCount_le_integral {N m : ℕ} (hm : 2 ≤ m) (B : Finset (Fin m))
    (A : Finset (Fin N)) :
    ProbabilityTheory.variance (firstBlueCount B A) (biddingMeasure N m) ≤
      ∫ ω, firstBlueCount B A ω ∂(biddingMeasure N m) := by
  have : NeZero m := ⟨by omega⟩
  rw [ProbabilityTheory.variance_eq_sub (MemLp.of_discrete)]
  suffices h_sq : ∫ ω, (firstBlueCount B A ω) ^ 2 ∂(biddingMeasure N m) ≤
      ∫ ω, firstBlueCount B A ω ∂(biddingMeasure N m) +
        (∫ ω, firstBlueCount B A ω ∂(biddingMeasure N m)) ^ 2 by
    change ∫ ω, (firstBlueCount B A ω) ^ 2 ∂(biddingMeasure N m) -
      (∫ ω, firstBlueCount B A ω ∂(biddingMeasure N m)) ^ 2 ≤ _
    linarith
  have h_expand : ∀ ω : BiddingSample N m,
      (firstBlueCount B A ω) ^ 2 =
        ∑ a ∈ A, ∑ i ∈ B, firstClaimInd i a ω +
          ∑ a ∈ A, ∑ b ∈ A.erase a, ∑ i ∈ B, ∑ j ∈ B.erase i,
            firstClaimInd i a ω * firstClaimInd j b ω := by
    intro ω
    rw [firstBlueCount_eq_sum_firstClaimInd, Finset.sum_comm, sq, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun a _ ↦
      Finset.mul_sum A (fun b ↦ ∑ i ∈ B, firstClaimInd i b ω)
        (∑ i ∈ B, firstClaimInd i a ω)).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.add_sum_erase A _ ha]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase B _ hi, firstClaimInd_mul_self]
      suffices ∑ j ∈ B.erase i, firstClaimInd i a ω * firstClaimInd j a ω = 0 by
        rw [this, add_zero]
      exact Finset.sum_eq_zero fun j hj ↦
        firstClaimInd_mul_eq_zero_of_ne_item (Finset.ne_of_mem_erase hj).symm a ω
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase B _ hi,
        firstClaimInd_mul_eq_zero_of_ne_agent i (Finset.ne_of_mem_erase hb).symm ω, zero_add]
  simp_rw [h_expand]
  rw [integral_add (Integrable.of_finite) (Integrable.of_finite)]
  have h_first : ∫ ω, (∑ a ∈ A, ∑ i ∈ B, firstClaimInd i a ω) ∂(biddingMeasure N m) =
      ∫ ω, firstBlueCount B A ω ∂(biddingMeasure N m) := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    rw [firstBlueCount_eq_sum_firstClaimInd, Finset.sum_comm]
  rw [h_first, add_le_add_iff_left, integral_finsetSum A (fun _ _ ↦ Integrable.of_finite)]
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let r : ℝ := 1 - 1 / (m : ℝ)
  have hr_nonneg : 0 ≤ r := by dsimp [r]; rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast hm1
  have h_inner_bound : ∀ a ∈ A, ∀ b ∈ A.erase a,
      ∫ ω, (∑ i ∈ B, ∑ j ∈ B.erase i, firstClaimInd i a ω * firstClaimInd j b ω)
        ∂(biddingMeasure N m) ≤
        ((B.card : ℝ) / (m : ℝ)) ^ 2 * (r ^ (a : ℕ) * r ^ (b : ℕ)) := by
    intro a ha b hb
    rw [integral_finsetSum B (fun _ _ ↦ Integrable.of_finite)]
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    have h_sum_le : ∑ i ∈ B, ∫ ω, (∑ j ∈ B.erase i, firstClaimInd i a ω * firstClaimInd j b ω)
        ∂(biddingMeasure N m) ≤
        ∑ i ∈ B, ∑ _j ∈ B.erase i, (1 / (m : ℝ) ^ 2) * r ^ ((a : ℕ) + (b : ℕ) - 1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [integral_finsetSum (B.erase i) (fun _ _ ↦ Integrable.of_finite)]
      exact Finset.sum_le_sum fun j hj ↦
        integral_firstClaimInd_mul_le hm (Finset.ne_of_mem_erase hj).symm hab
    refine h_sum_le.trans ?_
    rcases B.eq_empty_or_nonempty with rfl | hB_ne
    · simp
    · have hB1 : 1 ≤ B.card := Finset.card_pos.mpr hB_ne
      have hB_le_m : B.card ≤ m := by simpa using Finset.card_le_univ B
      have h_const : ∑ i ∈ B, ∑ _j ∈ B.erase i,
          (1 / (m : ℝ) ^ 2) * r ^ ((a : ℕ) + (b : ℕ) - 1) =
          (((B.card : ℝ) * ((B.card : ℝ) - 1)) / (m : ℝ) ^ 2) *
            r ^ ((a : ℕ) + (b : ℕ) - 1) := by
        trans ∑ i ∈ B, ((B.card : ℝ) - 1) * ((1 / (m : ℝ) ^ 2) * r ^ ((a : ℕ) + (b : ℕ) - 1))
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul,
            Nat.cast_sub hB1, Nat.cast_one]
        · rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [h_const]
      have h_ell : ((B.card : ℝ) * ((B.card : ℝ) - 1)) / (m : ℝ) ^ 2 ≤
          ((B.card : ℝ) / (m : ℝ)) ^ 2 * r := by
        dsimp [r]
        have hBm : (B.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hB_le_m
        have hB0 : (0 : ℝ) ≤ (B.card : ℝ) := by positivity
        have h_diff : ((B.card : ℝ) / (m : ℝ)) ^ 2 * (1 - 1 / (m : ℝ)) -
            ((B.card : ℝ) * ((B.card : ℝ) - 1)) / (m : ℝ) ^ 2 =
            ((B.card : ℝ) * ((m : ℝ) - (B.card : ℝ))) / (m : ℝ) ^ 3 := by field_simp; ring
        linarith [div_nonneg (mul_nonneg hB0 (sub_nonneg.mpr hBm)) (pow_nonneg hm_pos.le 3)]
      have h_ab_pos : 1 ≤ (a : ℕ) + (b : ℕ) := by
        have : (a : ℕ) ≠ (b : ℕ) := Fin.val_ne_of_ne hab; omega
      have h_r_pow : r * r ^ ((a : ℕ) + (b : ℕ) - 1) = r ^ (a : ℕ) * r ^ (b : ℕ) := by
        rw [← pow_succ', Nat.sub_add_cancel h_ab_pos, pow_add]
      calc
        (((B.card : ℝ) * ((B.card : ℝ) - 1)) / (m : ℝ) ^ 2) * r ^ ((a : ℕ) + (b : ℕ) - 1)
          ≤ (((B.card : ℝ) / (m : ℝ)) ^ 2 * r) * r ^ ((a : ℕ) + (b : ℕ) - 1) := by gcongr
        _ = ((B.card : ℝ) / (m : ℝ)) ^ 2 * (r * r ^ ((a : ℕ) + (b : ℕ) - 1)) := by ring
        _ = ((B.card : ℝ) / (m : ℝ)) ^ 2 * (r ^ (a : ℕ) * r ^ (b : ℕ)) := by rw [h_r_pow]
  calc
    ∑ a ∈ A, ∫ ω, (∑ b ∈ A.erase a, ∑ i ∈ B, ∑ j ∈ B.erase i,
        firstClaimInd i a ω * firstClaimInd j b ω) ∂(biddingMeasure N m)
      ≤ ∑ a ∈ A, ∑ b ∈ A.erase a, ((B.card : ℝ) / (m : ℝ)) ^ 2 * (r ^ (a : ℕ) * r ^ (b : ℕ)) := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      rw [integral_finsetSum (A.erase a) (fun _ _ ↦ Integrable.of_finite)]
      exact Finset.sum_le_sum fun b hb ↦ h_inner_bound a ha b hb
    _ ≤ ∑ a ∈ A, ∑ b ∈ A, ((B.card : ℝ) / (m : ℝ)) ^ 2 * (r ^ (a : ℕ) * r ^ (b : ℕ)) :=
      Finset.sum_le_sum fun a _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a A) fun _ _ _ ↦ by positivity
    _ = (∫ ω, firstBlueCount B A ω ∂(biddingMeasure N m)) ^ 2 := by
      rw [integral_firstBlueCount hm1, mul_pow]
      simp_rw [← Finset.mul_sum]; congr 1; rw [sq, Finset.sum_mul]

/-- Extension of `variance_firstBlueCount_le_integral` to `1 ≤ m` (when `m = 1`, the sample space
is a `Subsingleton` so the variance is `0`). -/
theorem variance_firstBlueCount_le_integral_of_pos {N m : ℕ} (hm : 1 ≤ m) (B : Finset (Fin m))
    (A : Finset (Fin N)) :
    ProbabilityTheory.variance (firstBlueCount B A) (biddingMeasure N m) ≤
      ∫ ω, firstBlueCount B A ω ∂(biddingMeasure N m) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have : Subsingleton (BiddingSample N 1) := inferInstanceAs (Subsingleton (Fin N → Fin 1))
    have : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
    have hconst : firstBlueCount B A = fun _ ↦ firstBlueCount B A (fun _ ↦ 0) := by
      ext ω; congr 1; exact Subsingleton.elim ω _
    rw [hconst, ProbabilityTheory.variance_eq_sub (MemLp.of_discrete)]
    simp only [Pi.pow_apply, integral_const, probReal_univ, one_smul, sub_self]
    dsimp [firstBlueCount]; exact Nat.cast_nonneg _
  · exact variance_firstBlueCount_le_integral hm2 B A

/-- Combined expectation and variance bound for the number of blue items in `B` first chosen by a
member of `A`. -/
theorem lem_Aprime {N m : ℕ} (hm : 2 ≤ m) (B : Finset (Fin m)) (A : Finset (Fin N)) :
    ProbabilityTheory.variance (firstBlueCount B A) (biddingMeasure N m) ≤
      ∫ ω, firstBlueCount B A ω ∂(biddingMeasure N m) ∧
    ∫ ω, firstBlueCount B A ω ∂(biddingMeasure N m) =
      ((B.card : ℝ) / (m : ℝ)) * ∑ a ∈ A, (1 - 1 / (m : ℝ)) ^ (a : ℕ) :=
  ⟨variance_firstBlueCount_le_integral hm B A, integral_firstBlueCount (by omega) B A⟩

/-- Combined expectation and variance bound for `firstBlueCount` valid for all `1 ≤ m`. -/
theorem lem_Aprime_of_pos {N m : ℕ} (hm : 1 ≤ m) (B : Finset (Fin m)) (A : Finset (Fin N)) :
    ProbabilityTheory.variance (firstBlueCount B A) (biddingMeasure N m) ≤
      ∫ ω, firstBlueCount B A ω ∂(biddingMeasure N m) ∧
    ∫ ω, firstBlueCount B A ω ∂(biddingMeasure N m) =
      ((B.card : ℝ) / (m : ℝ)) * ∑ a ∈ A, (1 - 1 / (m : ℝ)) ^ (a : ℕ) :=
  ⟨variance_firstBlueCount_le_integral_of_pos hm B A, integral_firstBlueCount hm B A⟩

/-- The expected number of items first chosen by a member of `A` equals
`∑ a ∈ A, (1 - 1 / m)^a`. -/
theorem integral_firstChoiceCount {N m : ℕ} (hm : 1 ≤ m) (A : Finset (Fin N)) :
    ∫ ω, firstChoiceCount m A ω ∂(biddingMeasure N m) =
      ∑ a ∈ A, (1 - 1 / (m : ℝ)) ^ (a : ℕ) := by
  dsimp [firstChoiceCount]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  rw [integral_firstBlueCount hm, Finset.card_univ, Fintype.card_fin, div_self hm_ne, one_mul]

/-- The variance of the number of items first chosen by a member of `A` is bounded above by its
expectation. -/
theorem variance_firstChoiceCount_le_integral {N m : ℕ} (hm : 2 ≤ m) (A : Finset (Fin N)) :
    ProbabilityTheory.variance (firstChoiceCount m A) (biddingMeasure N m) ≤
      ∫ ω, firstChoiceCount m A ω ∂(biddingMeasure N m) :=
  variance_firstBlueCount_le_integral hm Finset.univ A

/-- Combined expectation and variance bound for the number of items first chosen by a member of
`A`. -/
theorem lem_A {N m : ℕ} (hm : 2 ≤ m) (A : Finset (Fin N)) :
    ProbabilityTheory.variance (firstChoiceCount m A) (biddingMeasure N m) ≤
      ∫ ω, firstChoiceCount m A ω ∂(biddingMeasure N m) ∧
    ∫ ω, firstChoiceCount m A ω ∂(biddingMeasure N m) =
      ∑ a ∈ A, (1 - 1 / (m : ℝ)) ^ (a : ℕ) :=
  ⟨variance_firstChoiceCount_le_integral hm A, integral_firstChoiceCount (by omega) A⟩

/-- Combined expectation and variance bound for `firstChoiceCount` valid for all `1 ≤ m`. -/
theorem lem_A_of_pos {N m : ℕ} (hm : 1 ≤ m) (A : Finset (Fin N)) :
    ProbabilityTheory.variance (firstChoiceCount m A) (biddingMeasure N m) ≤
      ∫ ω, firstChoiceCount m A ω ∂(biddingMeasure N m) ∧
    ∫ ω, firstChoiceCount m A ω ∂(biddingMeasure N m) =
      ∑ a ∈ A, (1 - 1 / (m : ℝ)) ^ (a : ℕ) :=
  ⟨variance_firstBlueCount_le_integral_of_pos hm Finset.univ A, integral_firstChoiceCount hm A⟩

/-! ### Infinite-sequence extensions of Lemmas 2.1 and 2.2 (`lem:A`, `lem:Aprime`) -/

/-- Infinite-sequence sample space of agents `0, 1, 2, ...` independently choosing among `m`
items. -/
abbrev BiddingSeq (m : ℕ) : Type := ℕ → Fin m

/-- Infinite product uniform probability measure on `BiddingSeq m`. -/
noncomputable def biddingSeqMeasure (m : ℕ) : Measure (BiddingSeq m) :=
  Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin m)))

instance instIsProbabilityMeasureBiddingSeqMeasure (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (biddingSeqMeasure m) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  have : ∀ _ : ℕ, IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) :=
    fun _ ↦ inferInstance
  dsimp [biddingSeqMeasure]; infer_instance

/-- Agent `a : ℕ` chooses a blue item `ω a ∈ B` that no earlier agent `b < a` has chosen. -/
def isFirstBlueChoiceSeq {m : ℕ} (B : Finset (Fin m)) (ω : BiddingSeq m) (a : ℕ) : Prop :=
  ω a ∈ B ∧ ∀ b : ℕ, b < a → ω b ≠ ω a

/-- Set of agents in `A : Set ℕ` who choose a blue item in `B` that no earlier agent has chosen. -/
def firstBlueAgentsSeq {m : ℕ} (B : Finset (Fin m)) (A : Set ℕ) (ω : BiddingSeq m) : Set ℕ :=
  {a ∈ A | isFirstBlueChoiceSeq B ω a}

/-- Finset of blue items in `B` first chosen by some agent in `A : Set ℕ`. -/
noncomputable def firstBlueItemsSeq {m : ℕ} (B : Finset (Fin m)) (A : Set ℕ)
    (ω : BiddingSeq m) : Finset (Fin m) := by
  classical
  exact B.filter (fun i ↦ ∃ a ∈ A, ω a = i ∧ ∀ b : ℕ, b < a → ω b ≠ i)

private lemma mem_firstBlueItemsSeq {m : ℕ} {B : Finset (Fin m)} {A : Set ℕ}
    {ω : BiddingSeq m} {i : Fin m} :
    i ∈ firstBlueItemsSeq B A ω ↔ i ∈ B ∧ ∃ a ∈ A, ω a = i ∧ ∀ b : ℕ, b < a → ω b ≠ i := by
  classical
  simp [firstBlueItemsSeq]

/-- The set of agents in `A` who first claim a blue item in `B` is finite and has the same
cardinality as the finset `firstBlueItemsSeq B A ω` of blue items first claimed by `A`. -/
theorem ncard_firstBlueAgentsSeq_eq_card_firstBlueItemsSeq {m : ℕ} (B : Finset (Fin m))
    (A : Set ℕ) (ω : BiddingSeq m) :
    (firstBlueAgentsSeq B A ω).Finite ∧
      (firstBlueAgentsSeq B A ω).ncard = (firstBlueItemsSeq B A ω).card := by
  have h_im : ω '' firstBlueAgentsSeq B A ω = (firstBlueItemsSeq B A ω : Set (Fin m)) := by
    ext i
    simp only [Set.mem_image, firstBlueAgentsSeq, Set.mem_ofPred_eq, isFirstBlueChoiceSeq,
      Finset.mem_coe, mem_firstBlueItemsSeq]
    constructor
    · rintro ⟨a, ⟨haA, haB, hlt⟩, rfl⟩
      exact ⟨haB, a, haA, rfl, hlt⟩
    · rintro ⟨hiB, a, haA, rfl, hlt⟩
      exact ⟨a, ⟨haA, hiB, hlt⟩, rfl⟩
  have h_inj : Set.InjOn ω (firstBlueAgentsSeq B A ω) := by
    intro a₁ ha₁ a₂ ha₂ h_eq
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact absurd h_eq (ha₂.2.2 a₁ hlt)
    · rfl
    · exact absurd h_eq.symm (ha₁.2.2 a₂ hgt)
  refine ⟨Set.Finite.of_finite_image (h_im ▸ (firstBlueItemsSeq B A ω).finite_toSet) h_inj, ?_⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun a _ ↦ ω a) ?_ ?_ ?_
  · intro a ha
    have : ω a ∈ ω '' firstBlueAgentsSeq B A ω := ⟨a, ha, rfl⟩
    rwa [h_im] at this
  · exact fun a b ha hb h_eq ↦ h_inj ha hb h_eq
  · intro i hi
    rw [← h_im] at hi
    rcases hi with ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩

/-- Number of blue items in `B` first chosen by an agent in `A : Set ℕ` along an infinite bidding
sequence `ω : ℕ → Fin m`. -/
noncomputable def firstBlueCountSeq {m : ℕ} (B : Finset (Fin m)) (A : Set ℕ)
    (ω : BiddingSeq m) : ℝ :=
  ((firstBlueItemsSeq B A ω).card : ℝ)

/-- Number of items first chosen by an agent in `A : Set ℕ` along an infinite bidding sequence. -/
noncomputable def firstChoiceCountSeq (m : ℕ) (A : Set ℕ) (ω : BiddingSeq m) : ℝ :=
  firstBlueCountSeq Finset.univ A ω

private lemma measurableSet_firstBlueItem {m : ℕ} (A : Set ℕ) (i : Fin m) :
    MeasurableSet {ω : BiddingSeq m | ∃ a ∈ A, ω a = i ∧ ∀ b : ℕ, b < a → ω b ≠ i} := by
  have h_eq : {ω : BiddingSeq m | ∃ a ∈ A, ω a = i ∧ ∀ b : ℕ, b < a → ω b ≠ i} =
      ⋃ a ∈ A, ((fun ω : BiddingSeq m ↦ ω a) ⁻¹' {i}) ∩
        ⋂ b ∈ Finset.range a, ((fun ω : BiddingSeq m ↦ ω b) ⁻¹' {i})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_range, exists_prop]
  rw [h_eq]
  refine MeasurableSet.biUnion (Set.to_countable A) fun a _ ↦ ?_
  refine ((measurable_pi_apply a) (measurableSet_singleton i)).inter ?_
  exact Finset.measurableSet_biInter _ fun b _ ↦
    ((measurable_pi_apply b) (measurableSet_singleton i)).compl

private lemma measurable_firstBlueCountSeq {m : ℕ} (B : Finset (Fin m)) (A : Set ℕ) :
    Measurable (firstBlueCountSeq B A) := by
  classical
  have h_eq : firstBlueCountSeq B A = fun ω ↦
      ∑ i ∈ B, if (∃ a ∈ A, ω a = i ∧ ∀ b : ℕ, b < a → ω b ≠ i) then (1 : ℝ) else 0 := by
    ext ω
    simp only [firstBlueCountSeq, firstBlueItemsSeq, Finset.card_filter, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [h_eq]
  refine Finset.measurable_sum B fun i _ ↦ ?_
  exact Measurable.ite (measurableSet_firstBlueItem A i) measurable_const measurable_const

private lemma firstBlueCountSeq_nonneg {m : ℕ} (B : Finset (Fin m)) (A : Set ℕ)
    (ω : BiddingSeq m) : 0 ≤ firstBlueCountSeq B A ω :=
  Nat.cast_nonneg _

private lemma firstBlueCountSeq_le_card {m : ℕ} (B : Finset (Fin m)) (A : Set ℕ)
    (ω : BiddingSeq m) : firstBlueCountSeq B A ω ≤ (B.card : ℝ) := by
  classical
  dsimp [firstBlueCountSeq, firstBlueItemsSeq]
  exact_mod_cast Finset.card_filter_le _ _

private lemma memLp_firstBlueCountSeq {m : ℕ} [NeZero m] (B : Finset (Fin m)) (A : Set ℕ) :
    MemLp (firstBlueCountSeq B A) 2 (biddingSeqMeasure m) := by
  refine MemLp.of_bound (measurable_firstBlueCountSeq B A).aestronglyMeasurable
    (B.card : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (firstBlueCountSeq_nonneg B A ω)]
  exact firstBlueCountSeq_le_card B A ω

private def prefixProj (N m : ℕ) (ω : BiddingSeq m) : BiddingSample N m :=
  fun k ↦ ω (k : ℕ)

private lemma measurable_prefixProj (N m : ℕ) : Measurable (prefixProj N m) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k : ℕ)

private lemma map_prefixProj_biddingSeqMeasure (N m : ℕ) [NeZero m] :
    (biddingSeqMeasure m).map (prefixProj N m) = biddingMeasure N m := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  rw [Measure.ext_iff_singleton]
  intro x
  rw [Measure.map_apply (measurable_prefixProj N m) (measurableSet_singleton x)]
  have h_pre : prefixProj N m ⁻¹' {x} =
      (Finset.range N : Set ℕ).pi
        (fun j ↦ if h : j < N then ({x ⟨j, h⟩} : Set (Fin m)) else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro h j hj
      have h' := congr_fun h ⟨j, hj⟩
      simpa [prefixProj, hj] using h'
    · intro h
      funext k
      have h' := h k.1 k.2
      simpa [prefixProj, k.2] using h'
  have h_pi := Measure.infinitePi_pi
    (fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin m)))
    (s := Finset.range N)
    (t := fun j ↦ if h : j < N then ({x ⟨j, h⟩} : Set (Fin m)) else Set.univ)
    (fun j _ ↦ by split_ifs <;> exact MeasurableSet.of_discrete)
  dsimp [biddingSeqMeasure]
  rw [h_pre, h_pi]
  have h_prod : (∏ j ∈ Finset.range N, ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))
      (if h : j < N then ({x ⟨j, h⟩} : Set (Fin m)) else Set.univ)) =
      ((m : ℝ≥0∞) ^ N)⁻¹ := by
    have h_factor : ∀ j ∈ Finset.range N,
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))
          (if h : j < N then ({x ⟨j, h⟩} : Set (Fin m)) else Set.univ) =
          (m : ℝ≥0∞)⁻¹ := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      rw [dite_eq_left hjN, ProbabilityTheory.uniformOn_univ]
      simp
    rw [Finset.prod_congr rfl h_factor, Finset.prod_const, Finset.card_range, ENNReal.inv_pow]
  rw [h_prod]
  dsimp [biddingMeasure]
  rw [ProbabilityTheory.uniformOn_univ]
  simp [BiddingSample]

private noncomputable def truncAgentFinset (N : ℕ) (A : Set ℕ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun a : Fin N ↦ (a : ℕ) ∈ A)

private lemma mem_truncAgentFinset {N : ℕ} {A : Set ℕ} {a : Fin N} :
    a ∈ truncAgentFinset N A ↔ (a : ℕ) ∈ A := by
  classical
  simp [truncAgentFinset]

private lemma firstBlueItems_prefixProj_subset {m N : ℕ} (B : Finset (Fin m)) (A : Set ℕ)
    (ω : BiddingSeq m) :
    firstBlueItems B (truncAgentFinset N A) (prefixProj N m ω) ⊆ firstBlueItemsSeq B A ω := by
  intro i hi
  rcases Finset.mem_filter.mp hi with ⟨hiB, a, ha, h_eq, hlt⟩
  have haA : (a : ℕ) ∈ A := mem_truncAgentFinset.mp ha
  refine mem_firstBlueItemsSeq.mpr ⟨hiB, (a : ℕ), haA, h_eq, fun b hb ↦ ?_⟩
  exact hlt ⟨b, lt_trans hb a.isLt⟩ hb

private lemma tendsto_firstBlueCount_trunc {m : ℕ} (B : Finset (Fin m)) (A : Set ℕ)
    (ω : BiddingSeq m) :
    Tendsto (fun N ↦ firstBlueCount B (truncAgentFinset N A) (prefixProj N m ω)) atTop
      (nhds (firstBlueCountSeq B A ω)) := by
  have h_exists : ∃ N₀ : ℕ, ∀ i ∈ firstBlueItemsSeq B A ω,
      ∃ a ∈ A, a < N₀ ∧ ω a = i ∧ ∀ b < a, ω b ≠ i := by
    have h_each : ∀ i : Fin m, i ∈ firstBlueItemsSeq B A ω →
        ∃ a ∈ A, ω a = i ∧ ∀ b < a, ω b ≠ i := fun i hi ↦
      (mem_firstBlueItemsSeq.mp hi).2
    choose a_fn ha_spec using h_each
    refine ⟨(firstBlueItemsSeq B A ω).attach.sup (fun i ↦ a_fn i.1 i.2 + 1), fun i hi ↦ ?_⟩
    have hlt_sup : a_fn i hi + 1 ≤
        (firstBlueItemsSeq B A ω).attach.sup (fun j ↦ a_fn j.1 j.2 + 1) :=
      Finset.le_sup (f := fun j : {x // x ∈ firstBlueItemsSeq B A ω} ↦ a_fn j.1 j.2 + 1)
        (Finset.mem_attach _ ⟨i, hi⟩)
    obtain ⟨hA, h_eq, h_first⟩ := ha_spec i hi
    exact ⟨a_fn i hi, hA, by omega, h_eq, h_first⟩
  obtain ⟨N₀, hN₀⟩ := h_exists
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have h_items :
      firstBlueItems B (truncAgentFinset N A) (prefixProj N m ω) = firstBlueItemsSeq B A ω := by
    refine Finset.Subset.antisymm (firstBlueItems_prefixProj_subset B A ω) ?_
    intro i hi
    obtain ⟨a, haA, ha_lt, h_eq, h_first⟩ := hN₀ i hi
    have hiB : i ∈ B := (mem_firstBlueItemsSeq.mp hi).1
    refine Finset.mem_filter.mpr ⟨hiB, ⟨a, lt_of_lt_of_le ha_lt hN⟩, ?_, h_eq, ?_⟩
    · exact mem_truncAgentFinset.mpr haA
    · intro b hb; exact h_first b.1 hb
  dsimp [firstBlueCount, firstBlueCountSeq]
  rw [← card_firstBlueItems_eq_card_firstBlueAgents, h_items]

/-- For `m ≥ 2` items, the geometric series `∑_{a ∈ A} (1 - 1 / m)^a` converges for every subset
`A : Set ℕ`. -/
theorem summable_firstClaim_geom {m : ℕ} (hm : 2 ≤ m) (A : Set ℕ) :
    Summable (fun a : A ↦ (1 - 1 / (m : ℝ)) ^ (a : ℕ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h_nonneg : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast (by omega : 1 ≤ m)
  have h_lt : 1 - 1 / (m : ℝ) < 1 := by
    rw [sub_lt_self_iff]; exact div_pos zero_lt_one hm_pos
  exact (summable_geometric_of_lt_one h_nonneg h_lt).subtype (fun a ↦ a ∈ A)

private lemma tendsto_sum_trunc_geom {m : ℕ} (hm : 2 ≤ m) (A : Set ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ a ∈ truncAgentFinset N A, (1 - 1 / (m : ℝ)) ^ (a : ℕ))
      atTop (nhds (∑' a : A, (1 - 1 / (m : ℝ)) ^ (a : ℕ))) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h_nonneg : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast (by omega : 1 ≤ m)
  have h_lt : 1 - 1 / (m : ℝ) < 1 := by
    rw [sub_lt_self_iff]; exact div_pos zero_lt_one hm_pos
  have h_summ : Summable (A.indicator (fun k : ℕ ↦ (1 - 1 / (m : ℝ)) ^ k)) :=
    (summable_geometric_of_lt_one h_nonneg h_lt).indicator A
  have h_hasSum : HasSum (A.indicator (fun k : ℕ ↦ (1 - 1 / (m : ℝ)) ^ k))
      (∑' a : A, (1 - 1 / (m : ℝ)) ^ (a : ℕ)) := by
    rw [tsum_subtype A (fun k : ℕ ↦ (1 - 1 / (m : ℝ)) ^ k)]
    exact h_summ.hasSum
  refine h_hasSum.tendsto_sum_nat.congr fun N ↦ ?_
  have h_filter :
      ∑ a ∈ truncAgentFinset N A, (1 - 1 / (m : ℝ)) ^ (a : ℕ) =
        ∑ k ∈ Finset.range N, A.indicator (fun j : ℕ ↦ (1 - 1 / (m : ℝ)) ^ j) k := by
    rw [truncAgentFinset, Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun k ↦
      if k ∈ A then (1 - 1 / (m : ℝ)) ^ k else 0) N]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Set.indicator]
  exact h_filter.symm

private lemma norm_firstBlueCount_trunc_le {m : ℕ} (B : Finset (Fin m)) (A : Set ℕ)
    (N : ℕ) (ω : BiddingSeq m) :
    ‖firstBlueCount B (truncAgentFinset N A) (prefixProj N m ω)‖ ≤ (B.card : ℝ) := by
  have h0 : 0 ≤ firstBlueCount B (truncAgentFinset N A) (prefixProj N m ω) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg h0]
  dsimp [firstBlueCount]
  rw [← card_firstBlueItems_eq_card_firstBlueAgents]
  exact_mod_cast Finset.card_filter_le _ _

/-- Expected number of blue items in `B` first chosen by an agent in `A : Set ℕ` across an infinite
sequence of agents (`Lemma 2.2`, `lem:Aprime`). Agents are `0`-indexed (`a = 0` is Agent 1). -/
theorem integral_firstBlueCountSeq {m : ℕ} (hm : 2 ≤ m) (B : Finset (Fin m)) (A : Set ℕ) :
    ∫ ω, firstBlueCountSeq B A ω ∂(biddingSeqMeasure m) =
      ((B.card : ℝ) / (m : ℝ)) * ∑' a : A, (1 - 1 / (m : ℝ)) ^ (a : ℕ) := by
  have : NeZero m := ⟨by omega⟩
  let F : ℕ → BiddingSeq m → ℝ :=
    fun N ω ↦ firstBlueCount B (truncAgentFinset N A) (prefixProj N m ω)
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) (biddingSeqMeasure m) := fun N ↦
    ((Measurable.of_discrete (α := BiddingSample N m)
      (f := firstBlueCount B (truncAgentFinset N A))).comp
      (measurable_prefixProj N m)).aestronglyMeasurable
  have hF_bound : ∀ N, ∀ᵐ ω ∂(biddingSeqMeasure m), ‖F N ω‖ ≤ (B.card : ℝ) := fun N ↦
    Eventually.of_forall fun ω ↦ norm_firstBlueCount_trunc_le B A N ω
  have hF_lim : ∀ᵐ ω ∂(biddingSeqMeasure m),
      Tendsto (fun N ↦ F N ω) atTop (nhds (firstBlueCountSeq B A ω)) :=
    Eventually.of_forall fun ω ↦ tendsto_firstBlueCount_trunc B A ω
  have h_int_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ (B.card : ℝ))
    hF_meas (integrable_const _) hF_bound hF_lim
  have h_int_eq : ∀ N : ℕ, ∫ ω, F N ω ∂(biddingSeqMeasure m) =
      ((B.card : ℝ) / (m : ℝ)) * ∑ a ∈ truncAgentFinset N A, (1 - 1 / (m : ℝ)) ^ (a : ℕ) := by
    intro N
    have h_map : ∫ ω, F N ω ∂(biddingSeqMeasure m) =
        ∫ y, firstBlueCount B (truncAgentFinset N A) y ∂(biddingMeasure N m) := by
      rw [← map_prefixProj_biddingSeqMeasure N m,
        integral_map (measurable_prefixProj N m).aemeasurable
          (Measurable.of_discrete.aestronglyMeasurable)]
    rw [h_map, integral_firstBlueCount (by omega : 1 ≤ m)]
  have h_rhs_lim : Tendsto (fun N ↦ ∫ ω, F N ω ∂(biddingSeqMeasure m)) atTop
      (nhds (((B.card : ℝ) / (m : ℝ)) * ∑' a : A, (1 - 1 / (m : ℝ)) ^ (a : ℕ))) := by
    simp_rw [h_int_eq]
    exact tendsto_const_nhds.mul (tendsto_sum_trunc_geom hm A)
  exact tendsto_nhds_unique h_int_lim h_rhs_lim

/-- Variance-to-mean bound for `firstBlueCountSeq B A` across an infinite agent sequence
(`Lemma 2.2`, `lem:Aprime`). -/
theorem variance_firstBlueCountSeq_le_integral {m : ℕ} (hm : 2 ≤ m) (B : Finset (Fin m))
    (A : Set ℕ) :
    ProbabilityTheory.variance (firstBlueCountSeq B A) (biddingSeqMeasure m) ≤
      ∫ ω, firstBlueCountSeq B A ω ∂(biddingSeqMeasure m) := by
  have : NeZero m := ⟨by omega⟩
  let F : ℕ → BiddingSeq m → ℝ :=
    fun N ω ↦ firstBlueCount B (truncAgentFinset N A) (prefixProj N m ω)
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) (biddingSeqMeasure m) := fun N ↦
    ((Measurable.of_discrete (α := BiddingSample N m)
      (f := firstBlueCount B (truncAgentFinset N A))).comp
      (measurable_prefixProj N m)).aestronglyMeasurable
  have hF_bound : ∀ N, ∀ᵐ ω ∂(biddingSeqMeasure m), ‖F N ω‖ ≤ (B.card : ℝ) := fun N ↦
    Eventually.of_forall fun ω ↦ norm_firstBlueCount_trunc_le B A N ω
  have hF_lim : ∀ᵐ ω ∂(biddingSeqMeasure m),
      Tendsto (fun N ↦ F N ω) atTop (nhds (firstBlueCountSeq B A ω)) :=
    Eventually.of_forall fun ω ↦ tendsto_firstBlueCount_trunc B A ω
  have h_int_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ (B.card : ℝ))
    hF_meas (integrable_const _) hF_bound hF_lim
  have hF2_meas : ∀ N, AEStronglyMeasurable (fun ω ↦ (F N ω) ^ 2) (biddingSeqMeasure m) :=
    fun N ↦ ((hF_meas N).pow 2)
  have hF2_bound : ∀ N, ∀ᵐ ω ∂(biddingSeqMeasure m), ‖(F N ω) ^ 2‖ ≤ (B.card : ℝ) ^ 2 := by
    intro N
    filter_upwards [hF_bound N] with ω hω
    have h0 : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_sq, sq_le_sq]
    simpa [abs_of_nonneg h0] using hω
  have hF2_lim : ∀ᵐ ω ∂(biddingSeqMeasure m),
      Tendsto (fun N ↦ (F N ω) ^ 2) atTop (nhds ((firstBlueCountSeq B A ω) ^ 2)) := by
    filter_upwards [hF_lim] with ω hω
    exact hω.pow 2
  have h_sq_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ (B.card : ℝ) ^ 2)
    hF2_meas (integrable_const _) hF2_bound hF2_lim
  have h_var_lim : Tendsto (fun N ↦ ProbabilityTheory.variance (F N) (biddingSeqMeasure m))
      atTop
      (nhds (ProbabilityTheory.variance (firstBlueCountSeq B A) (biddingSeqMeasure m))) := by
    have hF_memLp : ∀ N, MemLp (F N) 2 (biddingSeqMeasure m) := fun N ↦
      MemLp.of_bound (hF_meas N) (B.card : ℝ) (hF_bound N)
    simp_rw [fun N ↦ ProbabilityTheory.variance_eq_sub (hF_memLp N),
      ProbabilityTheory.variance_eq_sub (memLp_firstBlueCountSeq B A)]
    exact h_sq_lim.sub (h_int_lim.pow 2)
  have h_le : ∀ N : ℕ, ProbabilityTheory.variance (F N) (biddingSeqMeasure m) ≤
      ∫ ω, F N ω ∂(biddingSeqMeasure m) := by
    intro N
    have h_var_map : ProbabilityTheory.variance (F N) (biddingSeqMeasure m) =
        ProbabilityTheory.variance (firstBlueCount B (truncAgentFinset N A))
          (biddingMeasure N m) := by
      rw [← map_prefixProj_biddingSeqMeasure N m,
        ProbabilityTheory.variance_map (Measurable.of_discrete.aemeasurable)
          (measurable_prefixProj N m).aemeasurable]
      rfl
    have h_int_map : ∫ ω, F N ω ∂(biddingSeqMeasure m) =
        ∫ y, firstBlueCount B (truncAgentFinset N A) y ∂(biddingMeasure N m) := by
      rw [← map_prefixProj_biddingSeqMeasure N m,
        integral_map (measurable_prefixProj N m).aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
    rw [h_var_map, h_int_map]
    exact variance_firstBlueCount_le_integral hm B (truncAgentFinset N A)
  exact le_of_tendsto_of_tendsto h_var_lim h_int_lim (Eventually.of_forall h_le)

/-- Lemma 2.2 (, full infinite-sequence statement): for `m ≥ 2` items, an
infinite sequence of agents choosing independently and uniformly, `B : Finset (Fin m)` of blue
items, and an arbitrary subset `A : Set ℕ` of agents,
`Var(C_A) ≤ E[C_A] = (|B| / m) * ∑' a : A, (1 - 1 / m)^a`. -/
theorem lem_Aprime_inf {m : ℕ} (hm : 2 ≤ m) (B : Finset (Fin m)) (A : Set ℕ) :
    ProbabilityTheory.variance (firstBlueCountSeq B A) (biddingSeqMeasure m) ≤
      ∫ ω, firstBlueCountSeq B A ω ∂(biddingSeqMeasure m) ∧
    ∫ ω, firstBlueCountSeq B A ω ∂(biddingSeqMeasure m) =
      ((B.card : ℝ) / (m : ℝ)) * ∑' a : A, (1 - 1 / (m : ℝ)) ^ (a : ℕ) :=
  ⟨variance_firstBlueCountSeq_le_integral hm B A, integral_firstBlueCountSeq hm B A⟩

/-- Expected number of items first chosen by an agent in `A : Set ℕ` across an infinite sequence
of agents (`Lemma 2.1`, `lem:A`). -/
theorem integral_firstChoiceCountSeq {m : ℕ} (hm : 2 ≤ m) (A : Set ℕ) :
    ∫ ω, firstChoiceCountSeq m A ω ∂(biddingSeqMeasure m) =
      ∑' a : A, (1 - 1 / (m : ℝ)) ^ (a : ℕ) := by
  dsimp [firstChoiceCountSeq]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  rw [integral_firstBlueCountSeq hm Finset.univ A, Finset.card_univ, Fintype.card_fin,
    div_self hm_ne, one_mul]

/-- Variance-to-mean bound for `firstChoiceCountSeq m A` across an infinite agent sequence
(`Lemma 2.1`, `lem:A`). -/
theorem variance_firstChoiceCountSeq_le_integral {m : ℕ} (hm : 2 ≤ m) (A : Set ℕ) :
    ProbabilityTheory.variance (firstChoiceCountSeq m A) (biddingSeqMeasure m) ≤
      ∫ ω, firstChoiceCountSeq m A ω ∂(biddingSeqMeasure m) :=
  variance_firstBlueCountSeq_le_integral hm Finset.univ A

/-- Lemma 2.1 (, full infinite-sequence statement): for `m ≥ 2` items, an
infinite sequence of agents choosing independently and uniformly, and an arbitrary subset
`A : Set ℕ` of agents, `Var(C_A) ≤ E[C_A] = ∑' a : A, (1 - 1 / m)^a`. -/
theorem lem_A_inf {m : ℕ} (hm : 2 ≤ m) (A : Set ℕ) :
    ProbabilityTheory.variance (firstChoiceCountSeq m A) (biddingSeqMeasure m) ≤
      ∫ ω, firstChoiceCountSeq m A ω ∂(biddingSeqMeasure m) ∧
    ∫ ω, firstChoiceCountSeq m A ω ∂(biddingSeqMeasure m) =
      ∑' a : A, (1 - 1 / (m : ℝ)) ^ (a : ℕ) :=
  ⟨variance_firstChoiceCountSeq_le_integral hm A, integral_firstChoiceCountSeq hm A⟩

end Papers.arxiv_2205_15418
