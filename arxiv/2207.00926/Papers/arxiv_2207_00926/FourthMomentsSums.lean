module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.Moments
public import Papers.arxiv_2207_00926.BivariateExpansions
public import Papers.arxiv_2207_00926.CumulantMoments
public import Papers.arxiv_2207_00926.TripleCumulants
public import Papers.arxiv_2207_00926.MultivariateCumulantsPointwise
public import Papers.arxiv_2207_00926.MultivariateCumulants
public import Papers.arxiv_2207_00926.CovarianceBounds
public import Papers.arxiv_2207_00926.FourthMomentsDegree

/-!
# Fourth-Moment Index Partition and Subset Upper Bound (`arXiv:2207.00926v1`)

This module partitions $S^4$ by index-set cardinality and combines `lem6_repaired_subset`,
`abs_cumul4_one_pair_le`, `lem5_subset`, `abs_covTest_general_le`, and degree bounds from
`FourthMomentsDegree` into the master fourth-moment upper bound `abs_fourth_moment_sum_le` for
Lemma 5 (`\label{lem-7}` of `Supp.tex:629-802`):

- `(C1)` all 4 indices distinct (`Distinct4`),
- `(C2)` 6 symmetric one-pair equalities (`Distinct3`),
- `(C3)`/`(C4)` `#{i, j, k, l} ≤ 2` bounded by `7 * (#S)^2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

/-! ### 4-Tuple Index Partition and Low-Cardinality Bounds -/

section FourthMomentPartition

private lemma card_three_triple {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card = 3 ↔ Distinct3 a b c := by
  rw [distinct3_def]
  constructor
  · intro hc
    have hlt : ({a, b, c} : Finset α).card ≤ 2 → False := fun hle => by omega
    refine ⟨fun h => hlt ?_, fun h => hlt ?_, fun h => hlt ?_⟩ <;> subst h
    · have : ({a, a, c} : Finset α) = {a, c} := by ext x; simp
      rw [this]; exact Finset.card_le_two
    · have : ({a, b, a} : Finset α) = {a, b} := by ext x; simp; tauto
      rw [this]; exact Finset.card_le_two
    · have : ({a, b, b} : Finset α) = {a, b} := by ext x; simp
      rw [this]; exact Finset.card_le_two
  · rintro ⟨hab, hac, hbc⟩
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hab, hac, hbc]

private lemma card_four_iff_distinct4 {α : Type*} [DecidableEq α] (i j k l : α) :
    ({i, j, k, l} : Finset α).card = 4 ↔ Distinct4 i j k l := by
  rw [distinct4_def]
  constructor
  · intro hc
    have hlt3 : ({i, j, k, l} : Finset α).card ≤ 3 → False := fun hle => by omega
    refine ⟨fun h => hlt3 ?_, fun h => hlt3 ?_, fun h => hlt3 ?_,
      fun h => hlt3 ?_, fun h => hlt3 ?_, fun h => hlt3 ?_⟩ <;> subst h <;> grind
  · rintro ⟨hij, hik, hil, hjk, hjl, hkl⟩
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp [hij, hik, hil, hjk, hjl, hkl]

private lemma card_three_iff_onePair {α : Type*} [DecidableEq α] (i j k l : α) :
    ({i, j, k, l} : Finset α).card = 3 ↔
      (i = j ∧ Distinct3 i k l) ∨ (i = k ∧ Distinct3 i j l) ∨
        (i = l ∧ Distinct3 i j k) ∨ (j = k ∧ Distinct3 i j l) ∨
        (j = l ∧ Distinct3 i j k) ∨ (k = l ∧ Distinct3 i j k) := by
  constructor
  · intro hc
    by_cases hij : i = j
    · have hs : ({i, j, k, l} : Finset α) = {i, k, l} := by
        subst hij; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact Or.inl ⟨hij, (card_three_triple i k l).mp (hs ▸ hc)⟩
    · by_cases hik : i = k
      · have hs : ({i, j, k, l} : Finset α) = {i, j, l} := by
          subst hik; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact Or.inr (Or.inl ⟨hik, (card_three_triple i j l).mp (hs ▸ hc)⟩)
      · by_cases hil : i = l
        · have hs : ({i, j, k, l} : Finset α) = {i, j, k} := by
            subst hil; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          exact Or.inr (Or.inr (Or.inl ⟨hil, (card_three_triple i j k).mp (hs ▸ hc)⟩))
        · by_cases hjk : j = k
          · have hs : ({i, j, k, l} : Finset α) = {i, j, l} := by
              subst hjk; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hjk, (card_three_triple i j l).mp (hs ▸ hc)⟩)))
          · by_cases hjl : j = l
            · have hs : ({i, j, k, l} : Finset α) = {i, j, k} := by
                subst hjl; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨hjl, (card_three_triple i j k).mp (hs ▸ hc)⟩))))
            · by_cases hkl : k = l
              · have hs : ({i, j, k, l} : Finset α) = {i, j, k} := by
                  subst hkl; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨hkl, (card_three_triple i j k).mp (hs ▸ hc)⟩))))
              · have hc4 : ({i, j, k, l} : Finset α).card = 4 :=
                  (card_four_iff_distinct4 i j k l).mpr
                    ⟨hij, hik, hil, hjk, hjl, hkl⟩
                omega
  · rintro (⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩)
    · rw [← (card_three_triple i k l).mpr hd]; congr 1; ext x; simp
    · rw [← (card_three_triple i j l).mpr hd]; congr 1; ext x; simp; tauto
    · rw [← (card_three_triple i j k).mpr hd]; congr 1; ext x; simp; tauto
    · rw [← (card_three_triple i j l).mpr hd]; congr 1; ext x; simp
    · rw [← (card_three_triple i j k).mpr hd]; congr 1; ext x; simp; tauto
    · rw [← (card_three_triple i j k).mpr hd]; congr 1; ext x; simp

private lemma card_le_two_cases {α : Type*} [DecidableEq α] (i j k l : α)
    (hc : ({i, j, k, l} : Finset α).card ≤ 2) :
    (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) ∨
      (i = j ∧ i = k) ∨ (i = j ∧ i = l) ∨ (i = k ∧ i = l) ∨ (j = k ∧ j = l) := by
  have hnot3 : ∀ a b c : α, a ∈ ({i, j, k, l} : Finset α) → b ∈ ({i, j, k, l} : Finset α) →
      c ∈ ({i, j, k, l} : Finset α) → a ≠ b → a ≠ c → b ≠ c → False :=
    fun a b c ha hb hc' h1 h2 h3 => by
    have hsub : ({a, b, c} : Finset α) ⊆ {i, j, k, l} := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard : ({a, b, c} : Finset α).card = 3 :=
      (card_three_triple a b c).mpr ⟨h1, h2, h3⟩
    have := Finset.card_le_card hsub
    omega
  by_cases hij : i = j
  · by_cases hik : i = k
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hij, hik⟩)))
    · by_cases hil : i = l
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hij, hil⟩))))
      · refine Or.inl ⟨hij, by_contra fun hkl => ?_⟩
        exact hnot3 i k l (by simp) (by simp) (by simp) hik hil hkl
  · by_cases hik : i = k
    · by_cases hjl : j = l
      · exact Or.inr (Or.inl ⟨hik, hjl⟩)
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hik, by_contra fun hil => ?_⟩)))))
        exact hnot3 i j l (by simp) (by simp) (by simp) hij hil hjl
    · have hjk : j = k := by_contra fun hjk =>
        hnot3 i j k (by simp) (by simp) (by simp) hij hik hjk
      by_cases hil : i = l
      · exact Or.inr (Or.inr (Or.inl ⟨hil, hjk⟩))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hjk, by_contra fun hjl => ?_⟩)))))
        exact hnot3 i j l (by simp) (by simp) (by simp) hij hil hjl

private lemma cumul4_symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} (t : ℝ) (i j k l i' j' k' l' : Fin p)
    (h : ∀ ω : Ω,
      (testInd t (Z ω) i - ∫ ω', testInd t (Z ω') i ∂P) *
        (testInd t (Z ω) j - ∫ ω', testInd t (Z ω') j ∂P) *
        (testInd t (Z ω) k - ∫ ω', testInd t (Z ω') k ∂P) *
        (testInd t (Z ω) l - ∫ ω', testInd t (Z ω') l ∂P) =
      (testInd t (Z ω) i' - ∫ ω', testInd t (Z ω') i' ∂P) *
        (testInd t (Z ω) j' - ∫ ω', testInd t (Z ω') j' ∂P) *
        (testInd t (Z ω) k' - ∫ ω', testInd t (Z ω') k' ∂P) *
        (testInd t (Z ω) l' - ∫ ω', testInd t (Z ω') l' ∂P)) :
    cumul4 P t Z i j k l = cumul4 P t Z i' j' k' l' := by
  simp only [cumul4_def]
  exact integral_congr_ae (ae_of_all _ h)

private lemma sum_ite_eq_cond {p : ℕ} (S : Finset (Fin p)) (a : Fin p) (ha : a ∈ S)
    (P : Prop) [Decidable P] (g : Fin p → ℝ) :
    (∑ b ∈ S, if a = b ∧ P then g b else 0) = if P then g a else 0 := by
  have h : (∑ b ∈ S, if a = b ∧ P then g b else 0) =
      ∑ b ∈ S, if b = a then (if P then g a else 0) else 0 :=
    Finset.sum_congr rfl fun b _ => by
      by_cases hba : b = a
      · subst hba; simp
      · simp [hba, Ne.symm hba]
  rw [h, Finset.sum_ite_eq']
  simp [ha]

private lemma sum3_distinct_swap12' {p : ℕ} (S : Finset (Fin p))
    (g : Fin p → Fin p → Fin p → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then g i j k else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then g j i k else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_
  have hd : Distinct3 i j k ↔ Distinct3 j i k := by simp only [distinct3_def]; tauto
  simp only [hd]

private lemma sum3_distinct_swap23' {p : ℕ} (S : Finset (Fin p))
    (g : Fin p → Fin p → Fin p → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then g i j k else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then g i k j else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have hd : Distinct3 i j k ↔ Distinct3 i k j := by simp only [distinct3_def]; tauto
  simp only [hd]

private lemma sum3_distinct_swap13' {p : ℕ} (S : Finset (Fin p))
    (g : Fin p → Fin p → Fin p → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then g i j k else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then g k j i else 0 := by
  rw [sum3_distinct_swap23' S g, sum3_distinct_swap12' S (fun a b c => g a c b),
    sum3_distinct_swap23' S (fun a b c => g b c a)]

private lemma sum4_cumul4_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p)) (t : ℝ) (S : Finset (Fin p)) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, cumul4 P t Z i j k l) =
      (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then cumul4 P t Z i j k l else 0) +
        6 * (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S,
          if Distinct3 i j k then cumul4 P t Z i j k k else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if ({i, j, k, l} : Finset (Fin p)).card ≤ 2 then cumul4 P t Z i j k l else 0) := by
  let f := cumul4 P t Z
  have hpart : ∀ i j k l : Fin p, f i j k l =
      (if Distinct4 i j k l then f i j k l else 0) +
        ((if i = j ∧ Distinct3 i k l then f i j k l else 0) +
          (if i = k ∧ Distinct3 i j l then f i j k l else 0) +
          (if i = l ∧ Distinct3 i j k then f i j k l else 0) +
          (if j = k ∧ Distinct3 i j l then f i j k l else 0) +
          (if j = l ∧ Distinct3 i j k then f i j k l else 0) +
          (if k = l ∧ Distinct3 i j k then f i j k l else 0)) +
        (if ({i, j, k, l} : Finset (Fin p)).card ≤ 2 then f i j k l else 0) := by
    intro i j k l
    by_cases h4 : Distinct4 i j k l
    · have hc4 : ({i, j, k, l} : Finset (Fin p)).card = 4 :=
        (card_four_iff_distinct4 i j k l).mpr h4
      have hne3 : ({i, j, k, l} : Finset (Fin p)).card ≠ 3 := by omega
      have hnot2 : ¬ ({i, j, k, l} : Finset (Fin p)).card ≤ 2 := by omega
      have hc3 := (card_three_iff_onePair i j k l).not.mp hne3
      simp only [not_or] at hc3
      rcases hc3 with ⟨c1, c2, c3, c4, c5, c6⟩
      simp [h4, hnot2, c1, c2, c3, c4, c5, c6]
    · by_cases h2 : ({i, j, k, l} : Finset (Fin p)).card ≤ 2
      · have hne3 : ({i, j, k, l} : Finset (Fin p)).card ≠ 3 := by omega
        have hc3 := (card_three_iff_onePair i j k l).not.mp hne3
        simp only [not_or] at hc3
        rcases hc3 with ⟨c1, c2, c3, c4, c5, c6⟩
        simp [h4, h2, c1, c2, c3, c4, c5, c6]
      · have hne4 : ({i, j, k, l} : Finset (Fin p)).card ≠ 4 :=
          (card_four_iff_distinct4 i j k l).not.mpr h4
        have h4le : ({i, j, k, l} : Finset (Fin p)).card ≤ 4 := by
          calc ({i, j, k, l} : Finset (Fin p)).card
              ≤ ({j, k, l} : Finset (Fin p)).card + 1 := Finset.card_insert_le i _
            _ ≤ ({k, l} : Finset (Fin p)).card + 1 + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le j _) 1
            _ ≤ 4 := by have := Finset.card_le_two (a := k) (b := l); omega
        have hc3 : ({i, j, k, l} : Finset (Fin p)).card = 3 := by omega
        rcases (card_three_iff_onePair i j k l).mp hc3 with
          ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ <;>
        · rw [distinct3_def] at hd
          simp [h4, hd.1, hd.2.1, hd.2.2, hd.1.symm, hd.2.1.symm, hd.2.2.symm, distinct3_def]
  have hsum3_congr : ∀ g : Fin p → Fin p → Fin p → ℝ,
      (∀ i j k, Distinct3 i j k → g i j k = f i j k k) →
      (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then g i j k else 0) =
        ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then f i j k k else 0 := fun g hg =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by split_ifs with hd <;> [exact hg i j k hd; rfl]
  have hs34 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if k = l ∧ Distinct3 i j k then f i j k l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then f i j k k else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k hk => sum_ite_eq_cond S k hk (Distinct3 i j k) (f i j k)
  have hs24 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if j = l ∧ Distinct3 i j k then f i j k l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then f i j k k else 0 := by
    have h1 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if j = l ∧ Distinct3 i j k then f i j k l else 0) =
        ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then f i j k j else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
        Finset.sum_congr rfl fun k _ => sum_ite_eq_cond S j hj (Distinct3 i j k) (f i j k)
    rw [h1, sum3_distinct_swap23']
    exact hsum3_congr (fun i j k => f i k j k) fun i j k _ =>
      cumul4_symm t i k j k i j k k (fun _ => by ring)
  have hs14 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = l ∧ Distinct3 i j k then f i j k l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then f i j k k else 0 := by
    have h1 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = l ∧ Distinct3 i j k then f i j k l else 0) =
        ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then f i j k i else 0 :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => sum_ite_eq_cond S i hi (Distinct3 i j k) (f i j k)
    rw [h1, sum3_distinct_swap13']
    exact hsum3_congr (fun i j k => f k j i k) fun i j k _ =>
      cumul4_symm t k j i k i j k k (fun _ => by ring)
  have hs23 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if j = k ∧ Distinct3 i j l then f i j k l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then f i j k k else 0 := by
    have h1 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if j = k ∧ Distinct3 i j l then f i j k l else 0) =
        ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, if Distinct3 i j l then f i j j l else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ =>
        sum_ite_eq_cond S j hj (Distinct3 i j l) (fun k => f i j k l)
    rw [h1, sum3_distinct_swap23']
    exact hsum3_congr (fun i j l => f i l l j) fun i j l _ =>
      cumul4_symm t i l l j i j l l (fun _ => by ring)
  have hs13 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = k ∧ Distinct3 i j l then f i j k l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then f i j k k else 0 := by
    have h1 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = k ∧ Distinct3 i j l then f i j k l else 0) =
        ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, if Distinct3 i j l then f i j i l else 0 := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ =>
        sum_ite_eq_cond S i hi (Distinct3 i j l) (fun k => f i j k l)
    rw [h1, sum3_distinct_swap13']
    exact hsum3_congr (fun i j l => f l j l i) fun i j l _ =>
      cumul4_symm t l j l i i j l l (fun _ => by ring)
  have hs12 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = j ∧ Distinct3 i k l then f i j k l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then f i j k k else 0 := by
    have h1 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = j ∧ Distinct3 i k l then f i j k l else 0) =
        ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct3 i k l then f i i k l else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ =>
        sum_ite_eq_cond S i hi (Distinct3 i k l) (fun j => f i j k l)
    rw [h1, sum3_distinct_swap13']
    exact hsum3_congr (fun i k l => f l l k i) fun i k l _ =>
      cumul4_symm t l l k i i k l l (fun _ => by ring)
  calc ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, f i j k l
      = ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          ((if Distinct4 i j k l then f i j k l else 0) +
            ((if i = j ∧ Distinct3 i k l then f i j k l else 0) +
              (if i = k ∧ Distinct3 i j l then f i j k l else 0) +
              (if i = l ∧ Distinct3 i j k then f i j k l else 0) +
              (if j = k ∧ Distinct3 i j l then f i j k l else 0) +
              (if j = l ∧ Distinct3 i j k then f i j k l else 0) +
              (if k = l ∧ Distinct3 i j k then f i j k l else 0)) +
            (if ({i, j, k, l} : Finset (Fin p)).card ≤ 2 then f i j k l else 0)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hpart i j k l
    _ = _ := by
          simp only [Finset.sum_add_distrib]
          rw [hs12, hs13, hs14, hs23, hs24, hs34]
          ring

private lemma sum2_diag_one {p : ℕ} (S : Finset (Fin p)) :
    (∑ i ∈ S, ∑ j ∈ S, if i = j then (1 : ℝ) else 0) = (#S : ℝ) := by
  have h1 : ∀ i ∈ S, (∑ j ∈ S, if i = j then (1 : ℝ) else 0) = 1 := fun i hi => by
    have h2 : (∑ j ∈ S, if i = j then (1 : ℝ) else 0) =
        ∑ j ∈ S, if j = i then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ => by simp only [eq_comm]
    rw [h2, Finset.sum_ite_eq']
    simp [hi]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum3_diag_one {p : ℕ} (S : Finset (Fin p)) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if i = j ∧ i = k then (1 : ℝ) else 0) = (#S : ℝ) := by
  have h1 : ∀ i ∈ S, (∑ j ∈ S, ∑ k ∈ S, if i = j ∧ i = k then (1 : ℝ) else 0) = 1 := fun i hi => by
    have h2 : ∀ j ∈ S, (∑ k ∈ S, if i = j ∧ i = k then (1 : ℝ) else 0) =
        if j = i then (1 : ℝ) else 0 := fun j _ => by
      by_cases hij : j = i
      · subst hij; simpa using sum_ite_eq_cond S j hi True (fun _ => (1 : ℝ))
      · simp [hij, Ne.symm hij]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
    simp [hi]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum4_card_le_two_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P)
    (t : ℝ) (S : Finset (Fin p)) :
    |(∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if ({i, j, k, l} : Finset (Fin p)).card ≤ 2 then cumul4 P t Z i j k l else 0)| ≤
      7 * (#S : ℝ) ^ 2 := by
  have h1 : ∀ i j k l : Fin p,
      (if ({i, j, k, l} : Finset (Fin p)).card ≤ 2 then |cumul4 P t Z i j k l| else 0) ≤
        (if i = j ∧ k = l then (1 : ℝ) else 0) + (if i = k ∧ j = l then 1 else 0) +
          (if i = l ∧ j = k then 1 else 0) + (if i = j ∧ i = k then 1 else 0) +
          (if i = j ∧ i = l then 1 else 0) + (if i = k ∧ i = l then 1 else 0) +
          (if j = k ∧ j = l then 1 else 0) := fun i j k l => by
    by_cases hc : ({i, j, k, l} : Finset (Fin p)).card ≤ 2
    · simp only [hc, ↓reduceIte]
      have hb : |cumul4 P t Z i j k l| ≤ 1 := abs_cumul4_le_one hZ t i j k l
      have hnn : ∀ P : Prop, ∀ [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 :=
        fun P _ => by split_ifs <;> norm_num
      have hsum_nn : (1 : ℝ) ≤ (if i = j ∧ k = l then (1 : ℝ) else 0) +
          (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) +
          (if i = j ∧ i = k then 1 else 0) + (if i = j ∧ i = l then 1 else 0) +
          (if i = k ∧ i = l then 1 else 0) + (if j = k ∧ j = l then 1 else 0) := by
        rcases card_le_two_cases i j k l hc with h | h | h | h | h | h | h
        · have heq : (if i = j ∧ k = l then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_of_eq_true _ _ (eq_true h)
          linarith only [heq, hnn (i = k ∧ j = l), hnn (i = l ∧ j = k),
            hnn (i = j ∧ i = k), hnn (i = j ∧ i = l), hnn (i = k ∧ i = l), hnn (j = k ∧ j = l)]
        · have heq : (if i = k ∧ j = l then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_of_eq_true _ _ (eq_true h)
          linarith only [heq, hnn (i = j ∧ k = l), hnn (i = l ∧ j = k),
            hnn (i = j ∧ i = k), hnn (i = j ∧ i = l), hnn (i = k ∧ i = l), hnn (j = k ∧ j = l)]
        · have heq : (if i = l ∧ j = k then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_of_eq_true _ _ (eq_true h)
          linarith only [heq, hnn (i = j ∧ k = l), hnn (i = k ∧ j = l),
            hnn (i = j ∧ i = k), hnn (i = j ∧ i = l), hnn (i = k ∧ i = l), hnn (j = k ∧ j = l)]
        · have heq : (if i = j ∧ i = k then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_of_eq_true _ _ (eq_true h)
          linarith only [heq, hnn (i = j ∧ k = l), hnn (i = k ∧ j = l),
            hnn (i = l ∧ j = k), hnn (i = j ∧ i = l), hnn (i = k ∧ i = l), hnn (j = k ∧ j = l)]
        · have heq : (if i = j ∧ i = l then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_of_eq_true _ _ (eq_true h)
          linarith only [heq, hnn (i = j ∧ k = l), hnn (i = k ∧ j = l),
            hnn (i = l ∧ j = k), hnn (i = j ∧ i = k), hnn (i = k ∧ i = l), hnn (j = k ∧ j = l)]
        · have heq : (if i = k ∧ i = l then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_of_eq_true _ _ (eq_true h)
          linarith only [heq, hnn (i = j ∧ k = l), hnn (i = k ∧ j = l),
            hnn (i = l ∧ j = k), hnn (i = j ∧ i = k), hnn (i = j ∧ i = l), hnn (j = k ∧ j = l)]
        · have heq : (if j = k ∧ j = l then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_of_eq_true _ _ (eq_true h)
          linarith only [heq, hnn (i = j ∧ k = l), hnn (i = k ∧ j = l),
            hnn (i = l ∧ j = k), hnn (i = j ∧ i = k), hnn (i = j ∧ i = l), hnn (i = k ∧ i = l)]
      exact hb.trans hsum_nn
    · simp only [hc, ↓reduceIte]; positivity
  have hpair : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
      if i = j ∧ k = l then (1 : ℝ) else 0) = (#S : ℝ) ^ 2 := by
    have hpt : ∀ i j k l : Fin p, (if i = j ∧ k = l then (1 : ℝ) else 0) =
        (if i = j then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0) := fun i j k l => by
      by_cases h1 : i = j <;> by_cases h2 : k = l <;> simp [h1, h2]
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, sum2_diag_one S, sq]
  have hp13 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
      if i = k ∧ j = l then (1 : ℝ) else 0) = (#S : ℝ) ^ 2 := by
    have hsw : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = k ∧ j = l then (1 : ℝ) else 0) =
        ∑ i ∈ S, ∑ k ∈ S, ∑ j ∈ S, ∑ l ∈ S, if i = k ∧ j = l then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hsw]
    simpa using hpair
  have hp14 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
      if i = l ∧ j = k then (1 : ℝ) else 0) = (#S : ℝ) ^ 2 := by
    have hsw : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = l ∧ j = k then (1 : ℝ) else 0) =
        ∑ i ∈ S, ∑ l ∈ S, ∑ j ∈ S, ∑ k ∈ S, if i = l ∧ j = k then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, (if i = l ∧ j = k then (1 : ℝ) else 0)
          = ∑ j ∈ S, ∑ l ∈ S, ∑ k ∈ S, (if i = l ∧ j = k then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l ∈ S, ∑ j ∈ S, ∑ k ∈ S, (if i = l ∧ j = k then (1 : ℝ) else 0) := Finset.sum_comm
    rw [hsw]
    simpa using hpair
  have ht123 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
      if i = j ∧ i = k then (1 : ℝ) else 0) = (#S : ℝ) ^ 2 := by
    have hpt : ∀ i j k : Fin p, (∑ _l ∈ S, if i = j ∧ i = k then (1 : ℝ) else 0) =
        (#S : ℝ) * (if i = j ∧ i = k then (1 : ℝ) else 0) := fun i j k => by
      simp
    simp_rw [hpt, ← Finset.mul_sum, sum3_diag_one S, sq]
  have ht124 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
      if i = j ∧ i = l then (1 : ℝ) else 0) = (#S : ℝ) ^ 2 := by
    have hsw : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = j ∧ i = l then (1 : ℝ) else 0) =
        ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, ∑ k ∈ S, if i = j ∧ i = l then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    simpa using ht123
  have ht134 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
      if i = k ∧ i = l then (1 : ℝ) else 0) = (#S : ℝ) ^ 2 := by
    have hsw : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = k ∧ i = l then (1 : ℝ) else 0) =
        ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, ∑ j ∈ S, if i = k ∧ i = l then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun _ _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    simpa using ht123
  have ht234 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
      if j = k ∧ j = l then (1 : ℝ) else 0) = (#S : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    have hsw : (∑ j ∈ S, ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if j = k ∧ j = l then (1 : ℝ) else 0) =
        ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, ∑ i ∈ S, if j = k ∧ j = l then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun _ _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    simpa using ht123
  have htri := abs_sum4_cond_le S (fun i j k l => ({i, j, k, l} : Finset (Fin p)).card ≤ 2)
    (cumul4 P t Z)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ S) => Finset.sum_le_sum fun j (_ : j ∈ S) =>
    Finset.sum_le_sum fun k (_ : k ∈ S) => Finset.sum_le_sum fun l (_ : l ∈ S) => h1 i j k l
  simp only [Finset.sum_add_distrib] at hsum
  linarith only [htri, hsum, hpair, hp13, hp14, ht123, ht124, ht134, ht234]

end FourthMomentPartition

/-! ### Universal Fourth-Moment Constant and Master Subset Bound -/

section FourthMomentMasterBound

/-- Explicit universal constant collecting all sub-leading fourth-moment remainders in
`abs_fourth_moment_sum_le`. -/
def fourthMomentConst : ℝ :=
  7 + 2 * lem6Const + 18 * lem5Const +
    6 * (dCoef1Bound ^ 2 + ((1 / 2 : ℝ) * dCoef2Bound ^ 2 +
      (1 / 6 : ℝ) * dCoef3Bound ^ 2 + bivariateExpandConst))

/-- Definitional equality for `fourthMomentConst`. -/
theorem fourthMomentConst_def :
    fourthMomentConst =
      7 + 2 * lem6Const + 18 * lem5Const +
        6 * (dCoef1Bound ^ 2 + ((1 / 2 : ℝ) * dCoef2Bound ^ 2 +
          (1 / 6 : ℝ) * dCoef3Bound ^ 2 + bivariateExpandConst)) :=
  rfl

/-- `fourthMomentConst` is strictly positive. -/
theorem fourthMomentConst_pos : 0 < fourthMomentConst := by
  rw [fourthMomentConst_def]
  have h6 := lem6Const_pos
  have h5 := lem5Const_pos
  have h1 := dCoef1Bound_nonneg
  have h2 := dCoef2Bound_nonneg
  have h3 := dCoef3Bound_nonneg
  have hb := bivariateExpandConst_pos
  positivity

/-- Master subset fourth-moment upper bound combining `lem6_repaired_subset`,
`abs_cumul4_one_pair_le`, `lem5_subset`, `abs_covTest_general_le`, and `sum4_card_le_two_bound`. -/
theorem abs_fourth_moment_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (S : Finset (Fin p)) :
    ∫ ω, ((∑ i ∈ S, testInd t (Z ω) i) - ∫ ω', (∑ i ∈ S, testInd t (Z ω') i) ∂P) ^ 4 ∂P ≤
      3 * (∑ i ∈ S ∩ H1 μ, ∑ j ∈ S ∩ H1 μ, if i ≠ j then
            dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0) ^ 2 +
        3 * (∑ i ∈ S ∩ H1 μ, ∑ j ∈ S ∩ H1 μ, if i ≠ j then
            dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0) *
          (∑ k ∈ S, ∑ l ∈ S, if k ≠ l then
            dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2 else 0) +
        fourthMomentConst *
          ((∑ i ∈ S, (∑ j ∈ S.erase i, |Sigma i j|) ^ 3) +
            (#S : ℝ) ^ 2 * (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 4 else 0) +
            (#S : ℝ) * (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0) +
            (#S : ℝ) * (∑ i ∈ S ∩ H1 μ, ∑ j ∈ S ∩ H1 μ, if i ≠ j then |Sigma i j| else 0) +
            (#S : ℝ) ^ 2) := by
  have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  rw [fourth_moment_sum_eq_sum_cumul4 hZ.aemeasurable t S, sum4_cumul4_split Z t S]
  set I11 := ∑ i ∈ S ∩ H1 μ, ∑ j ∈ S ∩ H1 μ, if i ≠ j then
    dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0
  set I22 := ∑ k ∈ S, ∑ l ∈ S, if k ≠ l then
    dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2 else 0
  set D3 := ∑ i ∈ S, (∑ j ∈ S.erase i, |Sigma i j|) ^ 3
  set S4 := ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 4 else 0
  set S2 := ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0
  set H1abs := ∑ i ∈ S ∩ H1 μ, ∑ j ∈ S ∩ H1 μ, if i ≠ j then |Sigma i j| else 0
  have hD3_nn : 0 ≤ D3 := Finset.sum_nonneg fun _ _ => by positivity
  have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  have hH1_nn : 0 ≤ H1abs := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  have hc4 := (abs_le.mp (lem6_repaired_subset hZ hSigma hdiag ht S)).2
  have hstar := sum_star_H1_le_sum_cube S μ Sigma
  have hpath := sum_path_H1_le_sum_cube S μ hSigma
  have hov1_sub : (∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2) ≤
      (#S : ℝ) * S2 := by
    have hs : (∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2) ≤
        ∑ i ∈ S, (∑ j ∈ S.erase i, |Sigma i j|) ^ 2 := by
      have hpt : ∀ i : Fin p, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2 ≤
          (∑ j ∈ S.erase i, |Sigma i j|) ^ 2 := fun i =>
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset_erase i Finset.inter_subset_left) fun _ _ _ => abs_nonneg _) 2
      exact (Finset.sum_le_sum fun i _ => hpt i).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => sq_nonneg _)
    exact hs.trans (sum_sq_abs_offDiag_le S Sigma)
  have hlem6 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then cumul4 P t Z i j k l else 0) ≤
      3 * I11 ^ 2 + 3 * I11 * I22 +
        lem6Const * (2 * D3 + (#S : ℝ) ^ 2 * S4 + 2 * ((#S : ℝ) * S2)) := by
    have h6p := lem6Const_pos.le
    have hsum_inner : (∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 3) +
        (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then |Sigma i j| * (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|) *
          (∑ l ∈ (S ∩ H1 μ).erase j, |Sigma j l|) else 0) +
        (#S : ℝ) ^ 2 * S4 + (∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2) +
        (#S : ℝ) * S2 ≤ 2 * D3 + (#S : ℝ) ^ 2 * S4 + 2 * ((#S : ℝ) * S2) :=
      by linarith only [hstar, hpath, hov1_sub]
    have hmul := mul_le_mul_of_nonneg_left hsum_inner h6p
    linarith only [hc4, hmul]
  have hone_pair_tri : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S,
        if Distinct3 i j k then cumul4 P t Z i j k k else 0) ≤
      (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then |cumul3 P t Z i j k| else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then |covTest t μ Sigma i j| else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hd : Distinct3 i j k
    · simp only [hd, ↓reduceIte]
      exact (le_abs_self _).trans (abs_cumul4_one_pair_le hZ t i j k)
    · simp [hd]
  have hc3_lem5 := lem5_subset hZ hSigma hdiag ht S
  have hdeg_all : (∑ i ∈ S, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2) ≤ (#S : ℝ) * S2 := by
    have hpt : ∀ i : Fin p, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2 ≤
        (∑ j ∈ S.erase i, |Sigma i j|) ^ 2 := fun i =>
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset_erase i Finset.inter_subset_left) fun _ _ _ => abs_nonneg _) 2
    exact (Finset.sum_le_sum fun i _ => hpt i).trans (sum_sq_abs_offDiag_le S Sigma)
  have hcross_all : (∑ i ∈ S ∩ H1 μ, (∑ j ∈ S.erase i, |Sigma i j|) *
        (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|)) ≤ (#S : ℝ) * S2 := by
    have hpt : ∀ i : Fin p, (∑ j ∈ S.erase i, |Sigma i j|) *
          (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|) ≤
        (∑ j ∈ S.erase i, |Sigma i j|) ^ 2 := fun i => by
      have hk : ∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k| ≤ ∑ j ∈ S.erase i, |Sigma i j| :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset_erase i Finset.inter_subset_left) fun _ _ _ => abs_nonneg _
      have hj_nn : 0 ≤ ∑ j ∈ S.erase i, |Sigma i j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      calc (∑ j ∈ S.erase i, |Sigma i j|) * (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|)
          ≤ (∑ j ∈ S.erase i, |Sigma i j|) * (∑ j ∈ S.erase i, |Sigma i j|) :=
            mul_le_mul_of_nonneg_left hk hj_nn
        _ = (∑ j ∈ S.erase i, |Sigma i j|) ^ 2 := (sq _).symm
    exact ((Finset.sum_le_sum fun i _ => hpt i).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
        fun _ _ _ => sq_nonneg _)).trans (sum_sq_abs_offDiag_le S Sigma)
  have hprod3 := sum3_distinct_abs_prod_le S hSigma hdiag
  have hS4_card : (#S : ℝ) * S4 ≤ (#S : ℝ) ^ 2 * S4 := by
    by_cases hs0 : #S = 0
    · simp [hs0]
    · have h1 : (1 : ℝ) ≤ #S := by exact_mod_cast Nat.pos_of_ne_zero hs0
      have hsq : (#S : ℝ) ≤ (#S : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq hS4_nn
  have hlem5_simp :
      (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if Distinct3 i j k then |cumul3 P t Z i j k| else 0) ≤
      lem5Const * (3 * ((#S : ℝ) * S2) + (#S : ℝ) ^ 2 * S4) :=
    hc3_lem5.trans (mul_le_mul_of_nonneg_left (by linarith only [hdeg_all, hcross_all, hprod3,
      hS4_card]) lem5Const_pos.le)
  set cCov2 := (1 / 2 : ℝ) * dCoef2Bound ^ 2 + (1 / 6 : ℝ) * dCoef3Bound ^ 2 +
    bivariateExpandConst
  have hcov_sum : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S,
        if Distinct3 i j k then |covTest t μ Sigma i j| else 0) ≤
      (#S : ℝ) * (dCoef1Bound ^ 2 * H1abs + cCov2 * S2) := by
    have hstep1 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S,
          if Distinct3 i j k then |covTest t μ Sigma i j| else 0) ≤
        (#S : ℝ) * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then |covTest t μ Sigma i j| else 0 := by
      have hpt : ∀ i j k : Fin p,
          (if Distinct3 i j k then |covTest t μ Sigma i j| else 0) ≤
            if i ≠ j then |covTest t μ Sigma i j| else 0 := fun i j k => by
        by_cases hd : Distinct3 i j k
        · simp [hd, hd.1]
        · split_ifs <;> positivity
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ S) => Finset.sum_le_sum fun j (_ : j ∈ S) =>
        Finset.sum_le_sum fun k (_ : k ∈ S) => hpt i j k
      refine hsum.trans_eq ?_
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hstep2 : (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then |covTest t μ Sigma i j| else 0) ≤
        dCoef1Bound ^ 2 * H1abs + cCov2 * S2 := by
      have hpt : ∀ i j : Fin p, (if i ≠ j then |covTest t μ Sigma i j| else 0) ≤
          (if i ≠ j then
            dCoef1Bound ^ 2 * (if i ∈ H1 μ ∧ j ∈ H1 μ then |Sigma i j| else 0) else 0) +
            (if i ≠ j then cCov2 * Sigma i j ^ 2 else 0) := fun i j => by
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
          exact abs_covTest_general_le ht hSigma hdiag i j
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ S) => Finset.sum_le_sum fun j (_ : j ∈ S) =>
        hpt i j
      simp only [Finset.sum_add_distrib] at hsum
      have hH1_eq : (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then
            dCoef1Bound ^ 2 * (if i ∈ H1 μ ∧ j ∈ H1 μ then |Sigma i j| else 0) else 0) =
          dCoef1Bound ^ 2 * H1abs := by
        let u : Fin p → Fin p → ℝ := fun a b =>
          dCoef1Bound ^ 2 * (if a ∈ H1 μ ∧ b ∈ H1 μ then |Sigma a b| else 0)
        have hu : ∀ a b : Fin p, (a ∉ H1 μ ∨ b ∉ H1 μ) → u a b = 0 := fun a b h => by
          dsimp only [u]
          rcases h with ha | hb
          · simp [ha]
          · simp [hb]
        change (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then u i j else 0) = dCoef1Bound ^ 2 * H1abs
        rw [← sum2_H1_eq_sum2 S μ u hu]
        dsimp only [u, H1abs]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        have hi1 : i ∈ H1 μ := (Finset.mem_inter.mp hi).2
        have hj1 : j ∈ H1 μ := (Finset.mem_inter.mp hj).2
        by_cases hij : i = j <;> simp [hij, hi1, hj1]
      have hS2_eq : (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then cCov2 * Sigma i j ^ 2 else 0) =
          cCov2 * S2 := by
        dsimp only [S2]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      linarith only [hsum, hH1_eq, hS2_eq]
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (Nat.cast_nonneg _))
  have hcard2 := (abs_le.mp (sum4_card_le_two_bound hZ.aemeasurable t S)).2
  have hb := bivariateExpandConst_pos.le
  have h6p := lem6Const_pos.le
  have h5p := lem5Const_pos.le
  have hsq1 : 0 ≤ dCoef1Bound ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ dCoef2Bound ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ dCoef3Bound ^ 2 := sq_nonneg _
  have h_D3 : 2 * lem6Const ≤ fourthMomentConst := by
    rw [fourthMomentConst_def]; linarith only [h5p, hb, hsq1, hsq2, hsq3]
  have h_S4 : lem6Const + 6 * lem5Const ≤ fourthMomentConst := by
    rw [fourthMomentConst_def]; linarith only [h6p, h5p, hb, hsq1, hsq2, hsq3]
  have h_S2 : 2 * lem6Const + 18 * lem5Const + 6 * cCov2 ≤ fourthMomentConst := by
    rw [fourthMomentConst_def]; dsimp only [cCov2]; linarith only [h6p, h5p, hb, hsq1, hsq2, hsq3]
  have h_H1 : 6 * dCoef1Bound ^ 2 ≤ fourthMomentConst := by
    rw [fourthMomentConst_def]; linarith only [h6p, h5p, hb, hsq1, hsq2, hsq3]
  have h_c2 : 7 ≤ fourthMomentConst := by
    rw [fourthMomentConst_def]; linarith only [h6p, h5p, hb, hsq1, hsq2, hsq3]
  have hS4_term_nn : 0 ≤ (#S : ℝ) ^ 2 * S4 := mul_nonneg (sq_nonneg _) hS4_nn
  have hS2_term_nn : 0 ≤ (#S : ℝ) * S2 := mul_nonneg (Nat.cast_nonneg _) hS2_nn
  have hH1_term_nn : 0 ≤ (#S : ℝ) * H1abs := mul_nonneg (Nat.cast_nonneg _) hH1_nn
  have hc2_term_nn : 0 ≤ (#S : ℝ) ^ 2 := sq_nonneg _
  have b1 := mul_le_mul_of_nonneg_right h_D3 hD3_nn
  have b2 := mul_le_mul_of_nonneg_right h_S4 hS4_term_nn
  have b3 := mul_le_mul_of_nonneg_right h_S2 hS2_term_nn
  have b4 := mul_le_mul_of_nonneg_right h_H1 hH1_term_nn
  have b5 := mul_le_mul_of_nonneg_right h_c2 hc2_term_nn
  linarith only [hlem6, hone_pair_tri, hlem5_simp, hcov_sum, hcard2, b1, b2, b3, b4, b5]

end FourthMomentMasterBound

end Papers.arxiv_2207_00926

end
