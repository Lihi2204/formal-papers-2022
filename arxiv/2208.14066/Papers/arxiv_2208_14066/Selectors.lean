module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stefano Della Fiore, Marco Dalai, Ugo Vaccaro, "Achievable Rates and Algorithms for Group Testing
with Runlength Constraints", arXiv:2208.14066 (v1), https://arxiv.org/abs/2208.14066. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import Papers.arxiv_2208_14066.BinomialBounds

import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Probability.Independence.InfinitePi

/-!
# Runlength-Constrained Selectors and Lovász Local Lemma Existence Bounds

This module formalizes Definitions 3.1 and 3.2, the coalitional equivalence of
Gargano–Rescigno–Vaccaro (`\cite[Lemma 2]{Vaccaro1}`), the counterexample to the unamended exponent
`w * (k - p + 1)` when `p < k`, and the Lovász Local Lemma existence theorem for
`(k, n, d, p, w)`-selectors (Theorem 3.3) from Section III of Della Fiore, Dalai, and Vaccaro,
*Achievable Rates and Algorithms for Group Testing with Runlength Constraints*
(`arXiv:2208.14066v1`).

## Main declarations

- `Papers.arxiv_2208_14066.isolatedColsIn`: the subset of columns `c ∈ S` isolated within `S` by
  rows of `M`.
- `Papers.arxiv_2208_14066.IsRunlengthSelector` and
  `Papers.arxiv_2208_14066.IsWeightedRunlengthSelector`: Definitions 3.1 and 3.2 of
  `(k, n, d, p)`-selectors and `(k, n, d, p, w)`-selectors, together with
  `Papers.arxiv_2208_14066.isRunlengthSelector_iff_embedding`,
  `Papers.arxiv_2208_14066.isRunlengthSelector_self_iff_isRunlengthSuperimposedCode`, and
  `isWeightedRunlengthSelector_self_iff_isWeightedRunlengthSuperimposedCode`.
- `Papers.arxiv_2208_14066.isRunlengthSelector_iff_forall_coalition` and
  `Papers.arxiv_2208_14066.isRunlengthSelector_iff_forall_disjoint_pairs`: coalitional
  equivalence (`k - p + 1` witnesses inside every `k`-subset) and disjoint-pair `(B₁, B₂)`
  characterization.
- `Papers.arxiv_2208_14066.cols_le_length_of_isWeightedRunlengthSelector_two_one_one`,
  `Papers.arxiv_2208_14066.counterexample_th_LLSelectors_unamended`,
  `Papers.arxiv_2208_14066.counterexample_th_LLSelectors_min_int`,
  `Papers.arxiv_2208_14066.counterexample_th_LLSelectors_k_one`, and
  `Papers.arxiv_2208_14066.counterexample_th_LLSelectors_neg_denom`: `n ≤ t` lower bound for any
  `(2, n, d, 1, 1)`-selector and concrete counterexamples for Theorem 3.3 and Corollary 3.4
  (the unamended exponent `w * (k - p + 1)` and minimum-integer claim at `(2, 6, 1, 1, 1, 5)`,
  the `k = 1` boundary at `(1, 2, 1, 1, 3, 4)`, and the negative-denominator regime at
  `(2, 2, 1, 2, 3, 1)`).
- `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSelector_of_lll_bound` and
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSelector_self_of_llSelBound`: Lovász Local
  Lemma existence theorem for `(k, n, d, p, w)`-selectors (Theorem 3.3).

## Source correspondence

- Section III, Definition 3.1 (`\label{def:selectors}`, lines 309–316):
  `Papers.arxiv_2208_14066.isolatedColsIn`, `Papers.arxiv_2208_14066.IsRunlengthSelector`,
  `Papers.arxiv_2208_14066.isRunlengthSelector_iff_embedding`,
  `Papers.arxiv_2208_14066.isRunlengthSelector_self_iff_isRunlengthSuperimposedCode`.
- Section III, Definition 3.2 (unlabelled, lines 318–320):
  `Papers.arxiv_2208_14066.IsWeightedRunlengthSelector`,
  `isWeightedRunlengthSelector_self_iff_isWeightedRunlengthSuperimposedCode`.
- Section III, coalitional equivalence (`\cite[Lemma 2]{Vaccaro1}`, lines 322–323):
  `Papers.arxiv_2208_14066.isRunlengthSelector_iff_forall_coalition`,
  `Papers.arxiv_2208_14066.isRunlengthSelector_iff_forall_disjoint_pairs`.
- Section III, Theorem 3.3 (`\label{th:LLSelectors}`, lines 325–348):
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSelector_of_lll_bound`,
  `Papers.arxiv_2208_14066.exists_isWeightedRunlengthSelector_self_of_llSelBound`,
  `Papers.arxiv_2208_14066.cols_le_length_of_isWeightedRunlengthSelector_two_one_one`,
  `Papers.arxiv_2208_14066.counterexample_th_LLSelectors_unamended`,
  `Papers.arxiv_2208_14066.counterexample_th_LLSelectors_min_int`,
  `Papers.arxiv_2208_14066.counterexample_th_LLSelectors_k_one`,
  `Papers.arxiv_2208_14066.counterexample_th_LLSelectors_neg_denom`.
-/

@[expose] public section

namespace Papers.arxiv_2208_14066

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Runlength-constrained selectors (Definitions 3.1 and 3.2) and coalitional equivalence -/

/-- Decidability of column isolation `IsColIsolatedIn M S c` for finite binary matrices. -/
instance instDecidableIsColIsolatedIn {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (S : Finset (Fin n)) (c : Fin n) :
    Decidable (IsColIsolatedIn M S c) :=
  decidable_of_iff
    (∃ i : Fin t, colVec M c i = true ∧ ∀ c' ∈ S, c' ≠ c → colVec M c' i = false)
    isColIsolatedIn_iff.symm

/-- The subset of columns `c ∈ S` that are isolated within `S` by some row of `M`
(equivalently, the columns `c ∈ S` whose corresponding row of the `|S| × |S|` identity matrix is
contained as a row of `M` restricted to `S`). -/
def isolatedColsIn {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter (fun c ↦ IsColIsolatedIn M S c)

theorem isolatedColsIn_def {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (S : Finset (Fin n)) :
    isolatedColsIn M S = S.filter (fun c ↦ IsColIsolatedIn M S c) :=
  rfl

@[simp, grind =]
theorem mem_isolatedColsIn {t n : ℕ} {M : Matrix (Fin t) (Fin n) Bool}
    {S : Finset (Fin n)} {c : Fin n} :
    c ∈ isolatedColsIn M S ↔ c ∈ S ∧ IsColIsolatedIn M S c := by
  simp [isolatedColsIn_def]

/-- The isolated columns of `M` in `S` form a subset of `S`. -/
theorem isolatedColsIn_subset {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (S : Finset (Fin n)) :
    isolatedColsIn M S ⊆ S :=
  Finset.filter_subset _ S

/-- The number of isolated columns of `M` in `S` is at most `S.card`. -/
theorem card_isolatedColsIn_le {t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (S : Finset (Fin n)) :
    (isolatedColsIn M S).card ≤ S.card :=
  Finset.card_filter_le S _

/-- A `t × n` binary matrix `M` is a `(k, n, d, p)`-selector of length `t` (Definition 3.1) if
every column satisfies the `d`-runlength constraint and for every `k`-subset `S` of columns, at
least `p` columns in `S` are isolated within `S` by rows of `M`. -/
def IsRunlengthSelector (k d p : ℕ) {t n : ℕ}
    (M : Matrix (Fin t) (Fin n) Bool) : Prop :=
  (∀ j : Fin n, IsRunlengthVector d (colVec M j)) ∧
    ∀ S : Finset (Fin n), S.card = k → p ≤ (isolatedColsIn M S).card

theorem isRunlengthSelector_def (k d p : ℕ) {t n : ℕ}
    (M : Matrix (Fin t) (Fin n) Bool) :
    IsRunlengthSelector k d p M =
      ((∀ j : Fin n, IsRunlengthVector d (colVec M j)) ∧
        ∀ S : Finset (Fin n), S.card = k → p ≤ (isolatedColsIn M S).card) :=
  rfl

@[simp, grind =]
theorem isRunlengthSelector_iff {k d p t n : ℕ}
    {M : Matrix (Fin t) (Fin n) Bool} :
    IsRunlengthSelector k d p M ↔
      (∀ j : Fin n, IsRunlengthVector d (colVec M j)) ∧
        ∀ S : Finset (Fin n), S.card = k → p ≤ (isolatedColsIn M S).card :=
  Iff.rfl

/-- The `(k, n, d, p)`-selector property is antitone in the threshold `p`. -/
theorem IsRunlengthSelector.anti_p {k d p₁ p₂ t n : ℕ}
    {M : Matrix (Fin t) (Fin n) Bool} (h : p₁ ≤ p₂)
    (hM : IsRunlengthSelector k d p₂ M) :
    IsRunlengthSelector k d p₁ M :=
  ⟨hM.1, fun S hS ↦ le_trans h (hM.2 S hS)⟩

private lemma selector_map_univ_orderEmbOfFin {m w : ℕ} (S : Finset (Fin m)) (hS : S.card = w) :
    Finset.univ.map (S.orderEmbOfFin hS).toEmbedding = S := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [hS])
  rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩
  exact Finset.orderEmbOfFin_mem S hS k

private lemma isolatedColsIn_map_univ_eq {k t n : ℕ} (M : Matrix (Fin t) (Fin n) Bool)
    (f : Fin k ↪ Fin n) :
    isolatedColsIn M (Finset.univ.map f) =
      (Finset.univ.filter (fun a : Fin k ↦
        ∃ i : Fin t, M i (f a) = true ∧ ∀ b : Fin k, b ≠ a → M i (f b) = false)).map f := by
  ext c
  simp only [mem_isolatedColsIn, isColIsolatedIn_iff, Finset.mem_map,
    Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, rfl⟩, i, hi1, hi2⟩
    refine ⟨a, ⟨i, hi1, fun b hba ↦ ?_⟩, rfl⟩
    exact hi2 (f b) ⟨b, rfl⟩ (fun hfb ↦ hba (f.injective hfb))
  · rintro ⟨a, ⟨i, hi1, hi2⟩, rfl⟩
    refine ⟨⟨a, rfl⟩, i, hi1, ?_⟩
    rintro c' ⟨b, rfl⟩ hne
    exact hi2 b (fun hba ↦ hne (congrArg f hba))

/-- Equivalence between the `k`-subset formulation and the `k`-tuple (`Fin k ↪ Fin n`) formulation
of a `(k, n, d, p)`-selector (Definition 3.1): for every `k`-tuple of distinct columns
`f : Fin k ↪ Fin n`, at least `p` rows of the `k × k` identity matrix are contained in the `t × k`
submatrix `fun i b ↦ M i (f b)`. -/
theorem isRunlengthSelector_iff_embedding {k d p t n : ℕ}
    {M : Matrix (Fin t) (Fin n) Bool} :
    IsRunlengthSelector k d p M ↔
      (∀ j : Fin n, IsRunlengthVector d (colVec M j)) ∧
        ∀ f : Fin k ↪ Fin n,
          p ≤ (Finset.univ.filter (fun a : Fin k ↦
            ∃ i : Fin t, M i (f a) = true ∧ ∀ b : Fin k, b ≠ a → M i (f b) = false)).card := by
  rw [isRunlengthSelector_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · intro h f
    have hcard := h (Finset.univ.map f) (by simp)
    rwa [isolatedColsIn_map_univ_eq, Finset.card_map] at hcard
  · intro h S hS
    let e : Fin k ↪o Fin n := S.orderEmbOfFin hS
    have hmap : Finset.univ.map e.toEmbedding = S := selector_map_univ_orderEmbOfFin S hS
    rw [← hmap, isolatedColsIn_map_univ_eq, Finset.card_map]
    exact h e.toEmbedding

/-- For `p = k`, a `(k, n, d, k)`-selector is identical to a `(k, n, d)`-superimposed code
(`main.tex` line 316). -/
theorem isRunlengthSelector_self_iff_isRunlengthSuperimposedCode {k d t n : ℕ}
    {M : Matrix (Fin t) (Fin n) Bool} :
    IsRunlengthSelector k d k M ↔ IsRunlengthSuperimposedCode k d M := by
  rw [isRunlengthSelector_iff, isRunlengthSuperimposedCode_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · intro h S hS c hc
    have hEq : isolatedColsIn M S = S :=
      Finset.eq_of_subset_of_card_le (isolatedColsIn_subset M S) (hS ▸ h S hS)
    exact (mem_isolatedColsIn.mp (hEq.symm ▸ hc)).2
  · intro h S hS
    have hEq : isolatedColsIn M S = S := by
      ext c
      simp only [mem_isolatedColsIn, and_iff_left_iff_imp]
      exact h S hS c
    rw [hEq, hS]

/-- A `t × n` binary matrix `M` is a `(k, n, d, p, w)`-selector of length `t` (Definition 3.2) if
it is a `(k, n, d, p)`-selector and every column has Hamming weight `w`. -/
def IsWeightedRunlengthSelector (k d p w : ℕ) {t n : ℕ}
    (M : Matrix (Fin t) (Fin n) Bool) : Prop :=
  IsRunlengthSelector k d p M ∧ ∀ j : Fin n, hammingWeight (colVec M j) = w

theorem isWeightedRunlengthSelector_def (k d p w : ℕ) {t n : ℕ}
    (M : Matrix (Fin t) (Fin n) Bool) :
    IsWeightedRunlengthSelector k d p w M =
      (IsRunlengthSelector k d p M ∧ ∀ j : Fin n, hammingWeight (colVec M j) = w) :=
  rfl

@[simp, grind =]
theorem isWeightedRunlengthSelector_iff {k d p w t n : ℕ}
    {M : Matrix (Fin t) (Fin n) Bool} :
    IsWeightedRunlengthSelector k d p w M ↔
      IsRunlengthSelector k d p M ∧ ∀ j : Fin n, hammingWeight (colVec M j) = w :=
  Iff.rfl

/-- Every `(k, n, d, p, w)`-selector is a `(k, n, d, p)`-selector. -/
theorem IsWeightedRunlengthSelector.isRunlengthSelector
    {k d p w t n : ℕ} {M : Matrix (Fin t) (Fin n) Bool}
    (hM : IsWeightedRunlengthSelector k d p w M) :
    IsRunlengthSelector k d p M :=
  hM.1

/-- For `p = k`, a `(k, n, d, k, w)`-selector is identical to a `(k, n, d, w)`-superimposed code. -/
theorem isWeightedRunlengthSelector_self_iff_isWeightedRunlengthSuperimposedCode
    {k d w t n : ℕ} {M : Matrix (Fin t) (Fin n) Bool} :
    IsWeightedRunlengthSelector k d k w M ↔ IsWeightedRunlengthSuperimposedCode k d w M := by
  rw [isWeightedRunlengthSelector_iff,
    isWeightedRunlengthSuperimposedCode_iff,
    isRunlengthSelector_self_iff_isRunlengthSuperimposedCode]

/-- Coalitional equivalence for `(k, n, d, p)`-selectors (`\cite[Lemma 2]{Vaccaro1}`, `main.tex`
line 322): for `p ≤ k`, `M` is a `(k, n, d, p)`-selector if and only if every column satisfies
the `d`-runlength constraint and for every `k`-subset `S` of columns and every `(k - p + 1)`-subset
`B₁ ⊆ S`, at least one column `c ∈ B₁` is isolated within `S`. -/
theorem isRunlengthSelector_iff_forall_coalition {k d p t n : ℕ}
    (hpk : p ≤ k) {M : Matrix (Fin t) (Fin n) Bool} :
    IsRunlengthSelector k d p M ↔
      (∀ j : Fin n, IsRunlengthVector d (colVec M j)) ∧
        ∀ S : Finset (Fin n), S.card = k →
          ∀ B₁ ⊆ S, B₁.card = k - p + 1 → ∃ c ∈ B₁, IsColIsolatedIn M S c := by
  rw [isRunlengthSelector_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · intro h S hS B₁ hB₁S hB₁card
    by_contra hno
    push Not at hno
    have hsub : B₁ ⊆ S \ isolatedColsIn M S := by
      intro c hc
      rw [Finset.mem_sdiff, mem_isolatedColsIn, not_and]
      exact ⟨hB₁S hc, fun _ ↦ hno c hc⟩
    have hcard_le : B₁.card ≤ (S \ isolatedColsIn M S).card := Finset.card_le_card hsub
    have hadd : (S \ isolatedColsIn M S).card + (isolatedColsIn M S).card = S.card :=
      Finset.card_sdiff_add_card_eq_card (isolatedColsIn_subset M S)
    have hp_le : p ≤ (isolatedColsIn M S).card := h S hS
    omega
  · intro h S hS
    by_contra hlt
    have hadd : (S \ isolatedColsIn M S).card + (isolatedColsIn M S).card = S.card :=
      Finset.card_sdiff_add_card_eq_card (isolatedColsIn_subset M S)
    have hsdiff_ge : k - p + 1 ≤ (S \ isolatedColsIn M S).card := by omega
    rcases Finset.exists_subset_card_eq hsdiff_ge with ⟨B₁, hB₁_sub, hB₁_card⟩
    rcases h S hS B₁ (hB₁_sub.trans Finset.sdiff_subset) hB₁_card with ⟨c, hcB₁, hcol⟩
    have hc_sdiff : c ∈ S \ isolatedColsIn M S := hB₁_sub hcB₁
    rw [Finset.mem_sdiff, mem_isolatedColsIn] at hc_sdiff
    exact hc_sdiff.2 ⟨hc_sdiff.1, hcol⟩

/-- Disjoint-pair `(B₁, B₂)` characterization of `(k, n, d, p)`-selectors used in the proof of
Theorem 3.3 (`main.tex` line 335): for `1 ≤ p ≤ k`, `M` is a `(k, n, d, p)`-selector if and only if
every column satisfies the `d`-runlength constraint and for every disjoint pair of subsets
`B₁, B₂ ⊆ Fin n` with `B₁.card = k - p + 1` and `B₂.card = p - 1`, at least one column `c ∈ B₁` is
isolated within `B₁ ∪ B₂`. -/
theorem isRunlengthSelector_iff_forall_disjoint_pairs {k d p t n : ℕ}
    (hp : 1 ≤ p) (hpk : p ≤ k) {M : Matrix (Fin t) (Fin n) Bool} :
    IsRunlengthSelector k d p M ↔
      (∀ j : Fin n, IsRunlengthVector d (colVec M j)) ∧
        ∀ B₁ B₂ : Finset (Fin n), Disjoint B₁ B₂ →
          B₁.card = k - p + 1 → B₂.card = p - 1 → ∃ c ∈ B₁, IsColIsolatedIn M (B₁ ∪ B₂) c := by
  rw [isRunlengthSelector_iff_forall_coalition hpk]
  refine and_congr_right' ⟨?_, ?_⟩
  · intro h B₁ B₂ hdisj hB₁ hB₂
    have hcard : (B₁ ∪ B₂).card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hB₁, hB₂]
      omega
    exact h (B₁ ∪ B₂) hcard B₁ Finset.subset_union_left hB₁
  · intro h S hS B₁ hB₁S hB₁
    have hdisj : Disjoint B₁ (S \ B₁) := disjoint_sdiff_self_right
    have hunion : B₁ ∪ (S \ B₁) = S := Finset.union_sdiff_of_subset hB₁S
    have hB₂ : (S \ B₁).card = p - 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hB₁S
      omega
    simpa [hunion] using h B₁ (S \ B₁) hdisj hB₁ hB₂

/-! ### Counterexamples to verbatim Theorem 3.3 (exponent, `k = 1`, and denominator) -/

/-- Every `(2, n, d, 1, 1)`-selector `M : Matrix (Fin t) (Fin n) Bool` has length `t ≥ n`.
Since every column has Hamming weight `1`, each column `j` has a unique row `r(j)` where
`M (r j) j = true`. If two distinct columns `j₁ ≠ j₂` had `r(j₁) = r(j₂)`, then in the `2`-column
subset `S = {j₁, j₂}` neither column would be isolated, so `(isolatedColsIn M S).card = 0 < 1`,
contradicting the `(2, n, d, 1)`-selector condition. Hence `r : Fin n → Fin t` is injective and
`n ≤ t`. -/
theorem cols_le_length_of_isWeightedRunlengthSelector_two_one_one {d t n : ℕ}
    {M : Matrix (Fin t) (Fin n) Bool}
    (hM : IsWeightedRunlengthSelector 2 d 1 1 M) :
    n ≤ t := by
  rw [isWeightedRunlengthSelector_iff, isRunlengthSelector_iff] at hM
  have hex : ∀ j : Fin n, ∃ i : Fin t, supportFinset (colVec M j) = {i} := by
    intro j
    have hcard : (supportFinset (colVec M j)).card = 1 := by
      rw [← hammingWeight_def]
      exact hM.2 j
    exact Finset.card_eq_one.mp hcard
  choose r hr using hex
  have hr_iff : ∀ (j : Fin n) (i : Fin t), M i j = true ↔ i = r j := by
    intro j i
    rw [← colVec_apply M j i, ← mem_supportFinset, hr j, Finset.mem_singleton]
  have hr_inj : Function.Injective r := by
    intro j₁ j₂ hEq
    by_contra hne
    let S : Finset (Fin n) := {j₁, j₂}
    have hScard : S.card = 2 := Finset.card_pair hne
    have hiso_pos : 0 < (isolatedColsIn M S).card := hM.1.2 S hScard
    rcases Finset.card_pos.mp hiso_pos with ⟨c, hc⟩
    rw [mem_isolatedColsIn, isColIsolatedIn_iff] at hc
    rcases hc with ⟨hcS, i, hic_true, hic_false⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hcS
    rcases hcS with hcj₁ | hcj₂
    · subst hcj₁
      have hi_eq : i = r c := (hr_iff c i).mp hic_true
      have hj₂_true : M i j₂ = true := (hr_iff j₂ i).mpr (hi_eq.trans hEq)
      have hj₂_false : M i j₂ = false :=
        hic_false j₂ (by simp [S]) (Ne.symm hne)
      exact Bool.noConfusion (hj₂_true.symm.trans hj₂_false)
    · subst hcj₂
      have hi_eq : i = r c := (hr_iff c i).mp hic_true
      have hj₁_true : M i j₁ = true := (hr_iff j₁ i).mpr (hi_eq.trans hEq.symm)
      have hj₁_false : M i j₁ = false :=
        hic_false j₁ (by simp [S]) hne
      exact Bool.noConfusion (hj₁_true.symm.trans hj₁_false)
  simpa using Fintype.card_le_of_injective r hr_inj

/-- Left-hand side of the Lovász Local Lemma inequality (Equation (16)) for `(k, n, d, p, w)`-
selectors of length `t` with exponent `e_pow`. -/
noncomputable def selectorLLLBoundLHS (k n d p w t e_pow : ℕ) : ℝ :=
  Real.exp 1 * (k.choose (p - 1) : ℝ) *
    ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) *
    (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
      ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ e_pow

theorem selectorLLLBoundLHS_def (k n d p w t e_pow : ℕ) :
    selectorLLLBoundLHS k n d p w t e_pow =
      Real.exp 1 * (k.choose (p - 1) : ℝ) *
        ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) *
        (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
          ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ e_pow :=
  rfl

private lemma selectorLLLBoundLHS_eq_mul_pow (k n d p w t e_pow : ℕ) {c r : ℝ}
    (h1 : (k.choose (p - 1) : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) = c)
    (h2 : (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
      ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ e_pow = r) :
    selectorLLLBoundLHS k n d p w t e_pow = Real.exp 1 * c * r := by
  rw [selectorLLLBoundLHS_def, mul_assoc (Real.exp 1), h1, h2]

/-- Concrete counterexample to the unamended exponent `w * (k - p + 1)` in Theorem 3.3
(Equation (16)) and Corollary 3.4 (Equation (20)) at `(k, n, d, p, w) = (2, 6, 1, 1, 1)` and
`t = 5`:
1. `t = 5` satisfies the unamended Local Lemma inequality (16) of Theorem 3.3;
2. `t = 5` equals the unamended ceiling upper bound (20) of Corollary 3.4;
3. Yet no `(2, 6, 1, 1, 1)`-selector of length `t = 5` exists (`6 > 5`). -/
theorem counterexample_th_LLSelectors_unamended :
    let k : ℕ := 2
    let n : ℕ := 6
    let d : ℕ := 1
    let p : ℕ := 1
    let w : ℕ := 1
    let t : ℕ := 5
    selectorLLLBoundLHS k n d p w t (w * (k - p + 1)) ≤ 1 ∧
      Nat.ceil
        (((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 +
          ((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) *
            (Real.exp 1 * (k.choose (p - 1) : ℝ) *
              ((n.choose k : ℝ) - ((n - k).choose k : ℝ))) ^
              (1 / ((w : ℝ) * ((k - p + 1 : ℕ) : ℝ)))) = t ∧
      ¬ ∃ M : Matrix (Fin t) (Fin n) Bool,
        IsWeightedRunlengthSelector k d p w M := by
  have hexp_lt : Real.exp 1 < (272 / 100 : ℝ) := by
    have h := Real.exp_one_lt_d9
    norm_num at h
    linarith
  have hexp_gt : (271 / 100 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    norm_num at h
    linarith
  have h20 : (2 : ℕ).choose 0 = 1 := by decide
  have h62 : (6 : ℕ).choose 2 = 15 := by decide
  have h42 : (4 : ℕ).choose 2 = 6 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [selectorLLLBoundLHS_eq_mul_pow _ _ _ _ _ _ _ (c := 9) (r := 1 / 25)
      (by rw [show 1 - 1 = 0 from rfl, show 6 - 2 = 4 from rfl, h20, h62, h42]; norm_num)
      (by norm_num)]
    linarith
  · rw [show 1 - 1 = 0 from rfl, show 6 - 2 = 4 from rfl, show 2 - 1 + 1 = 2 from rfl,
      h20, h62, h42]
    have h_simp :
        (((1 : ℕ) : ℝ) - 1) * ((1 : ℕ) : ℝ) + (((1 : ℕ) : ℝ) - 1) / 2 +
          (((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) - (((1 : ℕ) : ℝ) - 1) / 2) *
            (Real.exp 1 * ((1 : ℕ) : ℝ) *
              (((15 : ℕ) : ℝ) - ((6 : ℕ) : ℝ))) ^
              (1 / (((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) =
          Real.sqrt (Real.exp 1 * 9) := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    rw [h_simp, Nat.ceil_eq_iff (by norm_num)]
    refine ⟨?_, ?_⟩
    · rw [show ((5 - 1 : ℕ) : ℝ) = 4 by norm_num,
        ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    · rw [show ((5 : ℕ) : ℝ) = 5 by norm_num,
        ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
      exact Real.sqrt_le_sqrt (by linarith)
  · rintro ⟨M, hM⟩
    have hle := cols_le_length_of_isWeightedRunlengthSelector_two_one_one hM
    omega

/-- Companion counterexample to `counterexample_th_LLSelectors_unamended` refuting the verbatim
`"where t is the minimum integer"` statement of Theorem 3.3 (`\label{th:LLSelectors}`, `main.tex`
line 326) when `p < k`: at `(k, n, d, p, w) = (2, 6, 1, 1, 1)`, `t = 5` satisfies the unamended
Local Lemma inequality (16), every positive integer `t' : ℕ` satisfying Equation (16) satisfies
`5 ≤ t'` (so `t = 5` is the exact minimum positive integer solution), and yet no
`(2, 6, 1, 1, 1)`-selector of length `5` exists (`6 > 5`). -/
theorem counterexample_th_LLSelectors_min_int :
    let k : ℕ := 2
    let n : ℕ := 6
    let d : ℕ := 1
    let p : ℕ := 1
    let w : ℕ := 1
    let t : ℕ := 5
    selectorLLLBoundLHS k n d p w t (w * (k - p + 1)) ≤ 1 ∧
      (∀ t' : ℕ, 0 < t' →
        selectorLLLBoundLHS k n d p w t' (w * (k - p + 1)) ≤ 1 →
        t ≤ t') ∧
      ¬ ∃ M : Matrix (Fin t) (Fin n) Bool,
        IsWeightedRunlengthSelector k d p w M := by
  refine ⟨counterexample_th_LLSelectors_unamended.1, ?_,
    counterexample_th_LLSelectors_unamended.2.2⟩
  intro t' ht'_pos ht'_ineq
  by_contra! hlt
  have ht'_le4 : (t' : ℝ) ≤ 4 := by exact_mod_cast (by omega : t' ≤ 4)
  have ht'_sq_le : (t' : ℝ) ^ 2 ≤ 16 := by nlinarith
  have hexp_gt : (271 / 100 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    norm_num at h
    linarith
  have h20 : (2 : ℕ).choose 0 = 1 := by decide
  have h62 : (6 : ℕ).choose 2 = 15 := by decide
  have h42 : (4 : ℕ).choose 2 = 6 := by decide
  rw [selectorLLLBoundLHS_eq_mul_pow _ _ _ _ _ _ _ (c := 9) (r := ((t' : ℝ) ^ 2)⁻¹)
    (by rw [show 1 - 1 = 0 from rfl, show 6 - 2 = 4 from rfl, h20, h62, h42]; norm_num)
    (by norm_num)] at ht'_ineq
  have ht'_pos_r : (0 : ℝ) < (t' : ℝ) := Nat.cast_pos.mpr ht'_pos
  have h_mul : Real.exp 1 * 9 * ((t' : ℝ) ^ 2)⁻¹ * (t' : ℝ) ^ 2 ≤ 1 * (t' : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right ht'_ineq (by positivity)
  have h_cancel : Real.exp 1 * 9 * ((t' : ℝ) ^ 2)⁻¹ * (t' : ℝ) ^ 2 = Real.exp 1 * 9 := by
    field_simp
  linarith

/-- Concrete counterexample showing that the `2 ≤ k` hypothesis in Theorem 3.3
(`\label{th:LLSelectors}`, `main.tex` lines 325–330, Equation (16)) is necessary: at
`(k, n, d, p, w, t) = (1, 2, 1, 1, 3, 4)`, the selector parameter constraints
`1 ≤ p ≤ k ≤ n`, `1 ≤ d`, `1 ≤ w` and the denominator-positivity threshold
`(w - 1) * d + (w - 1) / 2 < t` (`3 < 4`) hold, both the repaired Theorem 3.3 inequality
(exponent `w`) and the verbatim Equation (16) inequality (exponent `w * (k - p + 1)`) hold
(`-e ≤ 1`), yet no `(1, 2, 1, 1, 3)`-selector of length `t = 4` exists because every
`1`-runlength vector of weight `3` requires length at least `(3 - 1) * 1 + 3 = 5 > 4`. -/
theorem counterexample_th_LLSelectors_k_one :
    let k : ℕ := 1
    let n : ℕ := 2
    let d : ℕ := 1
    let p : ℕ := 1
    let w : ℕ := 3
    let t : ℕ := 4
    1 ≤ p ∧ p ≤ k ∧ k ≤ n ∧ 1 ≤ d ∧ 1 ≤ w ∧
      ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ) ∧
      selectorLLLBoundLHS k n d p w t w ≤ 1 ∧
      selectorLLLBoundLHS k n d p w t (w * (k - p + 1)) ≤ 1 ∧
      ¬ ∃ M : Matrix (Fin t) (Fin n) Bool,
        IsWeightedRunlengthSelector k d p w M := by
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h10 : (1 : ℕ).choose 0 = 1 := by decide
  have h21 : (2 : ℕ).choose 1 = 2 := by decide
  have h11 : (1 : ℕ).choose 1 = 1 := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by norm_num, ?_, ?_, ?_⟩
  · rw [selectorLLLBoundLHS_eq_mul_pow _ _ _ _ _ _ _ (c := 1) (r := -1)
      (by
        rw [show (1 : ℕ) - 1 = 0 from rfl, show (2 : ℕ) - 1 = 1 from rfl, h10, h21, h11]
        norm_num)
      (by norm_num)]
    linarith
  · rw [selectorLLLBoundLHS_eq_mul_pow _ _ _ _ _ _ _ (c := 1) (r := -1)
      (by
        rw [show (1 : ℕ) - 1 = 0 from rfl, show (2 : ℕ) - 1 = 1 from rfl, h10, h21, h11]
        norm_num)
      (by norm_num)]
    linarith
  · rintro ⟨M, hM⟩
    rw [isWeightedRunlengthSelector_iff, isRunlengthSelector_iff] at hM
    have hrun := hM.1.1 (0 : Fin 2)
    have hwt := hM.2 (0 : Fin 2)
    have hlen := length_ge_of_isRunlengthVector hrun (by omega)
    omega

/-- Concrete counterexample showing that the denominator-positivity threshold
`(w - 1) * d + (w - 1) / 2 < t` in Theorem 3.3 (`\label{th:LLSelectors}`, `main.tex` lines
325–330, Equation (16)) is necessary: at `(k, n, d, p, w, t) = (2, 2, 1, 2, 3, 1)`, one has
`2 ≤ k ≤ n`, `1 ≤ d`, `1 ≤ p ≤ k`, `1 ≤ w`, and `1 ≤ t ≤ (w - 1) * d + (w - 1) / 2` (`1 ≤ 3`),
making the denominator `t - (w - 1) * d - (w - 1) / 2 = -2` negative; both the repaired and
unamended Equation (16) inequalities hold (`-2 * e ≤ 0 ≤ 1`), yet no `(2, 2, 1, 2, 3)`-selector
of length `t = 1` exists. -/
theorem counterexample_th_LLSelectors_neg_denom :
    let k : ℕ := 2
    let n : ℕ := 2
    let d : ℕ := 1
    let p : ℕ := 2
    let w : ℕ := 3
    let t : ℕ := 1
    2 ≤ k ∧ k ≤ n ∧ 1 ≤ d ∧ 1 ≤ p ∧ p ≤ k ∧ 1 ≤ w ∧ 1 ≤ t ∧
      (t : ℝ) ≤ ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 ∧
      selectorLLLBoundLHS k n d p w t w ≤ 1 ∧
      selectorLLLBoundLHS k n d p w t (w * (k - p + 1)) ≤ 1 ∧
      ¬ ∃ M : Matrix (Fin t) (Fin n) Bool,
        IsWeightedRunlengthSelector k d p w M := by
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h21 : (2 : ℕ).choose 1 = 2 := by decide
  have h22 : (2 : ℕ).choose 2 = 1 := by decide
  have h02 : (0 : ℕ).choose 2 = 0 := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by norm_num, ?_, ?_, ?_⟩
  · rw [selectorLLLBoundLHS_eq_mul_pow _ _ _ _ _ _ _ (c := 2) (r := -1)
      (by
        rw [show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl, h21, h22, h02]
        norm_num)
      (by norm_num)]
    linarith
  · rw [selectorLLLBoundLHS_eq_mul_pow _ _ _ _ _ _ _ (c := 2) (r := -1)
      (by
        rw [show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl, h21, h22, h02]
        norm_num)
      (by norm_num)]
    linarith
  · rintro ⟨M, hM⟩
    have hwt : hammingWeight (colVec M (0 : Fin 2)) = 3 := hM.2 (0 : Fin 2)
    have hle : hammingWeight (colVec M (0 : Fin 2)) ≤ 1 := hammingWeight_le (colVec M (0 : Fin 2))
    omega

/-! ### Lovász Local Lemma existence bounds for selectors (Theorem 3.3) -/

private def selectorPairEmb {n : ℕ} (S : Finset (Fin n)) :
    Finset (Fin n) ↪ Finset (Fin n) × Finset (Fin n) where
  toFun B₂ := (S \ B₂, B₂)
  inj' _ _ h := (Prod.mk.inj h).2

@[simp]
private lemma selectorPairEmb_apply {n : ℕ} (S B₂ : Finset (Fin n)) :
    selectorPairEmb S B₂ = (S \ B₂, B₂) :=
  rfl

private def selectorPairFinsetIn (k p : ℕ) {n : ℕ} (U : Finset (Fin n)) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  (U.powersetCard k).biUnion fun S ↦ (S.powersetCard (p - 1)).map (selectorPairEmb S)

private lemma mem_selectorPairFinsetIn {k p n : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k)
    {U : Finset (Fin n)} {x : Finset (Fin n) × Finset (Fin n)} :
    x ∈ selectorPairFinsetIn k p U ↔
      x.1 ⊆ U ∧ x.2 ⊆ U ∧ Disjoint x.1 x.2 ∧ x.1.card = k - p + 1 ∧ x.2.card = p - 1 := by
  rcases x with ⟨B₁, B₂⟩
  simp only [selectorPairFinsetIn, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_map,
    selectorPairEmb_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨S, ⟨hSU, hScard⟩, C, ⟨hCS, hCcard⟩, rfl, rfl⟩
    have hadd := Finset.card_sdiff_add_card_eq_card hCS
    refine ⟨Finset.sdiff_subset.trans hSU, hCS.trans hSU, disjoint_sdiff_self_left, ?_, hCcard⟩
    omega
  · rintro ⟨hB₁U, hB₂U, hdisj, hB₁card, hB₂card⟩
    refine ⟨B₁ ∪ B₂, ⟨Finset.union_subset hB₁U hB₂U, ?_⟩, B₂,
      ⟨Finset.subset_union_right, hB₂card⟩, ⟨Finset.union_sdiff_cancel_right hdisj, rfl⟩⟩
    rw [Finset.card_union_of_disjoint hdisj, hB₁card, hB₂card]
    omega

private lemma card_selectorPairFinsetIn (k p : ℕ) {n : ℕ} (U : Finset (Fin n)) :
    (selectorPairFinsetIn k p U).card = k.choose (p - 1) * U.card.choose k := by
  rw [selectorPairFinsetIn, Finset.card_biUnion]
  · have hsum :
        ∀ S ∈ U.powersetCard k,
          ((S.powersetCard (p - 1)).map (selectorPairEmb S)).card = k.choose (p - 1) := by
      intro S hS
      rw [Finset.card_map, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
      Nat.mul_comm]
  · intro S₁ _ S₂ _ hne
    change Disjoint ((S₁.powersetCard (p - 1)).map (selectorPairEmb S₁))
      ((S₂.powersetCard (p - 1)).map (selectorPairEmb S₂))
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨B₂, hB₂₁, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨B₂', hB₂₂, hEq⟩
    simp only [selectorPairEmb_apply, Prod.mk.injEq] at hEq
    rcases hEq with ⟨hdiff, hB_eq⟩
    subst hB_eq
    have hsub₁ : B₂' ⊆ S₁ := (Finset.mem_powersetCard.mp hB₂₁).1
    have hsub₂ : B₂' ⊆ S₂ := (Finset.mem_powersetCard.mp hB₂₂).1
    have hS_eq : S₁ = S₂ := by
      rw [← Finset.sdiff_union_of_subset hsub₁, ← Finset.sdiff_union_of_subset hsub₂, hdiff]
    exact hne hS_eq

private def selectorPairDigraph (n : ℕ) : Digraph (Finset (Fin n) × Finset (Fin n)) where
  Adj x y := ¬ Disjoint (x.1 ∪ x.2) (y.1 ∪ y.2)

private lemma card_outNeighborFinsetIn_selectorPairDigraph {k p n : ℕ}
    (hp : 1 ≤ p) (hpk : p ≤ k) (hkn : k ≤ n)
    {x : Finset (Fin n) × Finset (Fin n)}
    (hx : x ∈ selectorPairFinsetIn k p (Finset.univ : Finset (Fin n))) :
    ((selectorPairDigraph n).outNeighborFinsetIn
        (selectorPairFinsetIn k p (Finset.univ : Finset (Fin n))) x).card ≤
      k.choose (p - 1) * (n.choose k - (n - k).choose k) - 1 := by
  rcases (mem_selectorPairFinsetIn hp hpk).mp hx with ⟨_, _, hx_disj, hx₁, hx₂⟩
  have hx_card : (x.1 ∪ x.2).card = k := by
    rw [Finset.card_union_of_disjoint hx_disj, hx₁, hx₂]
    omega
  have hx_adj : (selectorPairDigraph n).Adj x x := by
    change ¬ Disjoint (x.1 ∪ x.2) (x.1 ∪ x.2)
    rw [Finset.disjoint_self_iff_empty]
    intro hempty
    rw [hempty, Finset.card_empty] at hx_card
    omega
  have hJ₀_iff :
      ∀ y : Finset (Fin n) × Finset (Fin n),
        y ∈ selectorPairFinsetIn k p (Finset.univ \ (x.1 ∪ x.2)) ↔
          y ∈ selectorPairFinsetIn k p (Finset.univ : Finset (Fin n)) ∧
            Disjoint (x.1 ∪ x.2) (y.1 ∪ y.2) := by
    intro y
    rw [mem_selectorPairFinsetIn hp hpk, mem_selectorPairFinsetIn hp hpk]
    simp only [Finset.subset_univ, true_and, Finset.subset_sdiff]
    rw [Finset.disjoint_union_right (s := x.1 ∪ x.2)]
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨⟨h3, h4, h5⟩, h1.symm, h2.symm⟩,
      fun ⟨⟨h3, h4, h5⟩, h1, h2⟩ ↦ ⟨h1.symm, h2.symm, h3, h4, h5⟩⟩
  have hJ₀_sub :
      selectorPairFinsetIn k p (Finset.univ \ (x.1 ∪ x.2)) ⊆
        selectorPairFinsetIn k p (Finset.univ : Finset (Fin n)) :=
    fun y hy ↦ ((hJ₀_iff y).mp hy).1
  have h_ins :
      insert x
        ((selectorPairDigraph n).outNeighborFinsetIn
          (selectorPairFinsetIn k p (Finset.univ : Finset (Fin n))) x) =
        selectorPairFinsetIn k p (Finset.univ : Finset (Fin n)) \
          selectorPairFinsetIn k p (Finset.univ \ (x.1 ∪ x.2)) := by
    ext y
    rw [Finset.mem_insert, Digraph.mem_outNeighborFinsetIn, Finset.mem_sdiff, hJ₀_iff]
    change y = x ∨
        (y ∈ selectorPairFinsetIn k p Finset.univ ∧ y ≠ x ∧ ¬ Disjoint (x.1 ∪ x.2) (y.1 ∪ y.2)) ↔
      y ∈ selectorPairFinsetIn k p Finset.univ ∧
        ¬ (y ∈ selectorPairFinsetIn k p Finset.univ ∧ Disjoint (x.1 ∪ x.2) (y.1 ∪ y.2))
    constructor
    · rintro (rfl | ⟨hyJ, _, hadj⟩)
      · exact ⟨hx, fun ⟨_, hdisj⟩ ↦ hx_adj hdisj⟩
      · exact ⟨hyJ, fun ⟨_, hdisj⟩ ↦ hadj hdisj⟩
    · rintro ⟨hyJ, hnot⟩
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hyJ, hyx, fun hdisj ↦ hnot ⟨hyJ, hdisj⟩⟩
  have h_part := Finset.card_sdiff_add_card_eq_card hJ₀_sub
  have hx_not_mem :
      x ∉ (selectorPairDigraph n).outNeighborFinsetIn
        (selectorPairFinsetIn k p (Finset.univ : Finset (Fin n))) x :=
    (selectorPairDigraph n).notMem_outNeighborFinsetIn_self _ x
  rw [← h_ins, Finset.card_insert_of_notMem hx_not_mem,
    card_selectorPairFinsetIn k p (Finset.univ \ (x.1 ∪ x.2)),
    card_selectorPairFinsetIn k p (Finset.univ : Finset (Fin n))] at h_part
  have hsdiff_card : (Finset.univ \ (x.1 ∪ x.2)).card = n - k := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (x.1 ∪ x.2))
    rw [hx_card, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  rw [hsdiff_card, Finset.card_univ, Fintype.card_fin] at h_part
  have h_sub :
      k.choose (p - 1) * (n.choose k - (n - k).choose k) =
        k.choose (p - 1) * n.choose k - k.choose (p - 1) * (n - k).choose k :=
    Nat.mul_sub _ _ _
  have h_le :
      ((selectorPairDigraph n).outNeighborFinsetIn
          (selectorPairFinsetIn k p (Finset.univ : Finset (Fin n))) x).card + 1 ≤
        k.choose (p - 1) * (n.choose k - (n - k).choose k) := by
    rw [h_sub]
    exact Nat.le_sub_of_add_le (le_of_eq h_part)
  exact Nat.le_sub_one_of_lt h_le

private abbrev SelectorCol (t d w : ℕ) : Type :=
  ↥(runlengthWeightFinset t d w)

private def selectorSampleMatrix {t n d w : ℕ} (ω : Fin n → SelectorCol t d w) :
    Matrix (Fin t) (Fin n) Bool :=
  fun i j ↦ (ω j).1 i

private noncomputable def selectorColMeasure (t d w : ℕ) : Measure (SelectorCol t d w) :=
  ((Fintype.card (SelectorCol t d w) : ℝ≥0∞))⁻¹ • Measure.count

private noncomputable def selectorMatrixMeasure (t n d w : ℕ) :
    Measure (Fin n → SelectorCol t d w) :=
  Measure.infinitePi (fun _ : Fin n ↦ selectorColMeasure t d w)

private lemma isProbabilityMeasure_selectorColMeasure {t d w : ℕ}
    (hw : 1 ≤ w) (ht : (w - 1) * d + w ≤ t) :
    IsProbabilityMeasure (selectorColMeasure t d w) := by
  constructor
  have huniv :
      (Set.univ : Set (SelectorCol t d w)) =
        ⋃ a ∈ (Finset.univ : Finset (SelectorCol t d w)), ({a} : Set (SelectorCol t d w)) := by
    ext a
    simp
  rw [selectorColMeasure, smul_apply, smul_eq_mul, huniv,
    measure_biUnion_finset
      (fun a _ a' _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun a _ ↦ measurableSet_singleton a)]
  simp only [Measure.count_singleton, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hpos : 0 < Fintype.card (SelectorCol t d w) := by
    rw [Fintype.card_coe]
    exact card_runlengthWeightFinset_pos hw ht
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hpos)) (ENNReal.natCast_ne_top _)

private lemma selectorMatrixMeasure_real_singleton {t n d w : ℕ}
    (hw : 1 ≤ w) (ht : (w - 1) * d + w ≤ t) (ω : Fin n → SelectorCol t d w) :
    (selectorMatrixMeasure t n d w).real {ω} =
      (((Fintype.card (SelectorCol t d w) : ℝ) ^ n))⁻¹ := by
  have : IsProbabilityMeasure (selectorColMeasure t d w) :=
    isProbabilityMeasure_selectorColMeasure hw ht
  rw [measureReal_def, selectorMatrixMeasure, Measure.infinitePi_singleton_of_fintype]
  simp [selectorColMeasure, Finset.prod_const]

private lemma selectorMatrixMeasure_real_apply {t n d w : ℕ}
    (hw : 1 ≤ w) (ht : (w - 1) * d + w ≤ t)
    (A : Set (Fin n → SelectorCol t d w)) :
    (selectorMatrixMeasure t n d w).real A =
      ((@Finset.filter (Fin n → SelectorCol t d w) (· ∈ A) (Classical.decPred _)
        Finset.univ).card : ℝ) /
        ((Fintype.card (SelectorCol t d w) : ℝ) ^ n) := by
  have : IsProbabilityMeasure (selectorColMeasure t d w) :=
    isProbabilityMeasure_selectorColMeasure hw ht
  have : IsProbabilityMeasure (selectorMatrixMeasure t n d w) := by
    rw [selectorMatrixMeasure]
    infer_instance
  let F : Finset (Fin n → SelectorCol t d w) :=
    @Finset.filter (Fin n → SelectorCol t d w) (· ∈ A) (Classical.decPred _) Finset.univ
  have hA : A = ⋃ ω ∈ F, ({ω} : Set (Fin n → SelectorCol t d w)) := by
    ext ω
    simp [F]
  nth_rw 1 [hA]
  rw [measureReal_biUnion_finset
    (fun ω _ ω' _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun ω _ ↦ measurableSet_singleton ω)]
  simp_rw [selectorMatrixMeasure_real_singleton hw ht, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]
  rfl

private def selectorBadEvent (t d w : ℕ) {n : ℕ}
    (x : Finset (Fin n) × Finset (Fin n)) : Set (Fin n → SelectorCol t d w) :=
  {ω | ∀ c ∈ x.1, ¬ IsColIsolatedIn (selectorSampleMatrix ω) (x.1 ∪ x.2) c}

private lemma isEventDependencyDigraph_selectorPairDigraph {t n d w : ℕ}
    (hw : 1 ≤ w) (ht : (w - 1) * d + w ≤ t) :
    IsEventDependencyDigraph (selectorPairDigraph n) (selectorBadEvent t d w)
      (selectorMatrixMeasure t n d w) := by
  have : IsProbabilityMeasure (selectorColMeasure t d w) :=
    isProbabilityMeasure_selectorColMeasure hw ht
  let Ξ : Fin n → (Fin n → SelectorCol t d w) → SelectorCol t d w := fun j ω ↦ ω j
  refine isEventDependencyDigraph_of_blockSigma (Ξ := Ξ)
    (fun j ↦ measurable_pi_apply j)
    (TauCeti.Probability.iIndepFun_eval_infinitePi _)
    (fun x : Finset (Fin n) × Finset (Fin n) ↦ ((x.1 ∪ x.2 : Finset (Fin n)) : Set (Fin n)))
    (fun x ↦ ?_)
    (fun x y _ hnd ↦ Finset.disjoint_coe.not.mp hnd)
  rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
  let T : Set (↥(x.1 ∪ x.2) → SelectorCol t d w) :=
    {r | ∀ c : ↥(x.1 ∪ x.2), c.1 ∈ x.1 →
      ¬ ∃ i : Fin t, (r c).1 i = true ∧ ∀ c' : ↥(x.1 ∪ x.2), c'.1 ≠ c.1 → (r c').1 i = false}
  refine ⟨T, (Set.to_countable T).measurableSet, ?_⟩
  ext ω
  simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, selectorBadEvent, isColIsolatedIn_iff,
    selectorSampleMatrix, Finset.restrict_def, Ξ, Subtype.forall]
  exact ⟨fun h c hc ↦ h c (Finset.mem_union_left x.2 hc) hc, fun h c _ hc ↦ h c hc⟩

private def selectorSplitColEquiv {n : ℕ} (c₀ : Fin n) (α : Type*) :
    (Fin n → α) ≃ ({j : Fin n // j ≠ c₀} → α) × α where
  toFun ω := (fun j ↦ ω j.1, ω c₀)
  invFun p j := if h : j = c₀ then p.2 else p.1 ⟨j, h⟩
  left_inv ω := by
    ext j
    by_cases h : j = c₀ <;> simp [h]
  right_inv := by
    rintro ⟨r, a⟩
    ext j
    · simp [j.2]
    · simp

private lemma card_selectorCol_support_subset_le {t d w : ℕ} (U : Finset (Fin t)) :
    (Finset.univ.filter (fun a : SelectorCol t d w ↦ supportFinset a.1 ⊆ U)).card ≤
      U.card.choose w := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun a : SelectorCol t d w ↦ supportFinset a.1) ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    have hcard : (supportFinset a.1).card = w := by
      rw [← hammingWeight_def]
      exact (mem_runlengthWeightFinset.mp a.2).1
    exact ⟨ha, hcard⟩
  · intro a₁ _ a₂ _ hEq
    exact Subtype.ext (supportFinset_inj hEq)

private lemma card_covered_single_col_le {t n d w : ℕ}
    (c₀ : Fin n) {B : Finset (Fin n)} (hc₀B : c₀ ∉ B) :
    (Finset.univ.filter (fun ω : Fin n → SelectorCol t d w ↦
        supportFinset (ω c₀).1 ⊆ B.biUnion (fun j ↦ supportFinset (ω j).1))).card ≤
      Fintype.card ({j : Fin n // j ≠ c₀} → SelectorCol t d w) * (w * B.card).choose w := by
  let Rest := {j : Fin n // j ≠ c₀} → SelectorCol t d w
  let U : Rest → Finset (Fin t) := fun r ↦
    B.attach.biUnion (fun j ↦ supportFinset (r ⟨j.1, fun hEq ↦ hc₀B (hEq ▸ j.2)⟩).1)
  have hU_eq : ∀ ω : Fin n → SelectorCol t d w,
      B.biUnion (fun j ↦ supportFinset (ω j).1) = U (fun j ↦ ω j.1) := by
    intro ω
    ext i
    simp [U]
  have hU_card : ∀ r : Rest, (U r).card ≤ w * B.card := by
    intro r
    calc
      (U r).card ≤ ∑ j ∈ B.attach,
          (supportFinset (r ⟨j.1, fun hEq ↦ hc₀B (hEq ▸ j.2)⟩).1).card :=
        Finset.card_biUnion_le
      _ = ∑ _j ∈ B.attach, w := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hammingWeight_def]
        exact (mem_runlengthWeightFinset.mp (r ⟨j.1, fun hEq ↦ hc₀B (hEq ▸ j.2)⟩).2).1
      _ = w * B.card := by
        rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, Nat.mul_comm]
  let E : Finset (Rest × SelectorCol t d w) :=
    (Finset.univ : Finset Rest).biUnion (fun r ↦
      ({r} : Finset Rest) ×ˢ
        Finset.univ.filter (fun a : SelectorCol t d w ↦ supportFinset a.1 ⊆ U r))
  have h_inj :
      (Finset.univ.filter (fun ω : Fin n → SelectorCol t d w ↦
        supportFinset (ω c₀).1 ⊆ B.biUnion (fun j ↦ supportFinset (ω j).1))).card ≤ E.card := by
    refine Finset.card_le_card_of_injOn (selectorSplitColEquiv c₀ (SelectorCol t d w)) ?_ ?_
    · intro ω hω
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rw [hU_eq ω] at hω
      simp only [E, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_singleton, Finset.mem_filter]
      exact ⟨fun j ↦ ω j.1, rfl, hω⟩
    · intro ω₁ _ ω₂ _ hEq
      exact (selectorSplitColEquiv c₀ (SelectorCol t d w)).injective hEq
  calc
    (Finset.univ.filter (fun ω : Fin n → SelectorCol t d w ↦
        supportFinset (ω c₀).1 ⊆ B.biUnion (fun j ↦ supportFinset (ω j).1))).card
      ≤ E.card := h_inj
    _ ≤ ∑ r ∈ (Finset.univ : Finset Rest),
        (({r} : Finset Rest) ×ˢ
          Finset.univ.filter (fun a : SelectorCol t d w ↦ supportFinset a.1 ⊆ U r)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ (Finset.univ : Finset Rest), (w * B.card).choose w := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [Finset.card_product, Finset.card_singleton, one_mul]
      exact le_trans (card_selectorCol_support_subset_le (U r))
        (Nat.choose_le_choose w (hU_card r))
    _ = Fintype.card Rest * (w * B.card).choose w := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma measureReal_selectorBadEvent_le {k p t n d w : ℕ}
    (hp : 1 ≤ p) (hpk : p ≤ k) (hk : 2 ≤ k) (hw : 1 ≤ w)
    (hab : w * (k - 1) ≤ t - (w - 1) * d)
    {x : Finset (Fin n) × Finset (Fin n)}
    (hx : x ∈ selectorPairFinsetIn k p (Finset.univ : Finset (Fin n))) :
    (selectorMatrixMeasure t n d w).real (selectorBadEvent t d w x) ≤
      (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
        ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w := by
  have ht : (w - 1) * d + w ≤ t := by
    have hk1 : 1 ≤ k - 1 := by omega
    have hw_le : w ≤ w * (k - 1) := by
      simpa using Nat.mul_le_mul_left w hk1
    omega
  rcases (mem_selectorPairFinsetIn hp hpk).mp hx with ⟨_, _, hx_disj, hx₁, hx₂⟩
  have hx₁_pos : 0 < x.1.card := by omega
  rcases Finset.card_pos.mp hx₁_pos with ⟨c₀, hc₀⟩
  let B : Finset (Fin n) := (x.1 ∪ x.2).erase c₀
  have hc₀B : c₀ ∉ B := Finset.notMem_erase c₀ (x.1 ∪ x.2)
  have hB_card : B.card = k - 1 := by
    have hc₀_union : c₀ ∈ x.1 ∪ x.2 := Finset.mem_union_left x.2 hc₀
    change ((x.1 ∪ x.2).erase c₀).card = k - 1
    rw [Finset.card_erase_of_mem hc₀_union, Finset.card_union_of_disjoint hx_disj, hx₁, hx₂]
    omega
  have h_sub :
      @Finset.filter (Fin n → SelectorCol t d w) (· ∈ selectorBadEvent t d w x)
        (Classical.decPred _) Finset.univ ⊆
      Finset.univ.filter (fun ω : Fin n → SelectorCol t d w ↦
        supportFinset (ω c₀).1 ⊆ B.biUnion (fun j ↦ supportFinset (ω j).1)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    have hnot_iso : ¬ IsColIsolatedIn (selectorSampleMatrix ω) (x.1 ∪ x.2) c₀ := hω c₀ hc₀
    rw [isColIsolatedIn_iff] at hnot_iso
    push Not at hnot_iso
    intro i hi
    have hi_true : selectorSampleMatrix ω i c₀ = true := by
      simpa [selectorSampleMatrix] using mem_supportFinset.mp hi
    rcases hnot_iso i hi_true with ⟨c', hc'_union, hc'_ne, hc'_not_false⟩
    rw [Finset.mem_biUnion]
    refine ⟨c', Finset.mem_erase.mpr ⟨hc'_ne, hc'_union⟩, ?_⟩
    rw [mem_supportFinset]
    exact Bool.eq_true_of_not_eq_false hc'_not_false
  have h_card_le :
      ((@Finset.filter (Fin n → SelectorCol t d w) (· ∈ selectorBadEvent t d w x)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤
      (Fintype.card ({j : Fin n // j ≠ c₀} → SelectorCol t d w) : ℝ) *
        ((w * (k - 1)).choose w : ℝ) := by
    have h_nat := le_trans (Finset.card_le_card h_sub) (card_covered_single_col_le c₀ hc₀B)
    rw [hB_card] at h_nat
    exact_mod_cast h_nat
  have h_pow_eq :
      ((Fintype.card (SelectorCol t d w) : ℝ) ^ n) =
        (Fintype.card ({j : Fin n // j ≠ c₀} → SelectorCol t d w) : ℝ) *
          (Fintype.card (SelectorCol t d w) : ℝ) := by
    have h_fintype :
        Fintype.card (SelectorCol t d w) ^ n =
          Fintype.card ({j : Fin n // j ≠ c₀} → SelectorCol t d w) *
            Fintype.card (SelectorCol t d w) := by
      calc
        Fintype.card (SelectorCol t d w) ^ n
          = Fintype.card (Fin n → SelectorCol t d w) := by
            simp
        _ = Fintype.card (({j : Fin n // j ≠ c₀} → SelectorCol t d w) × SelectorCol t d w) :=
          Fintype.card_congr (selectorSplitColEquiv c₀ (SelectorCol t d w))
        _ = Fintype.card ({j : Fin n // j ≠ c₀} → SelectorCol t d w) *
            Fintype.card (SelectorCol t d w) :=
          Fintype.card_prod _ _
    exact_mod_cast h_fintype
  have h_col_card :
      Fintype.card (SelectorCol t d w) = (t - (w - 1) * d).choose w := by
    rw [Fintype.card_coe, card_runlengthWeightFinset]
  have h_col_pos : 0 < Fintype.card (SelectorCol t d w) := by
    rw [Fintype.card_coe]
    exact card_runlengthWeightFinset_pos hw ht
  have : Nonempty (SelectorCol t d w) := Fintype.card_pos_iff.mp h_col_pos
  have h_rest_pos : (0 : ℝ) < Fintype.card ({j : Fin n // j ≠ c₀} → SelectorCol t d w) := by
    exact_mod_cast Fintype.card_pos
  have h_ratio_le :
      (selectorMatrixMeasure t n d w).real (selectorBadEvent t d w x) ≤
        ((w * (k - 1)).choose w : ℝ) / ((t - (w - 1) * d).choose w : ℝ) := by
    rw [selectorMatrixMeasure_real_apply hw ht, h_pow_eq]
    calc
      ((@Finset.filter (Fin n → SelectorCol t d w) (· ∈ selectorBadEvent t d w x)
          (Classical.decPred _) Finset.univ).card : ℝ) /
        ((Fintype.card ({j : Fin n // j ≠ c₀} → SelectorCol t d w) : ℝ) *
          (Fintype.card (SelectorCol t d w) : ℝ))
        ≤ ((Fintype.card ({j : Fin n // j ≠ c₀} → SelectorCol t d w) : ℝ) *
            ((w * (k - 1)).choose w : ℝ)) /
          ((Fintype.card ({j : Fin n // j ≠ c₀} → SelectorCol t d w) : ℝ) *
            (Fintype.card (SelectorCol t d w) : ℝ)) := by
          gcongr
      _ = ((w * (k - 1)).choose w : ℝ) / ((t - (w - 1) * d).choose w : ℝ) := by
          rw [mul_div_mul_left _ _ (ne_of_gt h_rest_pos), h_col_card]
  have hca : w ≤ w * (k - 1) := by
    simpa using Nat.mul_le_mul_left w (show 1 ≤ k - 1 by omega)
  have h_binom := choose_div_choose_le_pow hca hab
  have h_cast_a : ((w * (k - 1) : ℕ) : ℝ) = (w : ℝ) * ((k : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have h_cast_b : ((t - (w - 1) * d : ℕ) : ℝ) = (t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub hw, Nat.cast_one]
  rw [h_cast_a, h_cast_b] at h_binom
  exact le_trans h_ratio_le h_binom

theorem choose_sub_choose_pos {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n - k).choose k < n.choose k := by
  rcases n with _ | n
  · omega
  · rcases k with _ | k
    · omega
    · rw [Nat.choose_succ_succ' n k]
      have h1 : (n + 1 - (k + 1)).choose (k + 1) ≤ n.choose (k + 1) :=
        Nat.choose_le_choose (k + 1) (by omega)
      have h2 : 0 < n.choose k := Nat.choose_pos (by omega)
      omega

/-- Repaired Theorem 3.3 (`\label{th:LLSelectors}`, `main.tex` lines 325–348): for `1 ≤ p ≤ k ≤ n`
with `2 ≤ k`, `1 ≤ w`, and `(w - 1) * d + (w - 1) / 2 < t`, if
$$e \binom{k}{p - 1} \left[\binom{n}{k} - \binom{n - k}{k}\right]
  \left(\frac{w (k - 1) - \frac{w - 1}{2}}{t - (w - 1) d - \frac{w - 1}{2}}\right)^w \le 1,$$
then there exists a `(k, n, d, p, w)`-selector `M : Matrix (Fin t) (Fin n) Bool` of length `t`. -/
theorem exists_isWeightedRunlengthSelector_of_lll_bound {k d p w t n : ℕ}
    (hp : 1 ≤ p) (hpk : p ≤ k) (hkn : k ≤ n) (hk : 2 ≤ k) (hw : 1 ≤ w)
    (ht : ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ))
    (hlll :
      Real.exp 1 * (k.choose (p - 1) : ℝ) *
        ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) *
        (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
          ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w ≤ 1) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSelector k d p w M := by
  have h_choose_p_pos : 1 ≤ k.choose (p - 1) := Nat.choose_pos (by omega)
  have h_choose_n_lt : (n - k).choose k < n.choose k := choose_sub_choose_pos (by omega) hkn
  have h_deg_pos : 1 ≤ k.choose (p - 1) * (n.choose k - (n - k).choose k) :=
    Nat.mul_pos h_choose_p_pos (by omega)
  have h_deg_real_ge :
      (1 : ℝ) ≤ (k.choose (p - 1) : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) := by
    have hcast :
        ((k.choose (p - 1) * (n.choose k - (n - k).choose k) : ℕ) : ℝ) =
          (k.choose (p - 1) : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub (le_of_lt h_choose_n_lt)]
    rw [← hcast]; exact_mod_cast h_deg_pos
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9; norm_num at h; linarith
  have hF_gt_one :
      (1 : ℝ) < Real.exp 1 * (k.choose (p - 1) : ℝ) *
        ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) := by
    calc (1 : ℝ) < 2 * 1 := by norm_num
      _ ≤ Real.exp 1 * ((k.choose (p - 1) : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ))) :=
        mul_le_mul (le_of_lt hexp_gt) h_deg_real_ge zero_le_one (by positivity)
      _ = _ := by ring
  have hden_pos : (0 : ℝ) < (t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2 := by linarith
  have hab : w * (k - 1) ≤ t - (w - 1) * d := by
    by_contra hgt
    have hle_nat : t ≤ (w - 1) * d + w * (k - 1) := by omega
    have hle_real : (t : ℝ) ≤ ((w : ℝ) - 1) * (d : ℝ) + (w : ℝ) * ((k : ℝ) - 1) := by
      have hcast : (((w - 1) * d + w * (k - 1) : ℕ) : ℝ) =
          ((w : ℝ) - 1) * (d : ℝ) + (w : ℝ) * ((k : ℝ) - 1) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hw,
          Nat.cast_sub (by omega), Nat.cast_one]
      rw [← hcast]; exact_mod_cast hle_nat
    have hpow_ge : (1 : ℝ) ≤
        (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
          ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w :=
      one_le_pow₀ ((one_le_div hden_pos).mpr (by linarith))
    have hprod_gt :=
      mul_le_mul_of_nonneg_left hpow_ge (le_of_lt (lt_trans zero_lt_one hF_gt_one))
    linarith
  have ht_len : (w - 1) * d + w ≤ t := by
    have : w ≤ w * (k - 1) := by simpa using Nat.mul_le_mul_left w (show 1 ≤ k - 1 by omega)
    omega
  have : IsProbabilityMeasure (selectorColMeasure t d w) :=
    isProbabilityMeasure_selectorColMeasure hw ht_len
  have : IsProbabilityMeasure (selectorMatrixMeasure t n d w) := by
    rw [selectorMatrixMeasure]; infer_instance
  let J := selectorPairFinsetIn k p (Finset.univ : Finset (Fin n))
  let p_prob : ℝ :=
    (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
      ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^ w
  let d_deg : ℕ := k.choose (p - 1) * (n.choose k - (n - k).choose k) - 1
  have hd_cast : (d_deg : ℝ) + 1 =
      (k.choose (p - 1) : ℝ) * ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) := by
    dsimp [d_deg]
    rw [Nat.cast_sub h_deg_pos, Nat.cast_one, sub_add_cancel, Nat.cast_mul,
      Nat.cast_sub (le_of_lt h_choose_n_lt)]
  rcases exists_forall_notMem_of_symmetric_lovasz_local_lemma
      (isEventDependencyDigraph_selectorPairDigraph hw ht_len)
      (J := J) (p := p_prob) (d := d_deg)
      (fun x hx ↦ measureReal_selectorBadEvent_le hp hpk hk hw hab hx)
      (fun x hx ↦ card_outNeighborFinsetIn_selectorPairDigraph hp hpk hkn hx)
      (by rw [hd_cast]; linarith) with ⟨ω, hω⟩
  refine ⟨selectorSampleMatrix ω, ?_⟩
  rw [isWeightedRunlengthSelector_iff, isRunlengthSelector_iff_forall_disjoint_pairs hp hpk]
  refine ⟨⟨fun j ↦ (mem_runlengthWeightFinset.mp (ω j).2).2, ?_⟩,
    fun j ↦ (mem_runlengthWeightFinset.mp (ω j).2).1⟩
  intro B₁ B₂ hdisj hB₁ hB₂
  have hmem : (B₁, B₂) ∈ J :=
    (mem_selectorPairFinsetIn hp hpk).mpr
      ⟨Finset.subset_univ B₁, Finset.subset_univ B₂, hdisj, hB₁, hB₂⟩
  have hnot : ω ∉ selectorBadEvent t d w (B₁, B₂) := hω (B₁, B₂) hmem
  simp only [selectorBadEvent, Set.mem_ofPred_eq, not_forall, not_not] at hnot
  rcases hnot with ⟨c, hc, hiso⟩
  exact ⟨c, hc, hiso⟩

/-- In the superimposed-code regime `p = k`, the paper's exponent `w * (k - p + 1)` equals `w`,
so Equation (16) of Theorem 3.3 (`\label{eq:LLSelBound}`, `main.tex` line 328) holds verbatim. -/
theorem exists_isWeightedRunlengthSelector_self_of_llSelBound {k d p w t n : ℕ}
    (hpk_eq : p = k) (hk : 2 ≤ k) (hkn : k ≤ n) (hw : 1 ≤ w)
    (ht : ((w : ℝ) - 1) * (d : ℝ) + ((w : ℝ) - 1) / 2 < (t : ℝ))
    (hlll :
      Real.exp 1 * (k.choose (p - 1) : ℝ) *
        ((n.choose k : ℝ) - ((n - k).choose k : ℝ)) *
        (((w : ℝ) * ((k : ℝ) - 1) - ((w : ℝ) - 1) / 2) /
          ((t : ℝ) - ((w : ℝ) - 1) * (d : ℝ) - ((w : ℝ) - 1) / 2)) ^
          (w * (k - p + 1)) ≤ 1) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsWeightedRunlengthSelector k d p w M := by
  subst hpk_eq
  simp only [Nat.sub_self, Nat.zero_add, Nat.mul_one] at hlll
  exact exists_isWeightedRunlengthSelector_of_lll_bound (by omega) le_rfl hkn hk hw ht hlll

end Papers.arxiv_2208_14066

end
