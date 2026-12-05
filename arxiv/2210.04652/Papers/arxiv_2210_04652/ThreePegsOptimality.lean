module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerold Jäger, Frank Drewes, "Optimal
   Strategies for Static Black-Peg AB Game With Two and Three Pegs", arXiv:2210.04652 (v1),
   https://arxiv.org/abs/2210.04652v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04652.ThreePegsFeasibility
public import Papers.arxiv_2210_04652.ThreePegsLemmas

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Optimality of the `⌊(3c - 1) / 2⌋`-Strategy for Three Pegs

This file completes the optimality proof for the Static Black-Peg AB Game with `p = 3` pegs and
`c ≥ 4` colors under standard Lean axioms.

We first establish that the color threshold `5 ≤ c` in `lem2f_missing_ne_and_mem` is sharp using
the feasible `4`-color strategy `exampleFourColors`, and give a conceptual counting proof that every
feasible `3`-peg `4`-color strategy requires at least `4` main questions (`s(3, 4) = 5`).

For general `c`, we prove the peg-once counting inequalities relating the once-color counts
`(onceColors S i).card` on the three pegs to `(typedQuestions S spec111).card`,
`(twoOneQuestions S).card`, and `S.length`. Combining these universal counting bounds with the
restricted-peg lower bounds for even and odd `c ≥ 5` and the normal-form upper bounds from
`ThreePegsNormalForms` and `ThreePegsLemmas`, we prove that every feasible `3`-peg strategy for
`c ≥ 4` has at least `⌊(3 * (c : ℚ) - 1) / 2⌋₊ - 1` main questions. Consequently,
`strategyThreePegs c` is both feasible and optimal, and `optimalStrategyNum 3 c =
⌊(3 * (c : ℚ) - 1) / 2⌋₊` for all `c ≥ 4`.

## Main declarations

* `Papers.arxiv_2210_04652.lem2f_counterexample_fourColors`: sharpness of the hypothesis `5 ≤ c`
  in `lem2f_missing_ne_and_mem` witnessed by `exampleFourColors` at `c = 4`.
* `Papers.arxiv_2210_04652.length_ge_four_of_isFeasible_threePegs_fourColors`,
  `Papers.arxiv_2210_04652.not_exists_isFeasible_threePegs_fourColors_kThree`,
  `Papers.arxiv_2210_04652.isOptimal_baseThreePegs4`,
  `Papers.arxiv_2210_04652.optimalStrategyNum_three_four`: `4`-question lower bound and optimality
  for `p = 3` and `c = 4`.
* `Papers.arxiv_2210_04652.two_mul_oneOneOne_add_twoOne_le_onceColors_sum`,
  `Papers.arxiv_2210_04652.onceColors_sum_le_length_add_two_mul_oneOneOne_add_twoOne`,
  `Papers.arxiv_2210_04652.obs4_onceColors_sum_sub_le_length`: peg-once counting inequalities and
  non-truncation guard for `3`-peg strategies.
* `Papers.arxiv_2210_04652.claim1_even_missing_color`,
  `Papers.arxiv_2210_04652.claim2_even_no_missing_color`,
  `Papers.arxiv_2210_04652.claim3_odd_missing_color`,
  `Papers.arxiv_2210_04652.claim4_odd_no_missing_color`: single-peg once-color lower bounds for
  even and odd `c ≥ 5`.
* `Papers.arxiv_2210_04652.length_ge_of_isFeasible_threePegs_ge_five`,
  `Papers.arxiv_2210_04652.length_ge_of_isFeasible_threePegs`: main `⌊(3c - 1) / 2⌋₊ - 1` lower
  bound on the number of main questions of any feasible `3`-peg strategy for `c ≥ 5` and `c ≥ 4`.
* `Papers.arxiv_2210_04652.isOptimal_strategyThreePegs`,
  `Papers.arxiv_2210_04652.strategyThreePegs_feasible_and_optimal`,
  `Papers.arxiv_2210_04652.optimalStrategyNum_three`: optimality of `strategyThreePegs c` and
  exact formula `s(3, c) = ⌊(3c - 1) / 2⌋₊` for all `c ≥ 4`.
* `Papers.arxiv_2210_04652.isOptimal_baseThreePegs5`–
  `Papers.arxiv_2210_04652.isOptimal_baseThreePegs9`,
  `Papers.arxiv_2210_04652.strategyThreePegs_iterated_benchmark`: optimality of the remaining base
  strategies and concrete benchmarks in the iterated `s ≥ 2` regime (`c = 16, 17`).

## Source correspondence

* Section 4.1, Theorem 2 (`\label{thp3}`, lines 1882–1888): `isOptimal_strategyThreePegs`,
  `strategyThreePegs_feasible_and_optimal`, `optimalStrategyNum_three`.
* Section 4.3, Lemma 2(f) remark (lines 2302–2307): `lem2f_counterexample_fourColors`.
* Section 4.3, `c = 4` optimality (lines 3299–3302):
  `length_ge_four_of_isFeasible_threePegs_fourColors`,
  `not_exists_isFeasible_threePegs_fourColors_kThree`, `isOptimal_baseThreePegs4`,
  `optimalStrategyNum_three_four`.
* Section 4.3, Observation 4 (`\label{lrel}`, lines 3318–3327):
  `two_mul_oneOneOne_add_twoOne_le_onceColors_sum`,
  `onceColors_sum_le_length_add_two_mul_oneOneOne_add_twoOne`,
  `obs4_onceColors_sum_sub_le_length`.
* Section 4.3, Claims 1–4 (`\label{claim missing color}`, lines 3345–3378 and
  3479–3510): `claim1_even_missing_color`, `claim2_even_no_missing_color`,
  `claim3_odd_missing_color`, `claim4_odd_no_missing_color`.
* Section 4.3, main optimality case analysis (`\label{heven}`, lines 3380–3637):
  `length_ge_of_isFeasible_threePegs_ge_five`, `length_ge_of_isFeasible_threePegs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_04652

/-! ### Sharpness of `5 ≤ c` in `lem2f_missing_ne_and_mem` -/

/-- Sharpness of the color bound `5 ≤ c` in `lem2f_missing_ne_and_mem`: for `c = 4`, the strategy
`exampleFourColors` is feasible, its fourth question `q = (3 | 0 | 2)` belongs to
`typedQuestions exampleFourColors spec11Star`, color `2` is missing on peg `0`, and color `1` is
missing on peg `1`, yet `q 0 ≠ 1`, `q 1 ≠ 2`, and `{q 0, q 1, 2, 1}` are four pairwise distinct
colors in `Fin 4`. -/
theorem lem2f_counterexample_fourColors :
    let q : Codeword 3 4 := codeword3 3 0 2 (by decide) (by decide) (by decide)
    IsFeasible exampleFourColors ∧
      q ∈ typedQuestions exampleFourColors spec11Star ∧
      (2 : Fin 4) ∈ missingColors exampleFourColors 0 ∧
      (1 : Fin 4) ∈ missingColors exampleFourColors 1 ∧
      q 0 ≠ 1 ∧ q 1 ≠ 2 ∧
      ({q 0, q 1, (2 : Fin 4), (1 : Fin 4)} : Finset (Fin 4)).card = 4 :=
  ⟨isFeasible_exampleFourColors, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Optimality for Three Pegs and Four Colors (`p = 3, c = 4`) -/

private lemma card_missingColors_le_one_fourColors {S : Strategy 3 4} (hS : IsFeasible S)
    (i : Fin 3) : (missingColors S i).card ≤ 1 := by
  have hzero : ∀ {T : Strategy 3 4}, IsFeasible T → (missingColors T 0).card ≤ 1 := by
    intro T hT
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    have hRcard : 1 < ((Finset.univ : Finset (Fin 4)) \ {a, b}).card := by
      have hsub : ({a, b} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.card_sdiff_add_card_eq_card hsub
      have hpair : ({a, b} : Finset (Fin 4)).card = 2 := Finset.card_pair hab
      have huniv : (Finset.univ : Finset (Fin 4)).card = 4 := Fintype.card_fin 4
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hRcard
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hx hy
    let s₁ := codeword3 a x y (Ne.symm hx.1) (Ne.symm hy.1) hxy
    let s₂ := codeword3 b x y (Ne.symm hx.2) (Ne.symm hy.2) hxy
    have hne : s₁ ≠ s₂ := fun h ↦ hab (by simpa [s₁, s₂] using congrArg (fun q ↦ q 0) h)
    refine not_isFeasible_of_ne_of_blackPegs_eq hne (fun q hq ↦ ?_) hT
    have hqa : q 0 ≠ a := pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp ha) q hq
    have hqb : q 0 ≠ b := pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hb) q hq
    rw [blackPegs_three, blackPegs_three]
    dsimp only [s₁, s₂]
    simp only [codeword3_zero, codeword3_one, codeword3_two, hqa, hqb, ↓reduceIte]
    split_ifs <;> rfl
  simpa using hzero ((isFeasible_permutePegsStrategy_iff (Equiv.swap 0 i) S).mpr hS)

private lemma pegColorCount_le_one_of_length_three_fourColors {T : Strategy 3 4}
    (hT : IsFeasible T) (hlen : T.length = 3) (i : Fin 3) (col : Fin 4) :
    pegColorCount T i col ≤ 1 := by
  have hm : (missingColors T i).card ≤ 1 := card_missingColors_le_one_fourColors hT i
  have hb := missingColors_card_add_onceColors_card_le T i
  have hge := length_ge_once_add_two_mul_ge_two T i
  rw [hlen] at hge
  have hcard_union : (missingColors T i ∪ onceColors T i).card = Fintype.card (Fin 4) := by
    rw [Finset.card_union_of_disjoint (disjoint_missingColors_onceColors T i), Fintype.card_fin]
    omega
  have huniv : missingColors T i ∪ onceColors T i = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard_union])
  have hmem : col ∈ missingColors T i ∪ onceColors T i := huniv ▸ Finset.mem_univ col
  rw [Finset.mem_union, mem_missingColors_iff, mem_onceColors_iff] at hmem
  omega

/-- Every feasible strategy for `p = 3` pegs and `c = 4` colors has at least `4` main questions. -/
theorem length_ge_four_of_isFeasible_threePegs_fourColors {S : Strategy 3 4}
    (hS : IsFeasible S) : 4 ≤ S.length := by
  by_contra hlt
  let q₀ : Codeword 3 4 := codeword3 0 1 2 (by decide) (by decide) (by decide)
  let T : Strategy 3 4 := List.replicate (3 - S.length) q₀ ++ S
  have hT : IsFeasible T := hS.mono fun _ hq ↦ List.mem_append_right _ hq
  have hTlen : T.length = 3 := by simp [T]; omega
  have hpeg : ∀ i : Fin 3, ∀ col : Fin 4, pegColorCount T i col ≤ 1 :=
    fun i col ↦ pegColorCount_le_one_of_length_three_fourColors hT hTlen i col
  rcases hTeq : T with _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, _ | _⟩⟩⟩
  · simp [hTeq] at hTlen
  · simp [hTeq] at hTlen
  · simp [hTeq] at hTlen
  · rw [hTeq] at hT hpeg
    have hsum_le : ∀ s : Codeword 3 4,
        blackPegs q₁ s + blackPegs q₂ s + blackPegs q₃ s ≤ 3 := by
      intro s
      have h0 := hpeg 0 (s 0)
      have h1 := hpeg 1 (s 1)
      have h2 := hpeg 2 (s 2)
      simp only [pegColorCount_cons, pegColorCount_nil, zero_add] at h0 h1 h2
      rw [blackPegs_three, blackPegs_three, blackPegs_three]
      omega
    let f : Codeword 3 4 → {v : Fin 4 × Fin 4 × Fin 4 // v.1.1 + v.2.1.1 + v.2.2.1 ≤ 3} :=
      fun s ↦ ⟨(⟨blackPegs q₁ s, (blackPegs_le q₁ s).trans_lt (by decide)⟩,
        ⟨blackPegs q₂ s, (blackPegs_le q₂ s).trans_lt (by decide)⟩,
        ⟨blackPegs q₃ s, (blackPegs_le q₃ s).trans_lt (by decide)⟩), hsum_le s⟩
    have hfinj : Function.Injective f := by
      intro s₁ s₂ heq
      have h1 : blackPegs q₁ s₁ = blackPegs q₁ s₂ :=
        congrArg (fun x ↦ x.1.1.1) heq
      have h2 : blackPegs q₂ s₁ = blackPegs q₂ s₂ :=
        congrArg (fun x ↦ x.1.2.1.1) heq
      have h3 : blackPegs q₃ s₁ = blackPegs q₃ s₂ :=
        congrArg (fun x ↦ x.1.2.2.1) heq
      refine hT.eq_of_blackPegs_eq fun q hq ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have hcard_le := Fintype.card_le_of_injective f hfinj
    have hcard_dom : Fintype.card (Codeword 3 4) = 24 := by
      simp [Fintype.card_embedding_eq]
    have hcard_cod :
        Fintype.card {v : Fin 4 × Fin 4 × Fin 4 // v.1.1 + v.2.1.1 + v.2.2.1 ≤ 3} = 20 := by
      decide
    omega
  · simp [hTeq] at hTlen

/-- For `p = 3` pegs and `c = 4` colors, no feasible `4`-strategy (`3` main questions) exists. -/
theorem not_exists_isFeasible_threePegs_fourColors_kThree :
    ¬ ∃ S : Strategy 3 4, IsFeasible S ∧ IsKPlusOneStrategy 3 S := by
  rintro ⟨S, hS, hk⟩
  have hge := length_ge_four_of_isFeasible_threePegs_fourColors hS
  rw [isKPlusOneStrategy_iff] at hk
  omega

/-- The `4`-question base strategy `baseThreePegs4` is optimal for `p = 3` pegs and `c = 4` colors.
-/
theorem isOptimal_baseThreePegs4 : IsOptimal baseThreePegs4 :=
  isOptimal_iff.mpr ⟨isFeasible_baseThreePegs4,
    fun _ hS' ↦ length_ge_four_of_isFeasible_threePegs_fourColors hS'⟩

/-- The optimal strategy number for `p = 3` pegs and `c = 4` colors is `s(3, 4) = 5`. -/
theorem optimalStrategyNum_three_four : optimalStrategyNum 3 4 = 5 := by
  rw [optimalStrategyNum_eq_of_isOptimal isOptimal_baseThreePegs4, length_baseThreePegs4]

/-! ### Once-Color Counting Relations and Non-Truncation Guard -/

private lemma card_filter_pegColorCount_eq_one {p c : ℕ} (S : Strategy p c) (i : Fin p) :
    (S.toFinset.filter fun q ↦ pegColorCount S i (q i) = 1).card = (onceColors S i).card := by
  apply Finset.card_bij (fun q _ ↦ q i)
  · intro q hq
    simp only [Finset.mem_filter, List.mem_toFinset] at hq
    exact mem_onceColors_iff.mpr hq.2
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_filter, List.mem_toFinset] at hq₁ hq₂
    exact eq_of_pegColorCount_eq_one hq₁.1 hq₂.1 hq₁.2 heq.symm
  · intro col hcol
    have h1 : pegColorCount S i col = 1 := mem_onceColors_iff.mp hcol
    obtain ⟨q, hq, rfl⟩ := pegColorCount_pos_iff.mp (by omega : 0 < pegColorCount S i col)
    exact ⟨q, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq, h1⟩, rfl⟩

private def oncePegHits {c : ℕ} (S : Strategy 3 c) (q : Codeword 3 c) : ℕ :=
  (if pegColorCount S 0 (q 0) = 1 then 1 else 0) +
    (if pegColorCount S 1 (q 1) = 1 then 1 else 0) +
    (if pegColorCount S 2 (q 2) = 1 then 1 else 0)

private lemma onceColors_sum_eq_sum_oncePegHits {c : ℕ} (S : Strategy 3 c) :
    (onceColors S 0).card + (onceColors S 1).card + (onceColors S 2).card =
      ∑ q ∈ S.toFinset, oncePegHits S q := by
  rw [← card_filter_pegColorCount_eq_one S 0, ← card_filter_pegColorCount_eq_one S 1,
    ← card_filter_pegColorCount_eq_one S 2, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rfl

private lemma twoOneQuestions_subset_toFinset {c : ℕ} (S : Strategy 3 c) :
    twoOneQuestions S ⊆ S.toFinset := by
  rw [twoOneQuestions_def]
  exact Finset.union_subset
    (Finset.union_subset (typedQuestions_subset_toFinset S _) (typedQuestions_subset_toFinset S _))
    (typedQuestions_subset_toFinset S _)

private lemma card_eq_sum_ite_of_subset {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : A ⊆ B) : A.card = ∑ x ∈ B, if x ∈ A then 1 else 0 := by
  rw [← Finset.card_filter]
  congr 1
  ext x
  simpa using fun hx ↦ hAB hx

private lemma mem_spec111_iff_oncePegHits {c : ℕ} {S : Strategy 3 c} {q : Codeword 3 c}
    (hq : q ∈ S.toFinset) :
    q ∈ typedQuestions S spec111 ↔ oncePegHits S q = 3 := by
  have hqS : q ∈ S := List.mem_toFinset.mp hq
  rw [mem_typedQuestions_iff, isTypedQuestion_iff]
  constructor
  · intro h
    have h0 : pegColorCount S 0 (q 0) = 1 := h.2 0
    have h1 : pegColorCount S 1 (q 1) = 1 := h.2 1
    have h2 : pegColorCount S 2 (q 2) = 1 := h.2 2
    simp [oncePegHits, h0, h1, h2]
  · intro h3
    simp only [oncePegHits] at h3
    refine ⟨hqS, fun ⟨i, _⟩ ↦ ?_⟩
    match i with
    | 0 => change pegColorCount S 0 (q 0) = 1; split_ifs at h3 <;> omega
    | 1 => change pegColorCount S 1 (q 1) = 1; split_ifs at h3 <;> omega
    | 2 => change pegColorCount S 2 (q 2) = 1; split_ifs at h3 <;> omega

private lemma mem_twoOneQuestions_iff_oncePegHits {c : ℕ} {S : Strategy 3 c} {q : Codeword 3 c}
    (hq : q ∈ S.toFinset) :
    q ∈ twoOneQuestions S ↔ oncePegHits S q = 2 := by
  have hqS : q ∈ S := List.mem_toFinset.mp hq
  have hp0 : 1 ≤ pegColorCount S 0 (q 0) := pegColorCount_pos_of_mem hqS 0
  have hp1 : 1 ≤ pegColorCount S 1 (q 1) := pegColorCount_pos_of_mem hqS 1
  have hp2 : 1 ≤ pegColorCount S 2 (q 2) := pegColorCount_pos_of_mem hqS 2
  rw [mem_twoOneQuestions_iff, mem_typedQuestions_iff, mem_typedQuestions_iff,
    mem_typedQuestions_iff, isTypedQuestion_iff, isTypedQuestion_iff, isTypedQuestion_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · have h0 : pegColorCount S 0 (q 0) = 1 := h 0
      have h1 : pegColorCount S 1 (q 1) = 1 := h 1
      have h2 : 2 ≤ pegColorCount S 2 (q 2) := h 2
      simp only [oncePegHits, h0, h1, ↓reduceIte]
      split_ifs <;> omega
    · have h0 : pegColorCount S 0 (q 0) = 1 := h 0
      have h1 : 2 ≤ pegColorCount S 1 (q 1) := h 1
      have h2 : pegColorCount S 2 (q 2) = 1 := h 2
      simp only [oncePegHits, h0, h2, ↓reduceIte]
      split_ifs <;> omega
    · have h0 : 2 ≤ pegColorCount S 0 (q 0) := h 0
      have h1 : pegColorCount S 1 (q 1) = 1 := h 1
      have h2 : pegColorCount S 2 (q 2) = 1 := h 2
      simp only [oncePegHits, h1, h2, ↓reduceIte]
      split_ifs <;> omega
  · intro h2
    simp only [oncePegHits] at h2
    by_cases hc0 : pegColorCount S 0 (q 0) = 1 <;>
      by_cases hc1 : pegColorCount S 1 (q 1) = 1 <;>
      by_cases hc2 : pegColorCount S 2 (q 2) = 1
    · simp [hc0, hc1, hc2] at h2
    · refine Or.inl ⟨hqS, fun ⟨i, hi⟩ ↦ match i with
        | 0 => hc0 | 1 => hc1
        | 2 => by have : (⟨2, hi⟩ : Fin 3) = 2 := rfl; rw [this]; change 2 ≤ _; omega⟩
    · refine Or.inr (Or.inl ⟨hqS, fun ⟨i, hi⟩ ↦ match i with
        | 0 => hc0
        | 1 => by have : (⟨1, hi⟩ : Fin 3) = 1 := rfl; rw [this]; change 2 ≤ _; omega
        | 2 => hc2⟩)
    · simp [hc0, hc1, hc2] at h2
    · refine Or.inr (Or.inr ⟨hqS, fun ⟨i, hi⟩ ↦ match i with
        | 0 => by have : (⟨0, hi⟩ : Fin 3) = 0 := rfl; rw [this]; change 2 ≤ _; omega
        | 1 => hc1 | 2 => hc2⟩)
    · simp [hc0, hc1, hc2] at h2
    · simp [hc0, hc1, hc2] at h2
    · simp [hc0, hc1, hc2] at h2

/-- Non-truncation guard for the peg-once counting formula: in any `3`-peg strategy `S`, twice the
number of `(1, 1, 1)`-questions plus the number of `twoOneQuestions` is bounded above by the sum of
the once-color counts across all three pegs. -/
theorem two_mul_oneOneOne_add_twoOne_le_onceColors_sum {c : ℕ} (S : Strategy 3 c) :
    2 * (typedQuestions S spec111).card + (twoOneQuestions S).card ≤
      (onceColors S 0).card + (onceColors S 1).card + (onceColors S 2).card := by
  rw [onceColors_sum_eq_sum_oncePegHits S, two_mul,
    card_eq_sum_ite_of_subset (typedQuestions_subset_toFinset S spec111),
    card_eq_sum_ite_of_subset (twoOneQuestions_subset_toFinset S),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  simp only [mem_spec111_iff_oncePegHits hq, mem_twoOneQuestions_iff_oncePegHits hq]
  split_ifs <;> omega

/-- Addition-form peg-once counting inequality: in any `3`-peg strategy `S`, the sum of the
once-color counts across all three pegs is at most `S.length + 2 * |(1, 1, 1)| + |twoOneQuestions|`.
-/
theorem onceColors_sum_le_length_add_two_mul_oneOneOne_add_twoOne {c : ℕ} (S : Strategy 3 c) :
    (onceColors S 0).card + (onceColors S 1).card + (onceColors S 2).card ≤
      S.length + 2 * (typedQuestions S spec111).card + (twoOneQuestions S).card := by
  have htf :
      (onceColors S 0).card + (onceColors S 1).card + (onceColors S 2).card ≤
        S.toFinset.card + 2 * (typedQuestions S spec111).card + (twoOneQuestions S).card := by
    rw [onceColors_sum_eq_sum_oncePegHits S, two_mul,
      card_eq_sum_ite_of_subset (Finset.Subset.refl S.toFinset),
      card_eq_sum_ite_of_subset (typedQuestions_subset_toFinset S spec111),
      card_eq_sum_ite_of_subset (twoOneQuestions_subset_toFinset S),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hle3 : oncePegHits S q ≤ 3 := by
      simp only [oncePegHits]
      split_ifs <;> omega
    simp only [mem_spec111_iff_oncePegHits hq, mem_twoOneQuestions_iff_oncePegHits hq]
    split_ifs <;> omega
  have hcard : S.toFinset.card ≤ S.length := List.toFinset_card_le S
  omega

/-- Every `3`-peg strategy `S` contains at least `(onceColors S 0).card + (onceColors S 1).card +
(onceColors S 2).card - 2 * (typedQuestions S spec111).card - (twoOneQuestions S).card` questions.
-/
theorem obs4_onceColors_sum_sub_le_length {c : ℕ} (S : Strategy 3 c) :
    (onceColors S 0).card + (onceColors S 1).card + (onceColors S 2).card -
      2 * (typedQuestions S spec111).card - (twoOneQuestions S).card ≤ S.length := by
  have h := onceColors_sum_le_length_add_two_mul_oneOneOne_add_twoOne S
  omega

/-! ### Single-Peg Once-Color Lower Bounds for Even and Odd `c ≥ 5` -/

/-- For even `c ≥ 5`, if a feasible `3`-peg strategy `S` has a missing color on peg `i` and at most
`c / 2` colors occurring once on peg `i`, then `S` has at least `⌊(3c - 1) / 2⌋₊ - 1` questions. -/
theorem claim1_even_missing_color {c : ℕ} (hc : 5 ≤ c) (heven : Even c) {S : Strategy 3 c}
    (hS : IsFeasible S) {i : Fin 3} (hmiss : (missingColors S i).Nonempty)
    (hl : (onceColors S i).card ≤ c / 2) :
    ⌊(3 * (c : ℚ) - 1) / 2⌋₊ - 1 ≤ S.length := by
  rw [floor_three_mul_sub_one_div_two (Nat.le_trans (by decide : 1 ≤ 5) hc)]
  have hd : (missingColors S i).card = 1 :=
    le_antisymm (lem2a_missingColors_card_le_one hc hS i) (Finset.one_le_card.mpr hmiss)
  have hlen := length_ge_once_add_two_mul_ge_two S i
  rw [hd] at hlen
  obtain ⟨m, rfl⟩ := heven
  omega

/-- For even `c ≥ 5`, if all colors occur on peg `i` of a `3`-peg strategy `S` and at most
`c / 2 + 2` colors occur once on peg `i`, then `S` has at least `⌊(3c - 1) / 2⌋₊ - 1` questions. -/
theorem claim2_even_no_missing_color {c : ℕ} (hc : 5 ≤ c) (heven : Even c) {S : Strategy 3 c}
    {i : Fin 3} (hfull : missingColors S i = ∅) (hl : (onceColors S i).card ≤ c / 2 + 2) :
    ⌊(3 * (c : ℚ) - 1) / 2⌋₊ - 1 ≤ S.length := by
  rw [floor_three_mul_sub_one_div_two (Nat.le_trans (by decide : 1 ≤ 5) hc)]
  have hlen := length_ge_once_add_two_mul_ge_two S i
  have hb := missingColors_card_add_onceColors_card_le S i
  rw [hfull, Finset.card_empty] at hlen hb
  obtain ⟨m, rfl⟩ := heven
  omega

/-- For odd `c ≥ 5`, if a feasible `3`-peg strategy `S` has a missing color on peg `i` and at most
`(c - 1) / 2` colors occurring once on peg `i`, then `S` has at least `⌊(3c - 1) / 2⌋₊ - 1`
questions. -/
theorem claim3_odd_missing_color {c : ℕ} (hc : 5 ≤ c) (hodd : Odd c) {S : Strategy 3 c}
    (hS : IsFeasible S) {i : Fin 3} (hmiss : (missingColors S i).Nonempty)
    (hl : (onceColors S i).card ≤ (c - 1) / 2) :
    ⌊(3 * (c : ℚ) - 1) / 2⌋₊ - 1 ≤ S.length := by
  rw [floor_three_mul_sub_one_div_two (Nat.le_trans (by decide : 1 ≤ 5) hc)]
  have hd : (missingColors S i).card = 1 :=
    le_antisymm (lem2a_missingColors_card_le_one hc hS i) (Finset.one_le_card.mpr hmiss)
  have hlen := length_ge_once_add_two_mul_ge_two S i
  rw [hd] at hlen
  obtain ⟨m, rfl⟩ := hodd
  omega

/-- For odd `c ≥ 5`, if all colors occur on peg `i` of a `3`-peg strategy `S` and at most
`(c + 1) / 2 + 1` colors occur once on peg `i`, then `S` has at least `⌊(3c - 1) / 2⌋₊ - 1`
questions. -/
theorem claim4_odd_no_missing_color {c : ℕ} (hc : 5 ≤ c) (hodd : Odd c) {S : Strategy 3 c}
    {i : Fin 3} (hfull : missingColors S i = ∅) (hl : (onceColors S i).card ≤ (c + 1) / 2 + 1) :
    ⌊(3 * (c : ℚ) - 1) / 2⌋₊ - 1 ≤ S.length := by
  rw [floor_three_mul_sub_one_div_two (Nat.le_trans (by decide : 1 ≤ 5) hc)]
  have hlen := length_ge_once_add_two_mul_ge_two S i
  have hb := missingColors_card_add_onceColors_card_le S i
  rw [hfull, Finset.card_empty] at hlen hb
  obtain ⟨m, rfl⟩ := hodd
  omega

/-! ### Main Optimality Lower Bound and Optimal Three-Peg Strategy Theorems -/

private lemma two_mul_111_add_twoOne_le_three_of_all_missing {c : ℕ} (hc : 5 ≤ c)
    {S : Strategy 3 c} (hS : IsFeasible S) (hmiss : ∀ i : Fin 3, (missingColors S i).Nonempty) :
    2 * (typedQuestions S spec111).card + (twoOneQuestions S).card ≤ 3 := by
  have he_le : (typedQuestions S spec111).card ≤ 1 :=
    lem3d_card_111_le_one_of_all_missing hc hS hmiss
  rcases (by omega : (typedQuestions S spec111).card = 0 ∨
      (typedQuestions S spec111).card = 1) with h0 | h1
  · have hf := lem4b_card_twoOne_le_three_of_all_missing hc hS hmiss
    omega
  · obtain ⟨q₁, hq₁⟩ := Finset.card_pos.mp (by omega : 0 < (typedQuestions S spec111).card)
    have hf : (twoOneQuestions S).card = 0 := by
      rw [twoOneQuestions_eq_empty_of_one_111_and_all_missing hc hS hq₁ hmiss, Finset.card_empty]
    omega

private lemma two_mul_111_add_twoOne_le_five_of_two_missing {c : ℕ} (hc : 5 ≤ c)
    {S : Strategy 3 c} (hS : IsFeasible S) {i j : Fin 3} (hij : i ≠ j)
    (hi : (missingColors S i).Nonempty) (hj : (missingColors S j).Nonempty) :
    2 * (typedQuestions S spec111).card + (twoOneQuestions S).card ≤ 5 := by
  have he_le : (typedQuestions S spec111).card ≤ 2 := lem3b_card_111_le_two hc hS
  rcases (by omega : (typedQuestions S spec111).card = 0 ∨
      (typedQuestions S spec111).card = 1 ∨ 2 ≤ (typedQuestions S spec111).card) with
    h0 | h1 | h2
  · have hf := lem5b_card_twoOne_le_five_of_no_111_and_two_missing hc hS
      (Finset.card_eq_zero.mp h0) hij hi hj
    omega
  · have hne : (typedQuestions S spec111).Nonempty := Finset.card_pos.mp (by omega)
    have hf := lem4a_card_twoOne_le_three_of_has_111 hc hS hne
    omega
  · have hf : (twoOneQuestions S).card = 0 := by
      rw [twoOneQuestions_eq_empty_of_two_111 hc hS h2, Finset.card_empty]
    omega

private lemma two_mul_111_add_twoOne_le_six {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) :
    2 * (typedQuestions S spec111).card + (twoOneQuestions S).card ≤ 6 := by
  have he_le : (typedQuestions S spec111).card ≤ 2 := lem3b_card_111_le_two hc hS
  rcases (by omega : (typedQuestions S spec111).card = 0 ∨
      (typedQuestions S spec111).card = 1 ∨ 2 ≤ (typedQuestions S spec111).card) with
    h0 | h1 | h2
  · have hf := lem5a_card_twoOne_le_six_of_no_111 hc hS (Finset.card_eq_zero.mp h0)
    omega
  · have hne : (typedQuestions S spec111).Nonempty := Finset.card_pos.mp (by omega)
    have hf := lem4a_card_twoOne_le_three_of_has_111 hc hS hne
    omega
  · have hf : (twoOneQuestions S).card = 0 := by
      rw [twoOneQuestions_eq_empty_of_two_111 hc hS h2, Finset.card_empty]
    omega

/-- Every feasible `3`-peg strategy for `c ≥ 5` colors contains at least `⌊(3c - 1) / 2⌋₊ - 1` main
questions. -/
theorem length_ge_of_isFeasible_threePegs_ge_five {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) : ⌊(3 * (c : ℚ) - 1) / 2⌋₊ - 1 ≤ S.length := by
  have hobs := obs4_onceColors_sum_sub_le_length S
  rcases Nat.even_or_odd c with heven | hodd
  · by_cases h1 : ∃ i : Fin 3, (missingColors S i).Nonempty ∧ (onceColors S i).card ≤ c / 2
    · obtain ⟨i, hmiss, hl⟩ := h1
      exact claim1_even_missing_color hc heven hS hmiss hl
    · by_cases h2 : ∃ i : Fin 3, missingColors S i = ∅ ∧ (onceColors S i).card ≤ c / 2 + 2
      · obtain ⟨i, hfull, hl⟩ := h2
        exact claim2_even_no_missing_color hc heven hfull hl
      · have hl_miss : ∀ i : Fin 3, (missingColors S i).Nonempty →
            c / 2 + 1 ≤ (onceColors S i).card := by
          intro i hm
          by_contra hlt
          exact h1 ⟨i, hm, by omega⟩
        have hl_full : ∀ i : Fin 3, missingColors S i = ∅ →
            c / 2 + 3 ≤ (onceColors S i).card := by
          intro i hemp
          by_contra hlt
          exact h2 ⟨i, hemp, by omega⟩
        have hl_any : ∀ i : Fin 3, c / 2 + 1 ≤ (onceColors S i).card := by
          intro i
          by_cases hm : (missingColors S i).Nonempty
          · exact hl_miss i hm
          · have := hl_full i (Finset.not_nonempty_iff_eq_empty.mp hm); omega
        rw [floor_three_mul_sub_one_div_two (Nat.le_trans (by decide : 1 ≤ 5) hc)]
        obtain ⟨m, hm⟩ := heven
        by_cases hall : ∀ i : Fin 3, (missingColors S i).Nonempty
        · have h0 := hl_any 0; have h1' := hl_any 1; have h2' := hl_any 2
          have hef := two_mul_111_add_twoOne_le_three_of_all_missing hc hS hall
          omega
        · push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          have hfull₀ := hl_full i₀ hi₀
          have h0 := hl_any 0; have h1' := hl_any 1; have h2' := hl_any 2
          have hef := two_mul_111_add_twoOne_le_six hc hS
          rcases i₀ with ⟨_ | _ | _ | _, hi₀lt⟩
          · change c / 2 + 3 ≤ (onceColors S 0).card at hfull₀; omega
          · change c / 2 + 3 ≤ (onceColors S 1).card at hfull₀; omega
          · change c / 2 + 3 ≤ (onceColors S 2).card at hfull₀; omega
          · omega
  · by_cases h3 : ∃ i : Fin 3, (missingColors S i).Nonempty ∧ (onceColors S i).card ≤ (c - 1) / 2
    · obtain ⟨i, hmiss, hl⟩ := h3
      exact claim3_odd_missing_color hc hodd hS hmiss hl
    · by_cases h4 : ∃ i : Fin 3, missingColors S i = ∅ ∧ (onceColors S i).card ≤ (c + 1) / 2 + 1
      · obtain ⟨i, hfull, hl⟩ := h4
        exact claim4_odd_no_missing_color hc hodd hfull hl
      · have hl_miss : ∀ i : Fin 3, (missingColors S i).Nonempty →
            (c - 1) / 2 + 1 ≤ (onceColors S i).card := by
          intro i hm
          by_contra hlt
          exact h3 ⟨i, hm, by omega⟩
        have hl_full : ∀ i : Fin 3, ¬ (missingColors S i).Nonempty →
            (c + 1) / 2 + 2 ≤ (onceColors S i).card := by
          intro i hnm
          have hemp : missingColors S i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnm
          by_contra hlt
          exact h4 ⟨i, hemp, by omega⟩
        rw [floor_three_mul_sub_one_div_two (Nat.le_trans (by decide : 1 ≤ 5) hc)]
        obtain ⟨m, rfl⟩ := hodd
        by_cases hm0 : (missingColors S 0).Nonempty <;>
          by_cases hm1 : (missingColors S 1).Nonempty <;>
          by_cases hm2 : (missingColors S 2).Nonempty
        · have hall : ∀ i : Fin 3, (missingColors S i).Nonempty := fun ⟨i, _⟩ ↦
            match i with | 0 => hm0 | 1 => hm1 | 2 => hm2
          have h0 := hl_miss 0 hm0; have h1 := hl_miss 1 hm1; have h2 := hl_miss 2 hm2
          have hef := two_mul_111_add_twoOne_le_three_of_all_missing hc hS hall
          omega
        · have h0 := hl_miss 0 hm0; have h1 := hl_miss 1 hm1; have h2 := hl_full 2 hm2
          have hef := two_mul_111_add_twoOne_le_five_of_two_missing hc hS
            (by decide : (0 : Fin 3) ≠ 1) hm0 hm1
          omega
        · have h0 := hl_miss 0 hm0; have h1 := hl_full 1 hm1; have h2 := hl_miss 2 hm2
          have hef := two_mul_111_add_twoOne_le_five_of_two_missing hc hS
            (by decide : (0 : Fin 3) ≠ 2) hm0 hm2
          omega
        · have h0 := hl_miss 0 hm0; have h1 := hl_full 1 hm1; have h2 := hl_full 2 hm2
          have hef := two_mul_111_add_twoOne_le_six hc hS
          omega
        · have h0 := hl_full 0 hm0; have h1 := hl_miss 1 hm1; have h2 := hl_miss 2 hm2
          have hef := two_mul_111_add_twoOne_le_five_of_two_missing hc hS
            (by decide : (1 : Fin 3) ≠ 2) hm1 hm2
          omega
        · have h0 := hl_full 0 hm0; have h1 := hl_miss 1 hm1; have h2 := hl_full 2 hm2
          have hef := two_mul_111_add_twoOne_le_six hc hS
          omega
        · have h0 := hl_full 0 hm0; have h1 := hl_full 1 hm1; have h2 := hl_miss 2 hm2
          have hef := two_mul_111_add_twoOne_le_six hc hS
          omega
        · have h0 := hl_full 0 hm0; have h1 := hl_full 1 hm1; have h2 := hl_full 2 hm2
          have hef := two_mul_111_add_twoOne_le_six hc hS
          omega

/-- Every feasible `3`-peg strategy for `c ≥ 4` colors contains at least `⌊(3c - 1) / 2⌋₊ - 1` main
questions. -/
theorem length_ge_of_isFeasible_threePegs {c : ℕ} (hc : 4 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) : ⌊(3 * (c : ℚ) - 1) / 2⌋₊ - 1 ≤ S.length := by
  rcases eq_or_lt_of_le hc with rfl | hc5
  · rw [floor_three_mul_sub_one_div_two (by decide : 1 ≤ 4)]
    have h4 := length_ge_four_of_isFeasible_threePegs_fourColors hS
    omega
  · exact length_ge_of_isFeasible_threePegs_ge_five hc5 hS

/-- The canonical `⌊(3c - 1) / 2⌋₊`-strategy `strategyThreePegs c` is optimal for every `c ≥ 4`. -/
theorem isOptimal_strategyThreePegs {c : ℕ} (hc : 4 ≤ c) : IsOptimal (strategyThreePegs c) := by
  rw [isOptimal_iff]
  refine ⟨isFeasible_strategyThreePegs hc, fun S' hS' ↦ ?_⟩
  rw [length_strategyThreePegs hc]
  exact length_ge_of_isFeasible_threePegs hc hS'

/-- For `p = 3` pegs and every `c ≥ 4`, `strategyThreePegs c` is a feasible and optimal
`⌊(3c - 1) / 2⌋₊`-strategy. -/
theorem strategyThreePegs_feasible_and_optimal {c : ℕ} (hc : 4 ≤ c) :
    IsKPlusOneStrategy (⌊(3 * (c : ℚ) - 1) / 2⌋₊ - 1) (strategyThreePegs c) ∧
      IsFeasible (strategyThreePegs c) ∧
      IsOptimal (strategyThreePegs c) :=
  ⟨isKPlusOneStrategy_strategyThreePegs hc, isFeasible_strategyThreePegs hc,
    isOptimal_strategyThreePegs hc⟩

/-- For `p = 3` pegs and every `c ≥ 4`, the optimal strategy number is
`s(3, c) = ⌊(3c - 1) / 2⌋₊`. -/
theorem optimalStrategyNum_three {c : ℕ} (hc : 4 ≤ c) :
    optimalStrategyNum 3 c = ⌊(3 * (c : ℚ) - 1) / 2⌋₊ := by
  rw [optimalStrategyNum_eq_of_isOptimal (isOptimal_strategyThreePegs hc),
    length_strategyThreePegs hc, floor_three_mul_sub_one_div_two (by omega)]
  omega

/-- Optimality of the `6`-question base strategy `baseThreePegs5` (`p = 3, c = 5`). -/
theorem isOptimal_baseThreePegs5 : IsOptimal baseThreePegs5 := by
  simpa using isOptimal_strategyThreePegs (c := 5) (by decide)

/-- Optimality of the `7`-question base strategy `baseThreePegs6` (`p = 3, c = 6`). -/
theorem isOptimal_baseThreePegs6 : IsOptimal baseThreePegs6 := by
  simpa using isOptimal_strategyThreePegs (c := 6) (by decide)

/-- Optimality of the `9`-question base strategy `baseThreePegs7` (`p = 3, c = 7`). -/
theorem isOptimal_baseThreePegs7 : IsOptimal baseThreePegs7 := by
  simpa using isOptimal_strategyThreePegs (c := 7) (by decide)

/-- Optimality of the `10`-question base strategy `baseThreePegs8` (`p = 3, c = 8`). -/
theorem isOptimal_baseThreePegs8 : IsOptimal baseThreePegs8 := by
  simpa using isOptimal_strategyThreePegs (c := 8) (by decide)

/-- Optimality of the `12`-question base strategy `baseThreePegs9` (`p = 3, c = 9`). -/
theorem isOptimal_baseThreePegs9 : IsOptimal baseThreePegs9 := by
  simpa using isOptimal_strategyThreePegs (c := 9) (by decide)

/-- Concrete specialization in the iterated `s ≥ 2` regime (`c = 16`, `s = 2`, `t = 4`, `k = 22`
main questions, `s(3, 16) = 23`, and `c = 17`, `s = 2`, `t = 5`, `k = 24` main questions,
`s(3, 17) = 25`). -/
theorem strategyThreePegs_iterated_benchmark :
    IsOptimal (strategyThreePegs 16) ∧ optimalStrategyNum 3 16 = 23 ∧
      IsOptimal (strategyThreePegs 17) ∧ optimalStrategyNum 3 17 = 25 := by
  refine ⟨isOptimal_strategyThreePegs (by decide), ?_,
    isOptimal_strategyThreePegs (by decide), ?_⟩
  · rw [optimalStrategyNum_three (by decide), floor_three_mul_sub_one_div_two (by decide)]
  · rw [optimalStrategyNum_three (by decide), floor_three_mul_sub_one_div_two (by decide)]

end Papers.arxiv_2210_04652
