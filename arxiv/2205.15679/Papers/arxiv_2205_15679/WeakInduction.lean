module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilio De Santis, Fabio Spizzichino,
   "Existence and construction of voting situations concordant with ranking patterns",
   arXiv:2205.15679v1, https://arxiv.org/abs/2205.15679v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2205_15679.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Tie-Index Induction for Weak Ranking Patterns and Cardinality Bounds

Inductive reduction from arbitrary (weak) ranking patterns to strict ranking patterns via the
tie index, together with the cardinality formula for strict ranking patterns and strict
cardinality bounds for all ranking patterns, following Emilio De Santis and Fabio Spizzichino,
*Existence and construction of voting situations concordant with ranking patterns*
(`arXiv:2205.15679`).

## Main declarations

* `rankFiber`, `rankFiberExcess`, `tieCount`, `tieIndex`: the rank fibers `S(σ, A, ℓ)`, fiber
  excesses `r(σ, A, ℓ)`, subset tie counts `η(σ, A)`, and total tie index `I(σ)`.
* `tieCount_eq_zero_iff_injective`, `tieIndex_eq_zero_iff_isStrict`,
  `exists_tie_fiber_of_tieIndex_pos`: characterization of strictness by vanishing tie index and
  existence of a tied rank fiber whenever `0 < tieIndex σ`.
* `splitRankingLower`, `splitRankingUpper`, `tieIndex_splitRankingLower`,
  `tieIndex_splitRankingUpper`: splitting a tied fiber into two ranking patterns whose tie indices
  each decrease by `1`.
* `combineVS`, `isQConcordant_combineVS`, `exists_isQConcordant_of_forall_strict`: combining two
  voting situations concordant with the split patterns to recover concordance with `σ`, and the
  inductive reduction of existence of `q`-concordant voting situations to strict ranking patterns.
* `card_strictRankingPattern_eq`, `card_strictRankingPattern_lt_card_rankingPattern`,
  `card_rankingPattern_lt_prod_pow`: exact count of strict ranking patterns and strict cardinality
  bounds for general ranking patterns.

## Source correspondence

* `rankFiber`, `rankFiberExcess`, `tieCount`, `tieIndex`: tie index `I(σ)` (`main.tex:756-787`,
  eq. `indice-induzione`).
* `splitRankingLower`, `splitRankingUpper`, `combineVS`, `isQConcordant_combineVS`,
  `exists_isQConcordant_of_forall_strict`: inductive proof of Theorem `forti-deboli`
  (`main.tex:789-905`, eq. `ProducedVotSit`).
* `card_strictRankingPattern_eq`, `card_strictRankingPattern_lt_card_rankingPattern`,
  `card_rankingPattern_lt_prod_pow`: Section 5 cardinality bounds (`main.tex:1405-1416`).
-/

@[expose] public section

namespace Papers.arxiv_2205_15679

open Finset
open scoped BigOperators

/-! ### Rank fibers and tie index -/

/-- Fiber of candidates in `A` assigned rank `ℓ` by the ranking pattern `σ`. -/
def rankFiber {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m)) (hA : 2 ≤ A.card) (ℓ : ℕ) :
    Finset A :=
  Finset.univ.filter (fun j : A ↦ σ.rank A hA j = ℓ)

/-- Membership in `rankFiber σ A hA ℓ` characterizes candidates assigned rank `ℓ`. -/
@[simp]
theorem mem_rankFiber {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m)) (hA : 2 ≤ A.card)
    (ℓ : ℕ) (j : A) : j ∈ rankFiber σ A hA ℓ ↔ σ.rank A hA j = ℓ := by
  simp [rankFiber]

/-- Excess cardinality of the rank fiber `rankFiber σ A hA ℓ`: `|S| - 1` when nonempty, and `0`
otherwise. -/
def rankFiberExcess {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m)) (hA : 2 ≤ A.card)
    (ℓ : ℕ) : ℕ :=
  if (rankFiber σ A hA ℓ).Nonempty then (rankFiber σ A hA ℓ).card - 1 else 0

/-- `rankFiberExcess` equals the truncated subtraction `(rankFiber σ A hA ℓ).card - 1`. -/
theorem rankFiberExcess_eq_card_sub_one {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m))
    (hA : 2 ≤ A.card) (ℓ : ℕ) :
    rankFiberExcess σ A hA ℓ = (rankFiber σ A hA ℓ).card - 1 := by
  unfold rankFiberExcess
  split_ifs with h
  · rfl
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Number of ties among candidates in `A` under the ranking pattern `σ`. -/
def tieCount {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m)) (hA : 2 ≤ A.card) : ℕ :=
  ∑ ℓ ∈ Finset.Icc 1 A.card, rankFiberExcess σ A hA ℓ

/-- Total tie index of a ranking pattern `σ`, summing `tieCount σ A hA` over all candidate subsets
`A` of cardinality at least `2`. -/
def tieIndex {m : ℕ} (σ : RankingPattern m) : ℕ :=
  ∑ A : {A : Finset (Fin m) // 2 ≤ A.card}, tieCount σ A.1 A.2

/-- The cardinalities of the rank fibers over `{1, ..., |A|}` sum to `|A|`. -/
private theorem sum_card_rankFiber {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m))
    (hA : 2 ≤ A.card) :
    ∑ ℓ ∈ Finset.Icc 1 A.card, (rankFiber σ A hA ℓ).card = A.card := by
  have hmaps : ∀ j ∈ (Finset.univ : Finset A), σ.rank A hA j ∈ Finset.Icc 1 A.card := fun j _ ↦
    Finset.mem_Icc.mpr ((σ.isRanking A hA).1 j)
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  simpa only [Finset.card_univ, Fintype.card_coe, rankFiber] using hcard.symm

/-- For every subset `A`, the tie count plus the number of distinct ranks equals `|A|`. -/
theorem tieCount_add_card_image {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m))
    (hA : 2 ≤ A.card) :
    tieCount σ A hA + (Finset.univ.image (σ.rank A hA)).card = A.card := by
  have himg :
      (Finset.univ.image (σ.rank A hA)).card =
        ∑ ℓ ∈ Finset.Icc 1 A.card, if (rankFiber σ A hA ℓ).Nonempty then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.Nonempty, mem_rankFiber]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨Finset.mem_Icc.mpr (by rw [← hj]; exact (σ.isRanking A hA).1 j), j, hj⟩,
      fun ⟨_, j, hj⟩ ↦ ⟨j, hj⟩⟩
  rw [tieCount, himg, ← Finset.sum_add_distrib]
  conv_rhs => rw [← sum_card_rankFiber σ A hA]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  unfold rankFiberExcess
  split_ifs with hne
  · have hpos : 0 < (rankFiber σ A hA ℓ).card := Finset.card_pos.mpr hne
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- The tie count on `A` vanishes if and only if `σ.rank A hA` is injective. -/
theorem tieCount_eq_zero_iff_injective {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m))
    (hA : 2 ≤ A.card) : tieCount σ A hA = 0 ↔ Function.Injective (σ.rank A hA) := by
  have hsum := tieCount_add_card_image σ A hA
  have hle : (Finset.univ.image (σ.rank A hA)).card ≤ (Finset.univ : Finset A).card :=
    Finset.card_image_le
  have hcardA : (Finset.univ : Finset A).card = A.card := by
    rw [Finset.card_univ, Fintype.card_coe]
  rw [show tieCount σ A hA = 0 ↔ (Finset.univ.image (σ.rank A hA)).card =
      (Finset.univ : Finset A).card by omega]
  rw [Finset.card_image_iff]
  simp [Set.InjOn, Function.Injective]

/-- The tie index of `σ` vanishes if and only if `σ` is a strict ranking pattern. -/
theorem tieIndex_eq_zero_iff_isStrict {m : ℕ} (σ : RankingPattern m) :
    tieIndex σ = 0 ↔ σ.IsStrict := by
  rw [tieIndex, Finset.sum_eq_zero_iff, RankingPattern.isStrict_iff]
  constructor
  · intro h A hA
    exact (tieCount_eq_zero_iff_injective σ A hA).mp (h ⟨A, hA⟩ (Finset.mem_univ _))
  · intro h A _
    exact (tieCount_eq_zero_iff_injective σ A.1 A.2).mpr (h A.1 A.2)

/-- If `tieIndex σ` is positive, then there exist a subset `A` with `|A| ≥ 2` and a rank
`ℓ ∈ {1, ..., |A|}` whose fiber has cardinality at least `2`. -/
theorem exists_tie_fiber_of_tieIndex_pos {m : ℕ} {σ : RankingPattern m} (hpos : 0 < tieIndex σ) :
    ∃ (A : Finset (Fin m)) (hA : 2 ≤ A.card) (ℓ : ℕ),
      ℓ ∈ Finset.Icc 1 A.card ∧ 2 ≤ (rankFiber σ A hA ℓ).card := by
  have hexA : ∃ A : {A : Finset (Fin m) // 2 ≤ A.card}, 0 < tieCount σ A.1 A.2 := by
    by_contra hall
    push Not at hall
    have hzero : tieIndex σ = 0 :=
      Finset.sum_eq_zero fun A _ ↦ Nat.eq_zero_of_le_zero (hall A)
    omega
  rcases hexA with ⟨⟨A, hA⟩, hApos⟩
  dsimp only at hApos
  have hexℓ : ∃ ℓ ∈ Finset.Icc 1 A.card, 0 < rankFiberExcess σ A hA ℓ := by
    by_contra hall
    push Not at hall
    have hzero : tieCount σ A hA = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ Nat.eq_zero_of_le_zero (hall ℓ hℓ)
    omega
  rcases hexℓ with ⟨ℓ, hℓ, hℓpos⟩
  rw [rankFiberExcess_eq_card_sub_one] at hℓpos
  exact ⟨A, hA, ℓ, hℓ, by omega⟩

/-! ### Gap lemma and splitting a weak ranking pattern -/

/-- Gap lemma for ranking functions: if `j` has rank `ℓ` and `x` has strictly larger rank, then
`x` has rank at least `ℓ + |rankFiber σ A hA ℓ|`. -/
theorem rank_ge_add_card_rankFiber_of_lt {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m))
    (hA : 2 ≤ A.card) {ℓ : ℕ} {j : A} (hj : j ∈ rankFiber σ A hA ℓ) {x : A}
    (hx : ℓ < σ.rank A hA x) :
    ℓ + (rankFiber σ A hA ℓ).card ≤ σ.rank A hA x := by
  have hjval : σ.rank A hA j = ℓ := (mem_rankFiber σ A hA ℓ j).mp hj
  have h1 := (σ.isRanking A hA).eq_one_add_card_lt j
  have h2 := (σ.isRanking A hA).eq_one_add_card_lt x
  rw [hjval] at h1
  set Slt : Finset A := Finset.univ.filter (fun y : A ↦ σ.rank A hA y < ℓ)
  have hdisj : Disjoint Slt (rankFiber σ A hA ℓ) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and, mem_rankFiber] at hy1 hy2
    omega
  have hsub : Slt ∪ rankFiber σ A hA ℓ ⊆ Finset.univ.filter (fun y : A ↦ σ.rank A hA y <
      σ.rank A hA x) := by
    intro y hy
    simp only [Slt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_rankFiber] at hy ⊢
    rcases hy with hlt | heq <;> omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hc
  omega

/-- No candidate has a rank strictly between `ℓ` and `ℓ + |rankFiber σ A hA ℓ|`. -/
private theorem rank_not_between {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m))
    (hA : 2 ≤ A.card) {ℓ : ℕ} {j : A} (hj : j ∈ rankFiber σ A hA ℓ) (k : ℕ)
    (hk1 : ℓ < k) (hk2 : k < ℓ + (rankFiber σ A hA ℓ).card) (x : A) :
    σ.rank A hA x ≠ k := by
  intro heq
  have hge := rank_ge_add_card_rankFiber_of_lt σ A hA hj (heq.symm ▸ hk1)
  omega

/-- Lower split `σ'` of a weak ranking pattern `σ` at tied fiber `rankFiber σ A hA ℓ` and
distinguished candidate `j`: on `A`, candidate `j` is moved to rank
`ℓ + |rankFiber σ A hA ℓ| - 1`, while all other ranks remain unchanged. -/
def splitRankingLower {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m)) (hA : 2 ≤ A.card)
    (ℓ : ℕ) (j : A) (hj : j ∈ rankFiber σ A hA ℓ)
    (hcard : 2 ≤ (rankFiber σ A hA ℓ).card) : RankingPattern m where
  rank B hB h :=
    if B = A ∧ h.1 = j.1 then ℓ + (rankFiber σ A hA ℓ).card - 1 else σ.rank B hB h
  isRanking B hB := by
    by_cases hBA : B = A
    · subst hBA
      have hjval : σ.rank B hB j = ℓ := (mem_rankFiber σ B hB ℓ j).mp hj
      have hℓ_pos : 1 ≤ ℓ := hjval ▸ (σ.isRanking B hB).one_le j
      rw [isRankingFunction_iff_card_lt]
      intro h
      let f' : B → ℕ :=
        fun x ↦ if B = B ∧ x.1 = j.1 then ℓ + (rankFiber σ B hB ℓ).card - 1 else σ.rank B hB x
      change f' h = 1 + (Finset.univ.filter (fun x : B ↦ f' x < f' h)).card
      have hf'_eq : ∀ x : B, f' x =
          if x = j then ℓ + (rankFiber σ B hB ℓ).card - 1 else σ.rank B hB x := fun x ↦ by
        simp only [f', true_and, Subtype.val_inj]
      by_cases hhj : h = j
      · subst hhj
        rw [hf'_eq h]
        simp only [↓reduceIte]
        set Slt : Finset B := Finset.univ.filter (fun x : B ↦ σ.rank B hB x < ℓ)
        have hfilt : Finset.univ.filter (fun x : B ↦ f' x < ℓ + (rankFiber σ B hB ℓ).card - 1) =
            Slt ∪ (rankFiber σ B hB ℓ).erase h := by
          ext x
          simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_erase, mem_rankFiber, hf'_eq]
          by_cases hxh : x = h
          · subst hxh; simp [hjval]
          · simp only [hxh, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
            constructor
            · intro hlt
              rcases lt_trichotomy (σ.rank B hB x) ℓ with h1 | h2 | h3
              · exact Or.inl h1
              · exact Or.inr h2
              · have hge := rank_ge_add_card_rankFiber_of_lt σ B hB hj h3
                omega
            · rintro (h1 | h2) <;> omega
        have hdisj : Disjoint Slt ((rankFiber σ B hB ℓ).erase h) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            mem_rankFiber] at hx1 hx2
          omega
        have h1 : ℓ = 1 + Slt.card := by
          have := (σ.isRanking B hB).eq_one_add_card_lt h
          rw [hjval] at this
          exact this
        have hcard' : 2 ≤ (rankFiber σ B hB ℓ).card := hcard
        have hj' : h ∈ rankFiber σ B hB ℓ := hj
        rw [hfilt, Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hj']
        omega
      · rw [hf'_eq h]
        simp only [hhj, ↓reduceIte]
        have hfilt : Finset.univ.filter (fun x : B ↦ f' x < σ.rank B hB h) =
            Finset.univ.filter (fun x : B ↦ σ.rank B hB x < σ.rank B hB h) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf'_eq]
          by_cases hxj : x = j
          · subst hxj
            simp only [↓reduceIte, hjval]
            constructor
            · intro hlt; omega
            · intro hlt
              have hge := rank_ge_add_card_rankFiber_of_lt σ B hB hj hlt
              omega
          · simp [hxj]
        rw [hfilt]
        exact (σ.isRanking B hB).eq_one_add_card_lt h
    · have heq : (fun h : B ↦
          if B = A ∧ h.1 = j.1 then ℓ + (rankFiber σ A hA ℓ).card - 1 else σ.rank B hB h) =
          σ.rank B hB := by
        funext h; simp [hBA]
      rw [heq]
      exact σ.isRanking B hB

/-- Upper split `σ''` of a weak ranking pattern `σ` at tied fiber `rankFiber σ A hA ℓ` and
distinguished candidate `j`: on `A`, every candidate in `rankFiber σ A hA ℓ` other than `j` is
moved to rank `ℓ + 1`, while all other ranks remain unchanged. -/
def splitRankingUpper {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m)) (hA : 2 ≤ A.card)
    (ℓ : ℕ) (j : A) (hj : j ∈ rankFiber σ A hA ℓ)
    (hcard : 2 ≤ (rankFiber σ A hA ℓ).card) : RankingPattern m where
  rank B hB h :=
    if B = A ∧ σ.rank B hB h = ℓ ∧ h.1 ≠ j.1 then ℓ + 1 else σ.rank B hB h
  isRanking B hB := by
    by_cases hBA : B = A
    · subst hBA
      have hjval : σ.rank B hB j = ℓ := (mem_rankFiber σ B hB ℓ j).mp hj
      have hcard' : 2 ≤ (rankFiber σ B hB ℓ).card := hcard
      rw [isRankingFunction_iff_card_lt]
      intro h
      let f'' : B → ℕ :=
        fun x ↦ if B = B ∧ σ.rank B hB x = ℓ ∧ x.1 ≠ j.1 then ℓ + 1 else σ.rank B hB x
      change f'' h = 1 + (Finset.univ.filter (fun x : B ↦ f'' x < f'' h)).card
      have hf''_eq : ∀ x : B, f'' x =
          if σ.rank B hB x = ℓ ∧ x ≠ j then ℓ + 1 else σ.rank B hB x := fun x ↦ by
        simp only [f'', true_and, ne_eq, Subtype.val_inj]
      by_cases hcond : σ.rank B hB h = ℓ ∧ h ≠ j
      · have hf''_h : f'' h = ℓ + 1 := by
          rw [hf''_eq h]
          exact ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn
        rw [hf''_h]
        set Slt : Finset B := Finset.univ.filter (fun x : B ↦ σ.rank B hB x < ℓ)
        have hfilt : Finset.univ.filter (fun x : B ↦ f'' x < ℓ + 1) = insert j Slt := by
          ext x
          simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            hf''_eq]
          by_cases hxj : x = j
          · subst hxj; simp [hjval]
          · simp only [hxj, false_or]
            by_cases hxr : σ.rank B hB x = ℓ
            · simp [hxr, hxj]
            · simp only [hxr, false_and, ↓reduceIte]
              constructor
              · intro hlt
                rcases lt_trichotomy (σ.rank B hB x) ℓ with h1 | h2 | h3
                · exact h1
                · exact absurd h2 hxr
                · have hge := rank_ge_add_card_rankFiber_of_lt σ B hB hj h3
                  omega
              · intro hlt; omega
        have hj_not_mem : j ∉ Slt := by
          simp [Slt, hjval]
        have h1 : ℓ = 1 + Slt.card := by
          have := (σ.isRanking B hB).eq_one_add_card_lt j
          rw [hjval] at this
          exact this
        rw [hfilt, Finset.card_insert_of_notMem hj_not_mem]
        omega
      · have hf''_h : f'' h = σ.rank B hB h := by
          rw [hf''_eq h]
          exact ite_eq_right_iff.mpr fun hp ↦ absurd hp hcond
        rw [hf''_h]
        have hfilt : Finset.univ.filter (fun x : B ↦ f'' x < σ.rank B hB h) =
            Finset.univ.filter (fun x : B ↦ σ.rank B hB x < σ.rank B hB h) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf''_eq]
          by_cases hx : σ.rank B hB x = ℓ ∧ x ≠ j
          · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hx hn]
            have hxr : σ.rank B hB x = ℓ := hx.1
            constructor
            · intro hlt; omega
            · intro hlt
              have hge := rank_ge_add_card_rankFiber_of_lt σ B hB hj (hxr ▸ hlt)
              omega
          · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hx]
        rw [hfilt]
        exact (σ.isRanking B hB).eq_one_add_card_lt h
    · have heq : (fun h : B ↦
          if B = A ∧ σ.rank B hB h = ℓ ∧ h.1 ≠ j.1 then ℓ + 1 else σ.rank B hB h) =
          σ.rank B hB := by
        funext h; simp [hBA]
      rw [heq]
      exact σ.isRanking B hB

/-- On any subset `B ≠ A`, `splitRankingLower` agrees with `σ`. -/
theorem splitRankingLower_rank_of_ne {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m))
    (hA : 2 ≤ A.card) (ℓ : ℕ) (j : A) (hj : j ∈ rankFiber σ A hA ℓ)
    (hcard : 2 ≤ (rankFiber σ A hA ℓ).card) {B : Finset (Fin m)} (hB : 2 ≤ B.card)
    (hBA : B ≠ A) (h : B) :
    (splitRankingLower σ A hA ℓ j hj hcard).rank B hB h = σ.rank B hB h := by
  simp [splitRankingLower, hBA]

/-- On `A`, `splitRankingLower` reassigns `j` to `ℓ + |rankFiber σ A hA ℓ| - 1` and keeps all
other ranks unchanged. -/
theorem splitRankingLower_rank_self {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m))
    (hA : 2 ≤ A.card) (ℓ : ℕ) (j : A) (hj : j ∈ rankFiber σ A hA ℓ)
    (hcard : 2 ≤ (rankFiber σ A hA ℓ).card) (h : A) :
    (splitRankingLower σ A hA ℓ j hj hcard).rank A hA h =
      if h = j then ℓ + (rankFiber σ A hA ℓ).card - 1 else σ.rank A hA h := by
  simp only [splitRankingLower, true_and, Subtype.val_inj]

/-- On any subset `B ≠ A`, `splitRankingUpper` agrees with `σ`. -/
theorem splitRankingUpper_rank_of_ne {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m))
    (hA : 2 ≤ A.card) (ℓ : ℕ) (j : A) (hj : j ∈ rankFiber σ A hA ℓ)
    (hcard : 2 ≤ (rankFiber σ A hA ℓ).card) {B : Finset (Fin m)} (hB : 2 ≤ B.card)
    (hBA : B ≠ A) (h : B) :
    (splitRankingUpper σ A hA ℓ j hj hcard).rank B hB h = σ.rank B hB h := by
  simp [splitRankingUpper, hBA]

/-- On `A`, `splitRankingUpper` reassigns every element of `rankFiber σ A hA ℓ \ {j}` to `ℓ + 1`
and keeps all other ranks unchanged. -/
theorem splitRankingUpper_rank_self {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m))
    (hA : 2 ≤ A.card) (ℓ : ℕ) (j : A) (hj : j ∈ rankFiber σ A hA ℓ)
    (hcard : 2 ≤ (rankFiber σ A hA ℓ).card) (h : A) :
    (splitRankingUpper σ A hA ℓ j hj hcard).rank A hA h =
      if σ.rank A hA h = ℓ ∧ h ≠ j then ℓ + 1 else σ.rank A hA h := by
  simp only [splitRankingUpper, true_and, ne_eq, Subtype.val_inj]

/-- Helper for updating one term in `tieIndex` when only subset `A` changes. -/
private theorem tieIndex_succ_of_single_subset {m : ℕ} (σ τ : RankingPattern m)
    (A : Finset (Fin m)) (hA : 2 ≤ A.card)
    (hother : ∀ (B : Finset (Fin m)) (hB : 2 ≤ B.card), B ≠ A →
      tieCount τ B hB = tieCount σ B hB)
    (hself : tieCount τ A hA + 1 = tieCount σ A hA) :
    tieIndex τ + 1 = tieIndex σ := by
  let a0 : {B : Finset (Fin m) // 2 ≤ B.card} := ⟨A, hA⟩
  rw [tieIndex, tieIndex, ← Finset.add_sum_erase _ _ (Finset.mem_univ a0),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
  have hrest :
      ∑ B ∈ Finset.univ.erase a0, tieCount τ B.1 B.2 =
        ∑ B ∈ Finset.univ.erase a0, tieCount σ B.1 B.2 := by
    refine Finset.sum_congr rfl fun B hB ↦ hother B.1 B.2 ?_
    intro heq
    exact (Finset.mem_erase.mp hB).1 (Subtype.ext heq)
  rw [hrest]
  dsimp only [a0]
  omega

/-- The lower split `splitRankingLower` decreases `tieIndex` by exactly `1`. -/
theorem tieIndex_splitRankingLower {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m))
    (hA : 2 ≤ A.card) (ℓ : ℕ) (j : A) (hj : j ∈ rankFiber σ A hA ℓ)
    (hcard : 2 ≤ (rankFiber σ A hA ℓ).card) :
    tieIndex (splitRankingLower σ A hA ℓ j hj hcard) + 1 = tieIndex σ := by
  let σ' := splitRankingLower σ A hA ℓ j hj hcard
  refine tieIndex_succ_of_single_subset σ σ' A hA (fun B hB hBA ↦ ?_) ?_
  · have hrank : σ'.rank B hB = σ.rank B hB :=
      funext fun h ↦ splitRankingLower_rank_of_ne σ A hA ℓ j hj hcard hB hBA h
    have h1 := tieCount_add_card_image σ' B hB
    have h2 := tieCount_add_card_image σ B hB
    rw [hrank] at h1
    omega
  · have hex_other : ∃ i ∈ rankFiber σ A hA ℓ, i ≠ j := by
      have hne : ((rankFiber σ A hA ℓ).erase j).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hj]
        omega
      rcases hne with ⟨i, hi⟩
      exact ⟨i, (Finset.mem_erase.mp hi).2, (Finset.mem_erase.mp hi).1⟩
    rcases hex_other with ⟨i, hi, hij⟩
    have himg : Finset.univ.image (σ'.rank A hA) =
        insert (ℓ + (rankFiber σ A hA ℓ).card - 1) (Finset.univ.image (σ.rank A hA)) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        σ', splitRankingLower_rank_self]
      constructor
      · rintro ⟨x, hx⟩
        by_cases hxj : x = j
        · left; simp only [hxj, ↓reduceIte] at hx; exact hx.symm
        · right; simp only [hxj, ↓reduceIte] at hx; exact ⟨x, hx⟩
      · rintro (rfl | ⟨x, hx⟩)
        · exact ⟨j, by simp⟩
        · by_cases hxj : x = j
          · subst hxj
            have hℓk : ℓ = k := ((mem_rankFiber σ A hA ℓ x).mp hj).symm.trans hx
            exact ⟨i, by simp [hij, (mem_rankFiber σ A hA ℓ i).mp hi, hℓk]⟩
          · exact ⟨x, by simp only [hxj, ↓reduceIte, hx]⟩
    have hnot : ℓ + (rankFiber σ A hA ℓ).card - 1 ∉ Finset.univ.image (σ.rank A hA) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro x
      exact rank_not_between σ A hA hj _ (by omega) (by omega) x
    have h1 := tieCount_add_card_image σ' A hA
    have h2 := tieCount_add_card_image σ A hA
    rw [himg, Finset.card_insert_of_notMem hnot] at h1
    omega

/-- The upper split `splitRankingUpper` decreases `tieIndex` by exactly `1`. -/
theorem tieIndex_splitRankingUpper {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m))
    (hA : 2 ≤ A.card) (ℓ : ℕ) (j : A) (hj : j ∈ rankFiber σ A hA ℓ)
    (hcard : 2 ≤ (rankFiber σ A hA ℓ).card) :
    tieIndex (splitRankingUpper σ A hA ℓ j hj hcard) + 1 = tieIndex σ := by
  let σ'' := splitRankingUpper σ A hA ℓ j hj hcard
  refine tieIndex_succ_of_single_subset σ σ'' A hA (fun B hB hBA ↦ ?_) ?_
  · have hrank : σ''.rank B hB = σ.rank B hB :=
      funext fun h ↦ splitRankingUpper_rank_of_ne σ A hA ℓ j hj hcard hB hBA h
    have h1 := tieCount_add_card_image σ'' B hB
    have h2 := tieCount_add_card_image σ B hB
    rw [hrank] at h1
    omega
  · have hex_other : ∃ i ∈ rankFiber σ A hA ℓ, i ≠ j := by
      have hne : ((rankFiber σ A hA ℓ).erase j).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hj]
        omega
      rcases hne with ⟨i, hi⟩
      exact ⟨i, (Finset.mem_erase.mp hi).2, (Finset.mem_erase.mp hi).1⟩
    rcases hex_other with ⟨i, hi, hij⟩
    have himg : Finset.univ.image (σ''.rank A hA) =
        insert (ℓ + 1) (Finset.univ.image (σ.rank A hA)) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        σ'', splitRankingUpper_rank_self]
      constructor
      · rintro ⟨x, hx⟩
        by_cases hcond : σ.rank A hA x = ℓ ∧ x ≠ j
        · left
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn] at hx
          exact hx.symm
        · right
          rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hcond] at hx
          exact ⟨x, hx⟩
      · rintro (rfl | ⟨x, hx⟩)
        · exact ⟨i, by simp [(mem_rankFiber σ A hA ℓ i).mp hi, hij]⟩
        · by_cases hcond : σ.rank A hA x = ℓ ∧ x ≠ j
          · have hℓk : ℓ = k := hcond.1.symm.trans hx
            exact ⟨j, by simp [(mem_rankFiber σ A hA ℓ j).mp hj, hℓk]⟩
          · exact ⟨x, by rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hcond, hx]⟩
    have hnot : ℓ + 1 ∉ Finset.univ.image (σ.rank A hA) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro x
      exact rank_not_between σ A hA hj _ (by omega) (by omega) x
    have h1 := tieCount_add_card_image σ'' A hA
    have h2 := tieCount_add_card_image σ A hA
    rw [himg, Finset.card_insert_of_notMem hnot] at h1
    omega

/-! ### Combining voting situations and inductive reduction -/

/-- Weighted combination `(n''_j(A) - n''_i(A)) × N₁ + (n'_i(A) - n'_j(A)) × N₂` of two voting
situations, equalizing the vote counts of candidates `i` and `j` on subset `A`. -/
def combineVS {m : ℕ} (N₁ N₂ : VotingSituation m) (A : Finset (Fin m)) (i j : Fin m) :
    VotingSituation m :=
  addVS (smulVS (votes N₂ A j - votes N₂ A i) N₁) (smulVS (votes N₁ A i - votes N₁ A j) N₂)

/-- Sufficient one-way characterization of `IsQConcordant`: preserving strict rank order and equal
ranks implies full `q`-concordance. -/
private theorem isQConcordant_of_imp {m : ℕ} (N : VotingSituation m) (σ : RankingPattern m)
    (hlt : ∀ (B : Finset (Fin m)) (hB : 2 ≤ B.card) (u v : B),
      σ.rank B hB u < σ.rank B hB v → votes N B v.1 < votes N B u.1)
    (heq : ∀ (B : Finset (Fin m)) (hB : 2 ≤ B.card) (u v : B), u ≠ v →
      σ.rank B hB u = σ.rank B hB v → votes N B u.1 = votes N B v.1) :
    IsQConcordant N σ := by
  intro B hB u v huv
  constructor
  · refine ⟨hlt B hB u v, fun hv ↦ ?_⟩
    rcases lt_trichotomy (σ.rank B hB u) (σ.rank B hB v) with h1 | h2 | h3
    · exact h1
    · have := heq B hB u v huv h2; omega
    · have := hlt B hB v u h3; omega
  · refine ⟨heq B hB u v huv, fun hv ↦ ?_⟩
    rcases lt_trichotomy (σ.rank B hB u) (σ.rank B hB v) with h1 | h2 | h3
    · have := hlt B hB u v h1; omega
    · exact h2
    · have := hlt B hB v u h3; omega

/-- Strict rank comparisons in `σ` are preserved by `splitRankingLower`. -/
private theorem splitRankingLower_lt_of_lt {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m))
    (hA : 2 ≤ A.card) (ℓ : ℕ) (j : A) (hj : j ∈ rankFiber σ A hA ℓ)
    (hcard : 2 ≤ (rankFiber σ A hA ℓ).card) {u v : A}
    (huv : σ.rank A hA u < σ.rank A hA v) :
    (splitRankingLower σ A hA ℓ j hj hcard).rank A hA u <
      (splitRankingLower σ A hA ℓ j hj hcard).rank A hA v := by
  have hjval : σ.rank A hA j = ℓ := (mem_rankFiber σ A hA ℓ j).mp hj
  rw [splitRankingLower_rank_self, splitRankingLower_rank_self]
  by_cases huj : u = j
  · subst huj
    have hvj : v ≠ u := fun h ↦ by subst h; exact lt_irrefl _ huv
    simp only [↓reduceIte, hvj]
    have hge := rank_ge_add_card_rankFiber_of_lt σ A hA hj (hjval ▸ huv)
    omega
  · simp only [huj, ↓reduceIte]
    by_cases hvj : v = j
    · subst hvj
      simp only [↓reduceIte]
      omega
    · simp only [hvj, ↓reduceIte]
      exact huv

/-- Strict rank comparisons in `σ` are preserved by `splitRankingUpper`. -/
private theorem splitRankingUpper_lt_of_lt {m : ℕ} (σ : RankingPattern m) (A : Finset (Fin m))
    (hA : 2 ≤ A.card) (ℓ : ℕ) (j : A) (hj : j ∈ rankFiber σ A hA ℓ)
    (hcard : 2 ≤ (rankFiber σ A hA ℓ).card) {u v : A}
    (huv : σ.rank A hA u < σ.rank A hA v) :
    (splitRankingUpper σ A hA ℓ j hj hcard).rank A hA u <
      (splitRankingUpper σ A hA ℓ j hj hcard).rank A hA v := by
  rw [splitRankingUpper_rank_self, splitRankingUpper_rank_self]
  split_ifs with hu hv hv
  · omega
  · have hge := rank_ge_add_card_rankFiber_of_lt σ A hA hj (hu.1 ▸ huv)
    omega
  · omega
  · exact huv

/-- Combining voting situations concordant with `splitRankingLower` and `splitRankingUpper` yields
a voting situation with positive total voters that is `q`-concordant with `σ`. -/
theorem isQConcordant_combineVS {m : ℕ} {σ : RankingPattern m}
    {A : Finset (Fin m)} {hA : 2 ≤ A.card} {ℓ : ℕ} {i j : A}
    (hi : i ∈ rankFiber σ A hA ℓ) (hj : j ∈ rankFiber σ A hA ℓ) (hij : i ≠ j)
    (hcard : 2 ≤ (rankFiber σ A hA ℓ).card)
    {N₁ N₂ : VotingSituation m}
    (htot₁ : 0 < totalVoters N₁) (htot₂ : 0 < totalVoters N₂)
    (hN₁ : IsQConcordant N₁ (splitRankingLower σ A hA ℓ j hj hcard))
    (hN₂ : IsQConcordant N₂ (splitRankingUpper σ A hA ℓ j hj hcard)) :
    0 < totalVoters (combineVS N₁ N₂ A i.1 j.1) ∧
      IsQConcordant (combineVS N₁ N₂ A i.1 j.1) σ := by
  set σ' := splitRankingLower σ A hA ℓ j hj hcard
  set σ'' := splitRankingUpper σ A hA ℓ j hj hcard
  set a := votes N₂ A j.1 - votes N₂ A i.1
  set b := votes N₁ A i.1 - votes N₁ A j.1
  have hival : σ.rank A hA i = ℓ := (mem_rankFiber σ A hA ℓ i).mp hi
  have hjval : σ.rank A hA j = ℓ := (mem_rankFiber σ A hA ℓ j).mp hj
  have hlt₁ : votes N₁ A j.1 < votes N₁ A i.1 := by
    refine (hN₁ A hA i j hij).1.mp ?_
    simp [σ', splitRankingLower_rank_self, hij, hival]
    omega
  have hlt₂ : votes N₂ A i.1 < votes N₂ A j.1 := by
    refine (hN₂ A hA j i hij.symm).1.mp ?_
    simp [σ'', splitRankingUpper_rank_self, hij, hival, hjval]
  have ha : 0 < a := Nat.sub_pos_of_lt hlt₂
  have hb : 0 < b := Nat.sub_pos_of_lt hlt₁
  have hvotes : ∀ B x, votes (combineVS N₁ N₂ A i.1 j.1) B x =
      a * votes N₁ B x + b * votes N₂ B x := fun B x ↦ by
    simp only [combineVS, votes_addVS, votes_smulVS, a, b]
  refine ⟨?_, ?_⟩
  · rw [combineVS, totalVoters_addVS, totalVoters_smulVS, totalVoters_smulVS]
    exact add_pos (Nat.mul_pos ha htot₁) (Nat.mul_pos hb htot₂)
  · refine isQConcordant_of_imp (combineVS N₁ N₂ A i.1 j.1) σ ?_ ?_
    · intro B hB u v huv
      have hne : u ≠ v := fun heq ↦ by subst heq; exact lt_irrefl _ huv
      have hlt_split : σ'.rank B hB u < σ'.rank B hB v ∧ σ''.rank B hB u < σ''.rank B hB v := by
        by_cases hBA : B = A
        · subst hBA
          exact ⟨splitRankingLower_lt_of_lt σ B hB ℓ j hj hcard huv,
            splitRankingUpper_lt_of_lt σ B hB ℓ j hj hcard huv⟩
        · rw [splitRankingLower_rank_of_ne σ A hA ℓ j hj hcard hB hBA u,
            splitRankingLower_rank_of_ne σ A hA ℓ j hj hcard hB hBA v,
            splitRankingUpper_rank_of_ne σ A hA ℓ j hj hcard hB hBA u,
            splitRankingUpper_rank_of_ne σ A hA ℓ j hj hcard hB hBA v]
          exact ⟨huv, huv⟩
      have hv1 : votes N₁ B v.1 < votes N₁ B u.1 := (hN₁ B hB u v hne).1.mp hlt_split.1
      have hv2 : votes N₂ B v.1 < votes N₂ B u.1 := (hN₂ B hB u v hne).1.mp hlt_split.2
      rw [hvotes B v.1, hvotes B u.1]
      exact Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hv1 ha) (Nat.mul_lt_mul_of_pos_left hv2 hb)
    · intro B hB u v huv heq
      by_cases hBA : B = A
      · subst hBA
        by_cases hℓ : σ.rank B hB u = ℓ
        · have hvℓ : σ.rank B hB v = ℓ := heq.symm.trans hℓ
          have hfiber_eq : ∀ x : B, σ.rank B hB x = ℓ →
              votes (combineVS N₁ N₂ B i.1 j.1) B x.1 =
                votes (combineVS N₁ N₂ B i.1 j.1) B j.1 := by
            intro x hx
            have hij_eq : votes (combineVS N₁ N₂ B i.1 j.1) B i.1 =
                votes (combineVS N₁ N₂ B i.1 j.1) B j.1 := by
              rw [hvotes B i.1, hvotes B j.1]
              have hle1 : votes N₁ B j.1 ≤ votes N₁ B i.1 := le_of_lt hlt₁
              have hle2 : votes N₂ B i.1 ≤ votes N₂ B j.1 := le_of_lt hlt₂
              zify [a, b, hle1, hle2]
              ring
            by_cases hxj : x = j
            · subst hxj; rfl
            · by_cases hxi : x = i
              · subst hxi; exact hij_eq
              · have hx1 : votes N₁ B x.1 = votes N₁ B i.1 := by
                  refine (hN₁ B hB x i hxi).2.mp ?_
                  simp [σ', splitRankingLower_rank_self, hxj, hij, hx, hival]
                have hx2 : votes N₂ B x.1 = votes N₂ B i.1 := by
                  refine (hN₂ B hB x i hxi).2.mp ?_
                  simp [σ'', splitRankingUpper_rank_self, hxj, hij, hx, hival]
                rw [← hij_eq, hvotes B x.1, hvotes B i.1, hx1, hx2]
          rw [hfiber_eq u hℓ, hfiber_eq v hvℓ]
        · have hvℓ : σ.rank B hB v ≠ ℓ := fun h ↦ hℓ (heq.trans h)
          have huj : u ≠ j := fun h ↦ hℓ (h ▸ hjval)
          have hvj : v ≠ j := fun h ↦ hvℓ (h ▸ hjval)
          have hv1 : votes N₁ B u.1 = votes N₁ B v.1 := by
            refine (hN₁ B hB u v huv).2.mp ?_
            simp [σ', splitRankingLower_rank_self, huj, hvj, heq]
          have hv2 : votes N₂ B u.1 = votes N₂ B v.1 := by
            refine (hN₂ B hB u v huv).2.mp ?_
            simp [σ'', splitRankingUpper_rank_self, hvℓ, heq]
          rw [hvotes B u.1, hvotes B v.1, hv1, hv2]
      · have hv1 : votes N₁ B u.1 = votes N₁ B v.1 := by
          refine (hN₁ B hB u v huv).2.mp ?_
          rw [splitRankingLower_rank_of_ne σ A hA ℓ j hj hcard hB hBA u,
            splitRankingLower_rank_of_ne σ A hA ℓ j hj hcard hB hBA v]
          exact heq
        have hv2 : votes N₂ B u.1 = votes N₂ B v.1 := by
          refine (hN₂ B hB u v huv).2.mp ?_
          rw [splitRankingUpper_rank_of_ne σ A hA ℓ j hj hcard hB hBA u,
            splitRankingUpper_rank_of_ne σ A hA ℓ j hj hcard hB hBA v]
          exact heq
        rw [hvotes B u.1, hvotes B v.1, hv1, hv2]

/-- Inductive reduction: if every strict ranking pattern admits a `q`-concordant voting situation
with positive total voters, then every ranking pattern admits one. -/
theorem exists_isQConcordant_of_forall_strict {m : ℕ}
    (hstrict : ∀ τ : RankingPattern m, τ.IsStrict →
      ∃ N : VotingSituation m, 0 < totalVoters N ∧ IsQConcordant N τ)
    (σ : RankingPattern m) :
    ∃ N : VotingSituation m, 0 < totalVoters N ∧ IsQConcordant N σ := by
  suffices h : ∀ (k : ℕ) (σ : RankingPattern m), tieIndex σ = k →
      ∃ N : VotingSituation m, 0 < totalVoters N ∧ IsQConcordant N σ from
    h (tieIndex σ) σ rfl
  intro k
  induction k with
  | zero =>
    intro σ h0
    exact hstrict σ ((tieIndex_eq_zero_iff_isStrict σ).mp h0)
  | succ k ih =>
    intro σ hk
    obtain ⟨A, hA, ℓ, _, hcard⟩ := exists_tie_fiber_of_tieIndex_pos (by omega : 0 < tieIndex σ)
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (rankFiber σ A hA ℓ).card)
    have hk₁ : tieIndex (splitRankingLower σ A hA ℓ j hj hcard) = k := by
      have := tieIndex_splitRankingLower σ A hA ℓ j hj hcard
      omega
    have hk₂ : tieIndex (splitRankingUpper σ A hA ℓ j hj hcard) = k := by
      have := tieIndex_splitRankingUpper σ A hA ℓ j hj hcard
      omega
    obtain ⟨N₁, htot₁, hN₁⟩ := ih (splitRankingLower σ A hA ℓ j hj hcard) hk₁
    obtain ⟨N₂, htot₂, hN₂⟩ := ih (splitRankingUpper σ A hA ℓ j hj hcard) hk₂
    exact ⟨combineVS N₁ N₂ A i.1 j.1,
      isQConcordant_combineVS hi hj hij hcard htot₁ htot₂ hN₁ hN₂⟩

/-! ### Cardinality formula and bounds for ranking patterns -/

/-- Decidability of strictness for a ranking pattern. -/
instance instDecidablePredIsStrict {m : ℕ} : DecidablePred (@RankingPattern.IsStrict m) :=
  fun σ ↦ decidable_of_iff
    (∀ (A : Finset (Fin m)), ∀ (hA : 2 ≤ A.card), ∀ (x y : A),
      σ.rank A hA x = σ.rank A hA y → x = y)
    Iff.rfl

/-- Grouping a product over subsets of `Fin m` of size at least `2` by subset cardinality. -/
private theorem prod_subsets_ge_two_eq (m : ℕ) (g : ℕ → ℕ) :
    ∏ A : {A : Finset (Fin m) // 2 ≤ A.card}, g A.1.card =
      ∏ h ∈ Finset.Icc 2 m, (g h) ^ (m.choose h) := by
  let U : Finset (Finset (Fin m)) := Finset.univ.filter (fun A : Finset (Fin m) ↦ 2 ≤ A.card)
  have hsub : ∏ A : {A : Finset (Fin m) // 2 ≤ A.card}, g A.1.card = ∏ A ∈ U, g A.card := by
    rw [← Finset.prod_coe_sort U (fun A ↦ g A.card)]
    refine Fintype.prod_equiv
      (Equiv.subtypeEquivRight fun A ↦ by simp [U]) _ _ (fun _ ↦ rfl)
  rw [hsub]
  have hmaps : ∀ A ∈ U, A.card ∈ Finset.Icc 2 m := fun A hA ↦ by
    rw [Finset.mem_Icc]
    have hle : A.card ≤ m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ A
    exact ⟨(Finset.mem_filter.mp hA).2, hle⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun h hh ↦ ?_
  have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
  have hfib : U.filter (fun A : Finset (Fin m) ↦ A.card = h) =
      (Finset.univ : Finset (Fin m)).powersetCard h := by
    ext A
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨hc ▸ hh2, hc⟩⟩
  rw [hfib]
  trans ∏ _A ∈ (Finset.univ : Finset (Fin m)).powersetCard h, g h
  · refine Finset.prod_congr rfl fun A hA ↦ ?_
    rw [(Finset.mem_powersetCard.mp hA).2]
  · rw [Finset.prod_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality of the set of strict ranking patterns on `m` candidates. -/
theorem card_strictRankingPattern_eq (m : ℕ) :
    Fintype.card {σ : RankingPattern m // σ.IsStrict} =
      ∏ h ∈ Finset.Icc 2 m, (h.factorial) ^ (m.choose h) := by
  let e : {σ : RankingPattern m // σ.IsStrict} ≃
      ∀ A : {A : Finset (Fin m) // 2 ≤ A.card}, (A.1 ≃ Fin A.1.card) :=
    { toFun := fun ⟨σ, hσ⟩ A ↦
        Equiv.ofBijective
          (fun i : A.1 ↦
            ⟨σ.rank A.1 A.2 i - 1, by
              have h1 := (σ.isRanking A.1 A.2).one_le i
              have h2 := (σ.isRanking A.1 A.2).le_card i
              omega⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun x y hxy ↦ hσ A.1 A.2 (by
              have hx := (σ.isRanking A.1 A.2).one_le x
              have hy := (σ.isRanking A.1 A.2).one_le y
              have hval : σ.rank A.1 A.2 x - 1 = σ.rank A.1 A.2 y - 1 := congrArg Fin.val hxy
              omega), by rw [Fintype.card_coe, Fintype.card_fin]⟩)
      invFun := fun f ↦
        ⟨{ rank := fun A hA i ↦ (f ⟨A, hA⟩ i).val + 1
           isRanking := fun A hA ↦
             ((isStrictRankingFunction_iff_inj_bounds A _).mpr
               ⟨fun i ↦ ⟨by omega, (f ⟨A, hA⟩ i).isLt⟩,
                fun x y hxy ↦ (f ⟨A, hA⟩).injective (Fin.ext (by omega))⟩).1 },
         fun A hA x y hxy ↦ (f ⟨A, hA⟩).injective (Fin.ext (by dsimp only at hxy; omega))⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        ext A hA i
        have h1 := (σ.isRanking A hA).one_le i
        change σ.rank A hA i - 1 + 1 = σ.rank A hA i
        omega
      right_inv := fun f ↦ by
        funext A
        ext i
        change (f A i).val + 1 - 1 = (f A i).val
        omega }
  rw [Fintype.card_congr e, Fintype.card_pi]
  have hfac : ∀ A : {A : Finset (Fin m) // 2 ≤ A.card},
      Fintype.card (A.1 ≃ Fin A.1.card) = (A.1.card).factorial := fun A ↦ by
    let eA : A.1 ≃ Fin A.1.card := Fintype.equivFinOfCardEq (Fintype.card_coe A.1)
    rw [Fintype.card_congr (Equiv.equivCongr eA (Equiv.refl (Fin A.1.card))),
      Fintype.card_perm, Fintype.card_fin]
  simp_rw [hfac]
  exact prod_subsets_ge_two_eq m Nat.factorial

/-- For `m ≥ 2`, the number of strict ranking patterns is strictly smaller than the total number
of ranking patterns. -/
theorem card_strictRankingPattern_lt_card_rankingPattern {m : ℕ} (hm : 2 ≤ m) :
    Fintype.card {σ : RankingPattern m // σ.IsStrict} < Fintype.card (RankingPattern m) := by
  refine Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
    (b := RankingPattern.allTied m) ?_
  rintro ⟨⟨σ, hσ⟩, heq⟩
  dsimp only at heq
  subst heq
  have huniv : 2 ≤ (Finset.univ : Finset (Fin m)).card := by
    simpa [Fintype.card_fin] using hm
  let i0 : (Finset.univ : Finset (Fin m)) := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let i1 : (Finset.univ : Finset (Fin m)) := ⟨⟨1, by omega⟩, Finset.mem_univ _⟩
  have hEq : i0 = i1 := hσ Finset.univ huniv (by simp)
  have hval : (0 : ℕ) = 1 := congrArg (fun x : (Finset.univ : Finset (Fin m)) ↦ x.1.val) hEq
  omega

/-- For `m ≥ 2`, the total number of ranking patterns is strictly smaller than the total number
of unconstrained functions `A → {1, ..., |A|}` across all subsets `A` with `|A| ≥ 2`. -/
theorem card_rankingPattern_lt_prod_pow {m : ℕ} (hm : 2 ≤ m) :
    Fintype.card (RankingPattern m) < ∏ h ∈ Finset.Icc 2 m, (h ^ h) ^ (m.choose h) := by
  let φ : RankingPattern m →
      (∀ A : {A : Finset (Fin m) // 2 ≤ A.card}, A.1 → Fin A.1.card) :=
    fun σ A i ↦
      ⟨σ.rank A.1 A.2 i - 1, by
        have h1 := (σ.isRanking A.1 A.2).one_le i
        have h2 := (σ.isRanking A.1 A.2).le_card i
        omega⟩
  have hφ_inj : Function.Injective φ := by
    intro σ₁ σ₂ h
    ext A hA i
    have hi := congrArg Fin.val (congrFun (congrFun h ⟨A, hA⟩) i)
    dsimp only [φ] at hi
    have h1 := (σ₁.isRanking A hA).one_le i
    have h2 := (σ₂.isRanking A hA).one_le i
    omega
  let g : ∀ A : {A : Finset (Fin m) // 2 ≤ A.card}, A.1 → Fin A.1.card :=
    fun A _ ↦ ⟨1, by have := A.2; omega⟩
  have hg_notMem : g ∉ Set.range φ := by
    rintro ⟨σ, hσ⟩
    have huniv : 2 ≤ (Finset.univ : Finset (Fin m)).card := by
      simpa [Fintype.card_fin] using hm
    let U : {A : Finset (Fin m) // 2 ≤ A.card} := ⟨Finset.univ, huniv⟩
    have hall : ∀ j : U.1, σ.rank U.1 U.2 j = 2 := fun j ↦ by
      have hj := congrArg Fin.val (congrFun (congrFun hσ U) j)
      dsimp only [φ, g] at hj
      have h1 := (σ.isRanking U.1 U.2).one_le j
      omega
    let i0 : U.1 := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hr := (σ.isRanking U.1 U.2).eq_one_add_card_lt i0
    have hemp : Finset.univ.filter (fun j : U.1 ↦ σ.rank U.1 U.2 j < σ.rank U.1 U.2 i0) = ∅ := by
      ext j
      simp [hall j, hall i0]
    rw [hemp, Finset.card_empty, hall i0] at hr
    omega
  have hlt := Fintype.card_lt_of_injective_of_notMem φ hφ_inj hg_notMem
  have hcard :
      Fintype.card (∀ A : {A : Finset (Fin m) // 2 ≤ A.card}, A.1 → Fin A.1.card) =
        ∏ h ∈ Finset.Icc 2 m, (h ^ h) ^ (m.choose h) := by
    rw [Fintype.card_pi]
    simp_rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact prod_subsets_ge_two_eq m (fun h ↦ h ^ h)
  rwa [hcard] at hlt

end Papers.arxiv_2205_15679
