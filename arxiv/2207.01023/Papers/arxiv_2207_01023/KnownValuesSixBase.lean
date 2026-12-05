module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Horňák, "On the achromatic number of
   the Cartesian product of two complete graphs", arXiv:2207.01023,
   https://arxiv.org/abs/2207.01023. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01023.RowSupportAux

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower Bounds and Bitmask Utilities for $K_6 \square K_q$ in `arXiv:2207.01023`

Block-matrix lower bounds for $\mathrm{achr}(K_6 \square K_q)$, row-support disjointness and
permutation lemmas, and a 6-bit mask evaluator for discharging weighted linear inequalities from
Mirko Horňák, *"On the achromatic number of the Cartesian product of two complete graphs"*
(`arXiv:2207.01023`), formalized on canonical `SimpleGraph` and `Finset` carriers under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2207_01023.theorem_known_part5_lower`: lower bound `2 * q + 3 ≤
  achrCompleteProd 6 q` for odd `q ≥ 41`.
- `Papers.arxiv_2207_01023.theorem_known_part6_lower`: lower bound `2 * q + 4 ≤
  achrCompleteProd 6 q` for even `q ≥ 42`.
- `Papers.arxiv_2207_01023.activePairs`: active 2-row support sets in `Fin 6`.
- `Papers.arxiv_2207_01023.weighted_bound_6_contra`: general weighted-inequality contradiction
  lemmas backed by `checkSpec6` and `cw_spec_contra`.

## Source correspondence

Corresponds to `main.tex`:
- Theorem 1 (`\label{known}`, `main.tex:61-67`), Parts 5–6 lower bounds and counting setup.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_01023

/-! ### 1. Block Matrices and Lower Bounds for $p = 6$ -/

private def matE4 : Fin 6 → Fin 4 → Fin 12
  | 0,0 => 0 | 0,1 => 1 | 0,2 => 2 | 0,3 => 3 | 1,0 => 1 | 1,1 => 0 | 1,2 => 3 | 1,3 => 2
  | 2,0 => 4 | 2,1 => 5 | 2,2 => 6 | 2,3 => 7 | 3,0 => 6 | 3,1 => 7 | 3,2 => 4 | 3,3 => 5
  | 4,0 => 8 | 4,1 => 9 | 4,2 => 10 | 4,3 => 11 | 5,0 => 11 | 5,1 => 10 | 5,2 => 9 | 5,3 => 8

private def matO3 : Fin 6 → Fin 3 → Fin 9
  | 0,0 => 0 | 0,1 => 1 | 0,2 => 2 | 1,0 => 1 | 1,1 => 2 | 1,2 => 0 | 2,0 => 3 | 2,1 => 4 | 2,2 => 5
  | 3,0 => 4 | 3,1 => 5 | 3,2 => 3 | 4,0 => 6 | 4,1 => 7 | 4,2 => 8 | 5,0 => 7 | 5,1 => 8 | 5,2 => 6

private def matB4 : Fin 6 → Fin 4 → Fin 8
  | 0,0 => 0 | 0,1 => 1 | 0,2 => 4 | 0,3 => 5 | 1,0 => 2 | 1,1 => 3 | 1,2 => 6 | 1,3 => 7
  | 2,0 => 4 | 2,1 => 0 | 2,2 => 2 | 2,3 => 6 | 3,0 => 1 | 3,1 => 5 | 3,2 => 7 | 3,3 => 3
  | 4,0 => 3 | 4,1 => 7 | 4,2 => 0 | 4,3 => 4 | 5,0 => 5 | 5,1 => 6 | 5,2 => 1 | 5,3 => 2

private def matB6 : Fin 6 → Fin 6 → Fin 12
  | 0,0 => 0 | 0,1 => 1 | 0,2 => 4 | 0,3 => 5 | 0,4 => 8 | 0,5 => 9
  | 1,0 => 2 | 1,1 => 3 | 1,2 => 6 | 1,3 => 7 | 1,4 => 10 | 1,5 => 11
  | 2,0 => 4 | 2,1 => 0 | 2,2 => 2 | 2,3 => 8 | 2,4 => 6 | 2,5 => 10
  | 3,0 => 1 | 3,1 => 5 | 3,2 => 3 | 3,3 => 9 | 3,4 => 11 | 3,5 => 7
  | 4,0 => 3 | 4,1 => 4 | 4,2 => 0 | 4,3 => 11 | 4,4 => 7 | 4,5 => 8
  | 5,0 => 5 | 5,1 => 2 | 5,2 => 1 | 5,3 => 10 | 5,4 => 9 | 5,5 => 6

private def pairSets3 : List (List (Fin 6)) := [[0, 1], [2, 3], [4, 5]]

private def transSets4 : List (List (Fin 6)) := [[0, 2, 4], [0, 3, 5], [1, 2, 5], [1, 3, 4]]

private def pairOrTransSets7 : List (List (Fin 6)) := pairSets3 ++ transSets4

private abbrev CoversInSets {β γ : Type*} (M : Fin 6 → β → γ)
    (L : List (List (Fin 6))) : Prop :=
  ∀ c : γ, ∃ S ∈ L, ∀ i ∈ S, ∃ j : β, M i j = c

private lemma pairOrTrans_meets_trans :
    ∀ S ∈ pairOrTransSets7, ∀ T ∈ transSets4, ∃ i : Fin 6, i ∈ S ∧ i ∈ T := by decide

private lemma isComplete_fin {q a : ℕ} [NeZero q] (M : Fin 6 → Fin q → Fin a)
    (hr : ∀ i j₁ j₂, M i j₁ = M i j₂ → j₁ = j₂) (hc : ∀ j i₁ i₂, M i₁ j = M i₂ j → i₁ = i₂)
    (hall : ∀ x y : Fin a, (∃ i j₁ j₂, M i j₁ = x ∧ M i j₂ = y) ∨
      (∃ j i₁ i₂, M i₁ j = x ∧ M i₂ j = y)) : SimpleGraph.IsCompleteBoxMatrix M :=
  (SimpleGraph.isCompleteBoxMatrix_iff_forall_ne_of_nonempty M).mpr
    ⟨⟨fun i _ _ ↦ hr i _ _, fun j _ _ ↦ hc j _ _⟩, fun c₁ c₂ _ ↦ hall c₁ c₂⟩

private lemma isRowComplete_fin {q a : ℕ} [NeZero q] (M : Fin 6 → Fin q → Fin a)
    (hr : ∀ i j₁ j₂, M i j₁ = M i j₂ → j₁ = j₂) (hc : ∀ j i₁ i₂, M i₁ j = M i₂ j → i₁ = i₂)
    (hall : ∀ x y : Fin a, ∃ i j₁ j₂, M i j₁ = x ∧ M i j₂ = y) :
    SimpleGraph.IsRowCompleteBoxMatrix M :=
  (SimpleGraph.isRowCompleteBoxMatrix_iff_forall_ne_of_nonempty M).mpr
    ⟨⟨fun i _ _ ↦ hr i _ _, fun j _ _ ↦ hc j _ _⟩, fun c₁ c₂ _ ↦ hall c₁ c₂⟩

private lemma covers_pair3 {β γ : Type*} {M : Fin 6 → β → γ} (h : CoversInSets M pairSets3) :
    CoversInSets M pairOrTransSets7 :=
  fun c ↦ let ⟨S, hS, hc⟩ := h c; ⟨S, List.mem_append_left _ hS, hc⟩

private lemma matE4_ok :
    SimpleGraph.IsCompleteBoxMatrix matE4 ∧ CoversInSets matE4 pairOrTransSets7 :=
  ⟨isComplete_fin matE4 (by decide) (by decide) (by decide), covers_pair3 (by decide)⟩

private lemma matO3_ok :
    SimpleGraph.IsCompleteBoxMatrix matO3 ∧ CoversInSets matO3 pairOrTransSets7 :=
  ⟨isComplete_fin matO3 (by decide) (by decide) (by decide), covers_pair3 (by decide)⟩

private lemma matB4_ok :
    SimpleGraph.IsRowCompleteBoxMatrix matB4 ∧ CoversInSets matB4 transSets4 :=
  ⟨isRowComplete_fin matB4 (by decide) (by decide) (by decide), by decide⟩

private lemma matB6_ok :
    SimpleGraph.IsRowCompleteBoxMatrix matB6 ∧ CoversInSets matB6 transSets4 :=
  ⟨isRowComplete_fin matB6 (by decide) (by decide) (by decide), by decide⟩

private def matrixSixMult (m : ℕ) : Fin 6 → Fin m × Fin 4 → Fin m × Fin 8
  | i, (k, j) => (k, matB4 i j)

private lemma matrixSixMult_isRowComplete {m : ℕ} (hm : 1 ≤ m) :
    SimpleGraph.IsRowCompleteBoxMatrix (matrixSixMult m) := by
  have : Nonempty (Fin 6) := ⟨0⟩
  have : Nonempty (Fin m × Fin 4) := ⟨(⟨0, hm⟩, 0)⟩
  rw [SimpleGraph.isRowCompleteBoxMatrix_iff_forall_ne_of_nonempty]
  refine ⟨⟨fun i _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (matB4_ok.1.1.1 i (Prod.mk.inj h).2),
    fun ⟨_, j⟩ _ _ h ↦ matB4_ok.1.1.2 j (congrArg Prod.snd h)⟩, fun ⟨k₁, c₁⟩ ⟨k₂, c₂⟩ _ ↦ ?_⟩
  exact if hc : c₁ = c₂ then
    let ⟨⟨i, j⟩, hij⟩ := matB4_ok.1.2.1 c₁
    ⟨i, (k₁, j), (k₂, j), Prod.ext rfl hij, Prod.ext rfl (hc ▸ hij)⟩
  else let ⟨i, j₁, j₂, h1, h2⟩ := matB4_ok.1.2.2 c₁ c₂ hc
    ⟨i, (k₁, j₁), (k₂, j₂), Prod.ext rfl h1, Prod.ext rfl h2⟩

private lemma matrixSixMult_covers (m : ℕ) : CoversInSets (matrixSixMult m) transSets4 :=
  fun ⟨k, c⟩ ↦ let ⟨S, hS, hc⟩ := matB4_ok.2 c
    ⟨S, hS, fun i hi ↦ let ⟨j, hj⟩ := hc i hi; ⟨(k, j), Prod.ext rfl hj⟩⟩

private lemma isCompleteBoxMatrix_sumMap {β₁ β₂ γ₁ γ₂ : Type*}
    {M₁ : Fin 6 → β₁ → γ₁} {M₂ : Fin 6 → β₂ → γ₂}
    (h₁ : SimpleGraph.IsCompleteBoxMatrix M₁) (h₂ : SimpleGraph.IsRowCompleteBoxMatrix M₂)
    (hc₁ : CoversInSets M₁ pairOrTransSets7) (hc₂ : CoversInSets M₂ transSets4) :
    SimpleGraph.IsCompleteBoxMatrix (fun i ↦ Sum.map (M₁ i) (M₂ i)) := by
  rw [SimpleGraph.isCompleteBoxMatrix_iff]
  refine ⟨isProperBoxMatrix_sumElim
    ⟨fun i _ _ h ↦ h₁.1.1 i (Sum.inl_injective h), fun j _ _ h ↦ h₁.1.2 j (Sum.inl_injective h)⟩
    ⟨fun i _ _ h ↦ h₂.1.1 i (Sum.inr_injective h), fun j _ _ h ↦ h₂.1.2 j (Sum.inr_injective h)⟩
    (fun _ _ _ _ h ↦ by cases h), fun
      | .inl c₁ => let ⟨⟨i, j⟩, hij⟩ := h₁.2.1 c₁; ⟨(i, .inl j), congrArg Sum.inl hij⟩
      | .inr d₂ => let ⟨⟨i, j⟩, hij⟩ := h₂.2.1 d₂; ⟨(i, .inr j), congrArg Sum.inr hij⟩,
    fun z₁ z₂ hne ↦ ?_⟩
  have hmix (c₁ : γ₁) (d₂ : γ₂) : ∃ i j₁ j₂, M₁ i j₁ = c₁ ∧ M₂ i j₂ = d₂ :=
    let ⟨S, hS, hs⟩ := hc₁ c₁; let ⟨T, hT, ht⟩ := hc₂ d₂
    let ⟨i, hiS, hiT⟩ := pairOrTrans_meets_trans S hS T hT
    ⟨i, (hs i hiS).choose, (ht i hiT).choose, (hs i hiS).choose_spec, (ht i hiT).choose_spec⟩
  rcases z₁ with c₁ | d₁ <;> rcases z₂ with c₂ | d₂
  · rcases h₁.2.2 c₁ c₂ (fun h ↦ hne (congrArg Sum.inl h)) with
      ⟨i, j₁, j₂, h1, h2⟩ | ⟨j, i₁, i₂, h1, h2⟩
    · exact .inl ⟨i, .inl j₁, .inl j₂, congrArg Sum.inl h1, congrArg Sum.inl h2⟩
    · exact .inr ⟨.inl j, i₁, i₂, congrArg Sum.inl h1, congrArg Sum.inl h2⟩
  · exact let ⟨i, j₁, j₂, h1, h2⟩ := hmix c₁ d₂
      .inl ⟨i, .inl j₁, .inr j₂, congrArg Sum.inl h1, congrArg Sum.inr h2⟩
  · exact let ⟨i, j₁, j₂, h1, h2⟩ := hmix c₂ d₁
      .inl ⟨i, .inr j₂, .inl j₁, congrArg Sum.inr h2, congrArg Sum.inl h1⟩
  · exact let ⟨i, j₁, j₂, h1, h2⟩ := h₂.2.2 d₁ d₂ (fun h ↦ hne (congrArg Sum.inr h))
      .inl ⟨i, .inr j₁, .inr j₂, congrArg Sum.inr h1, congrArg Sum.inr h2⟩

private lemma covers_sumMap {β₁ β₂ γ₁ γ₂ : Type*}
    {M₁ : Fin 6 → β₁ → γ₁} {M₂ : Fin 6 → β₂ → γ₂}
    (hc₁ : CoversInSets M₁ pairOrTransSets7) (hc₂ : CoversInSets M₂ transSets4) :
    CoversInSets (fun i ↦ Sum.map (M₁ i) (M₂ i)) pairOrTransSets7 := fun
  | .inl c₁ => let ⟨S, hS, hc⟩ := hc₁ c₁
      ⟨S, hS, fun i hi ↦ let ⟨j, hj⟩ := hc i hi; ⟨.inl j, congrArg Sum.inl hj⟩⟩
  | .inr d₂ => let ⟨T, hT, hc⟩ := hc₂ d₂
      ⟨T, List.mem_append_right _ hT,
        fun i hi ↦ ⟨.inr (hc i hi).choose, congrArg Sum.inr (hc i hi).choose_spec⟩⟩

private lemma lower_of_sumMap {β₁ γ₁ : Type*} {M₁ : Fin 6 → β₁ → γ₁}
    (h₁ : SimpleGraph.IsCompleteBoxMatrix M₁) (hc₁ : CoversInSets M₁ pairOrTransSets7)
    [Fintype β₁] [Fintype γ₁] {q m : ℕ} (hm : 1 ≤ m) (hq : q = Fintype.card β₁ + 4 * m) :
    Fintype.card γ₁ + 8 * m ≤ achrCompleteProd 6 q := by
  subst hq; simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using
    le_achrCompleteProd_of_isCompleteBoxMatrix (isCompleteBoxMatrix_sumMap h₁
      (matrixSixMult_isRowComplete hm) hc₁ (matrixSixMult_covers m))

/-- Lower bound `2 * q + 3 ≤ achrCompleteProd 6 q` for odd `q ≥ 41`. -/
theorem theorem_known_part5_lower {q : ℕ} (hq : 41 ≤ q) (hodd : Odd q) :
    2 * q + 3 ≤ achrCompleteProd 6 q := by
  have := Nat.odd_iff.mp hodd; rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with h1 | h3
  · simpa [Fintype.card_sum, Fintype.card_fin, show 2 * q + 3 = 21 + 8 * ((q - 9) / 4) by omega]
      using lower_of_sumMap (isCompleteBoxMatrix_sumMap matO3_ok.1 matB6_ok.1 matO3_ok.2 matB6_ok.2)
        (covers_sumMap matO3_ok.2 matB6_ok.2) (by omega)
        (show q = Fintype.card (Fin 3 ⊕ Fin 6) + 4 * ((q - 9) / 4) by simp; omega)
  · simpa [Fintype.card_fin, show 2 * q + 3 = 9 + 8 * (q / 4) by omega] using lower_of_sumMap
      matO3_ok.1 matO3_ok.2 (by omega) (show q = Fintype.card (Fin 3) + 4 * (q / 4) by simp; omega)

/-- Lower bound `2 * q + 4 ≤ achrCompleteProd 6 q` for even `q ≥ 42`. -/
theorem theorem_known_part6_lower {q : ℕ} (hq : 42 ≤ q) (heven : Even q) :
    2 * q + 4 ≤ achrCompleteProd 6 q := by
  have := Nat.even_iff.mp heven; rcases (by omega : q % 4 = 0 ∨ q % 4 = 2) with h0 | h2
  · simpa [Fintype.card_fin, show 2 * q + 4 = 12 + 8 * (q / 4 - 1) by omega] using
      lower_of_sumMap matE4_ok.1 matE4_ok.2 (by omega)
        (show q = Fintype.card (Fin 4) + 4 * (q / 4 - 1) by simp; omega)
  · simpa [Fintype.card_sum, Fintype.card_fin, show 2 * q + 4 = 24 + 8 * ((q - 10) / 4) by omega]
      using lower_of_sumMap (isCompleteBoxMatrix_sumMap matE4_ok.1 matB6_ok.1 matE4_ok.2 matB6_ok.2)
        (covers_sumMap matE4_ok.2 matB6_ok.2) (by omega)
        (show q = Fintype.card (Fin 4 ⊕ Fin 6) + 4 * ((q - 10) / 4) by simp; omega)

/-! ### 2. Row-Support Counts, Permutations, and Disjointness Bounds -/

/-- Total number of colors whose row-support in `M` is disjoint from `e`. -/
abbrev compCount {q a : ℕ} (M : Fin 6 → Fin q → Fin a) (e : Finset (Fin 6)) : ℕ :=
  ∑ S ∈ (Finset.univ \ e).powerset, supportCount M S

/-- The finset of 2-element row sets with positive support count in `M`. -/
abbrev activePairs {q a : ℕ} (M : Fin 6 → Fin q → Fin a) : Finset (Finset (Fin 6)) :=
  Finset.univ.filter fun e : Finset (Fin 6) ↦ e.card = 2 ∧ 0 < supportCount M e

/-- Cardinality of the complement of `S` in `Fin 6`. -/
theorem fin6_univ_sdiff_card (S : Finset (Fin 6)) : (Finset.univ \ S).card = 6 - S.card := by
  have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  simp only [Finset.card_univ, Fintype.card_fin] at this; omega

private lemma compCount_pos_of_mem_activePairs {q a : ℕ} (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ)
    {e : Finset (Fin 6)} (he : e ∈ activePairs M) : 0 < compCount M e := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp he).2.1; by_contra hz
  have := achrCompleteProd_le_two_mul_of_paired_edge hM hij (Nat.eq_zero_of_not_pos hz); omega

/-- For any active pair `e` in `M`, at most `8` colors are supported on `Finset.univ \ e`. -/
theorem compCount_le_eight {q a : ℕ} (hq : 1 ≤ q) {M : Fin 6 → Fin q → Fin a}
    (hM : M ∈ MatClass 6 q Finset.univ) {e : Finset (Fin 6)} (he : e ∈ activePairs M) :
    compCount M e ≤ 8 := by
  rcases Finset.mem_filter.mp he with ⟨_, hcard, hpos⟩
  have := sum_supportCount_subset_le (p := 6) (q := q) (by omega) hq hM (A := e)
    (B := Finset.univ \ e) (Finset.disjoint_right.mpr fun _ hx ↦ (Finset.mem_sdiff.mp hx).2) hpos
  rw [hcard, fin6_univ_sdiff_card, hcard] at this; omega

private lemma supportCount_le_of_disjoint {q a : ℕ} (hq : 1 ≤ q) {M : Fin 6 → Fin q → Fin a}
    (hM : M ∈ MatClass 6 q Finset.univ) {S T : Finset (Fin 6)} (hdisj : Disjoint T S)
    (hTpos : 0 < supportCount M T) : supportCount M S ≤ S.card * T.card := by
  rw [Nat.mul_comm]; exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_powerset.mpr Finset.Subset.rfl)).trans
    (sum_supportCount_subset_le (p := 6) (q := q) (by omega) hq hM hdisj hTpos)

/-- Every active pair `e` has support count at most `8` when `2 * q + 4 ≤ a`. -/
theorem supportCount_pair_le_eight {q a : ℕ} (hq : 1 ≤ q) (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ)
    {e : Finset (Fin 6)} (he : e ∈ activePairs M) : supportCount M e ≤ 8 := by
  obtain ⟨S, hSmem, hSne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (Nat.ne_of_gt (compCount_pos_of_mem_activePairs ha_lb hM he))
  have hSsub := Finset.mem_powerset.mp hSmem
  have hle := supportCount_le_of_disjoint hq hM (Finset.disjoint_left.mpr fun _ hxS hxe ↦
    (Finset.mem_sdiff.mp (hSsub hxS)).2 hxe) (Nat.pos_of_ne_zero hSne)
  have hce : e.card = 2 := (Finset.mem_filter.mp he).2.1
  have hcS := Finset.card_le_card hSsub; rw [fin6_univ_sdiff_card, hce] at hcS
  rw [hce] at hle; have := Nat.mul_le_mul_right 2 hcS; omega

/-- A pair disjoint from an active pair has support count at most `4`. -/
theorem supportCount_pair_le_four_of_disjoint {q a : ℕ} (hq : 1 ≤ q)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ) {e f : Finset (Fin 6)}
    (he : e.card = 2) (hf : f ∈ activePairs M) (hdisj : Disjoint e f) : supportCount M e ≤ 4 := by
  rcases Finset.mem_filter.mp hf with ⟨_, hfc, hfpos⟩
  have := supportCount_le_of_disjoint hq hM hdisj.symm hfpos; rwa [he, hfc] at this

/-- A triple disjoint from an active pair has support count at most `6`. -/
theorem supportCount_triple_le_six_of_disjoint {q a : ℕ} (hq : 1 ≤ q)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ) {T e : Finset (Fin 6)}
    (hT : T.card = 3) (he : e ∈ activePairs M) (hdisj : Disjoint e T) : supportCount M T ≤ 6 := by
  rcases Finset.mem_filter.mp he with ⟨_, hec, hepos⟩
  have := supportCount_le_of_disjoint hq hM hdisj hepos; rwa [hT, hec] at this

/-- A triple whose complement has positive support count has support count at most `9`. -/
theorem supportCount_triple_le_nine_of_compl_pos {q a : ℕ} (hq : 1 ≤ q)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ) {T : Finset (Fin 6)}
    (hT : T.card = 3) (hc : 0 < supportCount M (Finset.univ \ T)) : supportCount M T ≤ 9 := by
  have := supportCount_le_of_disjoint hq hM
    (Finset.disjoint_left.mpr fun _ hx ↦ (Finset.mem_sdiff.mp hx).2) hc
  rwa [hT, fin6_univ_sdiff_card, hT] at this

/-- Either a triple `T` or its complement `Finset.univ \ T` has support count at most `9`. -/
theorem supportCount_triple_le_nine_or_compl {q a : ℕ} (hq : 1 ≤ q)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ) {T : Finset (Fin 6)}
    (hT : T.card = 3) : supportCount M T ≤ 9 ∨ supportCount M (Finset.univ \ T) ≤ 9 :=
  if hc : 0 < supportCount M (Finset.univ \ T) then
    .inl (supportCount_triple_le_nine_of_compl_pos hq hM hT hc) else .inr (by omega)

/-- Pointwise bound `3 * supportCount M S` against `S.card * supportCount M S` plus active pairs. -/
theorem three_mul_supportCount_le {q a : ℕ} (hq : 1 ≤ q) (h6q : 6 + q ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ) (S : Finset (Fin 6)) :
    3 * supportCount M S ≤
      S.card * supportCount M S + if S ∈ activePairs M then supportCount M S else 0 := by
  by_cases h0 : S.card = 0
  · rw [Finset.card_eq_zero.mp h0, supportCount_empty (p := 6) (q := q) (by omega) hq hM]; omega
  by_cases h1 : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    rw [supportCount_singleton_eq_zero (p := 6) (q := q) (by omega) hq h6q hM i]; omega
  by_cases h2 : S.card = 2
  · by_cases hp : 0 < supportCount M S
    · have hm : S ∈ activePairs M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hp⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm)), h2]; omega
    · rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hp)]; omega
  · exact le_trans (Nat.mul_le_mul_right _ (by omega : 3 ≤ S.card)) (Nat.le_add_right _ _)

/-- Summed lower-degree bound `3 * a ≤ 6 * q + ∑ e ∈ activePairs M, supportCount M e`. -/
theorem three_mul_card_le_six_mul_add_activePairs {q a : ℕ} (hq : 1 ≤ q) (h6q : 6 + q ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ) :
    3 * a ≤ 6 * q + ∑ e ∈ activePairs M, supportCount M e := by
  calc 3 * a = ∑ S : Finset (Fin 6), 3 * supportCount M S := by
        rw [← Finset.mul_sum, sum_supportCount_eq]
    _ ≤ ∑ S : Finset (Fin 6), (S.card * supportCount M S +
          if S ∈ activePairs M then supportCount M S else 0) :=
        Finset.sum_le_sum fun S _ ↦ three_mul_supportCount_le hq h6q hM S
    _ = 6 * q + ∑ e ∈ activePairs M, supportCount M e := by
        rw [Finset.sum_add_distrib, sum_rowSupport_card_eq_mul hM, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Permuting the 6 rows of a matrix `M` by `σ : Equiv.Perm (Fin 6)`. -/
@[expose] def permMat {q a : ℕ} (σ : Equiv.Perm (Fin 6))
    (M : Fin 6 → Fin q → Fin a) : Fin 6 → Fin q → Fin a := fun i j ↦ M (σ i) j

/-- Definitional expansion of `permMat`. -/
theorem permMat_def {q a : ℕ} (σ : Equiv.Perm (Fin 6))
    (M : Fin 6 → Fin q → Fin a) : permMat σ M = fun i j ↦ M (σ i) j := rfl

/-- Row-permuted complete matrices remain in `MatClass 6 q Finset.univ`. -/
theorem permMat_mem_matClass {q a : ℕ} (σ : Equiv.Perm (Fin 6))
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ) :
    permMat σ M ∈ MatClass 6 q Finset.univ := by
  rcases mem_matClass_iff.mp hM with ⟨_, hprop, hcomp⟩
  refine mem_matClass_iff.mpr ⟨fun _ _ ↦ Finset.mem_univ _,
    ⟨fun i _ _ h ↦ hprop.1 (σ i) h, fun j _ _ h ↦ σ.injective (hprop.2 j h)⟩, fun c₁ _ c₂ _ h ↦ ?_⟩
  rcases hcomp c₁ (Finset.mem_univ _) c₂ (Finset.mem_univ _) h with
    ⟨i, j₁, j₂, h1, h2⟩ | ⟨j, i₁, i₂, h1, h2⟩
  · exact .inl ⟨σ.symm i, j₁, j₂, by simp [permMat, h1], by simp [permMat, h2]⟩
  · exact .inr ⟨j, σ.symm i₁, σ.symm i₂, by simp [permMat, h1], by simp [permMat, h2]⟩

/-- Row-support counts transform equivariantly under row permutation. -/
theorem supportCount_permMat {q a : ℕ} (σ : Equiv.Perm (Fin 6))
    (M : Fin 6 → Fin q → Fin a) (S : Finset (Fin 6)) :
    supportCount (permMat σ M) S = supportCount M (S.image σ) := by
  simp only [supportCount_eq_card]; congr 1; ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have himg : (rowSupport (permMat σ M) c).image σ = rowSupport M c := by
    ext x; simp only [Finset.mem_image, mem_rowSupport_iff, permMat]
    exact ⟨fun ⟨_, ⟨j, hj⟩, hy⟩ ↦ ⟨j, hy ▸ hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨σ.symm x, ⟨j, by simpa using hj⟩, by simp⟩⟩
  exact ⟨fun h ↦ himg ▸ congrArg (Finset.image σ) h,
    fun h ↦ (Finset.image_injective σ.injective) (himg.trans h)⟩

/-- Active pair membership under row permutation `permMat σ M`. -/
theorem mem_activePairs_permMat_iff {q a : ℕ} (σ : Equiv.Perm (Fin 6))
    (M : Fin 6 → Fin q → Fin a) (e : Finset (Fin 6)) :
    e ∈ activePairs (permMat σ M) ↔ e.image σ ∈ activePairs M := by
  simp only [activePairs, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.card_image_of_injective _ σ.injective, supportCount_permMat]

/-- Mapping an active pair `{u, v}` across a row permutation `σ`. -/
theorem permMat_activePair {q a : ℕ} (σ : Equiv.Perm (Fin 6)) {M : Fin 6 → Fin q → Fin a}
    {u v i j : Fin 6} (hi : σ i = u) (hj : σ j = v) (h : {u, v} ∈ activePairs M) :
    ({i, j} : Finset (Fin 6)) ∈ activePairs (permMat σ M) := by
  rw [mem_activePairs_permMat_iff, Finset.image_insert, Finset.image_singleton, hi, hj]; exact h

/-- Extending a duplicate-free list `L` over `Fin 6` to a permutation `σ : Equiv.Perm (Fin 6)`. -/
theorem extendNodupPerm_exists (L : List (Fin 6)) (hnd : L.Nodup) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ (k : ℕ) (hk : k < L.length), σ ⟨k, Nat.lt_of_lt_of_le hk (by
      have := Finset.card_le_univ L.toFinset
      rwa [List.toFinset_card_of_nodup hnd, Fintype.card_fin] at this)⟩ = L[k] := by
  classical
  let full := L ++ (List.finRange 6).filter (· ∉ L)
  have hfull_nd : full.Nodup := List.nodup_append.mpr ⟨hnd, (List.nodup_finRange 6).filter _,
    fun _ ha _ hb hab ↦ (decide_eq_true_eq.mp (List.mem_filter.mp hb).2) (hab ▸ ha)⟩
  have hfull_len : full.length = 6 := by
    have hs : full.toFinset = Finset.univ := by
      ext x; simp only [Finset.mem_univ, List.mem_toFinset, iff_true, full, List.mem_append,
        List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]; tauto
    rw [← List.toFinset_card_of_nodup hfull_nd, hs, Finset.card_univ, Fintype.card_fin]
  exact ⟨Equiv.ofBijective (fun i : Fin 6 ↦ full[i.1]'(by omega))
    (Finite.injective_iff_bijective.mp fun _ _ h ↦ Fin.ext (hfull_nd.getElem_inj_iff.mp h)),
    fun k hk ↦ List.getElem_append_left hk⟩

/-! ### 3. Fast Bitmask Evaluator and `weighted_bound_6_contra` -/

/-- Bit `i` of a 6-bit mask `m`. -/
@[expose] def maskBit6 (m : ℕ) : Fin 6 → Bool
  | 0 => m % 2 == 1 | 1 => (m / 2) % 2 == 1 | 2 => (m / 4) % 2 == 1
  | 3 => (m / 8) % 2 == 1 | 4 => (m / 16) % 2 == 1 | 5 => (m / 32) % 2 == 1

/-- Definitional expansion of `maskBit6`. -/
theorem maskBit6_def (m : ℕ) (i : Fin 6) :
    maskBit6 m i = match i with
      | 0 => m % 2 == 1 | 1 => (m / 2) % 2 == 1 | 2 => (m / 4) % 2 == 1
      | 3 => (m / 8) % 2 == 1 | 4 => (m / 16) % 2 == 1 | 5 => (m / 32) % 2 == 1 := by
  fin_cases i <;> rfl

/-- 6-bit mask encoding of a subset `S : Finset (Fin 6)`. -/
@[expose] def setMask6 (S : Finset (Fin 6)) : ℕ :=
  (if (0 : Fin 6) ∈ S then 1 else 0) + (if (1 : Fin 6) ∈ S then 2 else 0) +
  (if (2 : Fin 6) ∈ S then 4 else 0) + (if (3 : Fin 6) ∈ S then 8 else 0) +
  (if (4 : Fin 6) ∈ S then 16 else 0) + (if (5 : Fin 6) ∈ S then 32 else 0)

/-- Definitional expansion of `setMask6`. -/
theorem setMask6_def (S : Finset (Fin 6)) :
    setMask6 S =
      (if (0 : Fin 6) ∈ S then 1 else 0) + (if (1 : Fin 6) ∈ S then 2 else 0) +
      (if (2 : Fin 6) ∈ S then 4 else 0) + (if (3 : Fin 6) ∈ S then 8 else 0) +
      (if (4 : Fin 6) ∈ S then 16 else 0) + (if (5 : Fin 6) ∈ S then 32 else 0) := rfl

/-- 6-bit mask encoding of a list `L : List (Fin 6)`. -/
@[expose] def listMask6 (L : List (Fin 6)) : ℕ :=
  (if (0 : Fin 6) ∈ L then 1 else 0) + (if (1 : Fin 6) ∈ L then 2 else 0) +
  (if (2 : Fin 6) ∈ L then 4 else 0) + (if (3 : Fin 6) ∈ L then 8 else 0) +
  (if (4 : Fin 6) ∈ L then 16 else 0) + (if (5 : Fin 6) ∈ L then 32 else 0)

/-- Definitional expansion of `listMask6`. -/
theorem listMask6_def (L : List (Fin 6)) :
    listMask6 L =
      (if (0 : Fin 6) ∈ L then 1 else 0) + (if (1 : Fin 6) ∈ L then 2 else 0) +
      (if (2 : Fin 6) ∈ L then 4 else 0) + (if (3 : Fin 6) ∈ L then 8 else 0) +
      (if (4 : Fin 6) ∈ L then 16 else 0) + (if (5 : Fin 6) ∈ L then 32 else 0) := rfl

/-- Popcount of a 6-bit mask `m`. -/
@[expose] def cardMask6 (m : ℕ) : ℕ :=
  (if maskBit6 m 0 then 1 else 0) + (if maskBit6 m 1 then 1 else 0) +
  (if maskBit6 m 2 then 1 else 0) + (if maskBit6 m 3 then 1 else 0) +
  (if maskBit6 m 4 then 1 else 0) + (if maskBit6 m 5 then 1 else 0)

/-- Definitional expansion of `cardMask6`. -/
theorem cardMask6_def (m : ℕ) :
    cardMask6 m =
      (if maskBit6 m 0 then 1 else 0) + (if maskBit6 m 1 then 1 else 0) +
      (if maskBit6 m 2 then 1 else 0) + (if maskBit6 m 3 then 1 else 0) +
      (if maskBit6 m 4 then 1 else 0) + (if maskBit6 m 5 then 1 else 0) := rfl

/-- Disjointness predicate for two 6-bit masks `m₁` and `m₂`. -/
@[expose] def disjMask6 (m₁ m₂ : ℕ) : Bool :=
  !(maskBit6 m₁ 0 && maskBit6 m₂ 0) && !(maskBit6 m₁ 1 && maskBit6 m₂ 1) &&
  !(maskBit6 m₁ 2 && maskBit6 m₂ 2) && !(maskBit6 m₁ 3 && maskBit6 m₂ 3) &&
  !(maskBit6 m₁ 4 && maskBit6 m₂ 4) && !(maskBit6 m₁ 5 && maskBit6 m₂ 5)

/-- Definitional expansion of `disjMask6`. -/
theorem disjMask6_def (m₁ m₂ : ℕ) :
    disjMask6 m₁ m₂ =
      (!(maskBit6 m₁ 0 && maskBit6 m₂ 0) && !(maskBit6 m₁ 1 && maskBit6 m₂ 1) &&
      !(maskBit6 m₁ 2 && maskBit6 m₂ 2) && !(maskBit6 m₁ 3 && maskBit6 m₂ 3) &&
      !(maskBit6 m₁ 4 && maskBit6 m₂ 4) && !(maskBit6 m₁ 5 && maskBit6 m₂ 5)) := rfl

/-- Weighted sum of entries of `w` selected by the 6-bit mask `m`. -/
@[expose] def weightMask6 (w : Fin 6 → ℕ) (m : ℕ) : ℕ :=
  (if maskBit6 m 0 then w 0 else 0) + (if maskBit6 m 1 then w 1 else 0) +
  (if maskBit6 m 2 then w 2 else 0) + (if maskBit6 m 3 then w 3 else 0) +
  (if maskBit6 m 4 then w 4 else 0) + (if maskBit6 m 5 then w 5 else 0)

/-- Definitional expansion of `weightMask6`. -/
theorem weightMask6_def (w : Fin 6 → ℕ) (m : ℕ) :
    weightMask6 w m =
      (if maskBit6 m 0 then w 0 else 0) + (if maskBit6 m 1 then w 1 else 0) +
      (if maskBit6 m 2 then w 2 else 0) + (if maskBit6 m 3 then w 3 else 0) +
      (if maskBit6 m 4 then w 4 else 0) + (if maskBit6 m 5 then w 5 else 0) := rfl

/-- Upper bound `(if P then c else 0) ≤ c` on natural numbers. -/
theorem ite_zero_le (P : Prop) [Decidable P] (c : ℕ) : (if P then c else 0) ≤ c := by
  split_ifs <;> omega

private lemma setMask6_lt (S : Finset (Fin 6)) : setMask6 S < 64 := by
  have h := ite_zero_le
  have := h ((0 : Fin 6) ∈ S) 1; have := h ((1 : Fin 6) ∈ S) 2; have := h ((2 : Fin 6) ∈ S) 4
  have := h ((3 : Fin 6) ∈ S) 8; have := h ((4 : Fin 6) ∈ S) 16; have := h ((5 : Fin 6) ∈ S) 32
  dsimp [setMask6]; omega

/-- Rewrites `(if decide p = true then a else b)` to `if p then a else b`. -/
theorem if_decide_eq_if (p : Prop) [Decidable p] (a b : ℕ) :
    (if decide p = true then a else b) = if p then a else b := by split_ifs <;> simp_all

private lemma sum_univ_fin6 (f : Fin 6 → ℕ) :
    ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} by decide]
  repeat (rw [Finset.sum_insert (by decide)])
  rw [Finset.sum_singleton]; ring

private lemma bit_sum_six (b₀ b₁ b₂ b₃ b₄ b₅ : Bool) :
    let s := (if b₀ then 1 else 0) + (if b₁ then 2 else 0) + (if b₂ then 4 else 0) +
      (if b₃ then 8 else 0) + (if b₄ then 16 else 0) + (if b₅ then 32 else 0)
    (s % 2 == 1) = b₀ ∧ ((s / 2) % 2 == 1) = b₁ ∧ ((s / 4) % 2 == 1) = b₂ ∧
    ((s / 8) % 2 == 1) = b₃ ∧ ((s / 16) % 2 == 1) = b₄ ∧ ((s / 32) % 2 == 1) = b₅ := by
  revert b₀ b₁ b₂ b₃ b₄ b₅; decide

/-- Bit `i` of `setMask6 S` agrees with `decide (i ∈ S)`. -/
theorem maskBit6_setMask6 (S : Finset (Fin 6)) (i : Fin 6) :
    maskBit6 (setMask6 S) i = decide (i ∈ S) := by
  rcases bit_sum_six (decide ((0 : Fin 6) ∈ S)) (decide ((1 : Fin 6) ∈ S))
    (decide ((2 : Fin 6) ∈ S)) (decide ((3 : Fin 6) ∈ S)) (decide ((4 : Fin 6) ∈ S))
    (decide ((5 : Fin 6) ∈ S)) with ⟨h0, h1, h2, h3, h4, h5⟩
  have hs : setMask6 S = (if decide ((0 : Fin 6) ∈ S) then 1 else 0) +
      (if decide ((1 : Fin 6) ∈ S) then 2 else 0) + (if decide ((2 : Fin 6) ∈ S) then 4 else 0) +
      (if decide ((3 : Fin 6) ∈ S) then 8 else 0) + (if decide ((4 : Fin 6) ∈ S) then 16 else 0) +
      (if decide ((5 : Fin 6) ∈ S) then 32 else 0) := by simp only [setMask6, if_decide_eq_if]
  fin_cases i <;> dsimp [maskBit6] <;> rw [hs] <;> assumption

/-- Popcount `cardMask6 (setMask6 S)` equals `S.card`. -/
theorem cardMask6_setMask6 (S : Finset (Fin 6)) : cardMask6 (setMask6 S) = S.card := by
  rw [show S.card = ∑ i : Fin 6, if i ∈ S then 1 else 0 by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, mul_one], sum_univ_fin6]
  dsimp [cardMask6]; simp only [maskBit6_setMask6, if_decide_eq_if]

private lemma not_and_decide_eq (p q : Prop) [Decidable p] [Decidable q] :
    (!(decide p && decide q)) = true ↔ ¬ (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- Bitmask disjointness `disjMask6 (setMask6 S) (setMask6 T)` reflects `Disjoint S T`. -/
theorem disjMask6_setMask6 (S T : Finset (Fin 6)) :
    disjMask6 (setMask6 S) (setMask6 T) = decide (Disjoint S T) := by
  apply Bool.eq_iff_iff.mpr; dsimp [disjMask6]
  simp only [maskBit6_setMask6, Bool.and_eq_true, not_and_decide_eq, decide_eq_true_eq,
    Finset.disjoint_left]
  exact ⟨fun h i ↦ by fin_cases i <;> tauto, fun h ↦ ⟨⟨⟨⟨⟨fun ⟨a, b⟩ ↦ h a b,
    fun ⟨a, b⟩ ↦ h a b⟩, fun ⟨a, b⟩ ↦ h a b⟩, fun ⟨a, b⟩ ↦ h a b⟩,
    fun ⟨a, b⟩ ↦ h a b⟩, fun ⟨a, b⟩ ↦ h a b⟩⟩

private lemma weightMask6_setMask6 (w : Fin 6 → ℕ) (S : Finset (Fin 6)) :
    weightMask6 w (setMask6 S) = ∑ i ∈ S, w i := by
  rw [show ∑ i ∈ S, w i = ∑ i : Fin 6, if i ∈ S then w i else 0 by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter], sum_univ_fin6]
  dsimp [weightMask6]; simp only [maskBit6_setMask6, if_decide_eq_if]

/-- Injectivity of `setMask6` on `Finset (Fin 6)`. -/
theorem setMask6_eq_iff (S T : Finset (Fin 6)) : setMask6 S = setMask6 T ↔ S = T :=
  ⟨fun h ↦ by ext i; have := congrArg (maskBit6 · i) h; simpa [maskBit6_setMask6] using this,
   fun h ↦ h ▸ rfl⟩

/-- Evaluates the bitmask right-hand side for `checkSpec6` on a mask `m`. -/
@[expose] def specMaskRhs (w : Fin 6 → ℕ) (cw x4w x6w x9w : List (ℕ × ℕ)) (m : ℕ) : ℕ :=
  weightMask6 w m + (cw.map fun p ↦ if disjMask6 m p.1 then p.2 else 0).sum +
  (x4w.map fun p ↦ if m == p.1 then p.2 else 0).sum +
  (x6w.map fun p ↦ if m == p.1 then p.2 else 0).sum +
  (x9w.map fun p ↦ if m == p.1 then p.2 else 0).sum

/-- Definitional expansion of `specMaskRhs`. -/
theorem specMaskRhs_def (w : Fin 6 → ℕ) (cw x4w x6w x9w : List (ℕ × ℕ)) (m : ℕ) :
    specMaskRhs w cw x4w x6w x9w m =
      weightMask6 w m + (cw.map fun p ↦ if disjMask6 m p.1 then p.2 else 0).sum +
      (x4w.map fun p ↦ if m == p.1 then p.2 else 0).sum +
      (x6w.map fun p ↦ if m == p.1 then p.2 else 0).sum +
      (x9w.map fun p ↦ if m == p.1 then p.2 else 0).sum := rfl

/-- Boolean check that a weighted inequality holds over all 6-bit masks `m < 64` of size ≥ 2. -/
@[expose] def checkSpec6 (p2 : ℕ → Bool) (den : ℕ) (w : Fin 6 → ℕ)
    (cw x4w x6w x9w : List (List (Fin 6) × ℕ)) : Bool :=
  let f (L : List (List (Fin 6) × ℕ)) := L.map fun p ↦ (listMask6 p.1, p.2)
  (List.range 64).all fun m ↦ let c := cardMask6 m; !(2 ≤ c) || (c == 2 && !(p2 m)) ||
    (den ≤ specMaskRhs w (f cw) (f x4w) (f x6w) (f x9w) m)

/-- Definitional expansion of `checkSpec6`. -/
theorem checkSpec6_def (p2 : ℕ → Bool) (den : ℕ) (w : Fin 6 → ℕ)
    (cw x4w x6w x9w : List (List (Fin 6) × ℕ)) :
    checkSpec6 p2 den w cw x4w x6w x9w =
      let f (L : List (List (Fin 6) × ℕ)) := L.map fun p ↦ (listMask6 p.1, p.2)
      (List.range 64).all fun m ↦ let c := cardMask6 m; !(2 ≤ c) || (c == 2 && !(p2 m)) ||
        (den ≤ specMaskRhs w (f cw) (f x4w) (f x6w) (f x9w) m) := rfl

private lemma check_bool_extract (c : ℕ) (b r : Bool) (hc : 2 ≤ c) (hb : c = 2 → b = true)
    (h : (!(decide (2 ≤ c)) || ((c == 2) && !b) || r) = true) : r = true := by
  by_cases h2 : c = 2 <;> simp_all

/-- Equivalence between `listMask6 L` and `setMask6 L.toFinset`. -/
theorem listMask6_eq_setMask6 (L : List (Fin 6)) : listMask6 L = setMask6 L.toFinset := by
  simp [listMask6, setMask6]

private lemma sum_mask6_mul (p : ℕ → ℕ → Bool) (P : Finset (Fin 6) → Finset (Fin 6) → Prop)
    [∀ S T, Decidable (P S T)] (hp : ∀ S T, p (setMask6 S) (setMask6 T) = decide (P S T))
    (S : Finset (Fin 6)) (L : List (List (Fin 6) × ℕ)) (x : ℕ) :
    ((L.map fun q ↦ (listMask6 q.1, q.2)).map fun q ↦
      if p (setMask6 S) q.1 then q.2 else 0).sum * x =
    (L.map fun q ↦ if P S q.1.toFinset then q.2 * x else 0).sum := by
  induction L with | nil => simp | cons q _ ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, Nat.add_mul, ih, List.map_cons, List.sum_cons]
    dsimp only; rw [listMask6_eq_setMask6, hp]; by_cases hd : P S q.1.toFinset <;> simp [hd]

private lemma sum_finset_list_map {α : Type*} (L : List α) (f : α → Finset (Fin 6) → ℕ) :
    ∑ S : Finset (Fin 6), (L.map fun p ↦ f p S).sum =
      (L.map fun p ↦ ∑ S : Finset (Fin 6), f p S).sum := by
  induction L <;> simp_all [Finset.sum_add_distrib]

private lemma list_sum_map_mul_le {α : Type*} (L : List α) (f g : α → ℕ) (C : ℕ)
    (hf : ∀ p ∈ L, f p ≤ C) : (L.map fun p ↦ g p * f p).sum ≤ C * (L.map g).sum := by
  induction L with | nil => simp | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have := Nat.mul_le_mul_left (g a) (hf a List.mem_cons_self)
    have := ih fun p hp ↦ hf p (List.mem_cons_of_mem _ hp); nlinarith

/-- Discharges a contradiction from `checkSpec6` and weighted support-count bounds. -/
theorem weighted_bound_6_contra {q a : ℕ} (hq : 41 ≤ q) (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ)
    (p2 : ℕ → Bool) (den : ℕ) (w : Fin 6 → ℕ) (cw x4w x6w x9w : List (List (Fin 6) × ℕ))
    (hp2 : ∀ S : Finset (Fin 6), S.card = 2 → 0 < supportCount M S → p2 (setMask6 S) = true)
    (hcw : ∀ p ∈ cw, compCount M p.1.toFinset ≤ 8)
    (hx4 : ∀ p ∈ x4w, supportCount M p.1.toFinset ≤ 4)
    (hx6 : ∀ p ∈ x6w, supportCount M p.1.toFinset ≤ 6)
    (hx9 : ∀ p ∈ x9w, supportCount M p.1.toFinset ≤ 9)
    (hcheck : checkSpec6 p2 den w cw x4w x6w x9w = true)
    (halt : (∑ i : Fin 6, w i) * q + 8 * (cw.map Prod.snd).sum + 4 * (x4w.map Prod.snd).sum +
      6 * (x6w.map Prod.snd).sum + 9 * (x9w.map Prod.snd).sum < den * (2 * q + 4)) : False := by
  have heqMask (S T : Finset (Fin 6)) : (setMask6 S == setMask6 T) = decide (S = T) :=
    Bool.eq_iff_iff.mpr (by simp [setMask6_eq_iff])
  have hempty := supportCount_empty (p := 6) (q := q) (by omega) (by omega) hM
  have hsing (i) :=
    supportCount_singleton_eq_zero (p := 6) (q := q) (by omega) (by omega) (by omega) hM i
  have hpoint (S : Finset (Fin 6)) : den * supportCount M S ≤ (∑ i ∈ S, w i) * supportCount M S +
      (cw.map fun p ↦ if Disjoint S p.1.toFinset then p.2 * supportCount M S else 0).sum +
      (x4w.map fun p ↦ if S = p.1.toFinset then p.2 * supportCount M S else 0).sum +
      (x6w.map fun p ↦ if S = p.1.toFinset then p.2 * supportCount M S else 0).sum +
      (x9w.map fun p ↦ if S = p.1.toFinset then p.2 * supportCount M S else 0).sum := by
    by_cases h0 : S.card = 0; · simp [Finset.card_eq_zero.mp h0, hempty]
    by_cases h1 : S.card = 1; · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1; simp [hsing i]
    by_cases hpos : supportCount M S = 0; · simp [hpos]
    have hall := List.all_eq_true.mp hcheck (setMask6 S) (List.mem_range.mpr (setMask6_lt S))
    dsimp only at hall; rw [cardMask6_setMask6] at hall
    have hmul := Nat.mul_le_mul_right (supportCount M S) (decide_eq_true_eq.mp
      (check_bool_extract S.card (p2 (setMask6 S)) _ (by omega)
        (fun hc2 ↦ hp2 S hc2 (Nat.pos_of_ne_zero hpos)) hall))
    dsimp only [specMaskRhs] at hmul; rw [weightMask6_setMask6] at hmul; simp only [Nat.add_mul]
      at hmul
    rwa [sum_mask6_mul disjMask6 Disjoint disjMask6_setMask6, sum_mask6_mul (· == ·) (· = ·)
      heqMask, sum_mask6_mul (· == ·) (· = ·) heqMask, sum_mask6_mul (· == ·) (· = ·) heqMask]
      at hmul
  have hsum := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) ↦ hpoint S
  have hw : ∑ S : Finset (Fin 6), (∑ i ∈ S, w i) * supportCount M S = (∑ i : Fin 6, w i) * q := by
    simp_rw [Finset.sum_mul, show ∀ S : Finset (Fin 6), ∑ i ∈ S, w i * supportCount M S =
      ∑ i : Fin 6, if i ∈ S then w i * supportCount M S else 0 from fun S ↦ by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]]
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_filter, ← Finset.mul_sum,
      sum_supportCount_mem_eq hM]
  have hcw_s : ∑ S : Finset (Fin 6),
      (cw.map fun p ↦ if Disjoint S p.1.toFinset then p.2 * supportCount M S else 0).sum ≤
      8 * (cw.map Prod.snd).sum := by
    rw [sum_finset_list_map]; simp_rw [show ∀ p : List (Fin 6) × ℕ,
      (∑ S : Finset (Fin 6), if Disjoint S p.1.toFinset then p.2 * supportCount M S else 0) =
        p.2 * compCount M p.1.toFinset from fun p ↦ by
      rw [← Finset.sum_filter, show Finset.univ.filter (fun S ↦ Disjoint S p.1.toFinset) =
        (Finset.univ \ p.1.toFinset).powerset from by
          ext S; simp [Finset.disjoint_left, Finset.subset_iff], ← Finset.mul_sum]]
    exact list_sum_map_mul_le cw (fun p ↦ compCount M p.1.toFinset) Prod.snd 8 hcw
  have hx_s (L : List (List (Fin 6) × ℕ)) (C : ℕ) (hC : ∀ p ∈ L, supportCount M p.1.toFinset ≤ C) :
      ∑ S : Finset (Fin 6), (L.map fun p ↦ if S = p.1.toFinset then
        p.2 * supportCount M S else 0).sum ≤ C * (L.map Prod.snd).sum := by
    rw [sum_finset_list_map]; simp_rw [show ∀ p : List (Fin 6) × ℕ, (∑ S : Finset (Fin 6),
      if S = p.1.toFinset then p.2 * supportCount M S else 0) = p.2 * supportCount M p.1.toFinset
      from fun p ↦ by simp]
    exact list_sum_map_mul_le L (fun p ↦ supportCount M p.1.toFinset) Prod.snd C hC
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_supportCount_eq, hw] at hsum
  have := hx_s x4w 4 hx4; have := hx_s x6w 6 hx6; have := hx_s x9w 9 hx9
  have := Nat.mul_le_mul_left den ha_lb; omega

/-- Row-weight function `i ↦ L.getD i.1 0` from a list of natural weights. -/
@[expose] def wOfList (L : List ℕ) (i : Fin 6) : ℕ := L.getD i.1 0

/-- Definitional expansion of `wOfList`. -/
theorem wOfList_def (L : List ℕ) (i : Fin 6) : wOfList L i = L.getD i.1 0 := rfl

/-- Sum of `wOfList L` over `Fin 6` equals `L.sum` when `L.length = 6`. -/
theorem sum_wOfList (L : List ℕ) (hL : L.length = 6) : ∑ i : Fin 6, wOfList L i = L.sum := by
  rw [sum_univ_fin6]
  rcases L with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hL <;> first | omega | (simp [wOfList]; ring)

/-- Specialized contradiction helper using only `compCount ≤ 8` bounds on `cw`. -/
theorem cw_spec_contra {q a : ℕ} (hq : 41 ≤ q) (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ)
    (p2 : ℕ → Bool) (den : ℕ) (w : Fin 6 → ℕ) (cw : List (List (Fin 6) × ℕ))
    (hp2 : ∀ S : Finset (Fin 6), S.card = 2 → 0 < supportCount M S → p2 (setMask6 S) = true)
    (hmem : ∀ p ∈ cw, p.1.toFinset ∈ activePairs M)
    (hcheck : checkSpec6 p2 den w cw [] [] [] = true)
    (halt : (∑ i : Fin 6, w i) * q + 8 * (cw.map Prod.snd).sum < den * (2 * q + 4)) : False :=
  weighted_bound_6_contra hq ha_lb hM p2 den w cw [] [] [] hp2
    (fun p hp ↦ compCount_le_eight (by omega) hM (hmem p hp)) (by simp) (by simp) (by simp)
    hcheck (by simpa using halt)

/-- When `u ∈ B` and `v ∉ B`, the intersection `{u, v} ∩ B` has cardinality `1`. -/
theorem pair_inter_card_one {u v : Fin 6} {B : Finset (Fin 6)} (hu : u ∈ B) (hv : v ∉ B) :
    ({u, v} ∩ B : Finset (Fin 6)).card = 1 := by
  rw [show ({u, v} : Finset (Fin 6)) ∩ B = {u} by
    ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun h ↦ False.elim (hv (h ▸ h2)), fun h ↦ ⟨.inl h, h ▸ hu⟩⟩,
    Finset.card_singleton]

/-- A list whose `toFinset` has cardinality equal to its length is duplicate-free. -/
theorem list_nodup_of_toFinset_card {α : Type*} [DecidableEq α] {L : List α}
    (h : L.toFinset.card = L.length) : L.Nodup := by
  induction L with | nil => simp | cons x xs ih =>
    rw [List.toFinset_cons, List.length_cons] at h
    by_cases hx : x ∈ xs
    · rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr hx)] at h; have := xs.toFinset_card_le
      omega
    · rw [Finset.card_insert_of_notMem (by simpa using hx)] at h
      exact List.nodup_cons.mpr ⟨hx, ih (by omega)⟩

end Papers.arxiv_2207_01023
