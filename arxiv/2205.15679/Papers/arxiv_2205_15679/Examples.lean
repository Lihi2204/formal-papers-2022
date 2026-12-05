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

public import Papers.arxiv_2205_15679.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Illustrative Examples and Source-Discrepancy Witnesses

Concrete worked examples from Section 5 of Emilio De Santis and Fabio Spizzichino,
*Existence and construction of voting situations concordant with ranking patterns*
(`arXiv:2205.15679`), together with the general McGarvey-type construction for pairwise-only
ranking patterns and verified witnesses for minor arithmetic/typographical discrepancies in the
compiled source. All results are proved under standard Lean axioms.

## Main declarations

* `example1Pattern`, `example1Pattern_isStrict`, `example1VS`, `totalVoters_example1VS`,
  `isQConcordant_example1VS`: strict three-candidate ranking pattern and its 43-voter
  `q`-concordant voting situation.
* `example1_printed_prob_discrepancy`, `example1_repaired_prob_sum_eq_one`: exact rational check
  of the load-sharing probabilities at `a = 1 / 306`, documenting the denominator discrepancy
  `3 (1 - a)^2 (2 - a)` vs `3 (1 - a^2) (2 - a)` and verifying the repaired distribution.
* `example2WeakPattern`, `example2Strict1`, `example2Strict2`, `example2VS1`, `example2VS2`,
  `example2CombinedVS`, `isQConcordant_example2VS1`, `isQConcordant_example2VS2`,
  `example2_pair_votes`, `example2CombinedVS_eq_addVS`, `isQConcordant_example2CombinedVS`:
  combining two strictly concordant voting situations to realize a weak ranking pattern.
* `pairOnlyVS`, `totalVoters_pairOnlyVS`, `isQConcordant_pairOnlyVS`: general `m!`-voter
  McGarvey-type construction for any `m ≥ 2` and any ranking pattern tied on all subsets of size
  at least `3`.
* `example3Pattern4`, `totalVoters_example3VS4`, `isQConcordant_example3VS4`,
  `example3VS4_values_two`, `example3VS4_values_one`, `example3VS4_values_zero`: the explicit
  `m = 4` instance with `24` voters and verification of all 24 permutation multiplicities.
* `example3_printed_spec_contradiction`, `infsol2_proof_sign_discrepancy`,
  `th1semplificato_proof_denom_discrepancy`: formal witnesses for compiled-source typographical
  discrepancies.

## Source correspondence

* Example 1 (`\label{extra}`, `main.tex:1480-1546`): `example1Pattern`, `example1VS`,
  `totalVoters_example1VS`, `isQConcordant_example1VS`, `example1_printed_prob_discrepancy`,
  `example1_repaired_prob_sum_eq_one`.
* Example 2 (`main.tex:1553-1625`): `example2WeakPattern`, `example2Strict1`, `example2Strict2`,
  `example2VS1`, `example2VS2`, `example2CombinedVS`, `example2_pair_votes`,
  `example2CombinedVS_eq_addVS`, `isQConcordant_example2CombinedVS`.
* Example 3 (`\label{exTh}`, `main.tex:1629-1706`): `pairOnlyVS`, `totalVoters_pairOnlyVS`,
  `isQConcordant_pairOnlyVS`, `example3Pattern4`, `totalVoters_example3VS4`,
  `isQConcordant_example3VS4`, `example3VS4_values_two`, `example3VS4_values_one`,
  `example3VS4_values_zero`.
* Discrepancy witnesses: `example1_printed_prob_discrepancy` (`main.tex:1520,1526-1527`),
  `example3_printed_spec_contradiction` (`main.tex:1677,1681-1682`),
  `infsol2_proof_sign_discrepancy` (`main.tex:1210-1211`),
  `th1semplificato_proof_denom_discrepancy` (`main.tex:2657`).
-/

@[expose] public section

namespace Papers.arxiv_2205_15679

open Finset
open scoped BigOperators

/-! ### Auxiliary enumeration helpers on `Fin 3` -/

private def mkPerm3 (a b c : Fin 3)
    (h : let f : Fin 3 → Fin 3 := ![a, b, c]
         let g : Fin 3 → Fin 3 := fun y ↦ if a = y then 0 else if b = y then 1 else 2
         (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)) : Equiv.Perm (Fin 3) where
  toFun := ![a, b, c]
  invFun y := if a = y then 0 else if b = y then 1 else 2
  left_inv := h.1
  right_inv := h.2

private def p012 : Equiv.Perm (Fin 3) := mkPerm3 0 1 2 (by decide)
private def p021 : Equiv.Perm (Fin 3) := mkPerm3 0 2 1 (by decide)
private def p102 : Equiv.Perm (Fin 3) := mkPerm3 1 0 2 (by decide)
private def p120 : Equiv.Perm (Fin 3) := mkPerm3 1 2 0 (by decide)
private def p201 : Equiv.Perm (Fin 3) := mkPerm3 2 0 1 (by decide)
private def p210 : Equiv.Perm (Fin 3) := mkPerm3 2 1 0 (by decide)

private theorem univ_perm_fin3 :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {p012, p021, p102, p120, p201, p210} := by
  symm
  refine Finset.eq_univ_of_card _ ?_
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

private theorem sum_perm_fin3 {α : Type*} [AddCommMonoid α] (f : Equiv.Perm (Fin 3) → α) :
    ∑ π : Equiv.Perm (Fin 3), f π =
      f p012 + f p021 + f p102 + f p120 + f p201 + f p210 := by
  rw [univ_perm_fin3]
  have h1 : p012 ∉ ({p021, p102, p120, p201, p210} : Finset _) := by decide
  have h2 : p021 ∉ ({p102, p120, p201, p210} : Finset _) := by decide
  have h3 : p102 ∉ ({p120, p201, p210} : Finset _) := by decide
  have h4 : p120 ∉ ({p201, p210} : Finset _) := by decide
  have h5 : p201 ∉ ({p210} : Finset _) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
  ac_rfl

private theorem finset_fin3_card_ge_two {A : Finset (Fin 3)} (hA : 2 ≤ A.card) :
    A = Finset.univ ∨ A = {0, 1} ∨ A = {0, 2} ∨ A = {1, 2} := by
  revert A hA
  decide

private theorem totalVoters_fin3 (N : VotingSituation 3) :
    totalVoters N = N p012 + N p021 + N p102 + N p120 + N p201 + N p210 := by
  rw [totalVoters_def, sum_perm_fin3]

private theorem votes_fin3_eq (N : VotingSituation 3) (A : Finset (Fin 3)) (i : Fin 3) :
    votes N A i =
      (if isWinnerIn p012 A i then N p012 else 0) +
      (if isWinnerIn p021 A i then N p021 else 0) +
      (if isWinnerIn p102 A i then N p102 else 0) +
      (if isWinnerIn p120 A i then N p120 else 0) +
      (if isWinnerIn p201 A i then N p201 else 0) +
      (if isWinnerIn p210 A i then N p210 else 0) := by
  rw [votes_def, sum_perm_fin3]

private theorem isRankingFunction_pair_two {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    IsRankingFunction ({a, b} : Finset (Fin m)) (fun i ↦ if i.1 = a then 1 else 2) := by
  have hs :
      IsStrictRankingFunction ({a, b} : Finset (Fin m)) (fun i ↦ if i.1 = a then 1 else 2) := by
    rw [isStrictRankingFunction_iff_inj_bounds]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [Finset.card_pair hab]
      split_ifs <;> omega
    · have hi := i.2
      have hj := j.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with hia | hib <;> rcases hj with hja | hjb
      · exact Subtype.ext (hia.trans hja.symm)
      · simp [hia, hjb, hab.symm] at hij
      · simp [hib, hja, hab.symm] at hij
      · exact Subtype.ext (hib.trans hjb.symm)
  exact hs.1

private theorem isStrictRankingFunction_fin3_id :
    IsStrictRankingFunction (Finset.univ : Finset (Fin 3)) (fun i ↦ i.1.val + 1) := by
  rw [isStrictRankingFunction_iff_inj_bounds]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · dsimp only at hij
    exact Subtype.ext (Fin.ext (by omega))

/-! ### First worked example: strict ranking pattern on three candidates -/

/-- Strict ranking pattern on three candidates ranking `0, 1, 2` in ascending order on the full
candidate set while reversing the order on every two-candidate subset. -/
def example1Pattern : RankingPattern 3 where
  rank A _ i :=
    if A = Finset.univ then i.1.val + 1
    else if A = {0, 1} then (if i.1 = 0 then 2 else 1)
    else if A = {0, 2} then (if i.1 = 0 then 2 else 1)
    else if A = {1, 2} then (if i.1 = 1 then 2 else 1)
    else 1
  isRanking A hA := by
    rcases finset_fin3_card_ge_two hA with rfl | rfl | rfl | rfl
    · have h : (fun i : (Finset.univ : Finset (Fin 3)) ↦
          if (Finset.univ : Finset (Fin 3)) = Finset.univ then i.1.val + 1 else 1) =
          fun i ↦ i.1.val + 1 := funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      simpa using isStrictRankingFunction_fin3_id.1
    · have hne : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
      have h : (fun i : ({0, 1} : Finset (Fin 3)) ↦
          if ({0, 1} : Finset (Fin 3)) = Finset.univ then i.1.val + 1
          else if ({0, 1} : Finset (Fin 3)) = {0, 1} then (if i.1 = 0 then 2 else 1)
          else 1) = fun i ↦ if i.1 = 1 then 1 else 2 := by
        funext i
        rcases i with ⟨x, hx⟩
        fin_cases x <;> simp [hne] at hx ⊢
      have hs := isRankingFunction_pair_two (by decide : (1 : Fin 3) ≠ 0)
      rw [Finset.pair_comm] at hs
      simpa [hne] using h.symm ▸ hs
    · have hne1 : ({0, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
      have hne2 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
      have h : (fun i : ({0, 2} : Finset (Fin 3)) ↦
          if ({0, 2} : Finset (Fin 3)) = Finset.univ then i.1.val + 1
          else if ({0, 2} : Finset (Fin 3)) = {0, 1} then (if i.1 = 0 then 2 else 1)
          else if ({0, 2} : Finset (Fin 3)) = {0, 2} then (if i.1 = 0 then 2 else 1)
          else 1) = fun i ↦ if i.1 = 2 then 1 else 2 := by
        funext i
        rcases i with ⟨x, hx⟩
        fin_cases x <;> simp [hne1, hne2] at hx ⊢
      have hs := isRankingFunction_pair_two (by decide : (2 : Fin 3) ≠ 0)
      rw [Finset.pair_comm] at hs
      simpa [hne1, hne2] using h.symm ▸ hs
    · have hne1 : ({1, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
      have hne2 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
      have hne3 : ({1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide
      have h : (fun i : ({1, 2} : Finset (Fin 3)) ↦
          if ({1, 2} : Finset (Fin 3)) = Finset.univ then i.1.val + 1
          else if ({1, 2} : Finset (Fin 3)) = {0, 1} then (if i.1 = 0 then 2 else 1)
          else if ({1, 2} : Finset (Fin 3)) = {0, 2} then (if i.1 = 0 then 2 else 1)
          else if ({1, 2} : Finset (Fin 3)) = {1, 2} then (if i.1 = 1 then 2 else 1)
          else 1) = fun i ↦ if i.1 = 2 then 1 else 2 := by
        funext i
        rcases i with ⟨x, hx⟩
        fin_cases x <;> simp [hne1, hne2, hne3] at hx ⊢
      have hs := isRankingFunction_pair_two (by decide : (2 : Fin 3) ≠ 1)
      rw [Finset.pair_comm] at hs
      simpa [hne1, hne2, hne3] using h.symm ▸ hs

/-- `example1Pattern` is a strict ranking pattern. -/
theorem example1Pattern_isStrict : example1Pattern.IsStrict := by
  intro A hA i j hij
  rcases finset_fin3_card_ge_two hA with rfl | rfl | rfl | rfl
  · simp only [example1Pattern, ↓reduceIte] at hij
    exact Subtype.ext (Fin.ext (by omega))
  · have hne : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
    rcases i with ⟨x, hx⟩
    rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;> simp [example1Pattern, hne] at hx hy hij ⊢
  · have hne1 : ({0, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
    have hne2 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    rcases i with ⟨x, hx⟩
    rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;> simp [example1Pattern, hne1, hne2] at hx hy hij ⊢
  · have hne1 : ({1, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
    have hne2 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    have hne3 : ({1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide
    rcases i with ⟨x, hx⟩
    rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;> simp [example1Pattern, hne1, hne2, hne3] at hx hy hij ⊢

/-- Voting situation on three candidates with multiplicities `2, 15, 1, 13, 0, 12` on the six
linear preference rankings in lexicographical order. -/
def example1VS : VotingSituation 3 := fun π ↦
  match π 0, π 1, π 2 with
  | 0, 1, 2 => 2
  | 0, 2, 1 => 15
  | 1, 0, 2 => 1
  | 1, 2, 0 => 13
  | 2, 0, 1 => 0
  | 2, 1, 0 => 12
  | _, _, _ => 0

/-- The total number of voters in `example1VS` is `43`. -/
theorem totalVoters_example1VS : totalVoters example1VS = 43 := by
  rw [totalVoters_fin3]
  decide

/-- `example1VS` is `q`-concordant with `example1Pattern`. -/
theorem isQConcordant_example1VS : IsQConcordant example1VS example1Pattern := by
  rw [isQConcordant_iff_of_isStrict example1VS example1Pattern_isStrict]
  intro A hA i j hlt
  have hv0 : votes example1VS Finset.univ 0 = 17 := by rw [votes_fin3_eq]; decide
  have hv1 : votes example1VS Finset.univ 1 = 14 := by rw [votes_fin3_eq]; decide
  have hv2 : votes example1VS Finset.univ 2 = 12 := by rw [votes_fin3_eq]; decide
  have h01_0 : votes example1VS {0, 1} 0 = 17 := by rw [votes_fin3_eq]; decide
  have h01_1 : votes example1VS {0, 1} 1 = 26 := by rw [votes_fin3_eq]; decide
  have h02_0 : votes example1VS {0, 2} 0 = 18 := by rw [votes_fin3_eq]; decide
  have h02_2 : votes example1VS {0, 2} 2 = 25 := by rw [votes_fin3_eq]; decide
  have h12_1 : votes example1VS {1, 2} 1 = 16 := by rw [votes_fin3_eq]; decide
  have h12_2 : votes example1VS {1, 2} 2 = 27 := by rw [votes_fin3_eq]; decide
  rcases finset_fin3_card_ge_two hA with rfl | rfl | rfl | rfl
  · rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example1Pattern, hv0, hv1, hv2] at hlt ⊢
  · have hne : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
    rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example1Pattern, hne, h01_0, h01_1] at hx hy hlt ⊢
  · have hne1 : ({0, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
    have hne2 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example1Pattern, hne1, hne2, h02_0, h02_2] at hx hy hlt ⊢
  · have hne1 : ({1, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
    have hne2 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    have hne3 : ({1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide
    rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example1Pattern, hne1, hne2, hne3, h12_1, h12_2] at hx hy hlt ⊢

/-- At `a = 1 / 306`, the denominator `3 (1 - a)^2 (2 - a)` differs from `3 (1 - a^2) (2 - a)`,
and the six printed load-sharing fractions fail to sum to `1`. -/
theorem example1_printed_prob_discrepancy :
    let a : ℝ := (1 : ℝ) / 306
    3 * (1 - a) ^ 2 * (2 - a) ≠ 3 * (1 - a ^ 2) * (2 - a) ∧
    (1 / (3 * (1 + a) * (2 - a)) +
     1 / (3 * (1 - a) ^ 2 * (2 - a)) +
     (1 - a) / (3 * (2 - a)) +
     1 / (3 * (2 - a)) +
     (1 - 2 * a ^ 2) / (3 * (1 + a) * (2 - a)) +
     (1 - 2 * a ^ 2) / (3 * (1 - a) ^ 2 * (2 - a))) ≠ 1 := by
  norm_num

/-- Replacing `3 (1 - a)^2 (2 - a)` by `3 (1 - a^2) (2 - a)` at `a = 1 / 306` yields six
probabilities summing to `1` whose products with `3 (1 - a^2) (2 - a) * 306^3` are positive
integers. -/
theorem example1_repaired_prob_sum_eq_one :
    let a : ℝ := (1 : ℝ) / 306
    let p123 : ℝ := 1 / (3 * (1 + a) * (2 - a))
    let p132 : ℝ := 1 / (3 * (1 - a ^ 2) * (2 - a))
    let p213 : ℝ := (1 - a) / (3 * (2 - a))
    let p231 : ℝ := 1 / (3 * (2 - a))
    let p312 : ℝ := (1 - 2 * a ^ 2) / (3 * (1 + a) * (2 - a))
    let p321 : ℝ := (1 - 2 * a ^ 2) / (3 * (1 - a ^ 2) * (2 - a))
    let scale : ℝ := 3 * (1 - a ^ 2) * (2 - a) * (306 : ℝ) ^ 3
    p123 + p132 + p213 + p231 + p312 + p321 = 1 ∧
    ∃ n123 n132 n213 n231 n312 n321 : ℕ,
      0 < n123 ∧ 0 < n132 ∧ 0 < n213 ∧ 0 < n231 ∧ 0 < n312 ∧ 0 < n321 ∧
      p123 * scale = n123 ∧ p132 * scale = n132 ∧ p213 * scale = n213 ∧
      p231 * scale = n231 ∧ p312 * scale = n312 ∧ p321 * scale = n321 := by
  refine ⟨by norm_num, 305 * 306 ^ 2, 306 ^ 3, (306 ^ 2 - 1) * 305,
    (306 ^ 2 - 1) * 306, (306 ^ 2 - 2) * 305, (306 ^ 2 - 2) * 306, ?_⟩
  norm_num

/-! ### Second worked example: constructing a weak ranking pattern from two strict ones -/

/-- Weak ranking pattern on three candidates agreeing with `example1Pattern` except for a tie on
`{0, 1}`. -/
def example2WeakPattern : RankingPattern 3 where
  rank A _ i :=
    if A = Finset.univ then i.1.val + 1
    else if A = {0, 1} then 1
    else if A = {0, 2} then (if i.1 = 0 then 2 else 1)
    else if A = {1, 2} then (if i.1 = 1 then 2 else 1)
    else 1
  isRanking A hA := by
    rcases finset_fin3_card_ge_two hA with rfl | rfl | rfl | rfl
    · simpa using isStrictRankingFunction_fin3_id.1
    · have hne : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
      rw [isRankingFunction_iff_card_lt]
      intro i
      simp [hne]
    · have hne1 : ({0, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
      have hne2 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
      have h : (fun i : ({0, 2} : Finset (Fin 3)) ↦
          if ({0, 2} : Finset (Fin 3)) = Finset.univ then i.1.val + 1
          else if ({0, 2} : Finset (Fin 3)) = {0, 1} then 1
          else if ({0, 2} : Finset (Fin 3)) = {0, 2} then (if i.1 = 0 then 2 else 1)
          else 1) = fun i ↦ if i.1 = 2 then 1 else 2 := by
        funext i
        rcases i with ⟨x, hx⟩
        fin_cases x <;> simp [hne1, hne2] at hx ⊢
      have hs := isRankingFunction_pair_two (by decide : (2 : Fin 3) ≠ 0)
      rw [Finset.pair_comm] at hs
      simpa [hne1, hne2] using h.symm ▸ hs
    · have hne1 : ({1, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
      have hne2 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
      have hne3 : ({1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide
      have h : (fun i : ({1, 2} : Finset (Fin 3)) ↦
          if ({1, 2} : Finset (Fin 3)) = Finset.univ then i.1.val + 1
          else if ({1, 2} : Finset (Fin 3)) = {0, 1} then 1
          else if ({1, 2} : Finset (Fin 3)) = {0, 2} then (if i.1 = 0 then 2 else 1)
          else if ({1, 2} : Finset (Fin 3)) = {1, 2} then (if i.1 = 1 then 2 else 1)
          else 1) = fun i ↦ if i.1 = 2 then 1 else 2 := by
        funext i
        rcases i with ⟨x, hx⟩
        fin_cases x <;> simp [hne1, hne2, hne3] at hx ⊢
      have hs := isRankingFunction_pair_two (by decide : (2 : Fin 3) ≠ 1)
      rw [Finset.pair_comm] at hs
      simpa [hne1, hne2, hne3] using h.symm ▸ hs

/-- First strict refinement of `example2WeakPattern`, ranking `1` ahead of `0` on `{0, 1}`. -/
def example2Strict1 : RankingPattern 3 := example1Pattern

/-- Second strict refinement of `example2WeakPattern`, ranking `0` ahead of `1` on `{0, 1}`. -/
def example2Strict2 : RankingPattern 3 where
  rank A _ i :=
    if A = Finset.univ then i.1.val + 1
    else if A = {0, 1} then (if i.1 = 0 then 1 else 2)
    else if A = {0, 2} then (if i.1 = 0 then 2 else 1)
    else if A = {1, 2} then (if i.1 = 1 then 2 else 1)
    else 1
  isRanking A hA := by
    rcases finset_fin3_card_ge_two hA with rfl | rfl | rfl | rfl
    · simpa using isStrictRankingFunction_fin3_id.1
    · have hne : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
      have hs := isRankingFunction_pair_two (by decide : (0 : Fin 3) ≠ 1)
      simpa [hne] using hs
    · have hne1 : ({0, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
      have hne2 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
      have h : (fun i : ({0, 2} : Finset (Fin 3)) ↦
          if ({0, 2} : Finset (Fin 3)) = Finset.univ then i.1.val + 1
          else if ({0, 2} : Finset (Fin 3)) = {0, 1} then (if i.1 = 0 then 1 else 2)
          else if ({0, 2} : Finset (Fin 3)) = {0, 2} then (if i.1 = 0 then 2 else 1)
          else 1) = fun i ↦ if i.1 = 2 then 1 else 2 := by
        funext i
        rcases i with ⟨x, hx⟩
        fin_cases x <;> simp [hne1, hne2] at hx ⊢
      have hs := isRankingFunction_pair_two (by decide : (2 : Fin 3) ≠ 0)
      rw [Finset.pair_comm] at hs
      simpa [hne1, hne2] using h.symm ▸ hs
    · have hne1 : ({1, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
      have hne2 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
      have hne3 : ({1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide
      have h : (fun i : ({1, 2} : Finset (Fin 3)) ↦
          if ({1, 2} : Finset (Fin 3)) = Finset.univ then i.1.val + 1
          else if ({1, 2} : Finset (Fin 3)) = {0, 1} then (if i.1 = 0 then 1 else 2)
          else if ({1, 2} : Finset (Fin 3)) = {0, 2} then (if i.1 = 0 then 2 else 1)
          else if ({1, 2} : Finset (Fin 3)) = {1, 2} then (if i.1 = 1 then 2 else 1)
          else 1) = fun i ↦ if i.1 = 2 then 1 else 2 := by
        funext i
        rcases i with ⟨x, hx⟩
        fin_cases x <;> simp [hne1, hne2, hne3] at hx ⊢
      have hs := isRankingFunction_pair_two (by decide : (2 : Fin 3) ≠ 1)
      rw [Finset.pair_comm] at hs
      simpa [hne1, hne2, hne3] using h.symm ▸ hs

/-- `example2Strict2` is a strict ranking pattern. -/
theorem example2Strict2_isStrict : example2Strict2.IsStrict := by
  intro A hA i j hij
  rcases finset_fin3_card_ge_two hA with rfl | rfl | rfl | rfl
  · simp only [example2Strict2, ↓reduceIte] at hij
    exact Subtype.ext (Fin.ext (by omega))
  · have hne : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
    rcases i with ⟨x, hx⟩
    rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;> simp [example2Strict2, hne] at hx hy hij ⊢
  · have hne1 : ({0, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
    have hne2 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    rcases i with ⟨x, hx⟩
    rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;> simp [example2Strict2, hne1, hne2] at hx hy hij ⊢
  · have hne1 : ({1, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
    have hne2 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    have hne3 : ({1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide
    rcases i with ⟨x, hx⟩
    rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;> simp [example2Strict2, hne1, hne2, hne3] at hx hy hij ⊢

/-- First 9-voter voting situation with multiplicities `0, 4, 0, 3, 0, 2`. -/
def example2VS1 : VotingSituation 3 := fun π ↦
  match π 0, π 1, π 2 with
  | 0, 1, 2 => 0
  | 0, 2, 1 => 4
  | 1, 0, 2 => 0
  | 1, 2, 0 => 3
  | 2, 0, 1 => 0
  | 2, 1, 0 => 2
  | _, _, _ => 0

/-- Second 9-voter voting situation with multiplicities `0, 4, 0, 3, 1, 1`. -/
def example2VS2 : VotingSituation 3 := fun π ↦
  match π 0, π 1, π 2 with
  | 0, 1, 2 => 0
  | 0, 2, 1 => 4
  | 1, 0, 2 => 0
  | 1, 2, 0 => 3
  | 2, 0, 1 => 1
  | 2, 1, 0 => 1
  | _, _, _ => 0

/-- Combined 18-voter voting situation with multiplicities `0, 8, 0, 6, 1, 3`. -/
def example2CombinedVS : VotingSituation 3 := fun π ↦
  match π 0, π 1, π 2 with
  | 0, 1, 2 => 0
  | 0, 2, 1 => 8
  | 1, 0, 2 => 0
  | 1, 2, 0 => 6
  | 2, 0, 1 => 1
  | 2, 1, 0 => 3
  | _, _, _ => 0

/-- `example2VS1` is `q`-concordant with `example2Strict1`. -/
theorem isQConcordant_example2VS1 : IsQConcordant example2VS1 example2Strict1 := by
  change IsQConcordant example2VS1 example1Pattern
  rw [isQConcordant_iff_of_isStrict example2VS1 example1Pattern_isStrict]
  intro A hA i j hlt
  have hv0 : votes example2VS1 Finset.univ 0 = 4 := by rw [votes_fin3_eq]; decide
  have hv1 : votes example2VS1 Finset.univ 1 = 3 := by rw [votes_fin3_eq]; decide
  have hv2 : votes example2VS1 Finset.univ 2 = 2 := by rw [votes_fin3_eq]; decide
  have h01_0 : votes example2VS1 {0, 1} 0 = 4 := by rw [votes_fin3_eq]; decide
  have h01_1 : votes example2VS1 {0, 1} 1 = 5 := by rw [votes_fin3_eq]; decide
  have h02_0 : votes example2VS1 {0, 2} 0 = 4 := by rw [votes_fin3_eq]; decide
  have h02_2 : votes example2VS1 {0, 2} 2 = 5 := by rw [votes_fin3_eq]; decide
  have h12_1 : votes example2VS1 {1, 2} 1 = 3 := by rw [votes_fin3_eq]; decide
  have h12_2 : votes example2VS1 {1, 2} 2 = 6 := by rw [votes_fin3_eq]; decide
  rcases finset_fin3_card_ge_two hA with rfl | rfl | rfl | rfl
  · rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example1Pattern, hv0, hv1, hv2] at hlt ⊢
  · have hne : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
    rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example1Pattern, hne, h01_0, h01_1] at hx hy hlt ⊢
  · have hne1 : ({0, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
    have hne2 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example1Pattern, hne1, hne2, h02_0, h02_2] at hx hy hlt ⊢
  · have hne1 : ({1, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
    have hne2 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    have hne3 : ({1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide
    rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example1Pattern, hne1, hne2, hne3, h12_1, h12_2] at hx hy hlt ⊢

/-- `example2VS2` is `q`-concordant with `example2Strict2`. -/
theorem isQConcordant_example2VS2 : IsQConcordant example2VS2 example2Strict2 := by
  rw [isQConcordant_iff_of_isStrict example2VS2 example2Strict2_isStrict]
  intro A hA i j hlt
  have hv0 : votes example2VS2 Finset.univ 0 = 4 := by rw [votes_fin3_eq]; decide
  have hv1 : votes example2VS2 Finset.univ 1 = 3 := by rw [votes_fin3_eq]; decide
  have hv2 : votes example2VS2 Finset.univ 2 = 2 := by rw [votes_fin3_eq]; decide
  have h01_0 : votes example2VS2 {0, 1} 0 = 5 := by rw [votes_fin3_eq]; decide
  have h01_1 : votes example2VS2 {0, 1} 1 = 4 := by rw [votes_fin3_eq]; decide
  have h02_0 : votes example2VS2 {0, 2} 0 = 4 := by rw [votes_fin3_eq]; decide
  have h02_2 : votes example2VS2 {0, 2} 2 = 5 := by rw [votes_fin3_eq]; decide
  have h12_1 : votes example2VS2 {1, 2} 1 = 3 := by rw [votes_fin3_eq]; decide
  have h12_2 : votes example2VS2 {1, 2} 2 = 6 := by rw [votes_fin3_eq]; decide
  rcases finset_fin3_card_ge_two hA with rfl | rfl | rfl | rfl
  · rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example2Strict2, hv0, hv1, hv2] at hlt ⊢
  · have hne : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
    rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example2Strict2, hne, h01_0, h01_1] at hx hy hlt ⊢
  · have hne1 : ({0, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
    have hne2 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example2Strict2, hne1, hne2, h02_0, h02_2] at hx hy hlt ⊢
  · have hne1 : ({1, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
    have hne2 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    have hne3 : ({1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide
    rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example2Strict2, hne1, hne2, hne3, h12_1, h12_2] at hx hy hlt ⊢

/-- Pairwise vote counts on `{0, 1}` under `example2VS1` and `example2VS2`. -/
theorem example2_pair_votes :
    votes example2VS1 {0, 1} 0 = 4 ∧ votes example2VS1 {0, 1} 1 = 5 ∧
    votes example2VS2 {0, 1} 0 = 5 ∧ votes example2VS2 {0, 1} 1 = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [votes_fin3_eq]; decide
  · rw [votes_fin3_eq]; decide
  · rw [votes_fin3_eq]; decide
  · rw [votes_fin3_eq]; decide

/-- `example2CombinedVS` equals the internal sum `addVS example2VS1 example2VS2`. -/
theorem example2CombinedVS_eq_addVS :
    example2CombinedVS = addVS example2VS1 example2VS2 := by
  funext π
  have hmem : π ∈ ({p012, p021, p102, p120, p201, p210} : Finset _) := by
    rw [← univ_perm_fin3]; exact Finset.mem_univ π
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `example2CombinedVS` is `q`-concordant with `example2WeakPattern`. -/
theorem isQConcordant_example2CombinedVS :
    IsQConcordant example2CombinedVS example2WeakPattern := by
  intro A hA i j hne
  have hv0 : votes example2CombinedVS Finset.univ 0 = 8 := by rw [votes_fin3_eq]; decide
  have hv1 : votes example2CombinedVS Finset.univ 1 = 6 := by rw [votes_fin3_eq]; decide
  have hv2 : votes example2CombinedVS Finset.univ 2 = 4 := by rw [votes_fin3_eq]; decide
  have h01_0 : votes example2CombinedVS {0, 1} 0 = 9 := by rw [votes_fin3_eq]; decide
  have h01_1 : votes example2CombinedVS {0, 1} 1 = 9 := by rw [votes_fin3_eq]; decide
  have h02_0 : votes example2CombinedVS {0, 2} 0 = 8 := by rw [votes_fin3_eq]; decide
  have h02_2 : votes example2CombinedVS {0, 2} 2 = 10 := by rw [votes_fin3_eq]; decide
  have h12_1 : votes example2CombinedVS {1, 2} 1 = 6 := by rw [votes_fin3_eq]; decide
  have h12_2 : votes example2CombinedVS {1, 2} 2 = 12 := by rw [votes_fin3_eq]; decide
  rcases finset_fin3_card_ge_two hA with rfl | rfl | rfl | rfl
  · rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example2WeakPattern, hv0, hv1, hv2] at hne ⊢
  · have hne0 : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
    rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example2WeakPattern, hne0, h01_0, h01_1] at hx hy hne ⊢
  · have hne1 : ({0, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
    have hne2 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example2WeakPattern, hne1, hne2, h02_0, h02_2] at hx hy hne ⊢
  · have hne1 : ({1, 2} : Finset (Fin 3)) ≠ Finset.univ := by decide
    have hne2 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1} := by decide
    have hne3 : ({1, 2} : Finset (Fin 3)) ≠ {0, 2} := by decide
    rcases i with ⟨x, hx⟩; rcases j with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;>
      simp [example2WeakPattern, hne1, hne2, hne3, h12_1, h12_2] at hx hy hne ⊢

/-! ### Third worked example: McGarvey-type construction for pairwise-only ranking patterns -/

/-- McGarvey-type voting situation associated to a ranking pattern `σ` over `m ≥ 2` candidates:
each preference ranking `π` receives weight `2`, `1`, or `0` according to whether the penultimate
candidate `π (m - 2)` is ranked ahead of, tied with, or behind the last candidate `π (m - 1)` in
their two-candidate election. -/
def pairOnlyVS {m : ℕ} (hm : 2 ≤ m) (σ : RankingPattern m) : VotingSituation m := fun π ↦
  let a := π ⟨m - 2, by omega⟩
  let b := π ⟨m - 1, by omega⟩
  have hab : a ≠ b := fun h ↦ by
    have hval := congrArg Fin.val (π.injective h)
    dsimp only [a, b] at hval
    omega
  have hP : 2 ≤ ({a, b} : Finset (Fin m)).card := by rw [Finset.card_pair hab]
  let ra := σ.rank {a, b} hP ⟨a, Finset.mem_insert_self a {b}⟩
  let rb := σ.rank {a, b} hP ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  if ra < rb then 2 else if ra = rb then 1 else 0

private theorem rank_congr_set {m : ℕ} (σ : RankingPattern m) {A B : Finset (Fin m)}
    (hAB : A = B) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    {x : Fin m} (hxA : x ∈ A) (hxB : x ∈ B) :
    σ.rank A hA ⟨x, hxA⟩ = σ.rank B hB ⟨x, hxB⟩ := by
  subst hAB
  rfl

private def pairOrderWeight {m : ℕ} (σ : RankingPattern m) {a b : Fin m} (hab : a ≠ b) : ℕ :=
  have hP : 2 ≤ ({a, b} : Finset (Fin m)).card := by rw [Finset.card_pair hab]
  let ra := σ.rank {a, b} hP ⟨a, Finset.mem_insert_self a {b}⟩
  let rb := σ.rank {a, b} hP ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  if ra < rb then 2 else if ra = rb then 1 else 0

private theorem pairOrderWeight_eq {m : ℕ} (σ : RankingPattern m) {a b : Fin m} (hab : a ≠ b)
    (hP : 2 ≤ ({a, b} : Finset (Fin m)).card) :
    pairOrderWeight σ hab =
      let ra := σ.rank {a, b} hP ⟨a, Finset.mem_insert_self a {b}⟩
      let rb := σ.rank {a, b} hP ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
      if ra < rb then 2 else if ra = rb then 1 else 0 :=
  rfl

private theorem pairOrderWeight_symm_eq {m : ℕ} (σ : RankingPattern m) {a b : Fin m} (hab : a ≠ b)
    (hP : 2 ≤ ({a, b} : Finset (Fin m)).card) :
    pairOrderWeight σ hab.symm =
      let ra := σ.rank {a, b} hP ⟨a, Finset.mem_insert_self a {b}⟩
      let rb := σ.rank {a, b} hP ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
      if rb < ra then 2 else if rb = ra then 1 else 0 := by
  have hP2 : 2 ≤ ({b, a} : Finset (Fin m)).card := by rw [Finset.card_pair hab.symm]
  rw [pairOrderWeight_eq σ hab.symm hP2]
  have ha : σ.rank {b, a} hP2 ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a)⟩ =
      σ.rank {a, b} hP ⟨a, Finset.mem_insert_self a {b}⟩ :=
    rank_congr_set σ (Finset.pair_comm b a) hP2 hP _ _
  have hb : σ.rank {b, a} hP2 ⟨b, Finset.mem_insert_self b {a}⟩ =
      σ.rank {a, b} hP ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ :=
    rank_congr_set σ (Finset.pair_comm b a) hP2 hP _ _
  dsimp only
  rw [ha, hb]

private theorem pairOrderWeight_congr {m : ℕ} (σ : RankingPattern m) {a b a' b' : Fin m}
    (hab : a ≠ b) (hab' : a' ≠ b') (ha : a = a') (hb : b = b') :
    pairOrderWeight σ hab = pairOrderWeight σ hab' := by
  subst ha
  subst hb
  rfl

private theorem pairOrderWeight_add_symm {m : ℕ} (σ : RankingPattern m) {a b : Fin m}
    (hab : a ≠ b) :
    pairOrderWeight σ hab + pairOrderWeight σ hab.symm = 2 := by
  have hP : 2 ≤ ({a, b} : Finset (Fin m)).card := by rw [Finset.card_pair hab]
  rw [pairOrderWeight_eq σ hab hP, pairOrderWeight_symm_eq σ hab hP]
  dsimp only
  generalize σ.rank {a, b} hP ⟨a, Finset.mem_insert_self a {b}⟩ = ra
  generalize σ.rank {a, b} hP ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ = rb
  split_ifs <;> omega

private theorem pairOrderWeight_lt_iff {m : ℕ} (σ : RankingPattern m) {a b : Fin m} (hab : a ≠ b)
    (hP : 2 ≤ ({a, b} : Finset (Fin m)).card) :
    pairOrderWeight σ hab.symm < pairOrderWeight σ hab ↔
      σ.rank {a, b} hP ⟨a, Finset.mem_insert_self a {b}⟩ <
        σ.rank {a, b} hP ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ := by
  rw [pairOrderWeight_eq σ hab hP, pairOrderWeight_symm_eq σ hab hP]
  dsimp only
  generalize σ.rank {a, b} hP ⟨a, Finset.mem_insert_self a {b}⟩ = ra
  generalize σ.rank {a, b} hP ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ = rb
  split_ifs <;> omega

private theorem pairOrderWeight_eq_iff {m : ℕ} (σ : RankingPattern m) {a b : Fin m} (hab : a ≠ b)
    (hP : 2 ≤ ({a, b} : Finset (Fin m)).card) :
    pairOrderWeight σ hab = pairOrderWeight σ hab.symm ↔
      σ.rank {a, b} hP ⟨a, Finset.mem_insert_self a {b}⟩ =
        σ.rank {a, b} hP ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ := by
  rw [pairOrderWeight_eq σ hab hP, pairOrderWeight_symm_eq σ hab hP]
  dsimp only
  rcases lt_trichotomy
      (σ.rank {a, b} hP ⟨a, Finset.mem_insert_self a {b}⟩)
      (σ.rank {a, b} hP ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩)
      with hlt | heq | hgt
  · have h1 : ¬ (σ.rank {a, b} hP ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ <
        σ.rank {a, b} hP ⟨a, Finset.mem_insert_self a {b}⟩) := by omega
    have h2 : σ.rank {a, b} hP ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ ≠
        σ.rank {a, b} hP ⟨a, Finset.mem_insert_self a {b}⟩ := by omega
    simp [hlt, h1, h2]
    omega
  · simp [heq]
  · have h1 : ¬ (σ.rank {a, b} hP ⟨a, Finset.mem_insert_self a {b}⟩ <
        σ.rank {a, b} hP ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩) := by omega
    have h2 : σ.rank {a, b} hP ⟨a, Finset.mem_insert_self a {b}⟩ ≠
        σ.rank {a, b} hP ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ := by omega
    simp [hgt, h1, h2]

private theorem pairOnlyVS_eq_pairOrderWeight {m : ℕ} (hm : 2 ≤ m) (σ : RankingPattern m)
    (π : Equiv.Perm (Fin m)) (hab : π ⟨m - 2, by omega⟩ ≠ π ⟨m - 1, by omega⟩) :
    pairOnlyVS hm σ π = pairOrderWeight σ hab :=
  rfl

private def swapLastEquiv {m : ℕ} (hm : 2 ≤ m) :
    Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) where
  toFun π := (Equiv.swap (⟨m - 2, by omega⟩ : Fin m) ⟨m - 1, by omega⟩).trans π
  invFun π := (Equiv.swap (⟨m - 2, by omega⟩ : Fin m) ⟨m - 1, by omega⟩).trans π
  left_inv π := by ext r; simp [Equiv.trans_apply]
  right_inv π := by ext r; simp [Equiv.trans_apply]

private theorem swapLastEquiv_apply_pos1 {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin m)) :
    swapLastEquiv hm π ⟨m - 2, by omega⟩ = π ⟨m - 1, by omega⟩ := by
  simp [swapLastEquiv, Equiv.trans_apply]

private theorem swapLastEquiv_apply_pos2 {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin m)) :
    swapLastEquiv hm π ⟨m - 1, by omega⟩ = π ⟨m - 2, by omega⟩ := by
  simp [swapLastEquiv, Equiv.trans_apply]

private theorem pairOnlyVS_add_swapLast {m : ℕ} (hm : 2 ≤ m) (σ : RankingPattern m)
    (π : Equiv.Perm (Fin m)) :
    pairOnlyVS hm σ π + pairOnlyVS hm σ (swapLastEquiv hm π) = 2 := by
  have hab : π ⟨m - 2, by omega⟩ ≠ π ⟨m - 1, by omega⟩ := fun h ↦ by
    have hval := congrArg Fin.val (π.injective h)
    dsimp only at hval
    omega
  have hab' : swapLastEquiv hm π ⟨m - 2, by omega⟩ ≠ swapLastEquiv hm π ⟨m - 1, by omega⟩ := by
    rw [swapLastEquiv_apply_pos1, swapLastEquiv_apply_pos2]
    exact hab.symm
  rw [pairOnlyVS_eq_pairOrderWeight hm σ π hab,
    pairOnlyVS_eq_pairOrderWeight hm σ (swapLastEquiv hm π) hab',
    pairOrderWeight_congr σ hab' hab.symm
      (swapLastEquiv_apply_pos1 hm π) (swapLastEquiv_apply_pos2 hm π)]
  exact pairOrderWeight_add_symm σ hab

/-- The McGarvey-type voting situation `pairOnlyVS hm σ` always has total voter count `m!`. -/
theorem totalVoters_pairOnlyVS {m : ℕ} (hm : 2 ≤ m) (σ : RankingPattern m) :
    totalVoters (pairOnlyVS hm σ) = m.factorial := by
  have hswap : ∑ π : Equiv.Perm (Fin m), pairOnlyVS hm σ (swapLastEquiv hm π) =
      ∑ π : Equiv.Perm (Fin m), pairOnlyVS hm σ π :=
    Equiv.sum_comp (swapLastEquiv hm) (pairOnlyVS hm σ)
  have h2 : 2 * totalVoters (pairOnlyVS hm σ) = 2 * m.factorial := by
    rw [two_mul, totalVoters_def]
    conv_rhs => rw [← Fintype.card_fin m, ← Fintype.card_perm, ← Finset.card_univ, mul_comm,
      ← smul_eq_mul, ← Finset.sum_const]
    conv_lhs => rhs; rw [← hswap]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun π _ ↦ pairOnlyVS_add_swapLast hm σ π
  omega

private theorem isWinnerIn_swapLast_of_three_le_card {m : ℕ} (hm : 2 ≤ m)
    {A : Finset (Fin m)} (hA3 : 3 ≤ A.card) (π : Equiv.Perm (Fin m)) (x : Fin m) :
    isWinnerIn (swapLastEquiv hm π) A x ↔ isWinnerIn π A x := by
  suffices h : ∀ ρ : Equiv.Perm (Fin m),
      isWinnerIn ρ A x → isWinnerIn (swapLastEquiv hm ρ) A x by
    refine ⟨fun hw ↦ ?_, h π⟩
    have hsw := h (swapLastEquiv hm π) hw
    have hid : swapLastEquiv hm (swapLastEquiv hm π) = π := (swapLastEquiv hm).left_inv π
    rwa [hid] at hsw
  intro ρ hρ
  have hcard : 1 < (A.erase x).card := by
    rw [Finset.card_erase_of_mem hρ.1]
    omega
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp hcard
  rw [Finset.mem_erase] at hy₁ hy₂
  have hlt1 : (ρ.symm x).val < (ρ.symm y₁).val := hρ.2 y₁ hy₁.2 hy₁.1
  have hlt2 : (ρ.symm x).val < (ρ.symm y₂).val := hρ.2 y₂ hy₂.2 hy₂.1
  have hne12 : (ρ.symm y₁).val ≠ (ρ.symm y₂).val := fun h ↦
    hy12 (ρ.symm.injective (Fin.ext h))
  have hx_lt : (ρ.symm x).val < m - 2 := by
    have h1 := (ρ.symm y₁).isLt
    have h2 := (ρ.symm y₂).isLt
    omega
  have hsymm : ∀ z : Fin m, (swapLastEquiv hm ρ).symm z =
      Equiv.swap (⟨m - 2, by omega⟩ : Fin m) ⟨m - 1, by omega⟩ (ρ.symm z) := fun z ↦ by
    simp [swapLastEquiv]
  have hx_fix : (swapLastEquiv hm ρ).symm x = ρ.symm x := by
    rw [hsymm x]
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
    · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
  refine ⟨hρ.1, fun j hj hjx ↦ ?_⟩
  rw [hx_fix, hsymm j]
  change (ρ.symm x).val <
    (Equiv.swap (⟨m - 2, by omega⟩ : Fin m) ⟨m - 1, by omega⟩ (ρ.symm j)).val
  by_cases hj1 : ρ.symm j = ⟨m - 2, by omega⟩
  · rw [hj1, Equiv.swap_apply_left]; dsimp only; omega
  · by_cases hj2 : ρ.symm j = ⟨m - 1, by omega⟩
    · rw [hj2, Equiv.swap_apply_right]; dsimp only; omega
    · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      exact hρ.2 j hj hjx

private theorem votes_pairOnlyVS_of_three_le_card {m : ℕ} (hm : 2 ≤ m) (σ : RankingPattern m)
    {A : Finset (Fin m)} (hA3 : 3 ≤ A.card) (x : Fin m) :
    votes (pairOnlyVS hm σ) A x =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ isWinnerIn π A x)).card := by
  have hswap :
      ∑ π : Equiv.Perm (Fin m),
        (if isWinnerIn (swapLastEquiv hm π) A x then pairOnlyVS hm σ (swapLastEquiv hm π) else 0) =
      ∑ π : Equiv.Perm (Fin m),
        (if isWinnerIn π A x then pairOnlyVS hm σ π else 0) :=
    Equiv.sum_comp (swapLastEquiv hm) (fun π ↦ if isWinnerIn π A x then pairOnlyVS hm σ π else 0)
  have h2 : 2 * votes (pairOnlyVS hm σ) A x =
      2 * (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ isWinnerIn π A x)).card := by
    rw [two_mul, votes_def, Finset.card_filter, Finset.mul_sum]
    conv_lhs => rhs; rw [← hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    simp only [isWinnerIn_swapLast_of_three_le_card hm hA3 π x]
    split_ifs
    · exact pairOnlyVS_add_swapLast hm σ π
    · simp
  omega

private def isLastPair {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin m)) (a b : Fin m) : Prop :=
  (π ⟨m - 2, by omega⟩ = a ∧ π ⟨m - 1, by omega⟩ = b) ∨
  (π ⟨m - 2, by omega⟩ = b ∧ π ⟨m - 1, by omega⟩ = a)

private instance instDecidableIsLastPair {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin m))
    (a b : Fin m) : Decidable (isLastPair hm π a b) :=
  inferInstanceAs (Decidable (
    (π ⟨m - 2, by omega⟩ = a ∧ π ⟨m - 1, by omega⟩ = b) ∨
    (π ⟨m - 2, by omega⟩ = b ∧ π ⟨m - 1, by omega⟩ = a)))

private theorem isLastPair_swapLast {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin m)) (a b : Fin m) :
    isLastPair hm (swapLastEquiv hm π) a b ↔ isLastPair hm π a b := by
  simp only [isLastPair, swapLastEquiv_apply_pos1, swapLastEquiv_apply_pos2]
  tauto

private theorem isWinnerIn_pair_iff {m : ℕ} (π : Equiv.Perm (Fin m)) {a b : Fin m} (hab : a ≠ b) :
    isWinnerIn π {a, b} a ↔ π.symm a < π.symm b := by
  constructor
  · intro h
    exact h.2 b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hab.symm
  · intro hlt
    refine ⟨Finset.mem_insert_self a {b}, fun j hj hja ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact absurd rfl hja
    · exact hlt

private theorem isWinnerIn_pair_swapLast_of_not_isLastPair {m : ℕ} (hm : 2 ≤ m)
    (π : Equiv.Perm (Fin m)) {a b : Fin m} (hab : a ≠ b) (hnot : ¬ isLastPair hm π a b) :
    isWinnerIn (swapLastEquiv hm π) {a, b} a ↔ isWinnerIn π {a, b} a := by
  rw [isWinnerIn_pair_iff _ hab, isWinnerIn_pair_iff _ hab]
  set pos1 : Fin m := ⟨m - 2, by omega⟩
  set pos2 : Fin m := ⟨m - 1, by omega⟩
  have hsymm : ∀ z : Fin m, (swapLastEquiv hm π).symm z = Equiv.swap pos1 pos2 (π.symm z) :=
    fun z ↦ by simp [swapLastEquiv, pos1, pos2]
  rw [hsymm a, hsymm b]
  have hpair : ¬ ((π.symm a = pos1 ∧ π.symm b = pos2) ∨ (π.symm a = pos2 ∧ π.symm b = pos1)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · apply hnot; left
      dsimp only [pos1, pos2] at h1 h2
      exact ⟨by rw [← h1, Equiv.apply_symm_apply], by rw [← h2, Equiv.apply_symm_apply]⟩
    · apply hnot; right
      dsimp only [pos1, pos2] at h1 h2
      exact ⟨by rw [← h2, Equiv.apply_symm_apply], by rw [← h1, Equiv.apply_symm_apply]⟩
  have hne : π.symm a ≠ π.symm b := fun h ↦ hab (π.symm.injective h)
  have hua : (π.symm a).val < m := (π.symm a).isLt
  have hub : (π.symm b).val < m := (π.symm b).isLt
  by_cases ha1 : π.symm a = pos1
  · have hb2 : π.symm b ≠ pos2 := fun hb2 ↦ hpair (Or.inl ⟨ha1, hb2⟩)
    have hb1 : π.symm b ≠ pos1 := fun hb1 ↦ hne (ha1.trans hb1.symm)
    rw [ha1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
    have hbv : (π.symm b).val < m - 2 := by
      have : (π.symm b).val ≠ m - 2 := fun h ↦ hb1 (Fin.ext h)
      have : (π.symm b).val ≠ m - 1 := fun h ↦ hb2 (Fin.ext h)
      omega
    change pos2.val < (π.symm b).val ↔ pos1.val < (π.symm b).val
    dsimp only [pos1, pos2]; omega
  · by_cases ha2 : π.symm a = pos2
    · have hb1 : π.symm b ≠ pos1 := fun hb1 ↦ hpair (Or.inr ⟨ha2, hb1⟩)
      have hb2 : π.symm b ≠ pos2 := fun hb2 ↦ hne (ha2.trans hb2.symm)
      rw [ha2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
      have hbv : (π.symm b).val < m - 2 := by
        have : (π.symm b).val ≠ m - 2 := fun h ↦ hb1 (Fin.ext h)
        have : (π.symm b).val ≠ m - 1 := fun h ↦ hb2 (Fin.ext h)
        omega
      change pos1.val < (π.symm b).val ↔ pos2.val < (π.symm b).val
      dsimp only [pos1, pos2]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
      have hav : (π.symm a).val < m - 2 := by
        have : (π.symm a).val ≠ m - 2 := fun h ↦ ha1 (Fin.ext h)
        have : (π.symm a).val ≠ m - 1 := fun h ↦ ha2 (Fin.ext h)
        omega
      by_cases hb1 : π.symm b = pos1
      · rw [hb1, Equiv.swap_apply_left]
        change (π.symm a).val < pos2.val ↔ (π.symm a).val < pos1.val
        dsimp only [pos1, pos2]; omega
      · by_cases hb2 : π.symm b = pos2
        · rw [hb2, Equiv.swap_apply_right]
          change (π.symm a).val < pos1.val ↔ (π.symm a).val < pos2.val
          dsimp only [pos1, pos2]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2]

private theorem votes_pairOnlyVS_pair {m : ℕ} (hm : 2 ≤ m) (σ : RankingPattern m)
    {a b : Fin m} (hab : a ≠ b) :
    votes (pairOnlyVS hm σ) {a, b} a =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        ¬ isLastPair hm π a b ∧ isWinnerIn π {a, b} a)).card +
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        π ⟨m - 2, by omega⟩ = a ∧ π ⟨m - 1, by omega⟩ = b)).card *
        pairOrderWeight σ hab := by
  let N := pairOnlyVS hm σ
  have hsplit : votes N {a, b} a =
      (∑ π : Equiv.Perm (Fin m),
        if ¬ isLastPair hm π a b ∧ isWinnerIn π {a, b} a then N π else 0) +
      (∑ π : Equiv.Perm (Fin m),
        if isLastPair hm π a b ∧ isWinnerIn π {a, b} a then N π else 0) := by
    rw [votes_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    by_cases hl : isLastPair hm π a b <;> by_cases hw : isWinnerIn π {a, b} a <;>
      simp [hl, hw]
  rw [hsplit]
  congr 1
  · have hswap :
        ∑ π : Equiv.Perm (Fin m),
          (if ¬ isLastPair hm (swapLastEquiv hm π) a b ∧
              isWinnerIn (swapLastEquiv hm π) {a, b} a
            then N (swapLastEquiv hm π) else 0) =
        ∑ π : Equiv.Perm (Fin m),
          (if ¬ isLastPair hm π a b ∧ isWinnerIn π {a, b} a then N π else 0) :=
      Equiv.sum_comp (swapLastEquiv hm)
        (fun π ↦ if ¬ isLastPair hm π a b ∧ isWinnerIn π {a, b} a then N π else 0)
    have h2 : 2 * (∑ π : Equiv.Perm (Fin m),
          if ¬ isLastPair hm π a b ∧ isWinnerIn π {a, b} a then N π else 0) =
        2 * (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
          ¬ isLastPair hm π a b ∧ isWinnerIn π {a, b} a)).card := by
      rw [two_mul, Finset.card_filter, Finset.mul_sum]
      conv_lhs => rhs; rw [← hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      by_cases hl : isLastPair hm π a b
      · have hl' : isLastPair hm (swapLastEquiv hm π) a b := (isLastPair_swapLast hm π a b).mpr hl
        simp [hl, hl']
      · have hl' : ¬ isLastPair hm (swapLastEquiv hm π) a b := fun h ↦
          hl ((isLastPair_swapLast hm π a b).mp h)
        simp only [isWinnerIn_pair_swapLast_of_not_isLastPair hm π hab hl]
        by_cases hw : isWinnerIn π {a, b} a
        · simp only [hl, hl', hw, not_false_eq_true, and_self, ↓reduceIte, mul_one]
          exact pairOnlyVS_add_swapLast hm σ π
        · simp [hl, hl', hw]
    omega
  · rw [Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    by_cases h1 : π ⟨m - 2, by omega⟩ = a ∧ π ⟨m - 1, by omega⟩ = b
    · have hl : isLastPair hm π a b := Or.inl h1
      have hw : isWinnerIn π {a, b} a := by
        rw [isWinnerIn_pair_iff π hab]
        have ha : π.symm a = ⟨m - 2, by omega⟩ := by rw [← h1.1, Equiv.symm_apply_apply]
        have hb : π.symm b = ⟨m - 1, by omega⟩ := by rw [← h1.2, Equiv.symm_apply_apply]
        rw [ha, hb]
        change m - 2 < m - 1
        omega
      have hab' : π ⟨m - 2, by omega⟩ ≠ π ⟨m - 1, by omega⟩ := by
        rw [h1.1, h1.2]; exact hab
      have hN : N π = pairOrderWeight σ hab := by
        dsimp only [N]
        rw [pairOnlyVS_eq_pairOrderWeight hm σ π hab']
        exact pairOrderWeight_congr σ hab' hab h1.1 h1.2
      simp [h1, hl, hw, hN]
    · have hfalse : ¬ (isLastPair hm π a b ∧ isWinnerIn π {a, b} a) := by
        rintro ⟨hl, hw⟩
        rcases hl with h1' | h2'
        · exact h1 h1'
        · rw [isWinnerIn_pair_iff π hab] at hw
          have ha : π.symm a = ⟨m - 1, by omega⟩ := by rw [← h2'.2, Equiv.symm_apply_apply]
          have hb : π.symm b = ⟨m - 2, by omega⟩ := by rw [← h2'.1, Equiv.symm_apply_apply]
          rw [ha, hb] at hw
          change m - 1 < m - 2 at hw
          omega
      simp [h1, hfalse]

private theorem card_not_isLastPair_winner_eq {m : ℕ} (hm : 2 ≤ m) {a b : Fin m} (hab : a ≠ b) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
      ¬ isLastPair hm π a b ∧ isWinnerIn π {a, b} a)).card =
    (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
      ¬ isLastPair hm π b a ∧ isWinnerIn π {b, a} b)).card := by
  refine Finset.card_bij (fun π _ ↦ π.trans (Equiv.swap a b)) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    refine ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · apply hπ.1; left
        exact ⟨(Equiv.swap a b).injective (by simpa [Equiv.trans_apply] using h1),
          (Equiv.swap a b).injective (by simpa [Equiv.trans_apply] using h2)⟩
      · apply hπ.1; right
        exact ⟨(Equiv.swap a b).injective (by simpa [Equiv.trans_apply] using h1),
          (Equiv.swap a b).injective (by simpa [Equiv.trans_apply] using h2)⟩
    · rw [isWinnerIn_pair_iff _ hab.symm]
      rw [isWinnerIn_pair_iff _ hab] at hπ
      simpa using hπ.2
  · intro π₁ _ π₂ _ h
    exact Equiv.ext fun r ↦ (Equiv.swap a b).injective (Equiv.congr_fun h r)
  · intro π hπ
    refine ⟨π.trans (Equiv.swap a b), ?_, Equiv.ext fun r ↦ by simp [Equiv.trans_apply]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    refine ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · apply hπ.1; left
        exact ⟨(Equiv.swap a b).injective (by simpa [Equiv.trans_apply] using h1),
          (Equiv.swap a b).injective (by simpa [Equiv.trans_apply] using h2)⟩
      · apply hπ.1; right
        exact ⟨(Equiv.swap a b).injective (by simpa [Equiv.trans_apply] using h1),
          (Equiv.swap a b).injective (by simpa [Equiv.trans_apply] using h2)⟩
    · rw [isWinnerIn_pair_iff _ hab]
      rw [isWinnerIn_pair_iff _ hab.symm] at hπ
      simpa using hπ.2

private theorem card_lastPair_eq {m : ℕ} (hm : 2 ≤ m) (a b : Fin m) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
      π ⟨m - 2, by omega⟩ = a ∧ π ⟨m - 1, by omega⟩ = b)).card =
    (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
      π ⟨m - 2, by omega⟩ = b ∧ π ⟨m - 1, by omega⟩ = a)).card := by
  refine Finset.card_bij (fun π _ ↦ swapLastEquiv hm π) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      swapLastEquiv_apply_pos1, swapLastEquiv_apply_pos2] at hπ ⊢
    exact ⟨hπ.2, hπ.1⟩
  · intro π₁ _ π₂ _ h
    exact (swapLastEquiv hm).injective h
  · intro π hπ
    refine ⟨swapLastEquiv hm π, ?_, (swapLastEquiv hm).right_inv π⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      swapLastEquiv_apply_pos1, swapLastEquiv_apply_pos2] at hπ ⊢
    exact ⟨hπ.2, hπ.1⟩

private theorem card_lastPair_pos {m : ℕ} (hm : 2 ≤ m) {a b : Fin m} (hab : a ≠ b) :
    0 < (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
      π ⟨m - 2, by omega⟩ = a ∧ π ⟨m - 1, by omega⟩ = b)).card := by
  set pos1 : Fin m := ⟨m - 2, by omega⟩
  set pos2 : Fin m := ⟨m - 1, by omega⟩
  have h12 : pos1 ≠ pos2 := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp only [pos1, pos2] at hv
    omega
  let τ₁ : Equiv.Perm (Fin m) := Equiv.swap pos1 a
  let b' : Fin m := τ₁.symm b
  have hb'1 : b' ≠ pos1 := fun h ↦ by
    have : b = a := by
      have := congrArg τ₁ h
      simpa [b', τ₁] using this
    exact hab this.symm
  let π : Equiv.Perm (Fin m) := (Equiv.swap pos2 b').trans τ₁
  refine Finset.card_pos.mpr ⟨π, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · change τ₁ (Equiv.swap pos2 b' pos1) = a
    rw [Equiv.swap_apply_of_ne_of_ne h12 hb'1.symm]
    simp [τ₁]
  · change τ₁ (Equiv.swap pos2 b' pos2) = b
    rw [Equiv.swap_apply_left]
    simp [b']

/-- General McGarvey-type concordance theorem: for any `m ≥ 2` and any ranking pattern `σ` assigning
rank `1` to every candidate in every subset of size at least `3`, `pairOnlyVS hm σ` is
`q`-concordant with `σ`. -/
theorem isQConcordant_pairOnlyVS {m : ℕ} (hm : 2 ≤ m) (σ : RankingPattern m)
    (hσ : ∀ (A : Finset (Fin m)) (hA : 2 ≤ A.card), 3 ≤ A.card → ∀ i : A, σ.rank A hA i = 1) :
    IsQConcordant (pairOnlyVS hm σ) σ := by
  intro A hA i j hij
  by_cases hA3 : 3 ≤ A.card
  · have hri := hσ A hA hA3 i
    have hrj := hσ A hA hA3 j
    have hvi := votes_pairOnlyVS_of_three_le_card hm σ hA3 i.1
    have hvj := votes_pairOnlyVS_of_three_le_card hm σ hA3 j.1
    have hveq : votes (pairOnlyVS hm σ) A i.1 = votes (pairOnlyVS hm σ) A j.1 := by
      rw [hvi, hvj]
      exact card_isWinnerIn_eq A i.2 j.2
    rw [hri, hrj, hveq]
    simp
  · have hA2 : A.card = 2 := by omega
    have hab : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    have hAeq : A = {i.1, j.1} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact i.2
        · exact j.2
      · rw [hA2, Finset.card_pair hab]
    have hP : 2 ≤ ({i.1, j.1} : Finset (Fin m)).card := by rw [Finset.card_pair hab]
    have hri : σ.rank A hA i = σ.rank {i.1, j.1} hP ⟨i.1, Finset.mem_insert_self i.1 {j.1}⟩ :=
      rank_congr_set σ hAeq hA hP i.2 _
    have hrj : σ.rank A hA j =
        σ.rank {i.1, j.1} hP ⟨j.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self j.1)⟩ :=
      rank_congr_set σ hAeq hA hP j.2 _
    have hvi : votes (pairOnlyVS hm σ) A i.1 =
        (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
          ¬ isLastPair hm π i.1 j.1 ∧ isWinnerIn π {i.1, j.1} i.1)).card +
        (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
          π ⟨m - 2, by omega⟩ = i.1 ∧ π ⟨m - 1, by omega⟩ = j.1)).card *
          pairOrderWeight σ hab := by
      rw [congrArg (fun S ↦ votes (pairOnlyVS hm σ) S i.1) hAeq]
      exact votes_pairOnlyVS_pair hm σ hab
    have hvj : votes (pairOnlyVS hm σ) A j.1 =
        (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
          ¬ isLastPair hm π j.1 i.1 ∧ isWinnerIn π {j.1, i.1} j.1)).card +
        (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
          π ⟨m - 2, by omega⟩ = j.1 ∧ π ⟨m - 1, by omega⟩ = i.1)).card *
          pairOrderWeight σ hab.symm := by
      rw [congrArg (fun S ↦ votes (pairOnlyVS hm σ) S j.1) (hAeq.trans (Finset.pair_comm i.1 j.1))]
      exact votes_pairOnlyVS_pair hm σ hab.symm
    rw [hri, hrj, hvi, hvj, ← card_not_isLastPair_winner_eq hm hab, ← card_lastPair_eq hm i.1 j.1]
    have hKpos : 0 < (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        π ⟨m - 2, by omega⟩ = i.1 ∧ π ⟨m - 1, by omega⟩ = j.1)).card :=
      card_lastPair_pos hm hab
    constructor
    · rw [← pairOrderWeight_lt_iff σ hab hP, Nat.add_lt_add_iff_left, Nat.mul_lt_mul_left hKpos]
    · rw [← pairOrderWeight_eq_iff σ hab hP, Nat.add_right_inj, Nat.mul_right_inj (ne_of_gt hKpos)]

/-! ### Four-candidate instance of the McGarvey-type construction -/

/-- Four-candidate ranking pattern tied on `{0, 2}`, `{1, 3}`, and every subset of size at least
`3`, and strictly ranking `0 < 1`, `1 < 2`, `2 < 3`, and `3 < 0` on the remaining four pairs. -/
def example3Pattern4 : RankingPattern 4 where
  rank A _ i :=
    if A = {0, 1} then (if i.1 = 0 then 1 else 2)
    else if A = {1, 2} then (if i.1 = 1 then 1 else 2)
    else if A = {2, 3} then (if i.1 = 2 then 1 else 2)
    else if A = {0, 3} then (if i.1 = 3 then 1 else 2)
    else 1
  isRanking A _ := by
    by_cases h01 : A = {0, 1}
    · subst h01
      simpa using isRankingFunction_pair_two (by decide : (0 : Fin 4) ≠ 1)
    · by_cases h12 : A = {1, 2}
      · subst h12
        simpa [h01] using isRankingFunction_pair_two (by decide : (1 : Fin 4) ≠ 2)
      · by_cases h23 : A = {2, 3}
        · subst h23
          simpa [h01, h12] using isRankingFunction_pair_two (by decide : (2 : Fin 4) ≠ 3)
        · by_cases h03 : A = {0, 3}
          · subst h03
            have h : (fun i : ({0, 3} : Finset (Fin 4)) ↦
                if ({0, 3} : Finset (Fin 4)) = {0, 1} then (if i.1 = 0 then 1 else 2)
                else if ({0, 3} : Finset (Fin 4)) = {1, 2} then (if i.1 = 1 then 1 else 2)
                else if ({0, 3} : Finset (Fin 4)) = {2, 3} then (if i.1 = 2 then 1 else 2)
                else if ({0, 3} : Finset (Fin 4)) = {0, 3} then (if i.1 = 3 then 1 else 2)
                else 1) = fun i ↦ if i.1 = 3 then 1 else 2 := by
              funext i
              simp [h01, h12, h23]
            have hs := isRankingFunction_pair_two (by decide : (3 : Fin 4) ≠ 0)
            rw [Finset.pair_comm] at hs
            exact h.symm ▸ hs
          · rw [isRankingFunction_iff_card_lt]
            intro i
            simp [h01, h12, h23, h03]

/-- The four-candidate McGarvey-type voting situation has `24` voters. -/
theorem totalVoters_example3VS4 :
    totalVoters (pairOnlyVS (by omega) example3Pattern4) = 24 := by
  rw [totalVoters_pairOnlyVS]
  decide

/-- The four-candidate McGarvey-type voting situation is `q`-concordant with
`example3Pattern4`. -/
theorem isQConcordant_example3VS4 :
    IsQConcordant (pairOnlyVS (by omega) example3Pattern4) example3Pattern4 := by
  refine isQConcordant_pairOnlyVS (by omega) example3Pattern4 fun A hA hA3 i ↦ ?_
  have hne01 : A ≠ {0, 1} := fun h ↦ by subst h; norm_num at hA3
  have hne12 : A ≠ {1, 2} := fun h ↦ by subst h; norm_num at hA3
  have hne23 : A ≠ {2, 3} := fun h ↦ by subst h; norm_num at hA3
  have hne03 : A ≠ {0, 3} := fun h ↦ by subst h; norm_num at hA3
  simp [example3Pattern4, hne01, hne12, hne23, hne03]

/-- Construct a permutation of `Fin 4` from its image tuple `(a, b, c, d)`. -/
def mkPerm4 (a b c d : Fin 4)
    (h : let f : Fin 4 → Fin 4 := ![a, b, c, d]
         let g : Fin 4 → Fin 4 := fun y ↦
           if a = y then 0 else if b = y then 1 else if c = y then 2 else 3
         (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)) : Equiv.Perm (Fin 4) where
  toFun := ![a, b, c, d]
  invFun y := if a = y then 0 else if b = y then 1 else if c = y then 2 else 3
  left_inv := h.1
  right_inv := h.2

/-- The eight permutations receiving multiplicity `2` in the four-candidate instance. -/
theorem example3VS4_values_two :
    let N := pairOnlyVS (by omega) example3Pattern4
    N (mkPerm4 0 1 2 3 (by decide)) = 2 ∧
    N (mkPerm4 1 2 3 0 (by decide)) = 2 ∧
    N (mkPerm4 2 1 3 0 (by decide)) = 2 ∧
    N (mkPerm4 2 3 0 1 (by decide)) = 2 ∧
    N (mkPerm4 1 0 2 3 (by decide)) = 2 ∧
    N (mkPerm4 3 0 1 2 (by decide)) = 2 ∧
    N (mkPerm4 0 3 1 2 (by decide)) = 2 ∧
    N (mkPerm4 3 2 0 1 (by decide)) = 2 := by
  decide

/-- The eight permutations receiving multiplicity `1` in the four-candidate instance. -/
theorem example3VS4_values_one :
    let N := pairOnlyVS (by omega) example3Pattern4
    N (mkPerm4 0 2 1 3 (by decide)) = 1 ∧
    N (mkPerm4 0 2 3 1 (by decide)) = 1 ∧
    N (mkPerm4 2 0 1 3 (by decide)) = 1 ∧
    N (mkPerm4 2 0 3 1 (by decide)) = 1 ∧
    N (mkPerm4 1 3 0 2 (by decide)) = 1 ∧
    N (mkPerm4 1 3 2 0 (by decide)) = 1 ∧
    N (mkPerm4 3 1 0 2 (by decide)) = 1 ∧
    N (mkPerm4 3 1 2 0 (by decide)) = 1 := by
  decide

/-- The eight permutations receiving multiplicity `0` in the four-candidate instance. -/
theorem example3VS4_values_zero :
    let N := pairOnlyVS (by omega) example3Pattern4
    N (mkPerm4 0 1 3 2 (by decide)) = 0 ∧
    N (mkPerm4 1 2 0 3 (by decide)) = 0 ∧
    N (mkPerm4 2 1 0 3 (by decide)) = 0 ∧
    N (mkPerm4 1 0 3 2 (by decide)) = 0 ∧
    N (mkPerm4 0 3 2 1 (by decide)) = 0 ∧
    N (mkPerm4 3 0 2 1 (by decide)) = 0 ∧
    N (mkPerm4 2 3 1 0 (by decide)) = 0 ∧
    N (mkPerm4 3 2 1 0 (by decide)) = 0 := by
  decide

/-! ### Additional compiled-source discrepancy witnesses -/

/-- No ranking pattern on four candidates can simultaneously assign rank `1` and rank `2` to
candidate `2` in the two-candidate subset `{1, 2}`. -/
theorem example3_printed_spec_contradiction :
    ¬ ∃ σ : RankingPattern 4,
      σ.rank ({1, 2} : Finset (Fin 4)) (by decide) ⟨2, by decide⟩ = 1 ∧
      σ.rank ({1, 2} : Finset (Fin 4)) (by decide) ⟨2, by decide⟩ = 2 := by
  rintro ⟨σ, h1, h2⟩
  omega

/-- At `m = 3`, `k = 1`, `z = 306`, the positive-sign factor `z^(m - k) (m + 1 - k) + (m + 1 - k)
(m - k) / 2` differs from the negative-sign factor `z^(m - k) (m + 1 - k) - (m + 1 - k) (m - k) /
2`. -/
theorem infsol2_proof_sign_discrepancy :
    let m : ℕ := 3
    let k : ℕ := 1
    let z : ℕ := 306
    (z ^ (m - k) * (m + 1 - k) + (m + 1 - k) * (m - k) / 2 : ℕ) ≠
      (z ^ (m - k) * (m + 1 - k) - (m + 1 - k) * (m - k) / 2 : ℕ) := by
  norm_num

/-- At `n = 2` and `ε = 1 / 10`, the sum of intensities `(n + 1) - (n (n + 1) / 2) ε` differs
from `(n + 1) - n (n + 1) ε`. -/
theorem th1semplificato_proof_denom_discrepancy :
    let n : ℕ := 2
    let ε : ℝ := (1 : ℝ) / 10
    ((n + 1 : ℕ) : ℝ) - (n * (n + 1) : ℕ) * ε ≠
      ((n + 1 : ℕ) : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2 * ε := by
  norm_num

end Papers.arxiv_2205_15679
