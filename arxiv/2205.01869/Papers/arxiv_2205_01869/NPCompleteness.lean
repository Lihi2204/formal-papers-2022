module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kapur, Sung-Pil Hong, "The College
   Application Problem", arXiv:2205.01869, https://arxiv.org/abs/2205.01869. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Knapsack
public import Papers.arxiv_2205_01869.EllisDecision
public import Papers.arxiv_2205_01869.RankSort

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Finset.Prod

/-!
# NP-Completeness and Non-Nestedness for Ellis's Problem (Section 4.1)

Formalizes the Section 4.1 non-nestedness market (`section41MarketUtil`, `section41MarketProb`,
`section41MarketCost`), the Section 4.1 Karp reduction singleton counterexample
(`paperKnapsackToEllis`, `paperKnapsackToEllis_singleton_counterexample`), the repaired
polynomial-time many-one reduction `knapsackToEllis` from `posKnapsackLanguage` into strict
instances (`ellisStrictDecisionLanguage`), and unconditional $\mathrm{NP}$-hardness,
$\mathrm{NP}$-completeness, and $\mathrm{P} = \mathrm{NP}$ collapse theorems for both
`ellisDecisionLanguage` and `ellisStrictDecisionLanguage`. All declarations live in
`namespace Papers.arxiv_2205_01869`.

## Main declarations

* **Non-nestedness witness**: `section41MarketUtil`, `section41MarketProb`,
  `section41MarketCost`, `section41Market_budgetTwo_uniqueOpt`,
  `section41Market_budgetThree_uniqueOpt`, `section41Market_nonNested_and_card_decr`,
  `section41Market_isStrict`.
* **Paper reduction counterexample**: `paperKnapsackToEllis`, `paperKnapsackToEllis_def`,
  `paperKnapsackToEllis_singleton_counterexample`.
* **Repaired Karp reduction & $\mathrm{NP}$-completeness**: `posKnapsackCond`, `knapsackToEllis`,
  `knapsackToEllis_def`, `knapsackToEllis_isStrictEllisMarket`, `knapsackToEllis_mem_iff`,
  `knapsackToEllis_mem_strict_iff`, `computableInPolyTime_knapsackToEllis`,
  `polyTimeManyOneReducible_posKnapsack_ellis`,
  `polyTimeManyOneReducible_posKnapsack_strictEllis`, `ellisDecisionLanguage_isNPHard`,
  `ellisDecisionLanguage_isNPComplete`, `ellisStrictDecisionLanguage_isNPHard`,
  `ellisStrictDecisionLanguage_isNPComplete`, `inP_ellisDecisionLanguage_iff_eq`,
  `inP_ellisStrictDecisionLanguage_iff_eq`, `knapsackToEllis_yesWitness_mem`,
  `knapsackToEllis_noWitness_not_mem`.

## Source correspondence

* Section 4.1 non-nestedness example (lines 962–964): `section41Market_budgetTwo_uniqueOpt`,
  `section41Market_budgetThree_uniqueOpt`, `section41Market_nonNested_and_card_decr`,
  `section41Market_isStrict`.
* Section 4.1 Theorem (lines 987–1027): `paperKnapsackToEllis_singleton_counterexample`,
  `knapsackToEllis`, `knapsackToEllis_mem_iff`, `knapsackToEllis_mem_strict_iff`,
  `computableInPolyTime_knapsackToEllis`, `ellisDecisionLanguage_isNPComplete`,
  `ellisStrictDecisionLanguage_isNPComplete`, `inP_ellisDecisionLanguage_iff_eq`,
  `inP_ellisStrictDecisionLanguage_iff_eq`.

## Formalization Notes

In the Karp reduction proving NP-completeness (lines 1012–1023), the text sets
`\delta = 1 / (m U_{\max})`, `f_j = \delta`, `t_j = u_j / \delta`, and `V = U - 1`, claiming
`\sum_{j \in \mathcal{X}} u_j > v(\mathcal{X})` for every nonempty `\mathcal{X}` so that
`\sum_{j \in \mathcal{X}} u_j \ge U` iff `v(\mathcal{X}) \ge U - 1`. On any singleton
`\mathcal{X} = \{k\}`, the empty product makes `v(\{k\}) = f_k t_k = u_k = \sum_{j \in \mathcal{X}}
u_j`. Thus the valid positive knapsack no-instance `[(1, 1), (2, 1)]`, `U = 3`, `W = 1` maps to a
yes-instance of Ellis's problem via `\{1\}` (`v(\{1\}) = 2 \ge 3 - 1`)
(`paperKnapsackToEllis_singleton_counterexample`). Taking `\delta = 1 / (2 m U_{\max})` and
`V = U - 1/2` gives `\sum u_j - 1/2 \le v(\mathcal{X}) \le \sum u_j` for all `\mathcal{X}`,
yielding a sound polynomial-time reduction (`knapsackToEllis`).
-/

@[expose] public section

namespace Papers.arxiv_2205_01869

open Computability
open scoped unitInterval

/-! ### 1. Non-Nestedness and Non-Monotone Optimal Cardinality (Section 4.1, Lines 962–964) -/

section NonNestedExample

/-- Utilities `t = (1, 1, 219)` for the 3-school Section 4.1 market. -/
def section41MarketUtil : Fin 3 → ℝ := ![1, 1, 219]
/-- Definitional formula for `section41MarketUtil`. -/
theorem section41MarketUtil_def : section41MarketUtil = ![1, 1, 219] := rfl
/-- Admission probabilities `f = (1/2, 1/2, 1/2)` for the 3-school Section 4.1 market. -/
noncomputable def section41MarketProb : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
/-- Definitional formula for `section41MarketProb`. -/
theorem section41MarketProb_def : section41MarketProb = ![1 / 2, 1 / 2, 1 / 2] := rfl
/-- Application costs `g = (1, 1, 3)` for the 3-school Section 4.1 market. -/
def section41MarketCost : Fin 3 → ℝ := ![1, 1, 3]
/-- Definitional formula for `section41MarketCost`. -/
theorem section41MarketCost_def : section41MarketCost = ![1, 1, 3] := rfl

private lemma section41_val_01 :
    portfolioVal 0 section41MarketUtil section41MarketProb {0, 1} = 3 / 4 := by
  rw [show ({0, 1} : Finset (Fin 3)) = insert 1 {0} from by decide,
    portfolioVal_insert_of_le 0 _ _ (by decide) (fun j hj ↦ by
      simp only [Finset.mem_singleton] at hj; subst hj; norm_num [section41MarketUtil]),
    portfolioVal_singleton]
  norm_num [section41MarketUtil, section41MarketProb]

private lemma section41_val_2 :
    portfolioVal 0 section41MarketUtil section41MarketProb {2} = 219 / 2 := by
  rw [portfolioVal_singleton]; norm_num [section41MarketUtil, section41MarketProb]

/-- At `H = 2`, `{0, 1}` is the unique optimal portfolio for `section41Market*`. -/
theorem section41Market_budgetTwo_uniqueOpt (X : Finset (Fin 3)) :
    IsOptimalPortfolio 0 section41MarketUtil section41MarketProb section41MarketCost 2 X ↔
      X = {0, 1} := by
  have hfeas01 : IsFeasiblePortfolio section41MarketCost 2 {0, 1} := by
    rw [isFeasiblePortfolio_iff, Finset.sum_pair (by decide)]
    norm_num [section41MarketCost]
  have hval_lt : ∀ Y : Finset (Fin 3), IsFeasiblePortfolio section41MarketCost 2 Y →
      Y ≠ {0, 1} → portfolioVal 0 section41MarketUtil section41MarketProb Y < 3 / 4 := by
    intro Y hY hne
    have h2n : (2 : Fin 3) ∉ Y := fun h2 ↦ by
      have hle := Finset.single_le_sum (f := section41MarketCost) (fun j _ ↦ by
        fin_cases j <;> norm_num [section41MarketCost]) h2
      rw [isFeasiblePortfolio_iff] at hY; norm_num [section41MarketCost] at hle hY; linarith
    have hcases : Y = ∅ ∨ Y = {0} ∨ Y = {1} := by
      by_cases h0 : (0 : Fin 3) ∈ Y <;> by_cases h1 : (1 : Fin 3) ∈ Y
      · exact absurd (by ext i; fin_cases i <;> simp_all) hne
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp_all))
      · exact Or.inr (Or.inr (by ext i; fin_cases i <;> simp_all))
      · exact Or.inl (by ext i; fin_cases i <;> simp_all)
    rcases hcases with rfl | rfl | rfl <;>
      simp [portfolioVal_singleton, section41MarketUtil, section41MarketProb] <;> norm_num
  rw [isOptimalPortfolio_iff]; constructor
  · rintro ⟨hX, hmax⟩
    by_contra hne
    have := (hval_lt X hX hne).trans_le (section41_val_01 ▸ hmax {0, 1} hfeas01)
    linarith
  · rintro rfl; refine ⟨hfeas01, fun Y hY ↦ ?_⟩
    by_cases hne : Y = {0, 1}
    · subst hne; rfl
    · exact (hval_lt Y hY hne).le.trans_eq section41_val_01.symm

/-- At `H = 3`, `{2}` is the unique optimal portfolio for `section41Market*`. -/
theorem section41Market_budgetThree_uniqueOpt (X : Finset (Fin 3)) :
    IsOptimalPortfolio 0 section41MarketUtil section41MarketProb section41MarketCost 3 X ↔
      X = {2} := by
  have hfeas2 : IsFeasiblePortfolio section41MarketCost 3 {2} := by
    rw [isFeasiblePortfolio_iff, Finset.sum_singleton]; norm_num [section41MarketCost]
  have hf : ∀ j, 0 ≤ section41MarketProb j ∧ section41MarketProb j ≤ 1 := fun j ↦ by
    fin_cases j <;> norm_num [section41MarketProb]
  have ht : ∀ j, 0 ≤ section41MarketUtil j := fun j ↦ by
    fin_cases j <;> norm_num [section41MarketUtil]
  have hval_lt : ∀ Y : Finset (Fin 3), IsFeasiblePortfolio section41MarketCost 3 Y →
      Y ≠ {2} → portfolioVal 0 section41MarketUtil section41MarketProb Y < 219 / 2 := by
    intro Y hY hne
    by_cases h2 : (2 : Fin 3) ∈ Y
    · have hnot (i : Fin 3) (hi : i = 0 ∨ i = 1) (hiY : i ∈ Y) : False := by
        have hsum := Finset.add_le_sum (f := section41MarketCost) (fun j _ ↦ by
          fin_cases j <;> norm_num [section41MarketCost]) hiY h2
          (by rcases hi with rfl | rfl <;> decide)
        rw [isFeasiblePortfolio_iff] at hY
        rcases hi with rfl | rfl <;> norm_num [section41MarketCost] at hsum hY <;> linarith
      have h0n := hnot 0 (Or.inl rfl); have h1n := hnot 1 (Or.inr rfl)
      exact absurd (by ext i; fin_cases i <;> simp_all) hne
    · have hsub : Y ⊆ {0, 1} := fun i hi ↦ by fin_cases i <;> simp_all
      exact (portfolioVal_monotone hf ht hsub).trans_lt (by rw [section41_val_01]; norm_num)
  rw [isOptimalPortfolio_iff]; constructor
  · rintro ⟨hX, hmax⟩
    by_contra hne
    have := (hval_lt X hX hne).trans_le (section41_val_2 ▸ hmax {2} hfeas2)
    linarith
  · rintro rfl; refine ⟨hfeas2, fun Y hY ↦ ?_⟩
    by_cases hne : Y = {2}
    · subst hne; rfl
    · exact (hval_lt Y hY hne).le.trans_eq section41_val_2.symm

/-- Increasing the budget from `H = 2` to `H = 3` in the Section 4.1 market breaks nestedness and
strictly reduces optimal portfolio cardinality from `2` to `1`. -/
theorem section41Market_nonNested_and_card_decr {X₂ X₃ : Finset (Fin 3)}
    (h₂ : IsOptimalPortfolio 0 section41MarketUtil section41MarketProb section41MarketCost 2 X₂)
    (h₃ : IsOptimalPortfolio 0 section41MarketUtil section41MarketProb section41MarketCost 3 X₃) :
    ¬ (X₂ ⊆ X₃) ∧ X₃.card < X₂.card := by
  obtain rfl := (section41Market_budgetTwo_uniqueOpt X₂).mp h₂
  obtain rfl := (section41Market_budgetThree_uniqueOpt X₃).mp h₃
  decide

/-- The Section 4.1 non-nestedness market at `H = 3` (with target `V = 1`) forms a strict
Ellis market instance (`IsStrictEllisMarket`). -/
theorem section41Market_isStrict :
    IsStrictEllisMarket
      { schools := [(1, 1 / 2, 1), (1, 1 / 2, 1), (219, 1 / 2, 3)],
        budget := 3, targetVal := 1 } := by
  rw [isStrictEllisMarket_iff]
  refine ⟨by norm_num, by norm_num, fun s hs ↦ ?_, by norm_num, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> norm_num

end NonNestedExample

/-! ### 2. Counterexample to the Paper's Reduction (`\delta = 1 / (m Umax)`, `V = U - 1`) -/

section PaperErratum

/-- Direct formalization of the Section 4.1 reduction formula in `paper.tex` (lines 1006–1025)
using `\delta = 1 / (m * Umax)`, `f_j = \delta`, `t_j = u_j / \delta`, `H = W`, and `V = U - 1`. -/
def paperKnapsackToEllis (K : KnapsackInstance) : EllisDecisionInstance :=
  let m := K.items.length
  let umax := (K.items.map Prod.fst).sum
  let delta : ℚ := 1 / ((m : ℚ) * (umax : ℚ))
  { schools := K.items.map fun p ↦ ((p.1 : ℚ) / delta, delta, (p.2 : ℚ))
    budget := (K.capacity : ℚ)
    targetVal := (K.targetUtility : ℚ) - 1 }

/-- Definitional formula for `paperKnapsackToEllis`. -/
theorem paperKnapsackToEllis_def (K : KnapsackInstance) :
    paperKnapsackToEllis K =
      let m := K.items.length
      let umax := (K.items.map Prod.fst).sum
      let delta : ℚ := 1 / ((m : ℚ) * (umax : ℚ))
      { schools := K.items.map fun p ↦ ((p.1 : ℚ) / delta, delta, (p.2 : ℚ))
        budget := (K.capacity : ℚ)
        targetVal := (K.targetUtility : ℚ) - 1 } := rfl

/-- Counterexample showing that `paperKnapsackToEllis` maps the valid positive-utility,
capacity-bounded knapsack no-instance `[(1, 1), (2, 1)]` (`U = 3`, `W = 1`) — already sorted in
nondecreasing utility order with `0 < w_j ≤ W < ∑ w_j` and `1 ≤ U` — to a strict yes-instance of
`ellisStrictDecisionLanguage` because the singleton portfolio `{1}` achieves valuation `2 ≥ 3 - 1`.
-/
theorem paperKnapsackToEllis_singleton_counterexample :
    let K₀ : KnapsackInstance := { items := [(1, 1), (2, 1)], targetUtility := 3, capacity := 1 }
    (∀ p ∈ K₀.items, 1 ≤ p.1 ∧ 0 < p.2 ∧ p.2 ≤ K₀.capacity) ∧
      (K₀.items.map Prod.fst).Pairwise (· ≤ ·) ∧
      1 ≤ K₀.targetUtility ∧ K₀.capacity < (K₀.items.map Prod.snd).sum ∧
      K₀ ∉ posKnapsackLanguage ∧
      IsStrictEllisMarket (paperKnapsackToEllis K₀) ∧
      paperKnapsackToEllis K₀ ∈ ellisStrictDecisionLanguage := by
  intro K₀
  have hpos : ∀ p ∈ K₀.items, 1 ≤ p.1 ∧ 0 < p.2 ∧ p.2 ≤ K₀.capacity := fun p hp ↦ by
    simp only [K₀, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  have hsort : (K₀.items.map Prod.fst).Pairwise (· ≤ ·) := by decide
  have hno : K₀ ∉ posKnapsackLanguage := by
    intro hmem
    obtain ⟨S, hU, hW⟩ := (mem_knapsackLanguage_iff_finset K₀).mp hmem.2
    have hcard : S.card ≤ 1 := by
      have h1 : S.card = ∑ j ∈ S, (K₀.items[j]).2 := by
        rw [Finset.card_eq_sum_ones]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        fin_cases j <;> rfl
      have hW1 : (∑ j ∈ S, (K₀.items[j]).2) ≤ 1 := hW
      omega
    have hcases : S = ∅ ∨ S = {0} ∨ S = {1} := by
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · have hsub : ({0, 1} : Finset (Fin 2)) ⊆ S := fun i hi ↦ by fin_cases i <;> simp_all
        have := Finset.card_le_card hsub; simp at this; omega
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp_all))
      · exact Or.inr (Or.inr (by ext i; fin_cases i <;> simp_all))
      · exact Or.inl (by ext i; fin_cases i <;> simp_all)
    rcases hcases with rfl | rfl | rfl <;> simp [K₀] at hU
  have heq : paperKnapsackToEllis K₀ =
      { schools := [(6, 1 / 6, 1), (12, 1 / 6, 1)], budget := 1, targetVal := 2 } := by
    rw [paperKnapsackToEllis_def]; norm_num [K₀]
  have hstrict : IsStrictEllisMarket (paperKnapsackToEllis K₀) := by
    rw [heq, isStrictEllisMarket_iff]
    refine ⟨by norm_num, by norm_num, fun s hs ↦ ?_, by norm_num, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> norm_num
  have hmem : paperKnapsackToEllis K₀ ∈ ellisDecisionLanguage := by
    rw [mem_ellisDecisionLanguage_iff]
    refine ⟨by exact_mod_cast hstrict.1.le, fun s hs ↦ ?_, {⟨1, by simp [heq]⟩}, ?_, ?_⟩
    · have hst := hstrict.2.2.1 s hs; exact ⟨hst.1.le, hst.2.1.le, hst.2.2.1, hst.2.2.2.1.le⟩
    · rw [isFeasiblePortfolio_iff, Finset.sum_singleton, EllisDecisionInstance.costVec_def]
      simp [heq]
    · rw [portfolioVal_singleton, EllisDecisionInstance.utilVec_def,
        EllisDecisionInstance.probVec_def]
      norm_num [heq]
  exact ⟨hpos, hsort, by decide, by decide, hno, hstrict, hstrict, hmem⟩

end PaperErratum

/-! ### 4. Repaired Karp Reduction and Unconditional NP-Completeness -/

section RepairedReduction

/-- Standing positive-utility, capacity-bounded condition for 0-1 Binary Knapsack instances. -/
def posKnapsackCond (K : KnapsackInstance) : Prop :=
  ∀ p ∈ K.items, 1 ≤ p.1 ∧ p.2 ≤ K.capacity

/-- Definitional formula for `posKnapsackCond`. -/
theorem posKnapsackCond_def (K : KnapsackInstance) :
    posKnapsackCond K = ∀ p ∈ K.items, 1 ≤ p.1 ∧ p.2 ≤ K.capacity := rfl

/-- Definitional equivalence for `posKnapsackCond`. -/
@[simp, grind =] theorem posKnapsackCond_iff (K : KnapsackInstance) :
    posKnapsackCond K ↔ ∀ p ∈ K.items, 1 ≤ p.1 ∧ p.2 ≤ K.capacity := Iff.rfl

/-- Decidability of `posKnapsackCond`. -/
scoped instance instDecidablePosKnapsackCond (K : KnapsackInstance) :
    Decidable (posKnapsackCond K) :=
  inferInstanceAs (Decidable (∀ p ∈ K.items, 1 ≤ p.1 ∧ p.2 ≤ K.capacity))

private def nontrivialKnapsackEllis (K : KnapsackInstance) : EllisDecisionInstance :=
  let m := K.items.length
  let umax := (K.items.map Prod.fst).sum
  let bigM := 2 * m * umax
  { schools := (rankSortItems K.items).map fun p ↦
      ((bigM : ℚ) * (p.1 : ℚ), (1 : ℚ) / (bigM : ℚ),
        ((m + 1 : ℕ) : ℚ) * (p.2 : ℚ) + 1)
    budget := ((m + 1 : ℕ) : ℚ) * (K.capacity : ℚ) + (m : ℚ)
    targetVal := ((2 * K.targetUtility - 1 : ℕ) : ℚ) / 2 }

/-- Repaired polynomial-time many-one reduction from `posKnapsackLanguage` into strict instances
(`ellisStrictDecisionLanguage`), sorting items deterministically via `rankSortItems`, using
`g_j' = (m + 1) w_j + 1`, `H' = (m + 1) W + m`, `M = 2 m Umax`, `f_j' = 1 / M`, `t_j' = M u_j`,
and `V' = U - 1/2` on nontrivial instances. -/
def knapsackToEllis (K : KnapsackInstance) : EllisDecisionInstance :=
  let umax := (K.items.map Prod.fst).sum
  let wsum := (K.items.map Prod.snd).sum
  if ¬ posKnapsackCond K then strictNoEllis
  else if K.targetUtility = 0 then strictYesEllis
  else if wsum ≤ K.capacity then
    if K.targetUtility ≤ umax then strictYesEllis else strictNoEllis
  else
    let m := K.items.length
    let bigM := 2 * m * umax
    { schools := (rankSortItems K.items).map fun p ↦
        ((bigM : ℚ) * (p.1 : ℚ), (1 : ℚ) / (bigM : ℚ),
          ((m + 1 : ℕ) : ℚ) * (p.2 : ℚ) + 1)
      budget := ((m + 1 : ℕ) : ℚ) * (K.capacity : ℚ) + (m : ℚ)
      targetVal := ((2 * K.targetUtility - 1 : ℕ) : ℚ) / 2 }

/-- Definitional formula for `knapsackToEllis`. -/
theorem knapsackToEllis_def (K : KnapsackInstance) :
    knapsackToEllis K =
      let umax := (K.items.map Prod.fst).sum
      let wsum := (K.items.map Prod.snd).sum
      if ¬ posKnapsackCond K then strictNoEllis
      else if K.targetUtility = 0 then strictYesEllis
      else if wsum ≤ K.capacity then
        if K.targetUtility ≤ umax then strictYesEllis else strictNoEllis
      else
        let m := K.items.length
        let bigM := 2 * m * umax
        { schools := (rankSortItems K.items).map fun p ↦
            ((bigM : ℚ) * (p.1 : ℚ), (1 : ℚ) / (bigM : ℚ),
              ((m + 1 : ℕ) : ℚ) * (p.2 : ℚ) + 1)
          budget := ((m + 1 : ℕ) : ℚ) * (K.capacity : ℚ) + (m : ℚ)
          targetVal := ((2 * K.targetUtility - 1 : ℕ) : ℚ) / 2 } := rfl

private lemma list_sum_le_of_pos_all {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha := h a (by simp)
    have has := ih (fun x hx ↦ h x (by simp [hx]))
    omega

/-- Every image `knapsackToEllis K` satisfies `IsStrictEllisMarket`. -/
theorem knapsackToEllis_isStrictEllisMarket (K : KnapsackInstance) :
    IsStrictEllisMarket (knapsackToEllis K) := by
  classical
  rw [knapsackToEllis_def]
  dsimp only
  by_cases hpos : posKnapsackCond K
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hpos h]
    rw [posKnapsackCond_def] at hpos
    by_cases hU0 : K.targetUtility = 0
    · simp only [hU0, ↓reduceIte]; exact strictYesEllis_mem.1
    · simp only [hU0, ↓reduceIte]
      by_cases hW : (K.items.map Prod.snd).sum ≤ K.capacity
      · simp only [hW, ↓reduceIte]
        by_cases hUle : K.targetUtility ≤ (K.items.map Prod.fst).sum
        · simp only [hUle, ↓reduceIte]; exact strictYesEllis_mem.1
        · simp only [hUle, ↓reduceIte]; exact strictNoEllis_isStrict
      · simp only [hW, ↓reduceIte]
        push Not at hU0 hW
        have hm1 : 1 ≤ K.items.length := by
          cases h : K.items with
          | nil => simp [h] at hW
          | cons _ _ => simp
        have humax : K.items.length ≤ (K.items.map Prod.fst).sum := by
          have h1 := list_sum_le_of_pos_all (l := K.items.map Prod.fst) fun u hu ↦ by
            rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
            exact (hpos p hp).1
          simpa using h1
        have hM2 : 2 ≤ 2 * K.items.length * (K.items.map Prod.fst).sum := by nlinarith
        have hM_pos : (0 : ℚ) < ((2 * K.items.length * (K.items.map Prod.fst).sum : ℕ) : ℚ) := by
          exact_mod_cast (by omega : 0 < 2 * K.items.length * (K.items.map Prod.fst).sum)
        change IsStrictEllisMarket (nontrivialKnapsackEllis K)
        dsimp only [nontrivialKnapsackEllis]
        rw [isStrictEllisMarket_iff]
        refine ⟨?_, ?_, fun s hs ↦ ?_, ?_, ?_⟩
        · positivity
        · have h2U : (0 : ℚ) < ((2 * K.targetUtility - 1 : ℕ) : ℚ) := by
            exact_mod_cast (by omega : 0 < 2 * K.targetUtility - 1)
          positivity
        · rcases List.mem_map.mp hs with ⟨p, hp, rfl⟩
          have hpI : p ∈ K.items := (rankSortItems_perm K.items).mem_iff.mp hp
          have hp1 : (1 : ℚ) ≤ (p.1 : ℚ) := by exact_mod_cast (hpos p hpI).1
          have hpW : (p.2 : ℚ) ≤ (K.capacity : ℚ) := by exact_mod_cast (hpos p hpI).2
          have hM_ge1 : (1 : ℚ) ≤ ((2 * K.items.length * (K.items.map Prod.fst).sum : ℕ) : ℚ) := by
            exact_mod_cast (by omega : 1 ≤ 2 * K.items.length * (K.items.map Prod.fst).sum)
          refine ⟨mul_pos hM_pos (by linarith), div_pos one_pos hM_pos,
            div_le_one_of_le₀ hM_ge1 hM_pos.le, by positivity, ?_⟩
          have hm_ge1 : (1 : ℚ) ≤ (K.items.length : ℚ) := by exact_mod_cast hm1
          dsimp only
          have hmul : ((K.items.length + 1 : ℕ) : ℚ) * (p.2 : ℚ) + 1 ≤
              ((K.items.length + 1 : ℕ) : ℚ) * (K.capacity : ℚ) + (K.items.length : ℚ) := by
            nlinarith
          exact hmul
        · have hperm_sum : ((rankSortItems K.items).map fun p ↦
              ((K.items.length + 1 : ℕ) : ℚ) * (p.2 : ℚ) + 1).sum =
              (K.items.map fun p ↦ ((K.items.length + 1 : ℕ) : ℚ) * (p.2 : ℚ) + 1).sum :=
            ((rankSortItems_perm K.items).map _).sum_eq
          have hsum_eq : (K.items.map fun p ↦ ((K.items.length + 1 : ℕ) : ℚ) * (p.2 : ℚ) + 1).sum =
              ((K.items.length + 1 : ℕ) : ℚ) * ((K.items.map Prod.snd).sum : ℚ) +
                (K.items.length : ℚ) := by
            let c : ℚ := ((K.items.length + 1 : ℕ) : ℚ)
            suffices hgen : ∀ l : List (ℕ × ℕ),
                (l.map fun p ↦ c * (p.2 : ℚ) + 1).sum =
                  c * ((l.map Prod.snd).sum : ℚ) + (l.length : ℚ)
                from hgen K.items
            intro l
            induction l with
            | nil => simp
            | cons q qs ihq =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
              linarith
          dsimp only
          rw [List.map_map]
          change _ < ((rankSortItems K.items).map fun p ↦
              ((K.items.length + 1 : ℕ) : ℚ) * (p.2 : ℚ) + 1).sum
          rw [hperm_sum, hsum_eq]
          have hW_q : (K.capacity : ℚ) < ((K.items.map Prod.snd).sum : ℚ) := by exact_mod_cast hW
          have hm1_q : (0 : ℚ) < ((K.items.length + 1 : ℕ) : ℚ) := by positivity
          nlinarith
        · dsimp only
          rw [List.map_map]
          have hpair := rankSortItems_pairwise K.items
          rw [List.pairwise_iff_getElem] at hpair ⊢
          intro a b ha hb hab
          simp only [List.length_map, length_rankSortItems] at ha hb
          simp only [List.getElem_map, Function.comp_apply]
          have hle := hpair a b (by simp [ha]) (by simp [hb]) hab
          simp only [List.getElem_map] at hle
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hM_pos.le
  · simp only [hpos, not_false_eq_true, ↓reduceIte]
    exact strictNoEllis_isStrict

private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_one_sub_pow hx0 hx1 n
    have hpow_nn : 0 ≤ (1 - x) ^ n := pow_nonneg (by linarith) n
    calc 1 - ((n + 1 : ℕ) : ℝ) * x
        ≤ (1 - (n : ℝ) * x) * (1 - x) := by
          push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]
      _ ≤ (1 - x) ^ n * (1 - x) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 - x) ^ (n + 1) := by rw [pow_succ]

private lemma sum_perm_fin_equiv {α : Type*} {l₁ l₂ : List α} (hperm : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length,
      ∀ j : Fin l₁.length, l₁[j.1]'j.2 = l₂[(e j).1]'(e j).2 := by
  induction hperm with
  | nil => exact ⟨Equiv.refl _, fun j ↦ Fin.elim0 j⟩
  | cons x h ih =>
    rename_i l₁' l₂'
    obtain ⟨e', he'⟩ := ih
    refine ⟨{ toFun := fun j ↦ j.cases 0 fun j' ↦ (e' j').succ
              invFun := fun j ↦ j.cases 0 fun j' ↦ (e'.symm j').succ
              left_inv := fun j ↦ Fin.cases rfl (fun j' ↦ by simp) j
              right_inv := fun j ↦ Fin.cases rfl (fun j' ↦ by simp) j }, fun j ↦ ?_⟩
    exact Fin.cases rfl (fun j' ↦ by simpa using he' j') j
  | swap x y l =>
    refine ⟨Equiv.swap 0 1, fun j ↦ ?_⟩
    rcases j with ⟨_ | _ | k, hk⟩
    · rfl
    · rfl
    · have hne0 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ 0 := by simp [Fin.ext_iff]
      have hne1 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ 1 := by simp [Fin.ext_iff]
      have hsw : Equiv.swap (0 : Fin (l.length + 2)) 1 ⟨k + 2, hk⟩ = ⟨k + 2, hk⟩ :=
        Equiv.swap_apply_of_ne_of_ne hne0 hne1
      change (y :: x :: l)[k + 2]'hk =
        (x :: y :: l)[(Equiv.swap (0 : Fin (l.length + 2)) 1 ⟨k + 2, hk⟩).1]'_
      rw [hsw]; rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun j ↦ (he₁ j).trans (he₂ (e₁ j))⟩

private lemma sum_fin_map_eq {α : Type*} (l : List α) (f : α → ℕ) :
    (∑ j : Fin l.length, f l[j]) = (l.map f).sum := by
  rw [← List.sum_ofFn]; congr 1
  exact List.ext_getElem (by simp) fun j _ _ ↦ by simp

/-- Soundness and completeness of `knapsackToEllis` with respect to `ellisDecisionLanguage`. -/
theorem knapsackToEllis_mem_iff (K : KnapsackInstance) :
    knapsackToEllis K ∈ ellisDecisionLanguage ↔ K ∈ posKnapsackLanguage := by
  classical
  rw [knapsackToEllis_def, mem_posKnapsackLanguage_iff, mem_knapsackLanguage_iff_finset]
  dsimp only
  by_cases hpos : posKnapsackCond K
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hpos h]
    rw [posKnapsackCond_def] at hpos
    by_cases hU0 : K.targetUtility = 0
    · simp only [hU0, ↓reduceIte]
      exact ⟨fun _ ↦ ⟨hpos, ∅, by simp, by simp⟩, fun _ ↦ strictYesEllis_mem.2⟩
    · simp only [hU0, ↓reduceIte]
      by_cases hW : (K.items.map Prod.snd).sum ≤ K.capacity
      · simp only [hW, ↓reduceIte]
        by_cases hUle : K.targetUtility ≤ (K.items.map Prod.fst).sum
        · simp only [hUle, ↓reduceIte]
          exact ⟨fun _ ↦ ⟨hpos, Finset.univ, by rwa [sum_fin_map_eq], by rwa [sum_fin_map_eq]⟩,
            fun _ ↦ strictYesEllis_mem.2⟩
        · simp only [hUle, ↓reduceIte]
          refine ⟨fun h ↦ absurd h strictNoEllis_not_mem, fun ⟨_, S, hU, _⟩ ↦ ?_⟩
          have hle : (∑ j ∈ S, (K.items[j]).1) ≤ (K.items.map Prod.fst).sum :=
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_eq
              (sum_fin_map_eq K.items Prod.fst)
          exact absurd (hU.trans hle) hUle
      · simp only [hW, ↓reduceIte]
        push Not at hU0 hW
        let m := K.items.length
        let umax := (K.items.map Prod.fst).sum
        let bigM := 2 * m * umax
        let E : EllisDecisionInstance := nontrivialKnapsackEllis K
        change E ∈ ellisDecisionLanguage ↔ _
        have hm1 : 1 ≤ m := by
          cases h : K.items with | nil => simp [h] at hW | cons _ _ => simp [m, h]
        have humax : m ≤ umax := by
          simpa [m, umax] using list_sum_le_of_pos_all (l := K.items.map Prod.fst) fun u hu ↦ by
            rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact (hpos p hp).1
        have hM2 : 2 ≤ bigM := by change 2 ≤ 2 * m * umax; nlinarith
        have hM_pos : (0 : ℝ) < (bigM : ℝ) := by exact_mod_cast (by omega : 0 < bigM)
        have hM1 : (1 : ℝ) ≤ (bigM : ℝ) := by exact_mod_cast (by omega : 1 ≤ bigM)
        have hstrict := knapsackToEllis_isStrictEllisMarket K
        rw [knapsackToEllis_def] at hstrict
        dsimp only at hstrict
        have hpos_cond : posKnapsackCond K := (posKnapsackCond_def K).mpr hpos
        rw [ite_eq_right_iff.mpr fun h ↦ absurd hpos_cond h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hU0,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hW)] at hstrict
        change IsStrictEllisMarket E at hstrict
        obtain ⟨e, he⟩ := sum_perm_fin_equiv (rankSortItems_perm K.items)
        have hE_len : E.schools.length = (rankSortItems K.items).length := by
          simp [E, nontrivialKnapsackEllis]
        let castIdx : Fin E.schools.length ≃ Fin (rankSortItems K.items).length :=
          (Fin.castOrderIso hE_len).toEquiv
        let φ : Fin E.schools.length ≃ Fin K.items.length := castIdx.trans e
        have hφ : ∀ j : Fin E.schools.length,
            (rankSortItems K.items)[(castIdx j).1]'(castIdx j).2 = K.items[(φ j).1]'(φ j).2 :=
          fun j ↦ he (castIdx j)
        have hschool_eq : ∀ j : Fin E.schools.length,
            E.schools[j.1]'j.2 =
              ((bigM : ℚ) * ((K.items[(φ j).1]'(φ j).2).1 : ℚ), (1 : ℚ) / (bigM : ℚ),
                ((m + 1 : ℕ) : ℚ) * ((K.items[(φ j).1]'(φ j).2).2 : ℚ) + 1) := fun j ↦ by
          have hj_s : j.1 < (rankSortItems K.items).length := hE_len ▸ j.2
          have hj' : j.1 < ((rankSortItems K.items).map fun p ↦
              ((bigM : ℚ) * (p.1 : ℚ), (1 : ℚ) / (bigM : ℚ),
                ((m + 1 : ℕ) : ℚ) * (p.2 : ℚ) + 1)).length := by
            simpa [List.length_map] using hj_s
          change ((rankSortItems K.items).map fun p ↦
            ((bigM : ℚ) * (p.1 : ℚ), (1 : ℚ) / (bigM : ℚ),
              ((m + 1 : ℕ) : ℚ) * (p.2 : ℚ) + 1))[j.1]'hj' = _
          rw [List.getElem_map]
          have h_cast : (rankSortItems K.items)[j.1]'hj_s =
              (rankSortItems K.items)[(castIdx j).1]'(castIdx j).2 := rfl
          rw [h_cast, hφ j]
        have hfeas_iff : ∀ S : Finset (Fin E.schools.length),
            IsFeasiblePortfolio E.costVec (E.budget : ℝ) S ↔
              (∑ j ∈ S.image φ, (K.items[j]).2) ≤ K.capacity := fun S ↦ by
          rw [isFeasiblePortfolio_iff]
          have hsum_cost : (∑ j ∈ S, E.costVec j) =
              (((m + 1 : ℕ) : ℝ) * ((∑ j ∈ S.image φ, (K.items[j]).2 : ℕ) : ℝ) +
                (S.card : ℝ)) := by
            rw [Finset.sum_image (f := fun j : Fin K.items.length ↦ (K.items[j]).2)
                  (fun a _ b _ h ↦ φ.injective h),
              Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [EllisDecisionInstance.costVec_def]
            change ((E.schools[j.1]'j.2).2.2 : ℝ) = _
            rw [hschool_eq j]; push_cast; rfl
          have hB_r : (E.budget : ℝ) = ((m + 1 : ℕ) : ℝ) * (K.capacity : ℝ) + (m : ℝ) := by
            dsimp only [E, nontrivialKnapsackEllis]; push_cast; rfl
          rw [hsum_cost, hB_r]
          have hcard_le : S.card ≤ m :=
            (Finset.card_le_univ S).trans_eq ((Fintype.card_fin _).trans (by
              simp [E, nontrivialKnapsackEllis, m]))
          constructor
          · intro h
            by_contra hgt
            push Not at hgt
            have h1_r : (K.capacity : ℝ) + 1 ≤
                ((∑ j ∈ S.image φ, (K.items[j]).2 : ℕ) : ℝ) := by
              exact_mod_cast (hgt : K.capacity + 1 ≤ ∑ j ∈ S.image φ, (K.items[j]).2)
            have hm1_r : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            have hsc_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
            have hm_le_r : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
            nlinarith
          · intro h
            have h_r : ((∑ j ∈ S.image φ, (K.items[j]).2 : ℕ) : ℝ) ≤ (K.capacity : ℝ) := by
              exact_mod_cast h
            have hcard_r : (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard_le
            have hm1_r : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
            nlinarith
        have hmono : Monotone E.utilVec := fun a b hab ↦ by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · rw [EllisDecisionInstance.utilVec_def, EllisDecisionInstance.utilVec_def, Rat.cast_le]
            have hpair := hstrict.2.2.2.2
            rw [List.pairwise_iff_getElem] at hpair
            have hle := hpair a.1 b.1 (by rw [List.length_map]; exact a.2)
              (by rw [List.length_map]; exact b.2) hlt
            simpa using hle
        have hval_bounds : ∀ S : Finset (Fin E.schools.length),
            ((∑ j ∈ S.image φ, (K.items[j]).1 : ℕ) : ℝ) - 1 / 2 ≤
              portfolioVal 0 E.utilVec E.probVec S ∧
            portfolioVal 0 E.utilVec E.probVec S ≤
              ((∑ j ∈ S.image φ, (K.items[j]).1 : ℕ) : ℝ) := fun S ↦ by
          rw [portfolioVal_eq_portfolioValClosed 0 hmono, portfolioValClosed_eq_add_sum,
            zero_mul, zero_add]
          have hterm_eq : ∀ j ∈ S, E.probVec j * E.utilVec j =
              ((K.items[(φ j).1]'(φ j).2).1 : ℝ) := by
            intro j _
            rw [EllisDecisionInstance.probVec_def, EllisDecisionInstance.utilVec_def]
            change ((E.schools[j.1]'j.2).2.1 : ℝ) * ((E.schools[j.1]'j.2).1 : ℝ) = _
            rw [hschool_eq j]; push_cast
            have hM_ne : (bigM : ℝ) ≠ 0 := hM_pos.ne'
            field_simp [hM_ne]
          have hprob_eq : ∀ i : Fin E.schools.length, E.probVec i = 1 / (bigM : ℝ) := fun i ↦ by
            rw [EllisDecisionInstance.probVec_def]
            change ((E.schools[i.1]'i.2).2.1 : ℝ) = _
            rw [hschool_eq i]; push_cast; rfl
          have hsum_u : ∑ j ∈ S, E.probVec j * E.utilVec j =
              ((∑ j ∈ S.image φ, (K.items[j]).1 : ℕ) : ℝ) := by
            rw [Finset.sum_image (f := fun j : Fin K.items.length ↦ (K.items[j]).1)
                  (fun a _ b _ h ↦ φ.injective h),
              Nat.cast_sum]
            exact Finset.sum_congr rfl fun j hj ↦ hterm_eq j hj
          have hprod_bounds : ∀ j ∈ S,
              1 - 1 / (2 * (umax : ℝ)) ≤ ∏ i ∈ S with j < i, (1 - E.probVec i) ∧
              ∏ i ∈ S with j < i, (1 - E.probVec i) ≤ 1 := fun j _ ↦ by
            have hpeq : ∏ i ∈ S with j < i, (1 - E.probVec i) =
                (1 - 1 / (bigM : ℝ)) ^ (S.filter (j < ·)).card := by
              rw [Finset.prod_congr rfl fun i _ ↦ by rw [hprob_eq i], Finset.prod_const]
            rw [hpeq]
            have hcard_lt : (S.filter (j < ·)).card ≤ m :=
              (Finset.card_le_univ _).trans_eq ((Fintype.card_fin _).trans (by
                simp [E, nontrivialKnapsackEllis, m]))
            have hx0 : 0 ≤ 1 / (bigM : ℝ) := by positivity
            have hx1 : 1 / (bigM : ℝ) ≤ 1 := div_le_one_of_le₀ hM1 hM_pos.le
            have hpow_le : (1 - 1 / (bigM : ℝ)) ^ (S.filter (j < ·)).card ≤ 1 :=
              pow_le_one₀ (by linarith) (by linarith)
            have hpow_ge : 1 - 1 / (2 * (umax : ℝ)) ≤
                (1 - 1 / (bigM : ℝ)) ^ (S.filter (j < ·)).card := by
              have hb1 := one_sub_mul_le_one_sub_pow hx0 hx1 (S.filter (j < ·)).card
              have hm_ge : ((S.filter (j < ·)).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard_lt
              have hmul_le : ((S.filter (j < ·)).card : ℝ) * (1 / (bigM : ℝ)) ≤
                  (m : ℝ) * (1 / (bigM : ℝ)) := mul_le_mul_of_nonneg_right hm_ge hx0
              have hm_eq : (m : ℝ) * (1 / (bigM : ℝ)) = 1 / (2 * (umax : ℝ)) := by
                have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
                have hu_ne : (umax : ℝ) ≠ 0 := by exact_mod_cast (by omega : umax ≠ 0)
                change (m : ℝ) * (1 / ((2 * m * umax : ℕ) : ℝ)) = 1 / (2 * (umax : ℝ))
                push_cast; field_simp [hm_ne, hu_ne]
              linarith
            exact ⟨hpow_ge, hpow_le⟩
          constructor
          · have hle_u : ((∑ j ∈ S.image φ, (K.items[j]).1 : ℕ) : ℝ) ≤ (umax : ℝ) := by
              have h1 : (∑ j ∈ S.image φ, (K.items[j]).1) ≤
                  ∑ j : Fin K.items.length, (K.items[j]).1 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              exact_mod_cast h1.trans_eq (sum_fin_map_eq K.items Prod.fst)
            have hu_pos : (0 : ℝ) < (umax : ℝ) := by exact_mod_cast (by omega : 0 < umax)
            calc ((∑ j ∈ S.image φ, (K.items[j]).1 : ℕ) : ℝ) - 1 / 2
                ≤ ((∑ j ∈ S.image φ, (K.items[j]).1 : ℕ) : ℝ) *
                    (1 - 1 / (2 * (umax : ℝ))) := by
                  have : ((∑ j ∈ S.image φ, (K.items[j]).1 : ℕ) : ℝ) / (2 * (umax : ℝ)) ≤
                      1 / 2 := by
                    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
                  linarith [show ((∑ j ∈ S.image φ, (K.items[j]).1 : ℕ) : ℝ) *
                    (1 - 1 / (2 * (umax : ℝ))) =
                    ((∑ j ∈ S.image φ, (K.items[j]).1 : ℕ) : ℝ) -
                      ((∑ j ∈ S.image φ, (K.items[j]).1 : ℕ) : ℝ) / (2 * (umax : ℝ)) by ring]
              _ = ∑ j ∈ S, (E.probVec j * E.utilVec j) * (1 - 1 / (2 * (umax : ℝ))) := by
                  rw [← hsum_u, Finset.sum_mul]
              _ ≤ ∑ j ∈ S, E.probVec j * E.utilVec j *
                    ∏ i ∈ S with j < i, (1 - E.probVec i) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  have hnn : 0 ≤ E.probVec j * E.utilVec j := by rw [hterm_eq j hj]; positivity
                  exact mul_le_mul_of_nonneg_left (hprod_bounds j hj).1 hnn
          · calc ∑ j ∈ S, E.probVec j * E.utilVec j * ∏ i ∈ S with j < i, (1 - E.probVec i)
                ≤ ∑ j ∈ S, E.probVec j * E.utilVec j := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  have hnn : 0 ≤ E.probVec j * E.utilVec j := by rw [hterm_eq j hj]; positivity
                  exact mul_le_of_le_one_right hnn (hprod_bounds j hj).2
              _ = ((∑ j ∈ S.image φ, (K.items[j]).1 : ℕ) : ℝ) := hsum_u
        have hV_r : (E.targetVal : ℝ) = (K.targetUtility : ℝ) - 1 / 2 := by
          dsimp only [E, nontrivialKnapsackEllis]
          have h1 : ((2 * K.targetUtility - 1 : ℕ) : ℝ) = 2 * (K.targetUtility : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          push_cast; rw [h1]; ring
        rw [mem_ellisDecisionLanguage_iff]
        constructor
        · rintro ⟨_, _, S, hfeas, hval⟩
          refine ⟨hpos, S.image φ, ?_, (hfeas_iff S).mp hfeas⟩
          have hle := hval.trans (hval_bounds S).2
          rw [hV_r] at hle
          have hlt : (K.targetUtility : ℝ) - 1 <
              ((∑ j ∈ S.image φ, (K.items[j]).1 : ℕ) : ℝ) := by linarith
          have hnat : K.targetUtility - 1 < ∑ j ∈ S.image φ, (K.items[j]).1 :=
            (Nat.cast_lt (α := ℝ)).mp (by rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hlt)
          omega
        · rintro ⟨_, T, hU, hW_T⟩
          let S := T.image φ.symm
          have himg : S.image φ = T := by
            ext x; simp only [Finset.mem_image, S]; constructor
            · rintro ⟨y, ⟨t, ht, rfl⟩, rfl⟩; simpa using ht
            · intro hx; exact ⟨φ.symm x, ⟨x, hx, rfl⟩, φ.apply_symm_apply x⟩
          refine ⟨hstrict.1.le, fun s hs ↦ ?_, S, (hfeas_iff S).mpr (himg ▸ hW_T), ?_⟩
          · have hst := hstrict.2.2.1 s hs; exact ⟨hst.1.le, hst.2.1.le, hst.2.2.1, hst.2.2.2.1.le⟩
          · rw [hV_r]
            have hU_r : (K.targetUtility : ℝ) ≤
                ((∑ j ∈ S.image φ, (K.items[j]).1 : ℕ) : ℝ) := by
              rw [himg]; exact_mod_cast hU
            linarith [(hval_bounds S).1]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    rw [posKnapsackCond_def] at hpos
    exact ⟨fun h ↦ absurd h strictNoEllis_not_mem, fun h ↦ absurd h.1 hpos⟩

/-- Soundness and completeness of `knapsackToEllis` with respect to
`ellisStrictDecisionLanguage`. -/
theorem knapsackToEllis_mem_strict_iff (K : KnapsackInstance) :
    knapsackToEllis K ∈ ellisStrictDecisionLanguage ↔ K ∈ posKnapsackLanguage := by
  rw [mem_ellisStrictDecisionLanguage_iff, knapsackToEllis_mem_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨knapsackToEllis_isStrictEllisMarket K, h⟩⟩

section PolyTimeReduction

private lemma unaryToBinary_poly :
    ComputableInPolyTime unaryUnit encodeBinaryNat (id : ℕ → ℕ) := by
  let step : (ℕ × ℕ) × List Bool → List Bool := fun q ↦ encodeBinaryNat (natOfBits q.2 + 1)
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    have h1 : ComputableInPolyTime
        (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
        encodeBinaryNat (fun q ↦ natOfBits q.2) :=
      (computableInPolyTime_snd _ _).comp
        (computableInPolyTime_stripTrailingFalse.reencode fun L ↦
          (stripTrailingFalse_eq_encodeBinaryNat L).symm)
    have h2 : ComputableInPolyTime
        (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
        encodeBinaryNat (fun _ ↦ 1) := computableInPolyTime_const _ encodeBinaryNat 1
    exact ((h1.prodMk h2).comp computableInPolyTime_add_binary).comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hinv : ∀ n k, iterUnary step (fun _ ↦ []) n k = encodeBinaryNat k := fun n k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [iterUnary_succ, ih]; dsimp only [step]; rw [natOfBits_encodeBinaryNat]
  have hlen : ∀ k : ℕ, (encodeBinaryNat k).length ≤ k := fun k ↦
    encodeBinaryNat_len_le_of_lt (Nat.lt_two_pow_self)
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary
    (computableInPolyTime_const _ (id : List Bool → List Bool) []) hstep Polynomial.X
    fun n k hk ↦ by
      rw [hinv n k, Polynomial.eval_X, length_unaryUnit]; exact (hlen k).trans hk
  exact (hiter.comp (computableInPolyTime_stripTrailingFalse.reencode fun L ↦
    (stripTrailingFalse_eq_encodeBinaryNat L).symm)).of_eq fun n ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [hinv n n, natOfBits_encodeBinaryNat]

private lemma ratFlat_natCast (n : ℕ) : ratFlat (n : ℚ) = [0, n, 1] := by
  have hn : (n : ℚ).num = (n : ℤ) := rfl
  have hd : (n : ℚ).den = 1 := rfl
  rw [ratFlat_def, hn, hd]
  simp [Int.not_lt.mpr (Int.natCast_nonneg n)]

private lemma ratFlat_coprime {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ratFlat ((a : ℚ) / (b : ℚ)) = [0, a, b] := by
  let q : ℚ := { num := a, den := b, den_nz := hb.ne', reduced := by simpa using hcop }
  have hq : (a : ℚ) / (b : ℚ) = q := by rw [← Rat.num_div_den q]; rfl
  rw [hq, ratFlat_def]; simp [q]

private lemma ellisFlatList_nontrivial_getD (K : KnapsackInstance)
    (hU : 1 ≤ K.targetUtility) (hW : K.capacity < (K.items.map Prod.snd).sum)
    (hpos : ∀ p ∈ K.items, 1 ≤ p.1 ∧ p.2 ≤ K.capacity) (k : ℕ)
    (hk : k < 6 + 9 * K.items.length) :
    (ellisFlatList (nontrivialKnapsackEllis K)).getD k 0 =
      let m := K.items.length
      let umax := (K.items.map Prod.fst).sum
      let bigM := 2 * m * umax
      if k < 3 then
        [0, (m + 1) * K.capacity + m, 1].getD k 0
      else if k < 6 then
        [0, 2 * K.targetUtility - 1, 2].getD (k - 3) 0
      else
        let r := (k - 6) / 9
        let off := (k - 6) % 9
        let j := rankInv K.items r
        let u := (K.items.map Prod.fst).getD j 0
        let w := (K.items.map Prod.snd).getD j 0
        if off = 0 then 0
        else if off = 1 then bigM * u
        else if off = 2 then 1
        else if off = 3 then 0
        else if off = 4 then 1
        else if off = 5 then bigM
        else if off = 6 then 0
        else if off = 7 then (m + 1) * w + 1
        else 1 := by
  let m := K.items.length
  let umax := (K.items.map Prod.fst).sum
  let bigM := 2 * m * umax
  have hm1 : 1 ≤ m := by
    cases h : K.items with
    | nil => simp [h] at hW
    | cons _ _ => simp [m, h]
  have humax : m ≤ umax := by
    have h1 := list_sum_le_of_pos_all (l := K.items.map Prod.fst) fun u hu ↦ by
      rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact (hpos p hp).1
    simpa [m, umax] using h1
  have hM2 : 2 ≤ bigM := by change 2 ≤ 2 * m * umax; nlinarith
  have hB_flat : ratFlat (((m + 1 : ℕ) : ℚ) * (K.capacity : ℚ) + (m : ℚ)) =
      [0, (m + 1) * K.capacity + m, 1] := by
    rw [show (((m + 1 : ℕ) : ℚ) * (K.capacity : ℚ) + (m : ℚ)) =
      (((m + 1) * K.capacity + m : ℕ) : ℚ) by push_cast; ring, ratFlat_natCast]
  have hV_flat : ratFlat (((2 * K.targetUtility - 1 : ℕ) : ℚ) / 2) =
      [0, 2 * K.targetUtility - 1, 2] := by
    have hcop : Nat.Coprime (2 * K.targetUtility - 1) 2 := by
      rw [show 2 * K.targetUtility - 1 = 1 + 2 * (K.targetUtility - 1) by omega,
        Nat.coprime_add_mul_left_left]
      exact Nat.coprime_one_left 2
    exact_mod_cast ratFlat_coprime (a := 2 * K.targetUtility - 1) (b := 2) (by decide) hcop
  dsimp only
  by_cases hk3 : k < 3
  · simp only [hk3, ↓reduceIte]
    rw [ellisFlatList_getD_budget _ hk3]
    dsimp only [nontrivialKnapsackEllis]; exact congrArg (fun l ↦ l.getD k 0) hB_flat
  · simp only [hk3, ↓reduceIte]
    by_cases hk6 : k < 6
    · simp only [hk6, ↓reduceIte]
      have hk3' : k - 3 < 3 := by omega
      conv_lhs => rw [show k = 3 + (k - 3) by omega]
      rw [ellisFlatList_getD_targetVal _ hk3']
      dsimp only [nontrivialKnapsackEllis]; exact congrArg (fun l ↦ l.getD (k - 3) 0) hV_flat
    · simp only [hk6, ↓reduceIte]
      have hr_lt : (k - 6) / 9 < K.items.length := by change (k - 6) / 9 < m; omega
      have hoff_lt : (k - 6) % 9 < 9 := Nat.mod_lt _ (by decide)
      have hk_eq : k = 6 + 9 * ((k - 6) / 9) + (k - 6) % 9 := by omega
      conv_lhs => rw [hk_eq]
      rw [ellisFlatList_getD_school _ (by simpa [nontrivialKnapsackEllis] using hr_lt) hoff_lt]
      dsimp only [nontrivialKnapsackEllis]
      have hr_sort : (k - 6) / 9 < (rankSortItems K.items).length := by
        simpa [length_rankSortItems] using hr_lt
      have hr_map : (k - 6) / 9 < ((rankSortItems K.items).map fun p : ℕ × ℕ ↦
          ((bigM : ℚ) * (p.1 : ℚ), (1 : ℚ) / (bigM : ℚ),
            ((m + 1 : ℕ) : ℚ) * (p.2 : ℚ) + 1)).length := by
        simpa [List.length_map] using hr_sort
      change (schoolTripleFlat (((rankSortItems K.items).map fun p : ℕ × ℕ ↦
          ((bigM : ℚ) * (p.1 : ℚ), (1 : ℚ) / (bigM : ℚ),
            ((m + 1 : ℕ) : ℚ) * (p.2 : ℚ) + 1))[(k - 6) / 9]'hr_map)).getD
          ((k - 6) % 9) 0 = _
      rw [List.getElem_map]
      have hget_sort : (rankSortItems K.items)[(k - 6) / 9]'hr_sort =
          ((K.items.map Prod.fst).getD (rankInv K.items ((k - 6) / 9)) 0,
           (K.items.map Prod.snd).getD (rankInv K.items ((k - 6) / 9)) 0) := by
        have hj_lt : rankInv K.items ((k - 6) / 9) < K.items.length := by
          rw [rankInv_eq_symm K.items ⟨(k - 6) / 9, hr_lt⟩]
          exact ((rankEquiv K.items).symm _).2
        have hget : (rankSortItems K.items)[(k - 6) / 9]'hr_sort =
            ((List.range K.items.length).map fun r ↦
              K.items.getD (rankInv K.items r) (0, 0))[(k - 6) / 9]'(by simpa using hr_lt) :=
          rfl
        rw [hget, List.getElem_map, List.getElem_range]
        simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj_lt]
      rw [hget_sort]
      have hT_flat : ratFlat ((bigM : ℚ) *
          (((K.items.map Prod.fst).getD (rankInv K.items ((k - 6) / 9)) 0 : ℕ) : ℚ)) =
          [0, bigM * (K.items.map Prod.fst).getD (rankInv K.items ((k - 6) / 9)) 0, 1] := by
        rw [← Nat.cast_mul, ratFlat_natCast]
      have hF_flat : ratFlat ((1 : ℚ) / (bigM : ℚ)) = [0, 1, bigM] := by
        exact_mod_cast ratFlat_coprime (a := 1) (b := bigM) (by omega)
          (Nat.coprime_one_left bigM)
      have hG_flat : ratFlat (((m + 1 : ℕ) : ℚ) *
          (((K.items.map Prod.snd).getD (rankInv K.items ((k - 6) / 9)) 0 : ℕ) : ℚ) + 1) =
          [0, (m + 1) * (K.items.map Prod.snd).getD (rankInv K.items ((k - 6) / 9)) 0 + 1, 1] := by
        rw [show ((m + 1 : ℕ) : ℚ) *
            (((K.items.map Prod.snd).getD (rankInv K.items ((k - 6) / 9)) 0 : ℕ) : ℚ) + 1 =
          (((m + 1) * (K.items.map Prod.snd).getD (rankInv K.items ((k - 6) / 9)) 0 + 1 : ℕ) : ℚ)
            by push_cast; ring, ratFlat_natCast]
      rw [schoolTripleFlat_def, hT_flat, hF_flat, hG_flat]
      rcases (by omega : (k - 6) % 9 = 0 ∨ (k - 6) % 9 = 1 ∨ (k - 6) % 9 = 2 ∨
          (k - 6) % 9 = 3 ∨ (k - 6) % 9 = 4 ∨ (k - 6) % 9 = 5 ∨ (k - 6) % 9 = 6 ∨
          (k - 6) % 9 = 7 ∨ (k - 6) % 9 = 8) with
        hoff | hoff | hoff | hoff | hoff | hoff | hoff | hoff | hoff <;>
        · rw [hoff]; rfl

/-- `knapsackToEllis` is computable in polynomial time from `encodeKnapsack` to `encodeEllis`. -/
theorem computableInPolyTime_knapsackToEllis :
    ComputableInPolyTime encodeKnapsack encodeEllis knapsackToEllis := by
  let enc := encodeProdList encodeKnapsack unaryUnit
  have hK : ComputableInPolyTime enc encodeKnapsack Prod.fst := computableInPolyTime_fst _ _
  have hk : ComputableInPolyTime enc unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hUtilJ : ComputableInPolyTime enc encodeBinaryNat
      (fun q : KnapsackInstance × ℕ ↦ (q.1.items.map Prod.fst).getD q.2 0) :=
    ((hK.comp computableInPolyTime_utilities_knapsack).prodMk hk).comp
      computableInPolyTime_getD_binaryNatList
  have hWtJ : ComputableInPolyTime enc encodeBinaryNat
      (fun q : KnapsackInstance × ℕ ↦ (q.1.items.map Prod.snd).getD q.2 0) :=
    ((hK.comp computableInPolyTime_weights_knapsack).prodMk hk).comp
      computableInPolyTime_getD_binaryNatList
  have hposC : ComputableInPolyTime encodeKnapsack encodeBool
      (fun K ↦ (List.range K.items.length).all fun j ↦
        decide (1 ≤ (K.items.map Prod.fst).getD j 0) &&
          decide ((K.items.map Prod.snd).getD j 0 ≤ K.capacity)) :=
    computableInPolyTime_numItems_knapsack.forall_lt
      ((((computableInPolyTime_const _ encodeBinaryNat 1).prodMk hUtilJ).comp
          computableInPolyTime_le_binary).and
        ((hWtJ.prodMk (hK.comp computableInPolyTime_capacity_knapsack)).comp
          computableInPolyTime_le_binary))
  have hpos_iff : ∀ K : KnapsackInstance, ((List.range K.items.length).all fun j ↦
      decide (1 ≤ (K.items.map Prod.fst).getD j 0) &&
        decide ((K.items.map Prod.snd).getD j 0 ≤ K.capacity)) = true ↔
      ∀ p ∈ K.items, 1 ≤ p.1 ∧ p.2 ≤ K.capacity := by
    intro K; simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h p hp; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      simpa [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hj] using h j hj
    · intro h j hj
      simpa [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hj] using h (K.items[j]'hj) (List.getElem_mem hj)
  have hUmax : ComputableInPolyTime encodeKnapsack encodeBinaryNat
      (fun K ↦ (K.items.map Prod.fst).sum) :=
    computableInPolyTime_utilities_knapsack.comp computableInPolyTime_sum_binaryNatList
  have hWsum : ComputableInPolyTime encodeKnapsack encodeBinaryNat
      (fun K ↦ (K.items.map Prod.snd).sum) :=
    computableInPolyTime_weights_knapsack.comp computableInPolyTime_sum_binaryNatList
  have hU0 : ComputableInPolyTime encodeKnapsack encodeBool
      (fun K ↦ decide (K.targetUtility = 0)) :=
    (computableInPolyTime_targetUtility_knapsack.prodMk
      (computableInPolyTime_const _ encodeBinaryNat 0)).comp computableInPolyTime_eq_binary
  have hWle : ComputableInPolyTime encodeKnapsack encodeBool
      (fun K ↦ decide ((K.items.map Prod.snd).sum ≤ K.capacity)) :=
    (hWsum.prodMk computableInPolyTime_capacity_knapsack).comp computableInPolyTime_le_binary
  have hUle : ComputableInPolyTime encodeKnapsack encodeBool
      (fun K ↦ decide (K.targetUtility ≤ (K.items.map Prod.fst).sum)) :=
    (computableInPolyTime_targetUtility_knapsack.prodMk hUmax).comp computableInPolyTime_le_binary
  have hM_bin : ComputableInPolyTime encodeKnapsack encodeBinaryNat
      (fun K ↦ 2 * K.items.length * (K.items.map Prod.fst).sum) :=
    ((((computableInPolyTime_const _ encodeBinaryNat 2).prodMk
      (computableInPolyTime_numItems_knapsack.comp unaryToBinary_poly)).comp
        computableInPolyTime_mul_binary).prodMk hUmax).comp computableInPolyTime_mul_binary
  have hm1_bin : ComputableInPolyTime encodeKnapsack encodeBinaryNat
      (fun K ↦ K.items.length + 1) :=
    ((computableInPolyTime_numItems_knapsack.comp computableInPolyTime_succ_unary).comp
      unaryToBinary_poly).of_eq fun _ ↦ rfl
  have hm_bin : ComputableInPolyTime encodeKnapsack encodeBinaryNat (fun K ↦ K.items.length) :=
    computableInPolyTime_numItems_knapsack.comp unaryToBinary_poly
  have h2U1_bin : ComputableInPolyTime encodeKnapsack encodeBinaryNat
      (fun K ↦ 2 * K.targetUtility - 1) :=
    ((((computableInPolyTime_const _ encodeBinaryNat 2).prodMk
        computableInPolyTime_targetUtility_knapsack).comp computableInPolyTime_mul_binary).prodMk
      (computableInPolyTime_const _ encodeBinaryNat 1)).comp computableInPolyTime_sub_binary
  have hBval_bin : ComputableInPolyTime encodeKnapsack encodeBinaryNat
      (fun K ↦ (K.items.length + 1) * K.capacity + K.items.length) :=
    (((hm1_bin.prodMk computableInPolyTime_capacity_knapsack).comp
        computableInPolyTime_mul_binary).prodMk hm_bin).comp computableInPolyTime_add_binary
  have hr : ComputableInPolyTime enc unaryUnit
      (fun q : KnapsackInstance × ℕ ↦ (q.2 - 6) / 9) :=
    (((hk.prodMk (computableInPolyTime_const _ unaryUnit 6)).comp
        computableInPolyTime_sub_unary).prodMk
      (computableInPolyTime_const _ unaryUnit 9)).comp computableInPolyTime_div_unary
  have hoff : ComputableInPolyTime enc unaryUnit
      (fun q : KnapsackInstance × ℕ ↦ (q.2 - 6) % 9) :=
    (((hk.prodMk (computableInPolyTime_const _ unaryUnit 6)).comp
        computableInPolyTime_sub_unary).prodMk
      (computableInPolyTime_const _ unaryUnit 9)).comp computableInPolyTime_mod_unary
  have hj_rank : ComputableInPolyTime enc unaryUnit
      (fun q : KnapsackInstance × ℕ ↦ rankInv q.1.items ((q.2 - 6) / 9)) :=
    (hK.prodMk hr).comp computableInPolyTime_rankInv
  have hU_rank : ComputableInPolyTime enc encodeBinaryNat
      (fun q : KnapsackInstance × ℕ ↦
        (q.1.items.map Prod.fst).getD (rankInv q.1.items ((q.2 - 6) / 9)) 0) :=
    ((hK.comp computableInPolyTime_utilities_knapsack).prodMk hj_rank).comp
      computableInPolyTime_getD_binaryNatList
  have hW_rank : ComputableInPolyTime enc encodeBinaryNat
      (fun q : KnapsackInstance × ℕ ↦
        (q.1.items.map Prod.snd).getD (rankInv q.1.items ((q.2 - 6) / 9)) 0) :=
    ((hK.comp computableInPolyTime_weights_knapsack).prodMk hj_rank).comp
      computableInPolyTime_getD_binaryNatList
  have hBfield : ComputableInPolyTime enc encodeBinaryNat
      (fun q : KnapsackInstance × ℕ ↦
        if q.2 = 1 then (q.1.items.length + 1) * q.1.capacity + q.1.items.length
        else if q.2 = 2 then 1 else 0) :=
    (ComputableInPolyTime.ite
      ((hk.prodMk (computableInPolyTime_const _ unaryUnit 1)).comp computableInPolyTime_eq_unary)
      (hK.comp hBval_bin)
      (ComputableInPolyTime.ite
        ((hk.prodMk (computableInPolyTime_const _ unaryUnit 2)).comp computableInPolyTime_eq_unary)
        (computableInPolyTime_const _ encodeBinaryNat 1)
        (computableInPolyTime_const _ encodeBinaryNat 0))).of_eq fun _ ↦ by
          simp only [Function.comp_apply, decide_eq_true_eq]
  have hVfield : ComputableInPolyTime enc encodeBinaryNat
      (fun q : KnapsackInstance × ℕ ↦
        if q.2 - 3 = 1 then 2 * q.1.targetUtility - 1
        else if q.2 - 3 = 2 then 2 else 0) :=
    have hk3 := (hk.prodMk (computableInPolyTime_const _ unaryUnit 3)).comp
      computableInPolyTime_sub_unary
    (ComputableInPolyTime.ite
      ((hk3.prodMk (computableInPolyTime_const _ unaryUnit 1)).comp computableInPolyTime_eq_unary)
      (hK.comp h2U1_bin)
      (ComputableInPolyTime.ite
        ((hk3.prodMk (computableInPolyTime_const _ unaryUnit 2)).comp computableInPolyTime_eq_unary)
        (computableInPolyTime_const _ encodeBinaryNat 2)
        (computableInPolyTime_const _ encodeBinaryNat 0))).of_eq fun _ ↦ by
          simp only [Function.comp_apply, decide_eq_true_eq]
  have hSfield : ComputableInPolyTime enc encodeBinaryNat
      (fun q : KnapsackInstance × ℕ ↦
        let off := (q.2 - 6) % 9
        let m := q.1.items.length
        let bigM := 2 * m * (q.1.items.map Prod.fst).sum
        let u := (q.1.items.map Prod.fst).getD (rankInv q.1.items ((q.2 - 6) / 9)) 0
        let w := (q.1.items.map Prod.snd).getD (rankInv q.1.items ((q.2 - 6) / 9)) 0
        if off = 0 then 0 else if off = 1 then bigM * u else if off = 2 then 1
        else if off = 3 then 0 else if off = 4 then 1 else if off = 5 then bigM
        else if off = 6 then 0 else if off = 7 then (m + 1) * w + 1 else 1) := by
    have cEq (n : ℕ) : ComputableInPolyTime enc encodeBool
        (fun q : KnapsackInstance × ℕ ↦ decide ((q.2 - 6) % 9 = n)) :=
      (hoff.prodMk (computableInPolyTime_const _ unaryUnit n)).comp computableInPolyTime_eq_unary
    have hMu := ((hK.comp hM_bin).prodMk hU_rank).comp computableInPolyTime_mul_binary
    have hm1w1 := ((((hK.comp hm1_bin).prodMk hW_rank).comp computableInPolyTime_mul_binary).prodMk
      (computableInPolyTime_const _ encodeBinaryNat 1)).comp computableInPolyTime_add_binary
    have h0 := computableInPolyTime_const enc encodeBinaryNat 0
    have h1 := computableInPolyTime_const enc encodeBinaryNat 1
    exact (ComputableInPolyTime.ite (cEq 0) h0 <|
      ComputableInPolyTime.ite (cEq 1) hMu <|
      ComputableInPolyTime.ite (cEq 2) h1 <|
      ComputableInPolyTime.ite (cEq 3) h0 <|
      ComputableInPolyTime.ite (cEq 4) h1 <|
      ComputableInPolyTime.ite (cEq 5) (hK.comp hM_bin) <|
      ComputableInPolyTime.ite (cEq 6) h0 <|
      ComputableInPolyTime.ite (cEq 7) hm1w1 h1).of_eq fun _ ↦ by
        simp only [decide_eq_true_eq]; rfl
  let elemFn : KnapsackInstance → ℕ → ℕ := fun K k ↦
    if k < 3 then
      (if k = 1 then (K.items.length + 1) * K.capacity + K.items.length
       else if k = 2 then 1 else 0)
    else if k < 6 then
      (if k - 3 = 1 then 2 * K.targetUtility - 1 else if k - 3 = 2 then 2 else 0)
    else
      let off := (k - 6) % 9
      let m := K.items.length
      let bigM := 2 * m * (K.items.map Prod.fst).sum
      let u := (K.items.map Prod.fst).getD (rankInv K.items ((k - 6) / 9)) 0
      let w := (K.items.map Prod.snd).getD (rankInv K.items ((k - 6) / 9)) 0
      if off = 0 then 0 else if off = 1 then bigM * u else if off = 2 then 1
      else if off = 3 then 0 else if off = 4 then 1 else if off = 5 then bigM
      else if off = 6 then 0 else if off = 7 then (m + 1) * w + 1 else 1
  have hElem : ComputableInPolyTime enc encodeBinaryNat
      (fun q : KnapsackInstance × ℕ ↦ elemFn q.1 q.2) :=
    (ComputableInPolyTime.ite
      ((hk.prodMk (computableInPolyTime_const _ unaryUnit 3)).comp computableInPolyTime_lt_unary)
      hBfield
      (ComputableInPolyTime.ite
        ((hk.prodMk (computableInPolyTime_const _ unaryUnit 6)).comp computableInPolyTime_lt_unary)
        hVfield hSfield)).of_eq fun _ ↦ by
          simp only [Function.comp_apply, decide_eq_true_eq]; rfl
  have hNontrivLen : ComputableInPolyTime encodeKnapsack unaryUnit
      (fun K ↦ 6 + 9 * K.items.length) :=
    ((computableInPolyTime_const _ unaryUnit 6).prodMk
      (((computableInPolyTime_const _ unaryUnit 9).prodMk
        computableInPolyTime_numItems_knapsack).comp computableInPolyTime_mul_unary)).comp
      computableInPolyTime_add_unary
  have hNontrivBuild := hNontrivLen.build_binaryNatList hElem
  have hYesC := computableInPolyTime_const encodeKnapsack encodeBinaryNatList
    (ellisFlatList strictYesEllis)
  have hNoC := computableInPolyTime_const encodeKnapsack encodeBinaryNatList
    (ellisFlatList strictNoEllis)
  have hFlat : ComputableInPolyTime encodeKnapsack encodeBinaryNatList
      (fun K ↦ ellisFlatList (knapsackToEllis K)) := by
    let fOut : KnapsackInstance → List ℕ := fun K ↦
      if (!((List.range K.items.length).all fun j ↦
            decide (1 ≤ (K.items.map Prod.fst).getD j 0) &&
              decide ((K.items.map Prod.snd).getD j 0 ≤ K.capacity))) = true then
        ellisFlatList strictNoEllis
      else if decide (K.targetUtility = 0) = true then ellisFlatList strictYesEllis
      else if decide ((K.items.map Prod.snd).sum ≤ K.capacity) = true then
        (if decide (K.targetUtility ≤ (K.items.map Prod.fst).sum) = true then
          ellisFlatList strictYesEllis else ellisFlatList strictNoEllis)
      else (List.range (6 + 9 * K.items.length)).map (elemFn K)
    have hComp : ComputableInPolyTime encodeKnapsack encodeBinaryNatList fOut :=
      (ComputableInPolyTime.ite hposC.not hNoC <|
        ComputableInPolyTime.ite hU0 hYesC <|
        ComputableInPolyTime.ite hWle
          (ComputableInPolyTime.ite hUle hYesC hNoC) hNontrivBuild).of_eq fun _ ↦ rfl
    refine hComp.of_eq fun K ↦ ?_
    dsimp only [fOut]
    rw [knapsackToEllis_def]
    dsimp only
    by_cases hpos1 : posKnapsackCond K
    · have hpos1' : ∀ p ∈ K.items, 1 ≤ p.1 ∧ p.2 ≤ K.capacity :=
        (posKnapsackCond_def K) ▸ hpos1
      have hc1 : ((List.range K.items.length).all fun j ↦
          decide (1 ≤ (K.items.map Prod.fst).getD j 0) &&
            decide ((K.items.map Prod.snd).getD j 0 ≤ K.capacity)) = true :=
        (hpos_iff K).mpr hpos1'
      have hL1 : (!((List.range K.items.length).all fun j ↦
          decide (1 ≤ (K.items.map Prod.fst).getD j 0) &&
            decide ((K.items.map Prod.snd).getD j 0 ≤ K.capacity))) = false := by
        rw [hc1]; rfl
      rw [ite_eq_right_iff.mpr fun h ↦ absurd hpos1 h]
      simp only [hL1, Bool.false_eq_true, ↓reduceIte]
      by_cases hU01 : K.targetUtility = 0
      · simp only [hU01, decide_true, ↓reduceIte]
      · simp only [hU01, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hW1 : (K.items.map Prod.snd).sum ≤ K.capacity
        · simp only [hW1, decide_true, ↓reduceIte]
          by_cases hUle1 : K.targetUtility ≤ (K.items.map Prod.fst).sum
          · simp only [hUle1, decide_true, ↓reduceIte]
          · simp only [hUle1, decide_false, Bool.false_eq_true, ↓reduceIte]
        · simp only [hW1, decide_false, Bool.false_eq_true, ↓reduceIte]
          change (List.range (6 + 9 * K.items.length)).map (elemFn K) =
            ellisFlatList (nontrivialKnapsackEllis K)
          refine List.ext_getElem (by
              simp [length_ellisFlatList, nontrivialKnapsackEllis]) fun k hk₁ hk₂ ↦ ?_
          simp only [List.length_map, List.length_range] at hk₁
          rw [List.getElem_map, List.getElem_range]
          have hget : (ellisFlatList (nontrivialKnapsackEllis K))[k]'hk₂ =
              (ellisFlatList (nontrivialKnapsackEllis K)).getD k 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂]
          rw [hget, ellisFlatList_nontrivial_getD K (by omega) (by omega) hpos1' k hk₁]
          dsimp only [elemFn]
          by_cases hk3 : k < 3
          · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> rfl
          · by_cases hk6 : k < 6
            · rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl <;> rfl
            · simp only [hk3, hk6, ↓reduceIte]
    · have hpos1' : ¬ ∀ p ∈ K.items, 1 ≤ p.1 ∧ p.2 ≤ K.capacity :=
        (posKnapsackCond_def K) ▸ hpos1
      have hc1 : ¬ ((List.range K.items.length).all fun j ↦
          decide (1 ≤ (K.items.map Prod.fst).getD j 0) &&
            decide ((K.items.map Prod.snd).getD j 0 ≤ K.capacity)) = true :=
        fun h ↦ hpos1' ((hpos_iff K).mp h)
      have hc1f : ((List.range K.items.length).all fun j ↦
          decide (1 ≤ (K.items.map Prod.fst).getD j 0) &&
            decide ((K.items.map Prod.snd).getD j 0 ≤ K.capacity)) = false :=
        Bool.eq_false_iff.mpr hc1
      have hL : (!((List.range K.items.length).all fun j ↦
          decide (1 ≤ (K.items.map Prod.fst).getD j 0) &&
            decide ((K.items.map Prod.snd).getD j 0 ≤ K.capacity))) = true := by
        rw [hc1f]; rfl
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos1 h]
      simp only [hL, ↓reduceIte]
  rcases computableInPolyTime_iff.mp hFlat with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun K ↦ M.outputsFun K }⟩

/-- Polynomial-time many-one reduction from `posKnapsackLanguage` to `ellisDecisionLanguage`. -/
theorem polyTimeManyOneReducible_posKnapsack_ellis :
    PolyTimeManyOneReducible encodeKnapsack encodeEllis
      posKnapsackLanguage ellisDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨knapsackToEllis, computableInPolyTime_knapsackToEllis,
     fun K ↦ (knapsackToEllis_mem_iff K).symm⟩

/-- Polynomial-time many-one reduction from `posKnapsackLanguage` to
`ellisStrictDecisionLanguage`. -/
theorem polyTimeManyOneReducible_posKnapsack_strictEllis :
    PolyTimeManyOneReducible encodeKnapsack encodeEllis
      posKnapsackLanguage ellisStrictDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨knapsackToEllis, computableInPolyTime_knapsackToEllis,
     fun K ↦ (knapsackToEllis_mem_strict_iff K).symm⟩

/-- **Theorem (Section 4.1)**: `ellisDecisionLanguage` is unconditionally $\mathrm{NP}$-hard
under `encodeEllis`. -/
theorem ellisDecisionLanguage_isNPHard : IsNPHard encodeEllis ellisDecisionLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_posPartition.trans
      (polyTimeManyOneReducible_posPartition_posKnapsack.trans
        polyTimeManyOneReducible_posKnapsack_ellis))

/-- **Theorem (Section 4.1)**: `ellisDecisionLanguage` is unconditionally $\mathrm{NP}$-complete
under `encodeEllis`. -/
theorem ellisDecisionLanguage_isNPComplete : IsNPComplete encodeEllis ellisDecisionLanguage :=
  IsNPComplete.of_threeSAT_reducible ellisDecisionLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_posPartition.trans
      (polyTimeManyOneReducible_posPartition_posKnapsack.trans
        polyTimeManyOneReducible_posKnapsack_ellis))

/-- **Theorem (Section 4.1, strict market assumptions)**: `ellisStrictDecisionLanguage` is
unconditionally $\mathrm{NP}$-hard under `encodeEllis`. -/
theorem ellisStrictDecisionLanguage_isNPHard : IsNPHard encodeEllis ellisStrictDecisionLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_posPartition.trans
      (polyTimeManyOneReducible_posPartition_posKnapsack.trans
        polyTimeManyOneReducible_posKnapsack_strictEllis))

/-- **Theorem (Section 4.1, strict market assumptions)**: `ellisStrictDecisionLanguage` is
unconditionally $\mathrm{NP}$-complete under `encodeEllis`. -/
theorem ellisStrictDecisionLanguage_isNPComplete :
    IsNPComplete encodeEllis ellisStrictDecisionLanguage :=
  IsNPComplete.of_threeSAT_reducible ellisStrictDecisionLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_posPartition.trans
      (polyTimeManyOneReducible_posPartition_posKnapsack.trans
        polyTimeManyOneReducible_posKnapsack_strictEllis))

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion**: `ellisDecisionLanguage` lies in
`InP encodeEllis` iff `InP encodeEllis` equals `InNP encodeEllis`. -/
theorem inP_ellisDecisionLanguage_iff_eq :
    InP encodeEllis ellisDecisionLanguage ↔
      {S : Set EllisDecisionInstance | InP encodeEllis S} =
        {S : Set EllisDecisionInstance | InNP encodeEllis S} :=
  ellisDecisionLanguage_isNPComplete.inP_iff_eq

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion (strict)**: `ellisStrictDecisionLanguage` lies
in `InP encodeEllis` iff `InP encodeEllis` equals `InNP encodeEllis`. -/
theorem inP_ellisStrictDecisionLanguage_iff_eq :
    InP encodeEllis ellisStrictDecisionLanguage ↔
      {S : Set EllisDecisionInstance | InP encodeEllis S} =
        {S : Set EllisDecisionInstance | InNP encodeEllis S} :=
  ellisStrictDecisionLanguage_isNPComplete.inP_iff_eq

/-- Concrete yes-instance reduction witness: `knapsackToEllis yesWitnessKnapsack` belongs to
`ellisStrictDecisionLanguage`. -/
theorem knapsackToEllis_yesWitness_mem :
    knapsackToEllis yesWitnessKnapsack ∈ ellisStrictDecisionLanguage :=
  (knapsackToEllis_mem_strict_iff yesWitnessKnapsack).mpr yesWitnessKnapsack_mem_posKnapsack

/-- Concrete no-instance reduction witness: `knapsackToEllis noWitnessKnapsack` satisfies
`IsStrictEllisMarket` yet does not belong to `ellisDecisionLanguage`. -/
theorem knapsackToEllis_noWitness_not_mem :
    IsStrictEllisMarket (knapsackToEllis noWitnessKnapsack) ∧
      knapsackToEllis noWitnessKnapsack ∉ ellisDecisionLanguage :=
  ⟨knapsackToEllis_isStrictEllisMarket noWitnessKnapsack,
    fun h ↦ noWitnessKnapsack_not_mem_posKnapsack ((knapsackToEllis_mem_iff _).mp h)⟩

end PolyTimeReduction

end RepairedReduction

end Papers.arxiv_2205_01869
