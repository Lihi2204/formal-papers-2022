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

public import Papers.arxiv_2205_01869.PortfolioValuation

/-!
# Greedy and Knapsack-Surrogate Heuristics for Ellis's Problem

Formalizes the heuristic negative results from Section 4.1 of Max Kapur and Sung-Pil Hong,
*The College Application Problem* (`arXiv:2205.01869`, 2022-05-03): the marginal-ratio greedy
algorithm (`ellisMarginalGreedy`) with its `0`-opt witness  and arbitrary
inapproximability theorem (`ellisMarginalGreedy_zero_opt`), and the linear knapsack surrogate
(`IsKnapsackSurrogateOptimal`) with its `(1/(m - 1))`-approximation guarantee and matching tight
family . All declarations live in
`namespace Papers.arxiv_2205_01869`.

## Main declarations

* `ellisMarginalGreedyStep`, `ellisMarginalGreedy`: iterative marginal gain-to-cost greedy
  heuristic for Ellis's problem.
* `ellisMarginalGreedy_isFeasiblePortfolio`, `greedyZeroEllis_example`,
  `greedyZeroEllis_example_strict`, `ellisMarginalGreedy_zero_opt`: budget feasibility, concrete
  Example , and arbitrary suboptimality (`< ε * v(Xopt)` for all `ε > 0`).
* `IsKnapsackSurrogateOptimal`, `knapsackSurrogate_approx`, `knapsackSurrogate_approx_ratio`,
  `knapsackSurrogate_approx_rv`: linear knapsack surrogate and `1 / (m - 1)` approximation theorem.
* `knapsackHeuristicEllisF`, `knapsackHeuristicEllisT`, `knapsackHeuristicEllisG`,
  `knapsackHeuristicEllis_tight`: parametric tight family  for all
  `m ≥ 2`.

## Source correspondence

* Section 4.1 marginal-ratio greedy heuristic (lines 1029–1033): `ellisMarginalGreedyStep`,
  `ellisMarginalGreedy`, `ellisMarginalGreedy_isFeasiblePortfolio`, `ellisMarginalGreedy_zero_opt`.
* Example  (lines 1034–1040): `greedyZeroEllis_example`,
  `greedyZeroEllis_example_strict`.
* Section 4.1 knapsack surrogate (lines 1042–1046): `IsKnapsackSurrogateOptimal`,
  `knapsackSurrogate_approx`, `knapsackSurrogate_approx_ratio`, `knapsackSurrogate_approx_rv`.
* Example  (lines 1054–1070): `knapsackHeuristicEllisF`,
  `knapsackHeuristicEllisT`, `knapsackHeuristicEllisG`, `knapsackHeuristicEllis_tight`.

## Formalization Notes

None. Notice the `(1 / (m - 1))` surrogate ratio holds specifically because the standing
assumption `H < ∑ g_j` prevents any feasible portfolio from selecting all `m` schools, forcing
`|Y| ≤ m - 1`.
-/

@[expose] public section

namespace Papers.arxiv_2205_01869

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### 1. Marginal-Ratio Greedy Heuristic -/

section MarginalGreedy

variable {m : ℕ}

/-- One iteration of the marginal-ratio greedy heuristic: among schools `k ∉ X` fitting within the
remaining budget (`∑ j ∈ X, g j + g k ≤ H`), picks the first school maximizing
`(v(insert k X) - v(X)) / g k` and inserts it into `X`. -/
noncomputable def ellisMarginalGreedyStep (t f g : Fin m → ℝ) (H : ℝ)
    (X : Finset (Fin m)) : Finset (Fin m) := by
  classical
  let cands : List (Fin m) :=
    (List.finRange m).filter fun k ↦ decide (k ∉ X ∧ ∑ j ∈ X, g j + g k ≤ H)
  exact match cands with
  | [] => X
  | k₀ :: rest =>
    let ratio (j : Fin m) : ℝ :=
      (portfolioVal 0 t f (insert j X) - portfolioVal 0 t f X) / g j
    insert (rest.foldl (fun b j ↦ if ratio b < ratio j then j else b) k₀) X

/-- Definitional formula for `ellisMarginalGreedyStep`. -/
theorem ellisMarginalGreedyStep_def (t f g : Fin m → ℝ) (H : ℝ) (X : Finset (Fin m)) :
    ellisMarginalGreedyStep t f g H X = by
      classical
      let cands : List (Fin m) :=
        (List.finRange m).filter fun k ↦ decide (k ∉ X ∧ ∑ j ∈ X, g j + g k ≤ H)
      exact match cands with
      | [] => X
      | k₀ :: rest =>
        let ratio (j : Fin m) : ℝ :=
          (portfolioVal 0 t f (insert j X) - portfolioVal 0 t f X) / g j
        insert (rest.foldl (fun b j ↦ if ratio b < ratio j then j else b) k₀) X := rfl

/-- Marginal-ratio greedy algorithm for Ellis's problem, running `m` steps of
`ellisMarginalGreedyStep` from `∅`. -/
noncomputable def ellisMarginalGreedy (t f g : Fin m → ℝ) (H : ℝ) : Finset (Fin m) :=
  (ellisMarginalGreedyStep t f g H)^[m] ∅

/-- Definitional formula for `ellisMarginalGreedy`. -/
theorem ellisMarginalGreedy_def (t f g : Fin m → ℝ) (H : ℝ) :
    ellisMarginalGreedy t f g H = (ellisMarginalGreedyStep t f g H)^[m] ∅ := rfl

private lemma foldl_best_mem {α : Type*} (r : α → ℝ) (k₀ : α) (rest : List α) :
    by classical exact rest.foldl (fun b j ↦ if r b < r j then j else b) k₀ ∈ k₀ :: rest := by
  classical
  induction rest generalizing k₀ with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons]
    split_ifs
    · exact List.mem_cons_of_mem k₀ (ih a)
    · rcases List.mem_cons.mp (ih k₀) with ha | ha
      · rw [ha]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)

private lemma ellisMarginalGreedyStep_feasible {t f g : Fin m → ℝ} {H : ℝ} {X : Finset (Fin m)}
    (hX : IsFeasiblePortfolio g H X) :
    IsFeasiblePortfolio g H (ellisMarginalGreedyStep t f g H X) := by
  classical
  rw [ellisMarginalGreedyStep_def]
  dsimp only
  split
  · exact hX
  · rename_i k₀ rest hcands
    set best := rest.foldl
      (fun b j ↦ if (portfolioVal 0 t f (insert b X) - portfolioVal 0 t f X) / g b <
          (portfolioVal 0 t f (insert j X) - portfolioVal 0 t f X) / g j then j else b)
      k₀
    have hmem : best ∈ (List.finRange m).filter
        (fun k ↦ decide (k ∉ X ∧ ∑ j ∈ X, g j + g k ≤ H)) := by
      rw [hcands]; exact foldl_best_mem _ k₀ rest
    rw [List.mem_filter] at hmem
    have hcond := of_decide_eq_true hmem.2
    rw [isFeasiblePortfolio_iff, Finset.sum_insert hcond.1, add_comm]
    exact hcond.2

/-- Whenever `0 ≤ H`, `ellisMarginalGreedy t f g H` returns a feasible portfolio. -/
theorem ellisMarginalGreedy_isFeasiblePortfolio (t f g : Fin m → ℝ) {H : ℝ} (hH : 0 ≤ H) :
    IsFeasiblePortfolio g H (ellisMarginalGreedy t f g H) := by
  rw [ellisMarginalGreedy_def]
  suffices h : ∀ n, IsFeasiblePortfolio g H ((ellisMarginalGreedyStep t f g H)^[n] ∅) from h m
  intro n; induction n with
  | zero => exact isFeasiblePortfolio_empty g hH
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ellisMarginalGreedyStep_feasible ih

private lemma ellisMarginalGreedy_two_schools {t f g : Fin 2 → ℝ} {H : ℝ}
    (hg0 : g 0 ≤ H) (hg1 : g 1 ≤ H) (hsum : H < g 0 + g 1)
    (hratio : (portfolioVal 0 t f {1} - portfolioVal 0 t f ∅) / g 1 <
      (portfolioVal 0 t f {0} - portfolioVal 0 t f ∅) / g 0) :
    ellisMarginalGreedy t f g H = {0} := by
  classical
  rw [portfolioVal_empty, sub_zero, sub_zero] at hratio
  have hc0 : (List.finRange 2).filter
      (fun k ↦ decide (k ∉ (∅ : Finset (Fin 2)) ∧ ∑ j ∈ (∅ : Finset (Fin 2)), g j + g k ≤ H)) =
      [0, 1] := by
    change ([0, 1] : List (Fin 2)).filter _ = [0, 1]
    simp [Finset.sum_empty, zero_add, hg0, hg1]
  have hstep1 : ellisMarginalGreedyStep t f g H ∅ = {0} := by
    rw [ellisMarginalGreedyStep_def]; dsimp only
    rw [hc0]; simp [not_lt_of_gt hratio]
  have hc1 : (List.finRange 2).filter
      (fun k ↦ decide (k ∉ ({0} : Finset (Fin 2)) ∧ ∑ j ∈ ({0} : Finset (Fin 2)), g j + g k ≤ H)) =
      [] := by
    change ([0, 1] : List (Fin 2)).filter _ = []
    simp [Finset.sum_singleton, hsum.not_ge]
  have hstep2 : ellisMarginalGreedyStep t f g H {0} = {0} := by
    rw [ellisMarginalGreedyStep_def]; dsimp only; rw [hc1]
  rw [ellisMarginalGreedy_def, Function.iterate_succ_apply, Function.iterate_one, hstep1, hstep2]

/-- **Example **: for `t = ![10, 2021]`, `f = ![1/10, 1/10]`,
`g = ![1, 500]`, and `H = 500`, `ellisMarginalGreedy` outputs `{0}` with valuation `1`, whereas
`{1}` is optimal with valuation `2021 / 10`. -/
theorem greedyZeroEllis_example :
    let t : Fin 2 → ℝ := ![10, 2021]
    let f : Fin 2 → ℝ := ![1 / 10, 1 / 10]
    let g : Fin 2 → ℝ := ![1, 500]
    let H : ℝ := 500
    ellisMarginalGreedy t f g H = {0} ∧
      portfolioVal 0 t f (ellisMarginalGreedy t f g H) = 1 ∧
      IsOptimalPortfolio 0 t f g H {1} ∧
      portfolioVal 0 t f {1} = 2021 / 10 := by
  intro t f g H
  have h0 : portfolioVal 0 t f {0} = 1 := by
    rw [portfolioVal_singleton]; norm_num [t, f]
  have h1 : portfolioVal 0 t f {1} = 2021 / 10 := by
    rw [portfolioVal_singleton]; norm_num [t, f]
  have hgreedy : ellisMarginalGreedy t f g H = {0} := by
    refine ellisMarginalGreedy_two_schools (by norm_num [g, H]) (by norm_num [g, H])
      (by norm_num [g, H]) ?_
    rw [h0, h1, portfolioVal_empty]; norm_num [g]
  have hopt : IsOptimalPortfolio 0 t f g H {1} := by
    rw [isOptimalPortfolio_iff]
    refine ⟨by rw [isFeasiblePortfolio_iff, Finset.sum_singleton]; norm_num [g, H], fun Y hY ↦ ?_⟩
    rw [isFeasiblePortfolio_iff] at hY
    have hcases : Y = ∅ ∨ Y = {0} ∨ Y = {1} := by
      by_cases h0Y : (0 : Fin 2) ∈ Y <;> by_cases h1Y : (1 : Fin 2) ∈ Y
      · have hsub : ({0, 1} : Finset (Fin 2)) ⊆ Y := fun i hi ↦ by fin_cases i <;> simp_all
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := g) hsub fun i _ _ ↦ by
          fin_cases i <;> norm_num [g]
        rw [Finset.sum_pair (by decide)] at hsum; norm_num [g, H] at hsum hY; linarith
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp_all))
      · exact Or.inr (Or.inr (by ext i; fin_cases i <;> simp_all))
      · exact Or.inl (by ext i; fin_cases i <;> simp_all)
    rcases hcases with rfl | rfl | rfl <;> linarith [portfolioVal_empty (m := 2) 0 t f, h0, h1]
  exact ⟨hgreedy, by rw [hgreedy, h0], hopt, h1⟩

/-- Standing strict-market verification for Example : on
`t = ![10, 2021]`, `f = ![1/10, 1/10]`, `g = ![1, 500]`, and `H = 500`, all standing assumptions
(`0 < H`, `0 < t j`, `Monotone t`, `0 < f j ≤ 1`, `0 < g j ≤ H`, `H < ∑ g`) hold alongside the
greedy suboptimality conclusions of `greedyZeroEllis_example`. -/
theorem greedyZeroEllis_example_strict :
    let t : Fin 2 → ℝ := ![10, 2021]
    let f : Fin 2 → ℝ := ![1 / 10, 1 / 10]
    let g : Fin 2 → ℝ := ![1, 500]
    let H : ℝ := 500
    (0 < H ∧ (∀ j, 0 < t j) ∧ Monotone t ∧ (∀ j, 0 < f j ∧ f j ≤ 1) ∧
      (∀ j, 0 < g j ∧ g j ≤ H) ∧ H < ∑ j, g j) ∧
      ellisMarginalGreedy t f g H = {0} ∧
      portfolioVal 0 t f (ellisMarginalGreedy t f g H) = 1 ∧
      IsOptimalPortfolio 0 t f g H {1} ∧
      portfolioVal 0 t f {1} = 2021 / 10 := by
  intro t f g H
  refine ⟨⟨by norm_num [H], fun j ↦ by fin_cases j <;> norm_num [t], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num [t],
    fun j ↦ by fin_cases j <;> norm_num [f], fun j ↦ by fin_cases j <;> norm_num [g, H],
    by simp [Fin.sum_univ_two, g, H]⟩, greedyZeroEllis_example⟩

/-- **Arbitrary inapproximability of marginal-ratio greedy (`0`-opt)**: for every `ε > 0`, there is
a valid strict market satisfying all standing assumptions (`0 < H`, `0 < t`, `Monotone t`,
`f ∈ (0, 1]`, `0 < g ≤ H`, `H < ∑ g`) on which `v(ellisMarginalGreedy) < ε * v(Xopt)`. -/
theorem ellisMarginalGreedy_zero_opt {ε : ℝ} (hε : 0 < ε) :
    ∃ (t f g : Fin 2 → ℝ) (H : ℝ),
      0 < H ∧ (∀ j, 0 < t j) ∧ Monotone t ∧ (∀ j, 0 < f j ∧ f j ≤ 1) ∧
      (∀ j, 0 < g j ∧ g j ≤ H) ∧ H < ∑ j, g j ∧
      ∃ Xopt : Finset (Fin 2), IsOptimalPortfolio 0 t f g H Xopt ∧
        0 < portfolioVal 0 t f Xopt ∧
        portfolioVal 0 t f (ellisMarginalGreedy t f g H) < ε * portfolioVal 0 t f Xopt := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  let M : ℕ := max N 2
  have hM2 : 2 ≤ M := le_max_right N 2
  have hM2_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  have hM_gt : 1 / ε < (M : ℝ) := hN.trans_le (Nat.cast_le.mpr (le_max_left N 2))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let t : Fin 2 → ℝ := ![2, 4 * (M : ℝ)]
  let f : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let g : Fin 2 → ℝ := ![1, 2 * (M : ℝ) + 1]
  let H : ℝ := 2 * (M : ℝ) + 1
  have h0 : portfolioVal 0 t f {0} = 1 := by
    rw [portfolioVal_singleton]; norm_num [t, f]
  have h1 : portfolioVal 0 t f {1} = 2 * (M : ℝ) := by
    rw [portfolioVal_singleton]; dsimp only [t, f]; norm_num; ring
  have hgreedy : ellisMarginalGreedy t f g H = {0} := by
    refine ellisMarginalGreedy_two_schools (by simp [g, H]) (by simp [g, H]) (by simp [g, H]) ?_
    rw [h0, h1, portfolioVal_empty]
    simp only [sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, div_one, g]
    rw [div_lt_one (by linarith)]; linarith
  have hopt : IsOptimalPortfolio 0 t f g H {1} := by
    rw [isOptimalPortfolio_iff]
    refine ⟨by rw [isFeasiblePortfolio_iff, Finset.sum_singleton]; norm_num [g, H], fun Y hY ↦ ?_⟩
    rw [isFeasiblePortfolio_iff] at hY
    have hcases : Y = ∅ ∨ Y = {0} ∨ Y = {1} := by
      by_cases h0Y : (0 : Fin 2) ∈ Y <;> by_cases h1Y : (1 : Fin 2) ∈ Y
      · have hsub : ({0, 1} : Finset (Fin 2)) ⊆ Y := fun i hi ↦ by fin_cases i <;> simp_all
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := g) hsub fun i _ _ ↦ by
          fin_cases i
          · norm_num [g]
          · norm_num [g]; positivity
        rw [Finset.sum_pair (by decide)] at hsum; norm_num [g, H] at hsum hY; linarith
      · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp_all))
      · exact Or.inr (Or.inr (by ext i; fin_cases i <;> simp_all))
      · exact Or.inl (by ext i; fin_cases i <;> simp_all)
    rcases hcases with rfl | rfl | rfl
    · rw [portfolioVal_empty, h1]; positivity
    · rw [h0, h1]; linarith
    · exact le_rfl
  refine ⟨t, f, g, H, by dsimp only [H]; positivity,
    fun j ↦ by
      fin_cases j
      · norm_num [t]
      · norm_num [t]; omega,
    fun i j hij ↦ by
      have hMle : (2 : ℝ) ≤ 4 * (M : ℝ) := by linarith
      fin_cases i
      · fin_cases j <;> simp [t, hMle]
      · fin_cases j
        · simp at hij
        · simp [t],
    fun j ↦ by fin_cases j <;> norm_num [f],
    fun j ↦ by
      fin_cases j
      · norm_num [g, H]
      · norm_num [g, H]; positivity,
    by simp [Fin.sum_univ_two, g, H],
    {1}, hopt, by rw [h1]; positivity, ?_⟩
  rw [hgreedy, h0, h1]
  have h1eps : 1 < ε * (M : ℝ) := (div_lt_iff₀' hε).mp hM_gt
  nlinarith

end MarginalGreedy

/-! ### 2. Linear Knapsack Surrogate and Tightness -/

section KnapsackSurrogate

variable {m : ℕ}

/-- Optimality for the linear knapsack surrogate of Ellis's problem (Section 4.1): `Y` is
budget-feasible (`∑ j ∈ Y, g j ≤ H`) and maximizes `∑ j ∈ Y, f j * t j`. -/
def IsKnapsackSurrogateOptimal (t f g : Fin m → ℝ) (H : ℝ) (Y : Finset (Fin m)) : Prop :=
  IsFeasiblePortfolio g H Y ∧
    ∀ Z : Finset (Fin m), IsFeasiblePortfolio g H Z → ∑ j ∈ Z, f j * t j ≤ ∑ j ∈ Y, f j * t j
/-- Definitional formula for `IsKnapsackSurrogateOptimal`. -/
theorem isKnapsackSurrogateOptimal_def (t f g : Fin m → ℝ) (H : ℝ) (Y : Finset (Fin m)) :
    IsKnapsackSurrogateOptimal t f g H Y = (IsFeasiblePortfolio g H Y ∧
      ∀ Z : Finset (Fin m), IsFeasiblePortfolio g H Z →
        ∑ j ∈ Z, f j * t j ≤ ∑ j ∈ Y, f j * t j) := rfl
@[simp, grind =] theorem isKnapsackSurrogateOptimal_iff (t f g : Fin m → ℝ) (H : ℝ)
    (Y : Finset (Fin m)) : IsKnapsackSurrogateOptimal t f g H Y ↔
      IsFeasiblePortfolio g H Y ∧ ∀ Z : Finset (Fin m),
        IsFeasiblePortfolio g H Z → ∑ j ∈ Z, f j * t j ≤ ∑ j ∈ Y, f j * t j := Iff.rfl

private lemma portfolioVal_le_sum_mul {t f : Fin m → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (X : Finset (Fin m)) :
    portfolioVal 0 t f X ≤ ∑ j ∈ X, f j * t j := by
  rw [portfolioVal_def, zero_mul, zero_add]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  refine mul_le_of_le_one_right (mul_nonneg (hf j).1 (ht j)) ?_
  exact Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hf i).2) fun i _ ↦ by linarith [(hf i).1]

/-- **`(1 / (m - 1))`-approximation guarantee for the linear knapsack surrogate**: when
`0 ≤ t_j`, `0 ≤ f_j ≤ 1`, and `H < ∑ g_j` (so any feasible portfolio has cardinality at most
`m - 1`), any optimal surrogate solution `Y` satisfies `v(X) ≤ (m - 1) * v(Y)` for every feasible
portfolio `X`. -/
theorem knapsackSurrogate_approx {t f g : Fin m → ℝ} {H : ℝ} {Y X : Finset (Fin m)}
    (ht : ∀ j, 0 ≤ t j) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hlt : H < ∑ j : Fin m, g j)
    (hY : IsKnapsackSurrogateOptimal t f g H Y) (hX : IsFeasiblePortfolio g H X) :
    portfolioVal 0 t f X ≤ ((m - 1 : ℕ) : ℝ) * portfolioVal 0 t f Y := by
  have hY_ne_univ : Y ≠ Finset.univ := fun huniv ↦ by
    have hfeas := (isKnapsackSurrogateOptimal_iff t f g H Y).mp hY |>.1
    rw [isFeasiblePortfolio_iff, huniv] at hfeas; linarith
  have hY_card : Y.card ≤ m - 1 := by
    have hlt_card : Y.card < m := by
      simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hY_ne_univ)
    omega
  have hY_nonneg : 0 ≤ portfolioVal 0 t f Y := portfolioVal_nonneg hf le_rfl ht Y
  have hmono := portfolioVal_monotone (t₀ := 0) hf ht
  have hsum_le : ∑ j ∈ Y, f j * t j ≤ (Y.card : ℝ) * portfolioVal 0 t f Y := by
    have hpt : ∀ j ∈ Y, f j * t j ≤ portfolioVal 0 t f Y := fun j hj ↦ by
      have hsing : portfolioVal 0 t f {j} = f j * t j := by rw [portfolioVal_singleton]; ring
      exact hsing ▸ hmono (Finset.singleton_subset_iff.mpr hj)
    calc ∑ j ∈ Y, f j * t j ≤ ∑ _j ∈ Y, portfolioVal 0 t f Y := Finset.sum_le_sum hpt
      _ = (Y.card : ℝ) * portfolioVal 0 t f Y := by simp
  calc portfolioVal 0 t f X
      ≤ ∑ j ∈ X, f j * t j := portfolioVal_le_sum_mul ht hf X
    _ ≤ ∑ j ∈ Y, f j * t j := hY.2 X hX
    _ ≤ (Y.card : ℝ) * portfolioVal 0 t f Y := hsum_le
    _ ≤ ((m - 1 : ℕ) : ℝ) * portfolioVal 0 t f Y :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hY_card) hY_nonneg

/-- Ratio form of `knapsackSurrogate_approx`: for `2 ≤ m` and `0 < v(X)`,
`1 / (m - 1) ≤ v(Y) / v(X)`. -/
theorem knapsackSurrogate_approx_ratio (hm : 2 ≤ m) {t f g : Fin m → ℝ} {H : ℝ}
    {Y X : Finset (Fin m)} (ht : ∀ j, 0 ≤ t j) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    (hlt : H < ∑ j : Fin m, g j) (hY : IsKnapsackSurrogateOptimal t f g H Y)
    (hX : IsFeasiblePortfolio g H X) (hXpos : 0 < portfolioVal 0 t f X) :
    1 / ((m - 1 : ℕ) : ℝ) ≤ portfolioVal 0 t f Y / portfolioVal 0 t f X := by
  have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have happrox := knapsackSurrogate_approx ht hf hlt hY hX
  rw [div_le_div_iff₀ hm1 hXpos]; linarith

/-- Probabilistic random-utility form of `knapsackSurrogate_approx`. -/
theorem knapsackSurrogate_approx_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t g : Fin m → ℝ} {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (ht : ∀ j, 0 ≤ t j) {H : ℝ} (hlt : H < ∑ j : Fin m, g j)
    {Y X : Finset (Fin m)} (hY : IsKnapsackSurrogateOptimal t (fun j ↦ (f j : ℝ)) g H Y)
    (hX : IsFeasiblePortfolio g H X) :
    portfolioValRV P 0 t Z X ≤ ((m - 1 : ℕ) : ℝ) * portfolioValRV P 0 t Z Y := by
  rw [portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht X,
    portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht Y]
  exact knapsackSurrogate_approx ht (fun j ↦ (f j).2) hlt hY hX

/-- Admission probabilities for Example  (`m` schools). -/
noncomputable def knapsackHeuristicEllisF (m : ℕ) (j : Fin m) : ℝ :=
  if j.1 < m - 1 then 1 else 1 / ((m - 1 : ℕ) : ℝ)
/-- Definitional formula for `knapsackHeuristicEllisF`. -/
theorem knapsackHeuristicEllisF_def (m : ℕ) (j : Fin m) :
    knapsackHeuristicEllisF m j = if j.1 < m - 1 then 1 else 1 / ((m - 1 : ℕ) : ℝ) := rfl

/-- School utilities for Example  (`m` schools). -/
noncomputable def knapsackHeuristicEllisT (m : ℕ) (j : Fin m) : ℝ :=
  if j.1 < m - 1 then 1 / ((m - 1 : ℕ) : ℝ) else ((m - 1 : ℕ) : ℝ)
/-- Definitional formula for `knapsackHeuristicEllisT`. -/
theorem knapsackHeuristicEllisT_def (m : ℕ) (j : Fin m) :
    knapsackHeuristicEllisT m j =
      if j.1 < m - 1 then 1 / ((m - 1 : ℕ) : ℝ) else ((m - 1 : ℕ) : ℝ) := rfl

/-- Application costs for Example  (`m` schools). -/
noncomputable def knapsackHeuristicEllisG (m : ℕ) (j : Fin m) : ℝ :=
  if j.1 < m - 1 then 1 else ((m - 1 : ℕ) : ℝ)
/-- Definitional formula for `knapsackHeuristicEllisG`. -/
theorem knapsackHeuristicEllisG_def (m : ℕ) (j : Fin m) :
    knapsackHeuristicEllisG m j = if j.1 < m - 1 then 1 else ((m - 1 : ℕ) : ℝ) := rfl

/-- **Tightness of the `1 / (m - 1)` knapsack-surrogate bound**:
for every `m ≥ 2` and `H = m - 1`, all standing market assumptions hold, both
`Y = {0, ..., m - 2}` and `X = {m - 1}` achieve surrogate objective `∑ j, f j * t j = 1` and are
surrogate-optimal (`IsKnapsackSurrogateOptimal`), `v(Y) = 1 / (m - 1)`, `X` is optimal for
Ellis's problem with `v(X) = 1`, and `v(Y) / v(X) = 1 / (m - 1)`. -/
theorem knapsackHeuristicEllis_tight {m : ℕ} (hm : 2 ≤ m) :
    let t := knapsackHeuristicEllisT m
    let f := knapsackHeuristicEllisF m
    let g := knapsackHeuristicEllisG m
    let H : ℝ := ((m - 1 : ℕ) : ℝ)
    let Y : Finset (Fin m) := Finset.univ.filter (fun j ↦ j.1 < m - 1)
    let X : Finset (Fin m) := {⟨m - 1, by omega⟩}
    (0 < H ∧ (∀ j, 0 < t j) ∧ Monotone t ∧ (∀ j, 0 < f j ∧ f j ≤ 1) ∧
      (∀ j, 0 < g j ∧ g j ≤ H) ∧ H < ∑ j, g j) ∧
    (∑ j ∈ Y, f j * t j = 1) ∧
    (∑ j ∈ X, f j * t j = 1) ∧
    IsKnapsackSurrogateOptimal t f g H Y ∧
    IsKnapsackSurrogateOptimal t f g H X ∧
    IsOptimalPortfolio 0 t f g H X ∧
    portfolioVal 0 t f Y = 1 / ((m - 1 : ℕ) : ℝ) ∧
    portfolioVal 0 t f X = 1 ∧
    portfolioVal 0 t f Y / portfolioVal 0 t f X = 1 / ((m - 1 : ℕ) : ℝ) := by
  intro t f g H Y X
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hm1_ge : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
  have ht_pos : ∀ j, 0 < t j := fun j ↦ by
    dsimp only [t]; rw [knapsackHeuristicEllisT_def]; split_ifs <;> positivity
  have ht_mono : Monotone t := fun i j hij ↦ by
    dsimp only [t]; rw [knapsackHeuristicEllisT_def, knapsackHeuristicEllisT_def]
    split_ifs with hi hj hj
    · exact le_rfl
    · rw [div_le_iff₀ hm1_pos]; exact one_le_mul_of_one_le_of_one_le hm1_ge hm1_ge
    · omega
    · exact le_rfl
  have hf_bounds : ∀ j, 0 < f j ∧ f j ≤ 1 := fun j ↦ by
    dsimp only [f]; rw [knapsackHeuristicEllisF_def]; split_ifs
    · exact ⟨zero_lt_one, le_rfl⟩
    · exact ⟨div_pos zero_lt_one hm1_pos, (div_le_one hm1_pos).mpr hm1_ge⟩
  have hg_bounds : ∀ j, 0 < g j ∧ g j ≤ H := fun j ↦ by
    dsimp only [g, H]; rw [knapsackHeuristicEllisG_def]; split_ifs
    · exact ⟨zero_lt_one, hm1_ge⟩
    · exact ⟨hm1_pos, le_rfl⟩
  have hft_lt : ∀ j : Fin m, j.1 < m - 1 → f j * t j = 1 / ((m - 1 : ℕ) : ℝ) := fun j hj ↦ by
    dsimp only [f, t]; rw [knapsackHeuristicEllisF_def, knapsackHeuristicEllisT_def]
    simp only [hj, ↓reduceIte, one_mul]
  have hft_last : f ⟨m - 1, by omega⟩ * t ⟨m - 1, by omega⟩ = 1 := by
    dsimp only [f, t]; rw [knapsackHeuristicEllisF_def, knapsackHeuristicEllisT_def]
    split_ifs with h1
    · exfalso; simp at h1
    · field_simp [hm1_pos.ne']
  have hft_nonneg : ∀ j : Fin m, 0 ≤ f j * t j := fun j ↦
    mul_nonneg (hf_bounds j).1.le (ht_pos j).le
  have hY_card : Y.card = m - 1 := by
    have hbij : Y.image (fun j : Fin m ↦ j.1) = Finset.range (m - 1) := by
      ext k; simp only [Y, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨j, hj, hk⟩ ↦ hk ▸ hj, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
    rw [← Finset.card_image_of_injOn (fun _ _ _ _ h ↦ Fin.ext h), hbij, Finset.card_range]
  have hlast_notY : (⟨m - 1, by omega⟩ : Fin m) ∉ Y := by simp [Y]
  have hY_ins : insert (⟨m - 1, by omega⟩ : Fin m) Y = Finset.univ := by
    ext j; simp only [Finset.mem_insert, Finset.mem_univ, Y, Finset.mem_filter, true_and, iff_true]
    by_cases hj : j.1 < m - 1
    · exact Or.inr hj
    · exact Or.inl (Fin.ext (show j.1 = m - 1 by have := j.isLt; omega))
  have hg_sum_Y : ∑ j ∈ Y, g j = H := by
    have heq : ∑ j ∈ Y, g j = ∑ _j ∈ Y, (1 : ℝ) := Finset.sum_congr rfl fun j hj ↦ by
      dsimp only [g]; rw [knapsackHeuristicEllisG_def]
      split_ifs with h
      · rfl
      · exact absurd (Finset.mem_filter.mp hj).2 h
    rw [heq]; simp [hY_card, H]
  have hg_last : g ⟨m - 1, by omega⟩ = H := by
    dsimp only [g, H]; rw [knapsackHeuristicEllisG_def]
    split_ifs with h
    · exfalso; simp at h
    · rfl
  have hsum_gt : H < ∑ j : Fin m, g j := by
    rw [← hY_ins, Finset.sum_insert hlast_notY, hg_sum_Y, hg_last]
    linarith [hm1_pos]
  have hY_sum : ∑ j ∈ Y, f j * t j = 1 := by
    have heq : ∑ j ∈ Y, f j * t j = ∑ _j ∈ Y, (1 / ((m - 1 : ℕ) : ℝ)) :=
      Finset.sum_congr rfl fun j hj ↦ hft_lt j (Finset.mem_filter.mp hj).2
    rw [heq, Finset.sum_const, nsmul_eq_mul, hY_card]
    field_simp [hm1_pos.ne']
  have hX_sum : ∑ j ∈ X, f j * t j = 1 := by
    dsimp only [X]; rw [Finset.sum_singleton, hft_last]
  have hsurr : IsKnapsackSurrogateOptimal t f g H Y := by
    rw [isKnapsackSurrogateOptimal_iff]
    refine ⟨by rw [isFeasiblePortfolio_iff, hg_sum_Y], fun Z hZ ↦ ?_⟩
    rw [isFeasiblePortfolio_iff] at hZ
    by_cases hlast : (⟨m - 1, by omega⟩ : Fin m) ∈ Z
    · have hZ_eq : Z = {⟨m - 1, by omega⟩} := by
        ext i; refine ⟨fun hi ↦ ?_, fun hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hlast⟩
        by_contra hine
        have hpair : ({⟨m - 1, by omega⟩, i} : Finset (Fin m)) ⊆ Z := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hlast
          · rw [Finset.mem_singleton.mp hx]; exact hi
        have hcost := Finset.sum_le_sum_of_subset_of_nonneg (f := g) hpair
          fun x _ _ ↦ (hg_bounds x).1.le
        rw [Finset.sum_pair (fun he ↦ hine (Finset.mem_singleton.mpr he.symm)), hg_last] at hcost
        linarith [(hg_bounds i).1]
      rw [hZ_eq, Finset.sum_singleton, hft_last, hY_sum]
    · have hZY : Z ⊆ Y := fun i hi ↦ by
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
        have hine : i.1 ≠ m - 1 := fun he ↦ hlast (Fin.ext (b := ⟨m - 1, by omega⟩) he ▸ hi)
        have := i.isLt; omega
      rw [hY_sum]
      calc ∑ j ∈ Z, f j * t j
          ≤ ∑ j ∈ Y, f j * t j := Finset.sum_le_sum_of_subset_of_nonneg hZY fun i _ _ ↦ hft_nonneg i
        _ = 1 := hY_sum
  have hsurrX : IsKnapsackSurrogateOptimal t f g H X := by
    rw [isKnapsackSurrogateOptimal_iff]
    refine ⟨by dsimp only [X]; rw [isFeasiblePortfolio_iff, Finset.sum_singleton, hg_last],
      fun Z hZ ↦ ?_⟩
    rw [hX_sum, ← hY_sum]
    exact hsurr.2 Z hZ
  have hvX : portfolioVal 0 t f X = 1 := by
    dsimp only [X]; rw [portfolioVal_singleton, mul_zero, zero_add, hft_last]
  have hvY : portfolioVal 0 t f Y = 1 / ((m - 1 : ℕ) : ℝ) := by
    let lastY : Fin m := ⟨m - 2, by omega⟩
    have hlastY_val : lastY.1 = m - 2 := rfl
    have hlastY_lt : lastY.1 < m - 1 := by omega
    have hlastY_mem : lastY ∈ Y := by simp [Y, hlastY_lt]
    have ht_lt : ∀ {j : Fin m}, j.1 < m - 1 → t j = 1 / ((m - 1 : ℕ) : ℝ) := fun hj ↦ by
      dsimp only [t]; rw [knapsackHeuristicEllisT_def]
      simp only [hj, ↓reduceIte]
    have hf_lt : ∀ {j : Fin m}, j.1 < m - 1 → f j = 1 := fun hj ↦ by
      dsimp only [f]; rw [knapsackHeuristicEllisF_def]
      simp only [hj, ↓reduceIte]
    rw [portfolioVal_def, zero_mul, zero_add, Finset.sum_eq_single_of_mem lastY hlastY_mem]
    · have hfilt_empty : Y.filter
          (fun i ↦ t lastY < t i ∨ (t lastY = t i ∧ lastY < i)) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hi hrel
        have hi_lt := (Finset.mem_filter.mp hi).2
        have ht_eq : t lastY = t i := by rw [ht_lt hlastY_lt, ht_lt hi_lt]
        rcases hrel with hlt | ⟨_, hlt⟩
        · linarith
        · rw [Fin.lt_def] at hlt; omega
      rw [hfilt_empty, Finset.prod_empty, mul_one, hf_lt hlastY_lt, ht_lt hlastY_lt, one_mul]
    · intro j hj hne
      have hj_lt := (Finset.mem_filter.mp hj).2
      have hne_val : j.1 ≠ m - 2 := fun he ↦ hne (Fin.ext (by omega))
      have hlast_in : lastY ∈ Y.filter (fun i ↦ t j < t i ∨ (t j = t i ∧ j < i)) := by
        rw [Finset.mem_filter]
        refine ⟨hlastY_mem, Or.inr ⟨?_, ?_⟩⟩
        · rw [ht_lt hj_lt, ht_lt hlastY_lt]
        · rw [Fin.lt_def]; omega
      have hprod0 : ∏ i ∈ Y with (t j < t i ∨ (t j = t i ∧ j < i)), (1 - f i) = 0 :=
        Finset.prod_eq_zero hlast_in (by rw [hf_lt hlastY_lt, sub_self])
      rw [hprod0, mul_zero]
  have hopt : IsOptimalPortfolio 0 t f g H X := by
    rw [isOptimalPortfolio_iff]
    refine ⟨by dsimp only [X]; rw [isFeasiblePortfolio_iff, Finset.sum_singleton]
               exact (hg_bounds _).2, fun Z hZ ↦ ?_⟩
    rw [hvX]
    by_cases hlast : (⟨m - 1, by omega⟩ : Fin m) ∈ Z
    · have hZ_eq : Z = {⟨m - 1, by omega⟩} := by
        ext i; refine ⟨fun hi ↦ ?_, fun hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hlast⟩
        by_contra hine
        have hpair : ({⟨m - 1, by omega⟩, i} : Finset (Fin m)) ⊆ Z := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hlast
          · rw [Finset.mem_singleton.mp hx]; exact hi
        rw [isFeasiblePortfolio_iff] at hZ
        have hcost := Finset.sum_le_sum_of_subset_of_nonneg (f := g) hpair
          fun x _ _ ↦ (hg_bounds x).1.le
        rw [Finset.sum_pair (fun he ↦ hine (Finset.mem_singleton.mpr he.symm)), hg_last] at hcost
        linarith [(hg_bounds i).1]
      rw [hZ_eq, portfolioVal_singleton, mul_zero, zero_add, hft_last]
    · have hZY : Z ⊆ Y := fun i hi ↦ by
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
        have hine : i.1 ≠ m - 1 := fun he ↦ hlast (Fin.ext (b := ⟨m - 1, by omega⟩) he ▸ hi)
        have := i.isLt; omega
      calc portfolioVal 0 t f Z
          ≤ portfolioVal 0 t f Y :=
            portfolioVal_monotone (fun j ↦ ⟨(hf_bounds j).1.le, (hf_bounds j).2⟩)
              (fun j ↦ (ht_pos j).le) hZY
        _ = 1 / ((m - 1 : ℕ) : ℝ) := hvY
        _ ≤ 1 := (div_le_one hm1_pos).mpr hm1_ge
  exact ⟨⟨hm1_pos, ht_pos, ht_mono, hf_bounds, hg_bounds, hsum_gt⟩,
    hY_sum, hX_sum, hsurr, hsurrX, hopt, hvY, hvX, by rw [hvY, hvX, div_one]⟩

end KnapsackSurrogate

end Papers.arxiv_2205_01869
