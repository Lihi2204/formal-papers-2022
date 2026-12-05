module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuguang Gao, Khaled Alshehri, John R.
   Birge, "Quantification of Market Power Mitigation via Efficient Aggregation of Distributed
   Energy Resources", arXiv:2209.07020, https://arxiv.org/abs/2209.07020. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07020.Basic
public import Papers.arxiv_2209_07020.FullParticipation
public import Papers.arxiv_2209_07020.NoParticipationUtility
public import Papers.arxiv_2209_07020.NoParticipationStrategic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Illustrative Example (`arxiv-2209.07020`, Section VI)

Complete formalization of Section VI (`example3.tex:1-13`) and the companion Figure 4 caption
claims (`CDC22-arXiv.tex:594-599`) of `arXiv:2209.07020`, under standard Lean axioms.

## Main declarations

- `PowerMarket.illustrativeMarket`: the parametric two-prosumer, `N`-generator electricity market
  with `a_i = -1/10`, `b_i = 10`, `C = ![10, 30]`, and `α = 5`.
- `PowerMarket.illustrativeMarket_marginalAtCapacity`,
  `PowerMarket.illustrativeMarket_zTruthfulFull`,
  `PowerMarket.illustrativeMarket_supplyThreshold`: closed-form marginal utilities at capacity,
  truthful full-participation net purchases, and no-participation entry thresholds.
- `PowerMarket.illustrativeMarket_isNoPartFixedPoint`,
  `PowerMarket.illustrativeMarket_fixedPoint_unique`,
  `PowerMarket.illustrativeMarket_isAdmissible`: global uniqueness of the positive
  no-participation strategic fixed point `y^{SN} = 15 N / (N + 1)` and satisfaction of
  Assumption 1 for all `0 < N`.
- `PowerMarket.illustrativeMarket_priceTruthful`,
  `PowerMarket.illustrativeMarket_welfareTruthfulFull`,
  `PowerMarket.illustrativeMarket_priceStrategicFull`,
  `PowerMarket.illustrativeMarket_welfareStrategicFull`,
  `PowerMarket.illustrativeMarket_welfareTruthfulNoPart`,
  `PowerMarket.illustrativeMarket_priceStrategicNoPart`,
  `PowerMarket.illustrativeMarket_welfareStrategicNoPart`: exact closed-form equilibrium prices
  and social welfares across all four market setups.
- `PowerMarket.illustrativeMarket_full_generator_nash`,
  `PowerMarket.illustrativeMarket_generator_nash`: unconditional Cournot–Nash optimality of the
  symmetric strategic generator profiles under both full and no prosumer participation.
- `PowerMarket.illustrativeMarket_tendsto_welfareStrategicNoPart`,
  `PowerMarket.illustrativeMarket_tendsto_welfareStrategicFull`,
  `PowerMarket.illustrativeMarket_tendsto_priceStrategicNoPart`,
  `PowerMarket.illustrativeMarket_tendsto_priceStrategicFull`: asymptotic convergence as `N → ∞`
  of strategic social welfares to truthful social welfares and strategic prices to `α = 5`.
- `PowerMarket.illustrativeMarket_price_order_repaired`,
  `PowerMarket.erratum_example3_item3_false`: proof of the true strict price hierarchy
  `5 = α < λ^S < λ^{SN}` and refutation of the reversed inequality printed in item 3.
- `PowerMarket.illustrativeMarket_mitigation_strict`,
  `PowerMarket.illustrativeMarket_welfare_strict_inequalities`: strict market-power mitigation
  `𝒲^T - 𝒲^S < 𝒲^{TN} - 𝒲^{SN}` and strict versions of all social welfare comparisons for `0 < N`.

## Source correspondence

- `\label{sec:ex}` (`CDC22-arXiv.tex:651-652`, `example3.tex:2-7`): `illustrativeMarket`,
  `illustrativeMarket_marginalAtCapacity`, `illustrativeMarket_zTruthfulFull`,
  `illustrativeMarket_supplyThreshold`, `illustrativeMarket_fixedPoint_unique`,
  `illustrativeMarket_isAdmissible`, `illustrativeMarket_prosumer_zero_demand_pos`.
- `\label{sec:ex}` Outcome 1 (`example3.tex:9`) and `\label{numerical3}` (`CDC22-arXiv.tex:597`):
  `illustrativeMarket_tendsto_welfareStrategicNoPart`,
  `illustrativeMarket_tendsto_welfareStrategicFull`.
- `\label{sec:ex}` Outcome 2 (`example3.tex:10`) and `\label{numerical3}` (`CDC22-arXiv.tex:597`):
  `illustrativeMarket_tendsto_priceStrategicNoPart`,
  `illustrativeMarket_tendsto_priceStrategicFull`.
- `\label{sec:ex}` Outcome 3 (`example3.tex:11`) vs. `\label{numerical3}` (`CDC22-arXiv.tex:597`):
  `illustrativeMarket_price_order_repaired`, `erratum_example3_item3_false`,
  `erratum_example3_item3_counterexample_one`.
- `\label{sec:ex}` Outcome 4 (`example3.tex:12`) and `\label{numerical3}` (`CDC22-arXiv.tex:597`):
  `illustrativeMarket_welfare_loss_full`, `illustrativeMarket_welfare_loss_noPart`,
  `illustrativeMarket_mitigation_strict`, `illustrativeMarket_welfare_strict_inequalities`.
-/

namespace Papers.arxiv_2209_07020

public section

noncomputable section

open scoped BigOperators

namespace PowerMarket

/-! ### 1. Parametric Market Definition and Primitives -/

/-- Two-prosumer, `N`-generator illustrative electricity market with quadratic utility
coefficients `a_i = -1/10`, linear utility coefficients `b_i = 10`, prosumer capacities
`C_0 = 10` and `C_1 = 30`, and marginal generation cost `α = 5`. -/
def illustrativeMarket (N : ℕ) : PowerMarket 2 N where
  a := fun _ ↦ -(1 / 10 : ℝ)
  b := fun _ ↦ (10 : ℝ)
  C := ![10, 30]
  α := 5

theorem illustrativeMarket_def (N : ℕ) :
    illustrativeMarket N = ⟨fun _ ↦ -(1 / 10 : ℝ), fun _ ↦ (10 : ℝ), ![10, 30], 5⟩ := by rfl

@[simp]
theorem illustrativeMarket_a (N : ℕ) (i : Fin 2) :
    (illustrativeMarket N).a i = -(1 / 10 : ℝ) := by rfl

@[simp]
theorem illustrativeMarket_b (N : ℕ) (i : Fin 2) :
    (illustrativeMarket N).b i = 10 := by rfl

theorem illustrativeMarket_C_def (N : ℕ) :
    (illustrativeMarket N).C = ![10, 30] := by rfl

@[simp]
theorem illustrativeMarket_C_zero (N : ℕ) :
    (illustrativeMarket N).C 0 = 10 := by rfl

@[simp]
theorem illustrativeMarket_C_one (N : ℕ) :
    (illustrativeMarket N).C 1 = 30 := by rfl

@[simp]
theorem illustrativeMarket_α (N : ℕ) :
    (illustrativeMarket N).α = 5 := by rfl

/-- Aggregate prosumer generation capacity `C_0 + C_1 = 40` in `illustrativeMarket N`. -/
theorem illustrativeMarket_totalCapacity (N : ℕ) :
    (illustrativeMarket N).totalCapacity = 40 := by
  rw [totalCapacity_def, Fin.sum_univ_two]; norm_num

/-- Each prosumer in `illustrativeMarket N` has demand slope sensitivity `-1 / (2 a_i) = 5`. -/
theorem illustrativeMarket_sensitivity (N : ℕ) (i : Fin 2) :
    (illustrativeMarket N).sensitivity i = 5 := by
  rw [sensitivity_apply, illustrativeMarket_a]; norm_num

/-- Autarky reference welfare `𝒲_0 = u_0(10) + u_1(30) = 90 + 210 = 300`. -/
theorem illustrativeMarket_welfareZero (N : ℕ) :
    (illustrativeMarket N).welfareZero = 300 := by
  rw [welfareZero_def, Fin.sum_univ_two, prosumerUtility_apply, prosumerUtility_apply]; norm_num

/-- Marginal utility at capacity for prosumer `0` equals `8`. -/
theorem illustrativeMarket_marginalAtCapacity_zero (N : ℕ) :
    (illustrativeMarket N).marginalAtCapacity 0 = 8 := by
  rw [marginalAtCapacity_apply]; norm_num

/-- Marginal utility at capacity for prosumer `1` equals `4`. -/
theorem illustrativeMarket_marginalAtCapacity_one (N : ℕ) :
    (illustrativeMarket N).marginalAtCapacity 1 = 4 := by
  rw [marginalAtCapacity_apply]; norm_num

/-- Marginal utilities at capacity bracket the generator marginal cost `α = 5`:
prosumer `0` satisfies `2 a_0 C_0 + b_0 = 8 > α`, whereas prosumer `1` satisfies
`2 a_1 C_1 + b_1 = 4 < α`. -/
theorem illustrativeMarket_marginalAtCapacity (N : ℕ) :
    (illustrativeMarket N).marginalAtCapacity 0 = 8 ∧
      (illustrativeMarket N).α < (illustrativeMarket N).marginalAtCapacity 0 ∧
      (illustrativeMarket N).marginalAtCapacity 1 = 4 ∧
      (illustrativeMarket N).marginalAtCapacity 1 < (illustrativeMarket N).α := by
  rw [illustrativeMarket_marginalAtCapacity_zero, illustrativeMarket_marginalAtCapacity_one,
    illustrativeMarket_α]
  norm_num

/-- Prosumers in `illustrativeMarket N` are indexed in decreasing order of marginal utility at
capacity (`8 ≥ 4`). -/
theorem illustrativeMarket_antitone_marginalAtCapacity (N : ℕ) :
    Antitone (illustrativeMarket N).marginalAtCapacity := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
  · exact le_rfl
  · change (illustrativeMarket N).marginalAtCapacity 1 ≤
      (illustrativeMarket N).marginalAtCapacity 0
    rw [illustrativeMarket_marginalAtCapacity_zero, illustrativeMarket_marginalAtCapacity_one]
    norm_num
  · exact absurd hij (by decide)
  · exact le_rfl

/-- At the truthful price `α = 5`, only prosumer `0` has marginal utility strictly above `α`. -/
theorem illustrativeMarket_activeProsumersAtPrice_alpha (N : ℕ) :
    (illustrativeMarket N).activeProsumersAtPrice (illustrativeMarket N).α = {0} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [mem_activeProsumersAtPrice_iff, illustrativeMarket_marginalAtCapacity_zero,
      illustrativeMarket_α]; norm_num
  · by_contra h0
    have hi1 : i = 1 := by omega
    rw [hi1, mem_activeProsumersAtPrice_iff, illustrativeMarket_marginalAtCapacity_one,
      illustrativeMarket_α] at hi
    linarith

/-! ### 2. Thresholds, Unique No-Participation Fixed Point, and Admissibility -/

/-- Under truthful full participation, prosumer `0` purchases `z_0^T = 15`. -/
theorem illustrativeMarket_zTruthfulFull_zero (N : ℕ) :
    (illustrativeMarket N).zTruthfulFull 0 = 15 := by
  rw [zTruthfulFull_apply]; norm_num

/-- Under truthful full participation, prosumer `1` sells `5` units (`z_1^T = -5`). -/
theorem illustrativeMarket_zTruthfulFull_one (N : ℕ) :
    (illustrativeMarket N).zTruthfulFull 1 = -5 := by
  rw [zTruthfulFull_apply]; norm_num

/-- Aggregate truthful full-participation supply equals `y^T = 15 + (-5) = 10`. -/
theorem illustrativeMarket_totalSupplyTruthfulFull (N : ℕ) :
    (illustrativeMarket N).totalSupplyTruthfulFull = 10 := by
  rw [← (illustrativeMarket N).sum_zTruthfulFull, Fin.sum_univ_two,
    illustrativeMarket_zTruthfulFull_zero, illustrativeMarket_zTruthfulFull_one]; norm_num

/-- Combined truthful full-participation net purchases and aggregate supply. -/
theorem illustrativeMarket_zTruthfulFull (N : ℕ) :
    (illustrativeMarket N).zTruthfulFull 0 = 15 ∧
      (illustrativeMarket N).zTruthfulFull 1 = -5 ∧
      (illustrativeMarket N).totalSupplyTruthfulFull = 10 :=
  ⟨illustrativeMarket_zTruthfulFull_zero N, illustrativeMarket_zTruthfulFull_one N,
    illustrativeMarket_totalSupplyTruthfulFull N⟩

/-- Entry supply threshold for prosumer `0` in the no-participation model is `y^0 = 0`. -/
theorem illustrativeMarket_supplyThreshold_zero (N : ℕ) :
    (illustrativeMarket N).supplyThreshold 0 = 0 := by
  rw [supplyThreshold_apply, Fin.sum_univ_two, illustrativeMarket_marginalAtCapacity_zero,
    illustrativeMarket_marginalAtCapacity_one]; norm_num

/-- Entry supply threshold for prosumer `1` in the no-participation model is `y^1 = 20`. -/
theorem illustrativeMarket_supplyThreshold_one (N : ℕ) :
    (illustrativeMarket N).supplyThreshold 1 = 20 := by
  rw [supplyThreshold_apply, Fin.sum_univ_two, illustrativeMarket_marginalAtCapacity_zero,
    illustrativeMarket_marginalAtCapacity_one]; norm_num

/-- Combined entry supply thresholds `(y^0, y^1) = (0, 20)`. -/
theorem illustrativeMarket_supplyThreshold (N : ℕ) :
    (illustrativeMarket N).supplyThreshold 0 = 0 ∧
      (illustrativeMarket N).supplyThreshold 1 = 20 :=
  ⟨illustrativeMarket_supplyThreshold_zero N, illustrativeMarket_supplyThreshold_one N⟩

/-- For any positive total supply `0 < y ≤ 20`, prosumer `0` is the unique active buyer. -/
theorem illustrativeMarket_activeProsumers_of_le_twenty (N : ℕ) {y : ℝ}
    (hy0 : 0 < y) (hy20 : y ≤ 20) :
    (illustrativeMarket N).activeProsumers y = {0} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [mem_activeProsumers_iff, illustrativeMarket_supplyThreshold_zero]; exact hy0
  · by_contra h0
    have hi1 : i = 1 := by omega
    rw [hi1, mem_activeProsumers_iff, illustrativeMarket_supplyThreshold_one] at hi
    linarith

/-- For any total supply `20 < y`, both prosumers are active buyers. -/
theorem illustrativeMarket_activeProsumers_of_gt_twenty (N : ℕ) {y : ℝ} (hy20 : 20 < y) :
    (illustrativeMarket N).activeProsumers y = Finset.univ := by
  rw [Finset.eq_univ_iff_forall, Fin.forall_fin_two]
  exact ⟨(mem_activeProsumers_iff _ y 0).mpr
      (by rw [illustrativeMarket_supplyThreshold_zero]; linarith),
    (mem_activeProsumers_iff _ y 1).mpr
      (by rw [illustrativeMarket_supplyThreshold_one]; exact hy20)⟩

private lemma illustrative_ySN_pos {N : ℕ} (hN : 0 < N) :
    0 < 15 * (N : ℝ) / ((N : ℝ) + 1) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  positivity

private lemma illustrative_ySN_le_twenty (N : ℕ) :
    15 * (N : ℝ) / ((N : ℝ) + 1) ≤ 20 := by
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hden]; linarith [Nat.cast_nonneg (α := ℝ) N]

/-- For every `0 < N`, `y^{SN} = 15 N / (N + 1)` is a positive fixed point of the
no-participation strategic supply equation. -/
theorem illustrativeMarket_isNoPartFixedPoint {N : ℕ} (hN : 0 < N) :
    (illustrativeMarket N).IsNoPartFixedPoint (15 * (N : ℝ) / ((N : ℝ) + 1)) := by
  have hy0 := illustrative_ySN_pos hN
  have hy20 := illustrative_ySN_le_twenty N
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [isNoPartFixedPoint_iff, noPartFixedPointRHS_def,
    illustrativeMarket_activeProsumers_of_le_twenty N hy0 hy20, Finset.sum_singleton]
  refine ⟨hy0, ?_⟩; norm_num; field_simp [hden]

/-- For every `0 < N`, `y^{SN} = 15 N / (N + 1)` is the unique positive fixed point of the
no-participation strategic supply equation across all real candidate supplies. -/
theorem illustrativeMarket_fixedPoint_unique {N : ℕ} (hN : 0 < N) (ySN : ℝ) :
    (illustrativeMarket N).IsNoPartFixedPoint ySN ↔
      ySN = 15 * (N : ℝ) / ((N : ℝ) + 1) := by
  constructor
  · intro hy
    have hy0 : 0 < ySN := hy.pos
    have hyeq : ySN = (N : ℝ) * (illustrativeMarket N).noPartFixedPointRHS ySN := hy.eq
    have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    by_cases h20 : ySN ≤ 20
    · rw [noPartFixedPointRHS_def, illustrativeMarket_activeProsumers_of_le_twenty N hy0 h20,
        Finset.sum_singleton] at hyeq
      norm_num at hyeq; rw [hyeq]; ring
    · rw [not_le] at h20
      rw [noPartFixedPointRHS_def, illustrativeMarket_activeProsumers_of_gt_twenty N h20,
        Fin.sum_univ_two] at hyeq
      norm_num at hyeq
      have hlt10 : (N : ℝ) * (10 / ((N : ℝ) + 1)) < 10 := by
        rw [← mul_div_assoc, div_lt_iff₀ hden]; linarith
      linarith
  · rintro rfl; exact illustrativeMarket_isNoPartFixedPoint hN

/-- Strategic full-participation equilibrium market price `λ^S = 5 + 1 / (N + 1)`. -/
theorem illustrativeMarket_priceStrategicFull (N : ℕ) :
    (illustrativeMarket N).priceStrategicFull = 5 + 1 / ((N : ℝ) + 1) := by
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [priceStrategicFull_def, illustrativeMarket_totalCapacity, Fin.sum_univ_two,
    Fin.sum_univ_two]
  norm_num; field_simp [hden]; ring

/-- Strategic no-participation equilibrium market price `λ^{SN} = 5 + 3 / (N + 1)` at the unique
fixed point `y^{SN} = 15 N / (N + 1)` for `0 < N`. -/
theorem illustrativeMarket_priceStrategicNoPart {N : ℕ} (hN : 0 < N) :
    (illustrativeMarket N).priceStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) =
      5 + 3 / ((N : ℝ) + 1) := by
  have hy0 := illustrative_ySN_pos hN
  have hy20 := illustrative_ySN_le_twenty N
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [priceStrategicNoPart_def, illustrativeMarket_activeProsumers_of_le_twenty N hy0 hy20,
    Finset.sum_singleton, Finset.sum_singleton]
  norm_num; field_simp [hden]; ring

/-- For every `0 < N`, `illustrativeMarket N` satisfies all admissibility hypotheses. -/
theorem illustrativeMarket_isAdmissible {N : ℕ} (hN : 0 < N) :
    (illustrativeMarket N).IsAdmissible := by
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : 1 / ((N : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hden]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have h3 : 3 / ((N : ℝ) + 1) ≤ 3 := by
    rw [div_le_iff₀ hden]; linarith [Nat.cast_nonneg (α := ℝ) N]
  rw [isAdmissible_def]
  refine ⟨by decide, hN, fun _ ↦ by norm_num, by norm_num,
    by rw [illustrativeMarket_totalSupplyTruthfulFull]; norm_num,
    ⟨0, (illustrativeMarket_marginalAtCapacity N).2.1⟩, fun i ↦ ?_, fun ySN hySN i ↦ ?_⟩
  · rw [illustrativeMarket_priceStrategicFull, illustrativeMarket_b]; linarith
  · rw [(illustrativeMarket_fixedPoint_unique hN ySN).mp hySN,
      illustrativeMarket_priceStrategicNoPart hN, illustrativeMarket_b]; linarith

/-! ### 3. Closed-Form Prices, Allocations, Welfares, and Cournot–Nash Equilibria -/

/-- Truthful equilibrium market price `λ^T = λ^{TN} = 5`. -/
theorem illustrativeMarket_priceTruthful (N : ℕ) :
    (illustrativeMarket N).priceTruthful = 5 := by
  rw [priceTruthful_def, illustrativeMarket_α]

/-- Per-generator production `y_j^T = 10 / N` under truthful full participation. -/
theorem illustrativeMarket_yTruthfulFull (N : ℕ) (j : Fin N) :
    (illustrativeMarket N).yTruthfulFull j = 10 / (N : ℝ) := by
  rw [yTruthfulFull_apply, illustrativeMarket_totalSupplyTruthfulFull]

/-- Truthful full-participation social welfare `𝒲^T = 325` for every `0 < N`. -/
theorem illustrativeMarket_welfareTruthfulFull {N : ℕ} (hN : 0 < N) :
    (illustrativeMarket N).welfareTruthfulFull = 325 := by
  rw [(illustrativeMarket N).welfareTruthfulFull_eq_of_ne_zero hN (fun _ ↦ by norm_num),
    illustrativeMarket_totalCapacity, Fin.sum_univ_two]; norm_num

/-- Full-participation truthful dispatch `(z^T, y^T)` is globally welfare-optimal for `0 < N`. -/
theorem illustrativeMarket_truthfulFull_optimal {N : ℕ} (hN : 0 < N) :
    (illustrativeMarket N).IsTruthfulFullOptimal
      (illustrativeMarket N).zTruthfulFull (illustrativeMarket N).yTruthfulFull :=
  (illustrativeMarket N).prop_power1_optimal (illustrativeMarket_isAdmissible hN)

/-- Full-participation strategic price markup `δ = λ^S - λ^T = 1 / (N + 1)`. -/
theorem illustrativeMarket_priceGapFull (N : ℕ) :
    (illustrativeMarket N).priceGapFull = 1 / ((N : ℝ) + 1) := by
  rw [priceGapFull_def, illustrativeMarket_priceStrategicFull, illustrativeMarket_priceTruthful]
  ring

/-- Prosumer `0` net purchase `z_0^S = 15 - 5 / (N + 1)` under strategic full participation. -/
theorem illustrativeMarket_zStrategicFull_zero (N : ℕ) :
    (illustrativeMarket N).zStrategicFull 0 = 15 - 5 / ((N : ℝ) + 1) := by
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [zStrategicFull_apply, illustrativeMarket_priceStrategicFull]
  norm_num; field_simp [hden]; ring

/-- Prosumer `1` net purchase `z_1^S = -5 - 5 / (N + 1)` under strategic full participation. -/
theorem illustrativeMarket_zStrategicFull_one (N : ℕ) :
    (illustrativeMarket N).zStrategicFull 1 = -5 - 5 / ((N : ℝ) + 1) := by
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [zStrategicFull_apply, illustrativeMarket_priceStrategicFull]
  norm_num; field_simp [hden]; ring

/-- Per-generator output `y_j^S = 10 / (N + 1)` under strategic full participation. -/
theorem illustrativeMarket_yStrategicFull (N : ℕ) (j : Fin N) :
    (illustrativeMarket N).yStrategicFull j = 10 / ((N : ℝ) + 1) := by
  rw [yStrategicFull_apply, illustrativeMarket_totalSupplyTruthfulFull]

/-- Aggregate generator output `y^S = 10 N / (N + 1)` under strategic full participation. -/
theorem illustrativeMarket_totalSupplyStrategicFull (N : ℕ) :
    (illustrativeMarket N).totalSupplyStrategicFull = 10 * (N : ℝ) / ((N : ℝ) + 1) := by
  rw [totalSupplyStrategicFull_def, illustrativeMarket_totalSupplyTruthfulFull]; ring

/-- Strategic full-participation social welfare `𝒲^S = 325 - 5 / (N + 1)^2`. -/
theorem illustrativeMarket_welfareStrategicFull (N : ℕ) :
    (illustrativeMarket N).welfareStrategicFull = 325 - 5 / ((N : ℝ) + 1) ^ 2 := by
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [welfareStrategicFull_def, socialWelfare_apply, totalProsumerUtility_apply,
    totalGeneratorCost_apply, Fin.sum_univ_two, prosumerUtility_apply, prosumerUtility_apply,
    illustrativeMarket_zStrategicFull_zero, illustrativeMarket_zStrategicFull_one]
  simp_rw [generatorCost_apply]
  rw [← Finset.mul_sum, (illustrativeMarket N).sum_yStrategicFull,
    illustrativeMarket_totalSupplyStrategicFull]
  norm_num; field_simp [hden]; ring

/-- Under full prosumer participation, `y^S` is a Cournot–Nash equilibrium of the generators'
profit game on `[0, ∞)^N` for every `0 < N`. -/
theorem illustrativeMarket_full_generator_nash {N : ℕ} (hN : 0 < N) :
    GameTheory.IsNashEquilibriumOn (fun _ : Fin N ↦ Set.Ici 0)
      (GameTheory.cournotPayoff (illustrativeMarket N).fullCournotIntercept
        (illustrativeMarket N).fullCournotSlope
        (fun _ yj ↦ (illustrativeMarket N).generatorCost yj))
      (illustrativeMarket N).yStrategicFull :=
  (illustrativeMarket N).prop_power2_generator_nash (illustrativeMarket_isAdmissible hN)

/-- Under truthful no-participation dispatch, prosumer `0` purchases `z_0^{TN} = 15`. -/
theorem illustrativeMarket_zTruthfulNoPart_zero (N : ℕ) :
    (illustrativeMarket N).zTruthfulNoPart 0 = 15 := by
  rw [zTruthfulNoPart_apply, illustrativeMarket_zTruthfulFull_zero]; norm_num

/-- Under truthful no-participation dispatch, prosumer `1` neither buys nor sells
(`z_1^{TN} = 0`). -/
theorem illustrativeMarket_zTruthfulNoPart_one (N : ℕ) :
    (illustrativeMarket N).zTruthfulNoPart 1 = 0 := by
  rw [zTruthfulNoPart_apply, illustrativeMarket_zTruthfulFull_one]; norm_num

/-- Aggregate supply `y^{TN} = 15` under truthful no-participation dispatch. -/
theorem illustrativeMarket_totalSupplyTruthfulNoPart (N : ℕ) :
    (illustrativeMarket N).totalSupplyTruthfulNoPart = 15 := by
  rw [totalSupplyTruthfulNoPart_def, Fin.sum_univ_two, illustrativeMarket_zTruthfulNoPart_zero,
    illustrativeMarket_zTruthfulNoPart_one]; norm_num

/-- Per-generator output `y_j^{TN} = 15 / N` under truthful no-participation dispatch. -/
theorem illustrativeMarket_yTruthfulNoPart (N : ℕ) (j : Fin N) :
    (illustrativeMarket N).yTruthfulNoPart j = 15 / (N : ℝ) := by
  rw [yTruthfulNoPart_apply, illustrativeMarket_totalSupplyTruthfulNoPart]

/-- Truthful no-participation social welfare `𝒲^{TN} = 645 / 2 = 322.5` for every `0 < N`. -/
theorem illustrativeMarket_welfareTruthfulNoPart {N : ℕ} (hN : 0 < N) :
    (illustrativeMarket N).welfareTruthfulNoPart = 645 / 2 := by
  rw [welfareTruthfulNoPart_def, socialWelfare_apply, totalProsumerUtility_apply,
    totalGeneratorCost_apply, Fin.sum_univ_two, prosumerUtility_apply, prosumerUtility_apply,
    illustrativeMarket_zTruthfulNoPart_zero, illustrativeMarket_zTruthfulNoPart_one]
  simp_rw [generatorCost_apply]
  rw [← Finset.mul_sum, (illustrativeMarket N).sum_yTruthfulNoPart hN,
    illustrativeMarket_totalSupplyTruthfulNoPart]; norm_num

/-- No-participation strategic price markup `δ^N = λ^{SN} - λ^{TN} = 3 / (N + 1)` for `0 < N`. -/
theorem illustrativeMarket_priceGapNoPart {N : ℕ} (hN : 0 < N) :
    (illustrativeMarket N).priceGapNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) =
      3 / ((N : ℝ) + 1) := by
  rw [priceGapNoPart_def, illustrativeMarket_priceStrategicNoPart hN,
    illustrativeMarket_priceTruthful]; ring

/-- Under strategic no-participation bidding (`0 < N`), prosumer `0` purchases
`z_0^{SN} = 15 N / (N + 1)`. -/
theorem illustrativeMarket_zStrategicNoPart_zero {N : ℕ} (hN : 0 < N) :
    (illustrativeMarket N).zStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) 0 =
      15 * (N : ℝ) / ((N : ℝ) + 1) := by
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  have harg : -(illustrativeMarket N).C 0 +
      ((illustrativeMarket N).priceStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) -
        (illustrativeMarket N).b 0) / (2 * (illustrativeMarket N).a 0) =
      15 * (N : ℝ) / ((N : ℝ) + 1) := by
    rw [illustrativeMarket_priceStrategicNoPart hN]; norm_num; field_simp [hden]; ring
  rw [zStrategicNoPart_apply, harg]
  exact max_eq_left (le_of_lt (illustrative_ySN_pos hN))

/-- Under strategic no-participation bidding (`0 < N`), prosumer `1` purchases `z_1^{SN} = 0`. -/
theorem illustrativeMarket_zStrategicNoPart_one {N : ℕ} (hN : 0 < N) :
    (illustrativeMarket N).zStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) 1 = 0 := by
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hden0 : (N : ℝ) + 1 ≠ 0 := ne_of_gt hden
  have harg : -(illustrativeMarket N).C 1 +
      ((illustrativeMarket N).priceStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) -
        (illustrativeMarket N).b 1) / (2 * (illustrativeMarket N).a 1) =
      -5 - 15 / ((N : ℝ) + 1) := by
    rw [illustrativeMarket_priceStrategicNoPart hN]; norm_num; field_simp [hden0]; ring
  have hneg : -5 - 15 / ((N : ℝ) + 1) ≤ 0 := by
    have hpos : 0 < 15 / ((N : ℝ) + 1) := by positivity
    linarith
  rw [zStrategicNoPart_apply, harg]; exact max_eq_right hneg

/-- Per-generator output `y_j^{SN} = 15 / (N + 1)` at the unique no-participation fixed point for
`0 < N`. -/
theorem illustrativeMarket_yStrategicNoPart {N : ℕ} (hN : 0 < N) (j : Fin N) :
    (illustrativeMarket N).yStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) j =
      15 / ((N : ℝ) + 1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [yStrategicNoPart_apply]; field_simp [hN0, hden]

/-- Strategic no-participation social welfare `𝒲^{SN} = 645 / 2 - 45 / (2 (N + 1)^2)` at the
unique fixed point `y^{SN} = 15 N / (N + 1)` for every `0 < N`. -/
theorem illustrativeMarket_welfareStrategicNoPart {N : ℕ} (hN : 0 < N) :
    (illustrativeMarket N).welfareStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) =
      645 / 2 - 45 / (2 * ((N : ℝ) + 1) ^ 2) := by
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [welfareStrategicNoPart_def, socialWelfare_apply, totalProsumerUtility_apply,
    totalGeneratorCost_apply, Fin.sum_univ_two, prosumerUtility_apply, prosumerUtility_apply,
    illustrativeMarket_zStrategicNoPart_zero hN, illustrativeMarket_zStrategicNoPart_one hN]
  simp_rw [generatorCost_apply]
  rw [← Finset.mul_sum,
    (illustrativeMarket N).sum_yStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) hN]
  norm_num; field_simp [hden]; ring

/-- Because `2 a_0 C_0 + b_0 = 8 > 5 = α`, prosumer `0` has strictly positive net demand across
all four equilibrium regimes for every `0 < N`. -/
theorem illustrativeMarket_prosumer_zero_demand_pos {N : ℕ} (hN : 0 < N) :
    0 < (illustrativeMarket N).zTruthfulFull 0 ∧
      0 < (illustrativeMarket N).zStrategicFull 0 ∧
      0 < (illustrativeMarket N).zTruthfulNoPart 0 ∧
      0 < (illustrativeMarket N).zStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) 0 := by
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h5 : 5 / ((N : ℝ) + 1) ≤ 5 := by
    rw [div_le_iff₀ hden]; linarith [Nat.cast_nonneg (α := ℝ) N]
  rw [illustrativeMarket_zTruthfulFull_zero, illustrativeMarket_zStrategicFull_zero,
    illustrativeMarket_zTruthfulNoPart_zero, illustrativeMarket_zStrategicNoPart_zero hN]
  exact ⟨by norm_num, by linarith, by norm_num, illustrative_ySN_pos hN⟩

/-- Unconditional Cournot–Nash optimality of the no-participation strategic generator profile
`y^{SN}` on `[0, ∞)^N` for every `0 < N`, established via the single-buyer-above-`α` criterion. -/
theorem illustrativeMarket_generator_nash {N : ℕ} (hN : 0 < N) :
    GameTheory.IsNashEquilibriumOn (fun _ : Fin N ↦ Set.Ici 0)
      (illustrativeMarket N).noPartGenPayoff
      ((illustrativeMarket N).yStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1))) := by
  refine (illustrativeMarket N).prop_power2n_generator_nash_of_card_above_alpha_le_one
    (illustrativeMarket_isAdmissible hN) (illustrativeMarket_isNoPartFixedPoint hN) ?_
  rw [illustrativeMarket_activeProsumersAtPrice_alpha]; simp

/-! ### 4. Asymptotic Limits, Erratum 2 Price Hierarchy, and Strict Welfare Mitigation -/

private lemma tendsto_const_div_nat_add_one (c : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ c / ((N : ℝ) + 1)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
  exact h1.const_div_atTop c

private lemma tendsto_const_div_nat_add_one_sq (c : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ c / ((N : ℝ) + 1) ^ 2) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
  exact hsq.const_div_atTop c

/-- As the number of generators `N → ∞`, strategic no-participation social welfare `𝒲^{SN}`
converges to the truthful no-participation benchmark `𝒲^{TN} = 645 / 2`. -/
theorem illustrativeMarket_tendsto_welfareStrategicNoPart :
    Filter.Tendsto
      (fun N : ℕ ↦ (illustrativeMarket N).welfareStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)))
      Filter.atTop (nhds (645 / 2)) := by
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ (645 / 2 : ℝ) - (45 / 2 : ℝ) / ((N : ℝ) + 1) ^ 2)
      Filter.atTop (nhds (645 / 2)) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_div_nat_add_one_sq (45 / 2))
  refine hlim.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun N hN ↦ ?_⟩
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [illustrativeMarket_welfareStrategicNoPart (Nat.pos_of_ne_zero (by omega))]
  field_simp [hden]

/-- As the number of generators `N → ∞`, strategic full-participation social welfare `𝒲^S`
converges to the truthful full-participation benchmark `𝒲^T = 325`. -/
theorem illustrativeMarket_tendsto_welfareStrategicFull :
    Filter.Tendsto (fun N : ℕ ↦ (illustrativeMarket N).welfareStrategicFull)
      Filter.atTop (nhds 325) := by
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (325 : ℝ) - 5 / ((N : ℝ) + 1) ^ 2)
      Filter.atTop (nhds 325) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_div_nat_add_one_sq 5)
  exact hlim.congr fun N ↦ (illustrativeMarket_welfareStrategicFull N).symm

/-- As the number of generators `N → ∞`, the strategic no-participation price `λ^{SN}` converges
to the true marginal cost `α = 5`. -/
theorem illustrativeMarket_tendsto_priceStrategicNoPart :
    Filter.Tendsto
      (fun N : ℕ ↦ (illustrativeMarket N).priceStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)))
      Filter.atTop (nhds 5) := by
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (5 : ℝ) + 3 / ((N : ℝ) + 1))
      Filter.atTop (nhds 5) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_div_nat_add_one 3)
  refine hlim.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  exact ⟨1, fun N hN ↦
    (illustrativeMarket_priceStrategicNoPart (Nat.pos_of_ne_zero (by omega))).symm⟩

/-- As the number of generators `N → ∞`, the strategic full-participation price `λ^S` converges
to the true marginal cost `α = 5`. -/
theorem illustrativeMarket_tendsto_priceStrategicFull :
    Filter.Tendsto (fun N : ℕ ↦ (illustrativeMarket N).priceStrategicFull)
      Filter.atTop (nhds 5) := by
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (5 : ℝ) + 1 / ((N : ℝ) + 1))
      Filter.atTop (nhds 5) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_div_nat_add_one 1)
  exact hlim.congr fun N ↦ (illustrativeMarket_priceStrategicFull N).symm

/-- Repaired strict price ordering: for every finite `0 < N`, strategic full-participation
aggregation lowers the strategic wholesale price while keeping both strategic prices strictly
above `α = 5`, namely `5 < λ^S < λ^{SN}`. -/
theorem illustrativeMarket_price_order_repaired {N : ℕ} (hN : 0 < N) :
    5 < (illustrativeMarket N).priceStrategicFull ∧
      (illustrativeMarket N).priceStrategicFull <
        (illustrativeMarket N).priceStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) := by
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : 0 < 1 / ((N : ℝ) + 1) := by positivity
  have h13 : 1 / ((N : ℝ) + 1) < 3 / ((N : ℝ) + 1) :=
    div_lt_div_of_pos_right (by norm_num) hden
  rw [illustrativeMarket_priceStrategicFull, illustrativeMarket_priceStrategicNoPart hN]
  exact ⟨by linarith, by linarith⟩

/-- Repaired strict price ordering stated directly in terms of `(illustrativeMarket N).α`. -/
theorem illustrativeMarket_alpha_lt_priceStrategicFull_lt_priceStrategicNoPart
    {N : ℕ} (hN : 0 < N) :
    (illustrativeMarket N).α < (illustrativeMarket N).priceStrategicFull ∧
      (illustrativeMarket N).priceStrategicFull <
        (illustrativeMarket N).priceStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) := by
  rw [illustrativeMarket_α]; exact illustrativeMarket_price_order_repaired hN

/-- Refutation of the reversed price inequality `λ^{SN} < λ^S` for every positive generator count
`0 < N`. -/
theorem erratum_example3_item3_false {N : ℕ} (hN : 0 < N) :
    ¬ ((illustrativeMarket N).priceStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) <
        (illustrativeMarket N).priceStrategicFull) :=
  not_lt.mpr (le_of_lt (illustrativeMarket_price_order_repaired hN).2)

/-- Concrete `N = 1` disproof of `λ^{SN} < λ^S`: for a monopolist generator (`N = 1`),
`λ^{SN} = 13 / 2 = 6.5` whereas `λ^S = 11 / 2 = 5.5`. -/
theorem erratum_example3_item3_counterexample_one :
    ¬ ((illustrativeMarket 1).priceStrategicNoPart (15 * (1 : ℝ) / ((1 : ℝ) + 1)) <
        (illustrativeMarket 1).priceStrategicFull) := by
  have h := erratum_example3_item3_false Nat.one_pos
  rwa [Nat.cast_one] at h

/-- Exact efficiency loss `𝒲^T - 𝒲^S = 5 / (N + 1)^2` due to strategic generator bidding under
full prosumer participation (`0 < N`). -/
theorem illustrativeMarket_welfare_loss_full {N : ℕ} (hN : 0 < N) :
    (illustrativeMarket N).welfareTruthfulFull - (illustrativeMarket N).welfareStrategicFull =
      5 / ((N : ℝ) + 1) ^ 2 := by
  rw [illustrativeMarket_welfareTruthfulFull hN, illustrativeMarket_welfareStrategicFull]; ring

/-- Exact efficiency loss `𝒲^{TN} - 𝒲^{SN} = 45 / (2 (N + 1)^2)` due to strategic generator
bidding without prosumer participation (`0 < N`). -/
theorem illustrativeMarket_welfare_loss_noPart {N : ℕ} (hN : 0 < N) :
    (illustrativeMarket N).welfareTruthfulNoPart -
        (illustrativeMarket N).welfareStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) =
      45 / (2 * ((N : ℝ) + 1) ^ 2) := by
  rw [illustrativeMarket_welfareTruthfulNoPart hN, illustrativeMarket_welfareStrategicNoPart hN]
  ring

/-- Strict market-power mitigation: for every `0 < N`, the social welfare loss caused by
strategic generator bidding is strictly smaller under full DER participation (`5 / (N + 1)^2`)
than without DER participation (`45 / (2 (N + 1)^2)`). -/
theorem illustrativeMarket_mitigation_strict {N : ℕ} (hN : 0 < N) :
    (illustrativeMarket N).welfareTruthfulFull - (illustrativeMarket N).welfareStrategicFull <
      (illustrativeMarket N).welfareTruthfulNoPart -
        (illustrativeMarket N).welfareStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) := by
  rw [illustrativeMarket_welfare_loss_full hN, illustrativeMarket_welfare_loss_noPart hN]
  have hsq : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
  have hdiff : 45 / (2 * ((N : ℝ) + 1) ^ 2) - 5 / ((N : ℝ) + 1) ^ 2 =
      35 / (2 * ((N : ℝ) + 1) ^ 2) := by field_simp [ne_of_gt hsq]; ring
  have hpos : 0 < 35 / (2 * ((N : ℝ) + 1) ^ 2) := by positivity
  linarith

/-- Strict social welfare inequalities in `illustrativeMarket N` for every `0 < N`:
all five main welfare comparisons hold strictly, and in fact the four equilibrium welfares satisfy
the complete strict chain `𝒲^{SN} < 𝒲^{TN} < 𝒲^S < 𝒲^T`. -/
theorem illustrativeMarket_welfare_strict_inequalities {N : ℕ} (hN : 0 < N) :
    (illustrativeMarket N).welfareTruthfulNoPart < (illustrativeMarket N).welfareTruthfulFull ∧
      (illustrativeMarket N).welfareStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) <
        (illustrativeMarket N).welfareStrategicFull ∧
      (illustrativeMarket N).welfareStrategicFull < (illustrativeMarket N).welfareTruthfulFull ∧
      (illustrativeMarket N).welfareStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) <
        (illustrativeMarket N).welfareTruthfulNoPart ∧
      (illustrativeMarket N).welfareTruthfulNoPart <
        (illustrativeMarket N).welfareStrategicFull ∧
      (illustrativeMarket N).welfareTruthfulFull - (illustrativeMarket N).welfareStrategicFull <
        (illustrativeMarket N).welfareTruthfulNoPart -
          (illustrativeMarket N).welfareStrategicNoPart (15 * (N : ℝ) / ((N : ℝ) + 1)) := by
  have hmit := illustrativeMarket_mitigation_strict hN
  rw [illustrativeMarket_welfareTruthfulFull hN, illustrativeMarket_welfareStrategicFull,
    illustrativeMarket_welfareTruthfulNoPart hN,
    illustrativeMarket_welfareStrategicNoPart hN] at hmit ⊢
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsq_ge : (4 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
  have hsq_pos : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
  have h5_pos : 0 < 5 / ((N : ℝ) + 1) ^ 2 := by positivity
  have h5_le : 5 / ((N : ℝ) + 1) ^ 2 ≤ 5 / 4 := by
    rw [div_le_div_iff₀ hsq_pos (by norm_num)]; linarith
  have h45_pos : 0 < 45 / (2 * ((N : ℝ) + 1) ^ 2) := by positivity
  exact ⟨by norm_num, by linarith, by linarith, by linarith, by linarith, hmit⟩

end PowerMarket

end
end
end Papers.arxiv_2209_07020
