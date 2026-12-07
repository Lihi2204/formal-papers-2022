module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Mirzaee, Hamed Samarghandi, Keith
   Willoughby, "A robust optimization model for green supplier selection and order allocation in
   a closed-loop supply chain considering cap-and-trade mechanism", arXiv:2208.02926,
   https://arxiv.org/abs/2208.02926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02926.RobustSupplyChain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Discrepancies, Standing-Assumption Counterexamples, and Repaired Formulations

Formalization under standard Lean axioms of three discrepancies between the literal equations
and prose/numerical tables of Mirzaee, Samarghandi, and Willoughby (`arXiv:2208.02926`),
together with concrete counterexamples satisfying all standing assumptions and repaired
formulations:

1. **Truck-category SOS2 breakpoints and double-echelon normalization**: the literal constraints
   `IsLiteralTruckOne` block selection of the largest truck category (`q (Fin.last (m + 1)) = 0`
   for all `m`), and `IsLiteralTruckFeasible` on `table2Params` forces `6000 ≤ ∑ i, u.x i j t`
   for every `(j, t)`, rendering `table3Orders` infeasible across inactive (`0`), small-truck
   (`126`), and medium-truck (`5999`) regimes. Under `IsAnchoredSupplyChainFeasible`,
   `table23FullAnchoredState` realizes `table3Orders` across all four regimes including Truck 3
   (`8615`, `q 0 1 2 0 = 1`).
2. **Normalized multi-objective deviation sign under net carbon revenue**: on a Table-2-interior
   benchmark `netProfitBenchmarkParams`, selling unused allowance yields a feasible state
   `netProfitLowState` with negative optimal cost `robustCostObj ... < 0` that strictly Pareto-
   dominates the zero-sales state `netProfitHighState`. Under literal `evalLiteralTotalObj`,
   negative `z1Star` flips the cost-normalization sign, so `evalLiteralTotalObj` attains negative
   values when Step-1 bounds hold and minimizes at the dominated `netProfitHighState`; dividing by
   `|z_k^*|` in `evalAbsNormTotalObj` restores nonnegativity and Step-2 Pareto efficiency.
3. **Cap-and-trade buy/sell variable nomenclature**: interpreting `alpha` as allowance bought
   (`alpha ≥ 0`) and `beta = 0` as zero allowance sold contradicts `IsCapFeasible` whenever
   `periodEmission > CAP`, exhibited on the Table-2-interior instance `excessCapBenchmarkParams`
   with `table3Orders` at `(t = 1, s = 2)`. Under `IsSwappedCapFeasible` and
   `swappedCostScenario`, `swapAnchoredCarbonRoles` establishes an exact bijection of feasible
   states and objective spectra.

## Main declarations

- **Discrepancy 1 (truck dispatch)**: `literalTruckOne_last_eq_zero`,
  `not_isLiteralTruckOne_select_last`, `not_exists_isLiteralTruckFeasible_select_last`,
  `table2Params_literalTruck_order_ge_6000`, `table3Orders_below_literal_lower_bound`,
  `not_exists_isLiteralTruckFeasible_table3Orders`,
  `not_exists_isLiteralSupplyChainFeasible_table3Orders`,
  `repaired_table3Orders_anchoredSupplyChainFeasible`.
- **Discrepancy 2 (normalized deviation)**: `netProfitBenchmarkParams`,
  `netProfitBenchmarkParams_standing_assumptions`, `netProfitBenchmarkParams_table2_interior`,
  `netProfitLowState`, `netProfitHighState`, `isAnchoredSupplyChainFeasible_netProfitLowState`,
  `isAnchoredSupplyChainFeasible_netProfitHighState`, `netProfit_objectives_low_high`,
  `netProfitLowState_pareto_lt_high`, `netProfit_twoPoint_step1_optima`,
  `evalLiteralTotalObj_neg_and_dominated_on_netProfit`,
  `evalLiteralTotalObj_reversal_forall_bounds`, `repaired_absNormTotalObj_netProfit`.
- **Discrepancy 3 (cap-and-trade nomenclature)**: `not_isCapFeasible_of_excess_emission_beta_zero`,
  `excessCapBenchmarkParams`, `excessCapBenchmarkParams_standing_assumptions`,
  `excessCapBenchmarkParams_periodEmission_gt_cap`, `not_isCapFeasible_excessCap_of_beta_zero`,
  `IsSwappedPriceDetected`, `IsSwappedCoreFeasible`, `IsSwappedAnchoredFeasible`,
  `swappedRobustCostObj`, `swappedTriObjVec`, `swapAnchoredCarbonRoles`,
  `isSwappedAnchoredFeasible_iff_isAnchoredSupplyChainFeasible_swap`,
  `swapAnchoredCarbonRoles_image_feasible`, `swappedTriObjVec_image_eq_triObjVec_image`,
  `excessCapLiteralState`, `excessCapSwappedState`,
  `repaired_excessCap_swapped_and_literal_equivalence`.

## Source correspondence

Corresponds to `main.tex`:
- Discrepancy 1: Eqs. (27)–(33) (`main.tex:446-452`) vs. Section 3.2/4 (`main.tex:469`, Table 2
  `M_k = {3000, 6000, 14000}`), and Table 3 (`main.tex:650-656`).
- Discrepancy 2: Eq. (43) and Section 3.3 (`main.tex:473-478`) vs. net-profit cap-and-trade
  revenue in Eq. (15) (`main.tex:392`) and Table 5 (`main.tex:814, 816-817`).
- Discrepancy 3: Section 3.2 variable definitions (`\alpha_t`, `\beta_t`, `\tau_t`, `\phi_t` at
  `main.tex:369-375`) and Section 4 prose vs. Eq. (15), Eq. (23), Eq. (24), and Eq. (25).

## Formalization Notes

Recorded separately in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_02926

/-! ### 1. Discrepancy 1: Literal truck-category SOS2 breakpoints and double-echelon sums -/

section TruckBreakpointDiscrepancy

/-- Under `IsLiteralTruckOne W q` over `m + 2` categories, the highest truck indicator
`q (Fin.last (m + 1))` is forced to `0`. -/
theorem literalTruckOne_last_eq_zero {m : ℕ} {W q : Fin (m + 2) → ℝ}
    (h : IsLiteralTruckOne W q) : q (Fin.last (m + 1)) = 0 := by
  rw [isLiteralTruckOne_iff] at h
  rcases h with ⟨hqb, hW0, hWmid, hWlast, hqsum, hWsum, hWbounds⟩
  by_contra hne
  have hlast1 : q (Fin.last (m + 1)) = 1 := (hqb (Fin.last (m + 1))).eq_one_of_ne_zero hne
  have hother0 : ∀ k : Fin (m + 2), k ≠ Fin.last (m + 1) → q k = 0 := by
    intro k hk
    have hsum_erase : ∑ j ∈ Finset.univ.erase (Fin.last (m + 1)), q j = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ q (Finset.mem_univ (Fin.last (m + 1)))
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ (hqb j).nonneg)).mp hsum_erase k
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  have hWzero : ∀ k : Fin (m + 2), W k = 0 := by
    intro k
    refine le_antisymm ?_ (hWbounds k).1
    induction k using Fin.cases with
    | zero =>
      linarith [hW0, hother0 0 (by intro heq; simpa using congrArg Fin.val heq)]
    | succ j =>
      by_cases hj : j = Fin.last m
      · subst hj; rw [Fin.succ_last]
        linarith [hWlast, hother0 (Fin.castSucc (Fin.last m))
          (by intro heq; simpa using congrArg Fin.val heq)]
      · have hjlt : (j : ℕ) < m :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun hval ↦ hj (Fin.ext hval))
        linarith [hWmid j,
          hother0 j.succ (by intro heq; have := congrArg Fin.val heq; simp at this; omega),
          hother0 j.castSucc (by intro heq; have := congrArg Fin.val heq; simp at this; omega)]
  have hsum0 : ∑ k : Fin (m + 2), W k = 0 := Finset.sum_eq_zero fun k _ ↦ hWzero k
  linarith

/-- Selecting the largest truck category `Fin.last (m + 1)` is infeasible in `IsLiteralTruckOne`
for every `m : ℕ` (`K = m + 2 ≥ 2`). -/
theorem not_isLiteralTruckOne_select_last (m : ℕ) :
    ¬ ∃ W q : Fin (m + 2) → ℝ, IsLiteralTruckOne W q ∧ q (Fin.last (m + 1)) = 1 := by
  rintro ⟨W, q, hlit, h1⟩
  linarith [literalTruckOne_last_eq_zero hlit]

/-- No `IsLiteralTruckFeasible` decision state can activate the largest truck category
`Fin.last (m + 1)` on any `(j, t, n)`. -/
theorem not_exists_isLiteralTruckFeasible_select_last {I J T m S M : ℕ}
    (P : SupplyChainParams I J T (m + 2) S M) (j : Fin J) (t : Fin T) (n : Fin 2) :
    ¬ ∃ u : DecisionState I J T (m + 2) S,
      IsLiteralTruckFeasible P u ∧ u.q j t (Fin.last (m + 1)) n = 1 := by
  rintro ⟨u, hu, h1⟩
  rw [isLiteralTruckFeasible_iff] at hu
  linarith [literalTruckOne_last_eq_zero (hu.2 j t n)]

/-- Under literal truck feasibility on `table2Params`, every supplier-period total order is at
least `6000`. -/
theorem table2Params_literalTruck_order_ge_6000 {u : DecisionState 4 5 4 3 3}
    (hu : IsLiteralTruckFeasible table2Params u) (j : Fin 5) (t : Fin 4) :
    6000 ≤ ∑ i, u.x i j t := by
  have hM0 : ∀ k : Fin 3, (3000 : ℝ) ≤ table2Params.Mload k := fun k ↦ by
    rw [table2Params_Mload]; fin_cases k <;> norm_num
  linarith [hu.two_mul_le hM0 j t]

/-- Concrete inactive (`0`), small-truck (`126`), and medium-truck (`5999`) supplier-period order
totals in `table3Orders` that all lie strictly below `6000`. -/
theorem table3Orders_below_literal_lower_bound :
    (∑ i, table3Orders i 4 0 < 6000) ∧ (∑ i, table3Orders i 2 0 < 6000) ∧
      (∑ i, table3Orders i 4 2 < 6000) := by
  obtain ⟨h20, h42, _, h40⟩ := table3Orders_active_regimes
  exact ⟨by linarith, by linarith, by linarith⟩

/-- No decision state with order quantities `table3Orders` satisfies `IsLiteralTruckFeasible` on
`table2Params`. -/
theorem not_exists_isLiteralTruckFeasible_table3Orders :
    ¬ ∃ u : DecisionState 4 5 4 3 3,
      u.x = table3Orders ∧ IsLiteralTruckFeasible table2Params u := by
  rintro ⟨u, hx, htruck⟩
  have hge := table2Params_literalTruck_order_ge_6000 htruck 2 0
  have hlt := table3Orders_below_literal_lower_bound.2.1
  rw [hx] at hge
  linarith

/-- No decision state with order quantities `table3Orders` satisfies
`IsLiteralSupplyChainFeasible` on `table2Params`. -/
theorem not_exists_isLiteralSupplyChainFeasible_table3Orders :
    ¬ ∃ u : DecisionState 4 5 4 3 3,
      u.x = table3Orders ∧ IsLiteralSupplyChainFeasible table2Params u := by
  rintro ⟨u, hx, hfeas⟩
  exact not_exists_isLiteralTruckFeasible_table3Orders ⟨u, hx, hfeas.truck⟩

/-- Repaired formulation theorem: under `IsAnchoredSupplyChainFeasible table2Params`,
`table23FullAnchoredState` realizes `table3Orders` simultaneously across inactive (`0`),
small-truck (`126`, `q 2 0 0 0 = 1`), medium-truck (`5999`, `q 4 2 1 0 = 1`), and largest-category
large-truck (`8615`, `q 0 1 2 0 = 1`) regimes. -/
theorem repaired_table3Orders_anchoredSupplyChainFeasible :
    IsAnchoredSupplyChainFeasible table2Params table23FullAnchoredState ∧
      table23FullAnchoredState.base.x = table3Orders ∧
      ((∑ i, table23FullAnchoredState.base.x i 0 1 = 8615) ∧
        table23FullAnchoredState.base.q 0 1 2 0 = 1) ∧
      ((∑ i, table23FullAnchoredState.base.x i 4 2 = 5999) ∧
        table23FullAnchoredState.base.q 4 2 1 0 = 1) ∧
      ((∑ i, table23FullAnchoredState.base.x i 2 0 = 126) ∧
        table23FullAnchoredState.base.q 2 0 0 0 = 1) ∧
      ((∑ i, table23FullAnchoredState.base.x i 4 0 = 0) ∧
        ∀ k n, table23FullAnchoredState.base.q 4 0 k n = 0) := by
  obtain ⟨hx, _, _, _, hfeas⟩ := table23_full_model_nonvacuous
  obtain ⟨h20, h42, h01, h40⟩ := table3Orders_active_regimes
  refine ⟨hfeas, hx, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [table23FullAnchoredState_base_x, h01]
  · rw [table23FullAnchoredState_base_q, h01, table3Slot_def]
    split_ifs <;> [linarith; linarith; linarith; simp]
  · rw [table23FullAnchoredState_base_x, h42]
  · rw [table23FullAnchoredState_base_q, h42, table3Slot_def]
    split_ifs <;> [linarith; linarith; simp; linarith]
  · rw [table23FullAnchoredState_base_x, h20]
  · rw [table23FullAnchoredState_base_q, h20, table3Slot_def]
    split_ifs <;> [linarith; simp; linarith; linarith]
  · rw [table23FullAnchoredState_base_x, h40]
  · intro k n; rw [table23FullAnchoredState_base_q, h40, table3Slot_def]
    split_ifs <;> [rfl; linarith; linarith; linarith]

end TruckBreakpointDiscrepancy

/-! ### 2. Discrepancy 2: Normalized multi-objective deviation sign under net revenue -/

section NormalizedDeviationDiscrepancy

/-- Concrete `4 × 5 × 4 × 3 × 3 × 3` parameter instance strictly interior to every Table-2
uniform sampling interval, exhibiting negative optimal net cost when unused carbon allowance is
sold at `3995`. -/
noncomputable def netProfitBenchmarkParams : SupplyChainParams 4 5 4 3 3 3 where
  Pr := ![(1 : ℝ) / 5, 3 / 5, 1 / 5]
  C := fun s _ _ t ↦ ![(1301 : ℝ) / 100, 1302 / 100, 1303 / 100] s * (26 / 25 : ℝ) ^ (t : ℕ)
  ir := 1 / 25
  h := fun _ t ↦ 30 * (26 / 25 : ℝ) ^ (t : ℕ)
  f := fun _ t ↦ 35 * (26 / 25 : ℝ) ^ (t : ℕ)
  L := fun s _ _ ↦ ![(1 : ℝ) / 10, 11 / 100, 3 / 25] s
  G := fun _ _ t ↦ 7 * (26 / 25 : ℝ) ^ (t : ℕ)
  e := fun s _ _ ↦ ![(1 : ℝ) / 25, 3 / 50, 2 / 25] s
  u := fun s _ _ ↦ ![(7 : ℝ) / 10, 3 / 4, 4 / 5] s
  p := fun s _ _ ↦ ![(3 : ℝ) / 100, 1 / 25, 1 / 20] s
  v := fun s _ _ ↦ ![(7 : ℝ) / 10, 4 / 5, 17 / 20] s
  O := fun _ _ t ↦ 6 * (26 / 25 : ℝ) ^ (t : ℕ)
  SP := fun _ ↦ ![(4005 : ℝ), 4010, 4015]
  BP := fun _ ↦ ![(3985 : ℝ), 3990, 3995]
  DC := fun _ t ↦ 5 * (26 / 25 : ℝ) ^ (t : ℕ)
  RC := fun _ t ↦ 11 * (26 / 25 : ℝ) ^ (t : ℕ)
  DP := fun _ t ↦ 4 * (26 / 25 : ℝ) ^ (t : ℕ)
  TC := fun _ t k n ↦ ![![(32 : ℝ), 33], ![37, 38], ![45, 46]] k n * (26 / 25 : ℝ) ^ (t : ℕ)
  DE := fun s _ _ ↦ ![(14686 : ℝ) / 5, 15078 / 5, 15491 / 5] s
  d := fun j ↦ 4 + (j : ℝ) / 2
  CET := fun _ _ k _ ↦ ![(33 : ℝ) / 100, 39 / 100, 9 / 20] k
  CEP := fun _ _ _ ↦ 7 / 1000
  CER := fun _ _ ↦ 7 / 1000
  EM := fun _ j _ ↦ 3 + (j : ℝ)
  GP := fun _ j _ ↦ 4 + (j : ℝ)
  RE := fun _ j _ ↦ 8 - (j : ℝ)
  PT := fun _ j _ ↦ 9 - (j : ℝ)
  CAP := fun _ ↦ 198
  Mload := ![(3000 : ℝ), 6000, 14000]

/-- Standing-assumption verification on `netProfitBenchmarkParams`: valid probability weights,
exact `ir = 0.04` cost inflation, strict buyer–seller price gap, and positive caps and demands. -/
theorem netProfitBenchmarkParams_standing_assumptions :
    Optimization.IsProbWeights netProfitBenchmarkParams.Pr ∧
      IsCostInflated netProfitBenchmarkParams ∧
      (∀ t, 0 < maxBuyerPrice netProfitBenchmarkParams t ∧
        maxBuyerPrice netProfitBenchmarkParams t < minSellerPrice netProfitBenchmarkParams t) ∧
      (∀ t, 0 < netProfitBenchmarkParams.CAP t) ∧
      (∀ s i t, 0 < netProfitBenchmarkParams.DE s i t) := by
  have hPr : Optimization.IsProbWeights netProfitBenchmarkParams.Pr :=
    ⟨fun s ↦ by fin_cases s <;> dsimp only [netProfitBenchmarkParams] <;> norm_num,
      by dsimp only [netProfitBenchmarkParams]; rw [Fin.sum_univ_three]; norm_num⟩
  have hinf : IsCostInflated netProfitBenchmarkParams := by
    rw [isCostInflated_iff_pow]
    have hir : (1 : ℝ) + netProfitBenchmarkParams.ir = 26 / 25 := by
      dsimp only [netProfitBenchmarkParams]; norm_num
    rw [hir]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro; dsimp only [netProfitBenchmarkParams]; norm_num)
  have hprice : ∀ t, 0 < maxBuyerPrice netProfitBenchmarkParams t ∧
      maxBuyerPrice netProfitBenchmarkParams t < minSellerPrice netProfitBenchmarkParams t := by
    intro t
    have hmax : maxBuyerPrice netProfitBenchmarkParams t = 3995 := by
      rw [maxBuyerPrice_def]
      refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun m _ ↦ ?_)
        (Finset.le_sup' (f := ![(3985 : ℝ), 3990, 3995]) (Finset.mem_univ (2 : Fin 3)))
      change ![(3985 : ℝ), 3990, 3995] m ≤ 3995; fin_cases m <;> norm_num
    have hmin : minSellerPrice netProfitBenchmarkParams t = 4005 := by
      rw [minSellerPrice_def]
      refine le_antisymm
        (Finset.inf'_le (f := ![(4005 : ℝ), 4010, 4015]) (Finset.mem_univ (0 : Fin 3)))
        ((Finset.le_inf'_iff _ _).mpr fun m _ ↦ ?_)
      change 4005 ≤ ![(4005 : ℝ), 4010, 4015] m; fin_cases m <;> norm_num
    rw [hmax, hmin]; norm_num
  refine ⟨hPr, hinf, hprice, fun _ ↦ by dsimp only [netProfitBenchmarkParams]; norm_num,
    fun s _ _ ↦ ?_⟩
  fin_cases s <;> dsimp only [netProfitBenchmarkParams] <;> norm_num

/-- Strict Table-2 uniform-interval membership for all parameter families of
`netProfitBenchmarkParams`. -/
theorem netProfitBenchmarkParams_table2_interior :
    (∀ i j, netProfitBenchmarkParams.C 0 i j 0 ∈ Set.Ioo (10 : ℝ) 23) ∧
      (∀ i j, netProfitBenchmarkParams.C 1 i j 0 ∈ Set.Ioo (11.5 : ℝ) 26) ∧
      (∀ i j, netProfitBenchmarkParams.C 2 i j 0 ∈ Set.Ioo (13 : ℝ) 30) ∧
      (∀ t, netProfitBenchmarkParams.CAP t ∈ Set.Ioo (170 : ℝ) 200) ∧
      (∀ i j t, netProfitBenchmarkParams.CEP i j t ∈ Set.Ioo (0.006 : ℝ) 0.012) ∧
      (∀ i t, netProfitBenchmarkParams.CER i t ∈ Set.Ioo (0.006 : ℝ) 0.012) ∧
      (∀ i t, netProfitBenchmarkParams.DE 0 i t ∈ Set.Ioo (2500 : ℝ) 4600) ∧
      (∀ i t, netProfitBenchmarkParams.DE 1 i t ∈ Set.Ioo (2930 : ℝ) 4760) ∧
      (∀ i t, netProfitBenchmarkParams.DE 2 i t ∈ Set.Ioo (3070 : ℝ) 4990) ∧
      (∀ t m, netProfitBenchmarkParams.BP t m ∈ Set.Ioo (3980 : ℝ) 4000) ∧
      (∀ t m, netProfitBenchmarkParams.SP t m ∈ Set.Ioo (4000 : ℝ) 4020) := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ ↦ ?_,
    fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ m ↦ ?_, fun _ m ↦ ?_⟩ <;>
    dsimp only [netProfitBenchmarkParams, Set.mem_Ioo] <;>
    first | (fin_cases m <;> norm_num) | norm_num

/-- Anchored Truck-3 SOS2 slot assignment for load `11200 ∈ (6000, 14000]` on echelon `0`. -/
noncomputable def netProfitSlot11200 : (Fin 4 → Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ) :=
  (fun d n ↦ if n = 0 then Optimization.sos2SegmentWeight 2 (13 / 20) d else 0,
    fun k n ↦ if n = 0 then (Pi.single 2 1 : Fin 3 → ℝ) k else 0)

/-- Primal decision state underlying `netProfitLowState`. -/
noncomputable def netProfitLowPrimal : DecisionState 4 5 4 3 3 :=
  { x := fun _ j _ ↦ if j = 0 then 2800 else 0
    r := 0, b := 0, alpha := fun _ ↦ 110, beta := 0
    tau := maxBuyerPrice netProfitBenchmarkParams
    phi := minSellerPrice netProfitBenchmarkParams
    q := fun j _ ↦ if j = 0 then netProfitSlot11200.2 else 0
    W := 0, deltaPos := 0, deltaNeg := 0, theta1 := 0, theta2 := 0 }

/-- Feasible anchored state on `netProfitBenchmarkParams` that meets demand with zero slack and
sells `alpha = 110` units of unused carbon allowance per period at `3995`, achieving negative
optimal robust cost. -/
noncomputable def netProfitLowState : AnchoredDecisionState 4 5 4 3 3 :=
  { base := withYuLiTheta netProfitBenchmarkParams netProfitLowPrimal
    Wanchor := fun j _ ↦ if j = 0 then netProfitSlot11200.1 else 0 }

/-- Feasible anchored state identical to `netProfitLowState` in all operational, emission, green,
and auxiliary fields except `alpha := 0` (forfeiting carbon sales revenue). -/
noncomputable def netProfitHighState : AnchoredDecisionState 4 5 4 3 3 :=
  { netProfitLowState with base := { netProfitLowState.base with alpha := 0 } }

private lemma netProfitLowState_base_eq :
    netProfitLowState.base = withYuLiTheta netProfitBenchmarkParams netProfitLowPrimal := rfl
private lemma netProfitLowState_base_theta1 :
    netProfitLowState.base.theta1 =
      yuLiOptTheta netProfitBenchmarkParams.Pr
        (costScenario netProfitBenchmarkParams netProfitLowState.base) := by
  rw [netProfitLowState_base_eq, withYuLiTheta_theta1,
    funext (costScenario_withYuLiTheta netProfitBenchmarkParams netProfitLowPrimal)]
private lemma netProfitLowState_base_theta2 :
    netProfitLowState.base.theta2 =
      yuLiOptTheta netProfitBenchmarkParams.Pr
        (emissionScenario netProfitBenchmarkParams netProfitLowState.base) := by
  rw [netProfitLowState_base_eq, withYuLiTheta_theta2,
    funext (emissionScenario_withYuLiTheta netProfitBenchmarkParams netProfitLowPrimal)]

private lemma netProfit_maxBuyerPrice_eq (t : Fin 4) :
    maxBuyerPrice netProfitBenchmarkParams t = 3995 := by
  have hBP : netProfitBenchmarkParams.BP t = ![(3985 : ℝ), 3990, 3995] := by rfl
  rw [maxBuyerPrice_def, hBP]
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun m _ ↦ ?_)
    (Finset.le_sup' (f := ![(3985 : ℝ), 3990, 3995]) (Finset.mem_univ (2 : Fin 3)))
  fin_cases m <;> norm_num

private lemma netProfitLow_periodEmission_eq (t : Fin 4) (s : Fin 3) :
    periodEmission netProfitBenchmarkParams netProfitLowPrimal t s =
      ![(102802 : ℝ) / 1250, 52773 / 625, 108437 / 1250] s := by
  rw [periodEmission_def]
  have hq1 : ∀ j k, netProfitLowPrimal.q j t k 1 = 0 := fun j k ↦ by
    change (if j = 0 then netProfitSlot11200.2 else 0) k 1 = 0
    by_cases hj : j = 0 <;> simp [hj, netProfitSlot11200]
  have ht0 : ∑ j : Fin 5, netProfitBenchmarkParams.d j *
      ∑ k : Fin 3, netProfitBenchmarkParams.CET j t k 1 * netProfitLowPrimal.q j t k 1 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [hq1 j]
  have hx : ∀ i, ∑ j : Fin 5, netProfitLowPrimal.x i j t = 2800 := fun i ↦ by
    change ∑ j : Fin 5, (if j = 0 then (2800 : ℝ) else 0) = 2800; simp [Finset.sum_ite_eq']
  have hcep : ∑ i : Fin 4, ∑ j : Fin 5,
      netProfitLowPrimal.x i j t * netProfitBenchmarkParams.CEP i j t = 392 / 5 := by
    have hrow : ∀ i : Fin 4, ∑ j : Fin 5,
        netProfitLowPrimal.x i j t * netProfitBenchmarkParams.CEP i j t = 2800 * (7 / 1000) := by
      intro i; change ∑ j : Fin 5, (if j = 0 then (2800 : ℝ) else 0) * (7 / 1000) = _
      rw [← Finset.sum_mul, Finset.sum_ite_eq']; simp
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  rw [ht0, zero_add, hcep]
  simp_rw [hx]
  fin_cases s <;> dsimp only [netProfitBenchmarkParams] <;> norm_num

/-- `netProfitLowState` satisfies full anchored supply-chain feasibility on
`netProfitBenchmarkParams`. -/
theorem isAnchoredSupplyChainFeasible_netProfitLowState :
    IsAnchoredSupplyChainFeasible netProfitBenchmarkParams netProfitLowState := by
  rw [isAnchoredSupplyChainFeasible_iff, isCoreConstraintFeasible_iff]
  have hslot : IsAnchoredTruckSlot netProfitSlot11200.1 netProfitSlot11200.2 ∧
      (11200 : ℝ) = ∑ d, anchoredBreakpoints netProfitBenchmarkParams.Mload d *
        ∑ n, netProfitSlot11200.1 d n := by
    refine ⟨isAnchoredTruckSlot_single_echelon
        (Optimization.isSOS2Pair_sos2SegmentWeight (2 : Fin 3) ⟨by norm_num, by norm_num⟩) 0, ?_⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hinterp : ∑ d, anchoredBreakpoints netProfitBenchmarkParams.Mload d *
        ∑ n, netProfitSlot11200.1 d n =
        Optimization.sos2Interp (anchoredBreakpoints netProfitBenchmarkParams.Mload)
          (Optimization.sos2SegmentWeight (2 : Fin 3) (13 / 20)) := by
      rw [Optimization.sos2Interp_def]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      change _ * ∑ n : Fin 2, (if n = 0 then Optimization.sos2SegmentWeight 2 (13 / 20) d
        else 0) = _
      simp only [Fin.sum_univ_two, ↓reduceIte, h10, add_zero, smul_eq_mul]; exact mul_comm _ _
    have hM : netProfitBenchmarkParams.Mload = ![(3000 : ℝ), 6000, 14000] := by rfl
    have ha : anchoredBreakpoints netProfitBenchmarkParams.Mload (2 : Fin 3).castSucc = 6000 := by
      change anchoredBreakpoints netProfitBenchmarkParams.Mload (1 : Fin 3).succ = 6000
      rw [anchoredBreakpoints_succ, hM]; rfl
    have hb : anchoredBreakpoints netProfitBenchmarkParams.Mload (2 : Fin 3).succ = 14000 := by
      rw [anchoredBreakpoints_succ, hM]; rfl
    rw [hinterp, Optimization.sos2Interp_sos2SegmentWeight, smul_eq_mul, smul_eq_mul, ha, hb]
    norm_num
  have htruck : IsAnchoredTruckFeasible netProfitBenchmarkParams netProfitLowState := by
    rw [isAnchoredTruckFeasible_iff]
    refine ⟨fun j t ↦ ?_, fun j t ↦ ?_⟩
    · simp only [netProfitLowState_base_eq, withYuLiTheta_x]
      change ∑ i : Fin 4, (if j = 0 then (2800 : ℝ) else 0) =
        ∑ d, anchoredBreakpoints netProfitBenchmarkParams.Mload d *
          ∑ n, (if j = 0 then netProfitSlot11200.1 else 0) d n
      by_cases hj : j = 0
      · subst hj; simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [← hslot.2]; norm_num
      · simp [hj]
    · simp only [netProfitLowState_base_eq, withYuLiTheta_q]
      change IsAnchoredTruckSlot (if j = 0 then netProfitSlot11200.1 else 0)
        (if j = 0 then netProfitSlot11200.2 else 0)
      by_cases hj : j = 0
      · subst hj; simp only [↓reduceIte]; exact hslot.1
      · simp only [hj, ↓reduceIte]; exact isAnchoredTruckSlot_zero
  have htruckUnfold :=
    (isAnchoredTruckFeasible_iff netProfitBenchmarkParams netProfitLowState).mp htruck
  have hnonneg : IsDecisionNonneg netProfitLowState.base := by
    rw [isDecisionNonneg_iff]
    simp only [netProfitLowState_base_eq, withYuLiTheta_x, withYuLiTheta_r, withYuLiTheta_b,
      withYuLiTheta_alpha, withYuLiTheta_beta, withYuLiTheta_deltaPos, withYuLiTheta_deltaNeg]
    refine ⟨fun _ j _ ↦ ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ ↦ by change (0 : ℝ) ≤ 110; norm_num, fun _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl,
      fun _ _ _ _ ↦ le_rfl,
      fun j t k n ↦ ((isAnchoredTruckSlot_iff _ _).mp (htruckUnfold.2 j t)).2.1 k n⟩
    change 0 ≤ if j = 0 then (2800 : ℝ) else 0; split_ifs <;> norm_num
  have hcap : IsCapFeasible netProfitBenchmarkParams netProfitLowState.base := by
    rw [isCapFeasible_iff]; intro t s
    have hpe : periodEmission netProfitBenchmarkParams netProfitLowState.base t s =
        periodEmission netProfitBenchmarkParams netProfitLowPrimal t s := by
      simp [periodEmission_def, netProfitLowState_base_eq]
    rw [hpe, netProfitLow_periodEmission_eq]
    have hCAP : netProfitBenchmarkParams.CAP t = 198 := by rfl
    have ha : netProfitLowState.base.alpha t = 110 := by
      simp [netProfitLowState_base_eq, netProfitLowPrimal]
    have hb : netProfitLowState.base.beta t = 0 := by
      simp [netProfitLowState_base_eq, netProfitLowPrimal]
    rw [hCAP, ha, hb]; fin_cases s <;> norm_num
  have hbal : IsInventoryBalanced netProfitBenchmarkParams netProfitLowState.base := by
    rw [isInventoryBalanced_iff]; intro i t s
    simp only [netProfitLowState_base_eq, withYuLiTheta_x, withYuLiTheta_r, withYuLiTheta_b,
      withYuLiTheta_deltaPos, withYuLiTheta_deltaNeg]
    have hx : ∑ j : Fin 5, netProfitLowPrimal.x i j t = 2800 := by
      change ∑ j : Fin 5, (if j = 0 then (2800 : ℝ) else 0) = 2800; simp [Finset.sum_ite_eq']
    have hr : netProfitLowPrimal.r i t = 0 := rfl
    have hb : netProfitLowPrimal.b i t = 0 := rfl
    have hpr : prevPeriodVal netProfitLowPrimal.r i t = 0 := by
      rw [prevPeriodVal_def]; split_ifs <;> rfl
    have hpb : prevPeriodVal netProfitLowPrimal.b i t = 0 := by
      rw [prevPeriodVal_def]; split_ifs <;> rfl
    have hdp : ∑ j : Fin 5, netProfitLowPrimal.deltaPos s i j t = 0 := by
      change ∑ _ : Fin 5, (0 : ℝ) = 0; simp
    have hdn : ∑ j : Fin 5, netProfitLowPrimal.deltaNeg s i j t = 0 := by
      change ∑ _ : Fin 5, (0 : ℝ) = 0; simp
    have hde : (netProfitBenchmarkParams.u s i t * netProfitBenchmarkParams.e s i t +
        netProfitBenchmarkParams.p s i t * netProfitBenchmarkParams.v s i t + 1) * 2800 =
        netProfitBenchmarkParams.DE s i t := by
      fin_cases s <;> dsimp only [netProfitBenchmarkParams] <;> norm_num
    rw [hx, hr, hb, hpr, hpb, hdp, hdn]
    linarith [hde, mul_comm (netProfitBenchmarkParams.p s i t) (netProfitBenchmarkParams.v s i t)]
  have hprice : IsPriceDetected netProfitBenchmarkParams netProfitLowState.base := by
    rw [isPriceDetected_iff]
    simp [netProfitLowState_base_eq, netProfitLowPrimal]
  exact ⟨⟨hnonneg,
      by rw [netProfitLowState_base_theta1]; exact isYuLiAux_yuLiOptTheta _ _,
      by rw [netProfitLowState_base_theta2]; exact isYuLiAux_yuLiOptTheta _ _,
      hcap, hprice, hbal⟩, htruck⟩

/-- `netProfitHighState` satisfies full anchored supply-chain feasibility on
`netProfitBenchmarkParams`. -/
theorem isAnchoredSupplyChainFeasible_netProfitHighState :
    IsAnchoredSupplyChainFeasible netProfitBenchmarkParams netProfitHighState := by
  have hlow := isAnchoredSupplyChainFeasible_netProfitLowState
  rw [isAnchoredSupplyChainFeasible_iff, isCoreConstraintFeasible_iff] at hlow ⊢
  rcases hlow with ⟨⟨hnn, hyu1, hyu2, hcap, hprice, hbal⟩, htruck⟩
  have hShift : ∀ s, costScenario netProfitBenchmarkParams netProfitHighState.base s =
      costScenario netProfitBenchmarkParams netProfitLowState.base s + 1757800 := by
    intro s
    rw [costScenario_eq_operationalCost_add_trading, costScenario_eq_operationalCost_add_trading]
    have hop : operationalCost netProfitBenchmarkParams netProfitHighState.base s =
        operationalCost netProfitBenchmarkParams netProfitLowState.base s := by
      simp [netProfitHighState, operationalCost_def, operationalPeriodCost_def]
    have hbH : netProfitHighState.base.beta = netProfitLowState.base.beta := rfl
    have hpH : netProfitHighState.base.phi = netProfitLowState.base.phi := rfl
    have hsumL : ∑ t : Fin 4, netProfitLowState.base.alpha t * netProfitLowState.base.tau t =
        1757800 := by
      have haL : ∀ t, netProfitLowState.base.alpha t = 110 := fun _ ↦ by
        simp [netProfitLowState_base_eq, netProfitLowPrimal]
      have htL : ∀ t, netProfitLowState.base.tau t = 3995 := fun t ↦ by
        simp [netProfitLowState_base_eq, netProfitLowPrimal, netProfit_maxBuyerPrice_eq]
      simp_rw [haL, htL, Fin.sum_univ_four]; norm_num
    have hsumH : ∑ t : Fin 4, netProfitHighState.base.alpha t * netProfitHighState.base.tau t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        rw [show netProfitHighState.base.alpha t = 0 from rfl, zero_mul]
    rw [hop, hbH, hpH, hsumH, hsumL]; ring
  have hyu1H : IsYuLiAux netProfitBenchmarkParams.Pr
      (costScenario netProfitBenchmarkParams netProfitHighState.base)
      netProfitHighState.base.theta1 := by
    rw [isYuLiAux_iff] at hyu1 ⊢
    refine ⟨fun s ↦ ?_, hyu1.2⟩
    have hmean : ∑ s' : Fin 3, netProfitBenchmarkParams.Pr s' *
        costScenario netProfitBenchmarkParams netProfitHighState.base s' =
        (∑ s' : Fin 3, netProfitBenchmarkParams.Pr s' *
          costScenario netProfitBenchmarkParams netProfitLowState.base s') + 1757800 := by
      simp_rw [hShift, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [netProfitBenchmarkParams_standing_assumptions.1.sum_eq_one, one_mul]
    have hth : netProfitHighState.base.theta1 s = netProfitLowState.base.theta1 s := rfl
    rw [hShift s, hmean, hth]; linarith [hyu1.1 s]
  have hyu2H : IsYuLiAux netProfitBenchmarkParams.Pr
      (emissionScenario netProfitBenchmarkParams netProfitHighState.base)
      netProfitHighState.base.theta2 := by
    have hem : emissionScenario netProfitBenchmarkParams netProfitHighState.base =
        emissionScenario netProfitBenchmarkParams netProfitLowState.base := by
      funext s; simp [netProfitHighState, emissionScenario_def]
    rw [hem]; exact hyu2
  have hcapH : IsCapFeasible netProfitBenchmarkParams netProfitHighState.base := by
    rw [isCapFeasible_iff] at hcap ⊢; intro t s
    have hpe : periodEmission netProfitBenchmarkParams netProfitHighState.base t s =
        periodEmission netProfitBenchmarkParams netProfitLowState.base t s := by
      simp [netProfitHighState, periodEmission_def]
    have haH : netProfitHighState.base.alpha t = 0 := rfl
    have haL : netProfitLowState.base.alpha t = 110 := by
      simp [netProfitLowState_base_eq, netProfitLowPrimal]
    have hbH : netProfitHighState.base.beta t = netProfitLowState.base.beta t := rfl
    linarith [hcap t s]
  have hnnH : IsDecisionNonneg netProfitHighState.base := by
    rw [isDecisionNonneg_iff]
    exact ⟨hnn.x_nonneg, hnn.r_nonneg, hnn.b_nonneg, fun _ ↦ le_rfl, hnn.beta_nonneg,
      hnn.deltaPos_nonneg, hnn.deltaNeg_nonneg, hnn.q_isBinary⟩
  have hpriceH : IsPriceDetected netProfitBenchmarkParams netProfitHighState.base := by
    rw [isPriceDetected_iff] at hprice ⊢; exact hprice
  have hbalH : IsInventoryBalanced netProfitBenchmarkParams netProfitHighState.base := by
    rw [isInventoryBalanced_iff] at hbal ⊢; exact hbal
  have htruckH : IsAnchoredTruckFeasible netProfitBenchmarkParams netProfitHighState := by
    rw [isAnchoredTruckFeasible_iff] at htruck ⊢; exact htruck
  exact ⟨⟨hnnH, hyu1H, hyu2H, hcapH, hpriceH, hbalH⟩, htruckH⟩

private lemma netProfitHigh_opPeriodCost_eq (t : Fin 4) (s : Fin 3) :
    operationalPeriodCost netProfitBenchmarkParams netProfitHighState.base t s =
      ![(835913 : ℝ) / 5, 873209 / 5, 911093 / 5] s * (26 / 25 : ℝ) ^ (t : ℕ) := by
  rw [operationalPeriodCost_def]
  have hxH : netProfitHighState.base.x = netProfitLowPrimal.x := by
    simp [netProfitHighState, netProfitLowState_base_eq]
  have hrH : netProfitHighState.base.r = netProfitLowPrimal.r := by
    simp [netProfitHighState, netProfitLowState_base_eq]
  have hbH : netProfitHighState.base.b = netProfitLowPrimal.b := by
    simp [netProfitHighState, netProfitLowState_base_eq]
  have hqH : netProfitHighState.base.q = netProfitLowPrimal.q := by
    simp [netProfitHighState, netProfitLowState_base_eq]
  have hx : ∀ i, ∑ j : Fin 5, netProfitHighState.base.x i j t = 2800 := fun i ↦ by
    rw [hxH]; change ∑ j : Fin 5, (if j = 0 then (2800 : ℝ) else 0) = 2800
    simp [Finset.sum_ite_eq']
  have h1 : ∑ j : Fin 5, netProfitBenchmarkParams.L s j t *
      ∑ i : Fin 4, netProfitBenchmarkParams.G i j t * netProfitHighState.base.x i j t =
      4 * netProfitBenchmarkParams.L s 0 t * (7 * (26 / 25 : ℝ) ^ (t : ℕ)) * 2800 := by
    have hrow : ∀ j : Fin 5,
        (∑ i : Fin 4, netProfitBenchmarkParams.G i j t * netProfitHighState.base.x i j t) =
          if j = 0 then 4 * (7 * (26 / 25 : ℝ) ^ (t : ℕ)) * 2800 else 0 := fun j ↦ by
      rw [hxH]; change (∑ _ : Fin 4,
        (7 * (26 / 25 : ℝ) ^ (t : ℕ)) * (if j = 0 then (2800 : ℝ) else 0)) = _
      split_ifs <;> simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    simp_rw [hrow, mul_ite, mul_zero, Finset.sum_ite_eq']; simp; ring
  have h2 : ∑ i : Fin 4, netProfitBenchmarkParams.e s i t *
      ∑ j : Fin 5, netProfitBenchmarkParams.O i j t * netProfitHighState.base.x i j t =
      4 * netProfitBenchmarkParams.e s 0 t * (6 * (26 / 25 : ℝ) ^ (t : ℕ)) * 2800 := by
    have hrow : ∀ i : Fin 4,
        (∑ j : Fin 5, netProfitBenchmarkParams.O i j t * netProfitHighState.base.x i j t) =
          (6 * (26 / 25 : ℝ) ^ (t : ℕ)) * 2800 := fun i ↦ by
      rw [hxH]
      change ∑ j : Fin 5, (6 * (26 / 25 : ℝ) ^ (t : ℕ)) * (if j = 0 then (2800 : ℝ) else 0) = _
      simp [mul_ite, Finset.sum_ite_eq']
    simp_rw [hrow, Fin.sum_univ_four]
    have he : ∀ i : Fin 4, netProfitBenchmarkParams.e s i t = netProfitBenchmarkParams.e s 0 t :=
      fun _ ↦ rfl
    simp_rw [he]; ring
  have h3 : ∑ i : Fin 4, ∑ j : Fin 5,
      netProfitHighState.base.x i j t * netProfitBenchmarkParams.C s i j t =
      4 * 2800 * netProfitBenchmarkParams.C s 0 0 t := by
    have hrow : ∀ i : Fin 4, ∑ j : Fin 5,
        netProfitHighState.base.x i j t * netProfitBenchmarkParams.C s i j t =
        2800 * netProfitBenchmarkParams.C s 0 0 t := fun i ↦ by
      rw [hxH]
      change ∑ j : Fin 5,
        (if j = 0 then (2800 : ℝ) else 0) * netProfitBenchmarkParams.C s 0 0 t = _
      simp [ite_mul, Finset.sum_ite_eq']
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have h4 : ∑ i : Fin 4, netProfitHighState.base.r i t * netProfitBenchmarkParams.h i t = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [hrH, show netProfitLowPrimal.r i t = 0 from rfl, zero_mul]
  have h5 : ∑ i : Fin 4, netProfitHighState.base.b i t * netProfitBenchmarkParams.f i t = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [hbH, show netProfitLowPrimal.b i t = 0 from rfl, zero_mul]
  have hdc : ∀ i : Fin 4, ∑ j : Fin 5,
      netProfitHighState.base.x i j t * netProfitBenchmarkParams.DC i t =
      2800 * (5 * (26 / 25 : ℝ) ^ (t : ℕ)) := fun i ↦ by
    rw [hxH]
    change ∑ j : Fin 5, (if j = 0 then (2800 : ℝ) else 0) * (5 * (26 / 25 : ℝ) ^ (t : ℕ)) = _
    simp [ite_mul, Finset.sum_ite_eq']
  have h6 : ∑ i : Fin 4, netProfitBenchmarkParams.e s i t *
      ∑ j : Fin 5, netProfitHighState.base.x i j t * netProfitBenchmarkParams.DC i t =
      4 * netProfitBenchmarkParams.e s 0 t * 2800 * (5 * (26 / 25 : ℝ) ^ (t : ℕ)) := by
    simp_rw [hdc, Fin.sum_univ_four]
    have he : ∀ i : Fin 4, netProfitBenchmarkParams.e s i t = netProfitBenchmarkParams.e s 0 t :=
      fun _ ↦ rfl
    simp_rw [he]; ring
  have h7 : ∑ i : Fin 4, netProfitBenchmarkParams.p s i t *
      ∑ j : Fin 5, netProfitHighState.base.x i j t * netProfitBenchmarkParams.DC i t =
      4 * netProfitBenchmarkParams.p s 0 t * 2800 * (5 * (26 / 25 : ℝ) ^ (t : ℕ)) := by
    simp_rw [hdc, Fin.sum_univ_four]
    have hp : ∀ i : Fin 4, netProfitBenchmarkParams.p s i t = netProfitBenchmarkParams.p s 0 t :=
      fun _ ↦ rfl
    simp_rw [hp]; ring
  have h12 : ∑ j : Fin 5, ∑ k : Fin 3, ∑ n : Fin 2,
      netProfitBenchmarkParams.TC j t k n * netProfitHighState.base.q j t k n =
      45 * (26 / 25 : ℝ) ^ (t : ℕ) := by
    have hq : ∀ j : Fin 5, ∀ k n, netProfitHighState.base.q j t k n =
        if j = 0 then netProfitSlot11200.2 k n else 0 := fun j k n ↦ by
      rw [hqH]; change (if j = 0 then netProfitSlot11200.2 else 0) k n = _
      by_cases hj : j = 0 <;> simp [hj]
    have hrow : ∀ j : Fin 5, (∑ k : Fin 3, ∑ n : Fin 2,
        netProfitBenchmarkParams.TC j t k n * netProfitHighState.base.q j t k n) =
        if j = 0 then 45 * (26 / 25 : ℝ) ^ (t : ℕ) else 0 := fun j ↦ by
      simp_rw [hq j]
      by_cases hj : j = 0
      · subst hj; simp only [↓reduceIte, netProfitSlot11200, Fin.sum_univ_three, Fin.sum_univ_two,
          netProfitBenchmarkParams]; norm_num
      · simp [hj]
    simp_rw [hrow, Finset.sum_ite_eq']; simp
  rw [h1, h2, h3, h4, h5, h6, h7, h12]
  simp_rw [hx]
  fin_cases s <;> dsimp only [netProfitBenchmarkParams] <;> norm_num <;> ring

private lemma netProfitHigh_costScenario_eq (s : Fin 3) :
    costScenario netProfitBenchmarkParams netProfitHighState.base s =
      ![(55463663463 : ℝ) / 78125, 57938290359 / 78125, 60451931643 / 78125] s := by
  rw [costScenario_eq_operationalCost_add_trading, operationalCost_def]
  have ha : ∑ t : Fin 4, netProfitHighState.base.alpha t * netProfitHighState.base.tau t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by rw [show netProfitHighState.base.alpha t = 0 from rfl, zero_mul]
  have hb : ∑ t : Fin 4, netProfitHighState.base.beta t * netProfitHighState.base.phi t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      change netProfitLowState.base.beta t * _ = 0
      simp [netProfitLowState_base_eq, netProfitLowPrimal]
  rw [ha, hb, sub_zero, add_zero]
  simp_rw [netProfitHigh_opPeriodCost_eq, Fin.sum_univ_four]
  fin_cases s <;> norm_num

private lemma netProfitLow_costScenario_eq (s : Fin 3) :
    costScenario netProfitBenchmarkParams netProfitLowState.base s =
      ![(55463663463 : ℝ) / 78125, 57938290359 / 78125, 60451931643 / 78125] s - 1757800 := by
  rw [costScenario_eq_operationalCost_add_trading]
  have hop : operationalCost netProfitBenchmarkParams netProfitLowState.base s =
      costScenario netProfitBenchmarkParams netProfitHighState.base s := by
    have h1 : operationalCost netProfitBenchmarkParams netProfitLowState.base s =
        operationalCost netProfitBenchmarkParams netProfitHighState.base s := by
      simp [netProfitHighState, operationalCost_def, operationalPeriodCost_def]
    rw [h1, costScenario_eq_operationalCost_add_trading]
    have ha : ∑ t : Fin 4, netProfitHighState.base.alpha t * netProfitHighState.base.tau t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        rw [show netProfitHighState.base.alpha t = 0 from rfl, zero_mul]
    have hb : ∑ t : Fin 4, netProfitHighState.base.beta t * netProfitHighState.base.phi t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        change netProfitLowState.base.beta t * _ = 0
        simp [netProfitLowState_base_eq, netProfitLowPrimal]
    rw [ha, hb, sub_zero, add_zero]
  have haL : ∑ t : Fin 4, netProfitLowState.base.alpha t * netProfitLowState.base.tau t =
      1757800 := by
    have ha0 : ∀ t, netProfitLowState.base.alpha t = 110 := fun _ ↦ by
      simp [netProfitLowState_base_eq, netProfitLowPrimal]
    have ht0 : ∀ t, netProfitLowState.base.tau t = 3995 := fun t ↦ by
      simp [netProfitLowState_base_eq, netProfitLowPrimal, netProfit_maxBuyerPrice_eq]
    simp_rw [ha0, ht0, Fin.sum_univ_four]
    norm_num
  have hbL : ∑ t : Fin 4, netProfitLowState.base.beta t * netProfitLowState.base.phi t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by simp [netProfitLowState_base_eq, netProfitLowPrimal]
  rw [hop, netProfitHigh_costScenario_eq, haL, hbL, add_zero]

private lemma netProfitLowPrimal_expectedInfeasibility :
    expectedInfeasibility netProfitBenchmarkParams netProfitLowPrimal = 0 := by
  rw [expectedInfeasibility_def]
  exact Finset.sum_eq_zero fun s _ ↦ by
    simp [totalInfeasibility_def, netProfitLowPrimal]

private lemma netProfit_z1_high_eq :
    robustCostObj netProfitBenchmarkParams 15 50 netProfitHighState.base = 2919244947 / 3125 := by
  have hPr := netProfitBenchmarkParams_standing_assumptions.1
  have hexi : expectedInfeasibility netProfitBenchmarkParams netProfitHighState.base = 0 := by
    rw [expectedInfeasibility_def]
    exact Finset.sum_eq_zero fun s _ ↦ by
      simp [totalInfeasibility_def, netProfitHighState, netProfitLowState_base_eq,
        netProfitLowPrimal]
  have hth : netProfitHighState.base.theta1 =
      yuLiOptTheta netProfitBenchmarkParams.Pr
        (costScenario netProfitBenchmarkParams netProfitHighState.base) := by
    ext s
    have hth1 : netProfitHighState.base.theta1 s =
        yuLiOptTheta netProfitBenchmarkParams.Pr
          (costScenario netProfitBenchmarkParams netProfitLowPrimal) s := by
      change netProfitLowState.base.theta1 s = _
      rw [netProfitLowState_base_eq, withYuLiTheta_theta1]
    rw [hth1, yuLiOptTheta_def, yuLiOptTheta_def]
    have hdiff : ∀ s', costScenario netProfitBenchmarkParams netProfitLowPrimal s' =
        costScenario netProfitBenchmarkParams netProfitHighState.base s' - 1757800 := fun s' ↦
      (costScenario_withYuLiTheta netProfitBenchmarkParams netProfitLowPrimal s').symm.trans
        ((netProfitLow_costScenario_eq s').trans (by rw [netProfitHigh_costScenario_eq]))
    simp_rw [hdiff, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hPr.sum_eq_one, one_mul]
    congr 1; ring
  rw [robustCostObj_eq_linSolRobust, hexi, mul_zero, add_zero, hth, linSolRobust_yuLiOptTheta,
    absSolRobust_def]
  simp_rw [Fin.sum_univ_three, netProfitHigh_costScenario_eq]
  dsimp only [netProfitBenchmarkParams]; norm_num

private lemma netProfit_z1_low_eq :
    robustCostObj netProfitBenchmarkParams 15 50 netProfitLowState.base = -2573880053 / 3125 := by
  rw [netProfitLowState_base_eq, robustCostObj_withYuLiTheta,
    netProfitLowPrimal_expectedInfeasibility, mul_zero, add_zero, absSolRobust_def]
  have hcs : costScenario netProfitBenchmarkParams netProfitLowPrimal =
      costScenario netProfitBenchmarkParams netProfitLowState.base :=
    funext fun s ↦ (costScenario_withYuLiTheta netProfitBenchmarkParams netProfitLowPrimal s).symm
  simp_rw [Fin.sum_univ_three, hcs, netProfitLow_costScenario_eq]
  dsimp only [netProfitBenchmarkParams]; norm_num

private lemma netProfit_z2_low_eq :
    robustEmissionObj netProfitBenchmarkParams 15 50 netProfitLowState.base = 49098 / 125 := by
  have hem : ∀ s, emissionScenario netProfitBenchmarkParams netProfitLowPrimal s =
      ![(205604 : ℝ) / 625, 211092 / 625, 216874 / 625] s := fun s ↦ by
    rw [← sum_periodEmission_eq_emissionScenario]
    simp_rw [netProfitLow_periodEmission_eq, Fin.sum_univ_four]
    fin_cases s <;> norm_num
  rw [netProfitLowState_base_eq, robustEmissionObj_withYuLiTheta,
    netProfitLowPrimal_expectedInfeasibility, mul_zero, add_zero, absSolRobust_def]
  simp_rw [Fin.sum_univ_three, hem]
  dsimp only [netProfitBenchmarkParams]; norm_num

private lemma netProfitLow_qualitativeGreen_eq :
    qualitativeGreenObj netProfitBenchmarkParams netProfitLowState.base = 1075200 := by
  rw [qualitativeGreenObj_eq_sum_add]
  have hrow : ∀ (i : Fin 4) (j : Fin 5) (t : Fin 4),
      (netProfitBenchmarkParams.EM i j t + netProfitBenchmarkParams.GP i j t +
        netProfitBenchmarkParams.RE i j t + netProfitBenchmarkParams.PT i j t) *
        netProfitLowState.base.x i j t = if j = 0 then 24 * 2800 else 0 := fun i j t ↦ by
    simp only [netProfitLowState_base_eq, withYuLiTheta_x]
    change ((3 + (j : ℝ)) + (4 + (j : ℝ)) + (8 - (j : ℝ)) + (9 - (j : ℝ))) *
        (if j = 0 then (2800 : ℝ) else 0) = _
    split_ifs <;> ring
  simp_rw [hrow, Fin.sum_univ_four, Fin.sum_univ_five]
  norm_num

/-- Objective values on `(netProfitLowState, netProfitHighState)`: `robustCostObj` flips sign
(`z₁(low) < 0 < z₁(high)`), while `robustEmissionObj > 0` and `qualitativeGreenObj > 0` coincide
identically. -/
theorem netProfit_objectives_low_high :
    robustCostObj netProfitBenchmarkParams 15 50 netProfitLowState.base < 0 ∧
      0 < robustCostObj netProfitBenchmarkParams 15 50 netProfitHighState.base ∧
      robustEmissionObj netProfitBenchmarkParams 15 50 netProfitLowState.base =
        robustEmissionObj netProfitBenchmarkParams 15 50 netProfitHighState.base ∧
      0 < robustEmissionObj netProfitBenchmarkParams 15 50 netProfitLowState.base ∧
      qualitativeGreenObj netProfitBenchmarkParams netProfitLowState.base =
        qualitativeGreenObj netProfitBenchmarkParams netProfitHighState.base ∧
      0 < qualitativeGreenObj netProfitBenchmarkParams netProfitLowState.base := by
  have hemEq : robustEmissionObj netProfitBenchmarkParams 15 50 netProfitLowState.base =
      robustEmissionObj netProfitBenchmarkParams 15 50 netProfitHighState.base := by
    simp [netProfitHighState, robustEmissionObj_def, emissionScenario_def,
      expectedInfeasibility_def, totalInfeasibility_def]
  have hgrEq : qualitativeGreenObj netProfitBenchmarkParams netProfitLowState.base =
      qualitativeGreenObj netProfitBenchmarkParams netProfitHighState.base := by
    simp [netProfitHighState, qualitativeGreenObj_def]
  rw [netProfit_z1_low_eq, netProfit_z1_high_eq, hemEq, hgrEq]
  have hemH : robustEmissionObj netProfitBenchmarkParams 15 50 netProfitHighState.base =
      49098 / 125 := by rw [← hemEq, netProfit_z2_low_eq]
  have hgrH : qualitativeGreenObj netProfitBenchmarkParams netProfitHighState.base = 1075200 := by
    rw [← hgrEq, netProfitLow_qualitativeGreen_eq]
  rw [hemH, hgrH]; norm_num

/-- Strict Pareto dominance `triObjVec netProfitLowState < triObjVec netProfitHighState` in the
product order on `Fin 3 → ℝ`. -/
theorem netProfitLowState_pareto_lt_high :
    triObjVec netProfitBenchmarkParams 15 15 50 netProfitLowState.base <
      triObjVec netProfitBenchmarkParams 15 15 50 netProfitHighState.base := by
  obtain ⟨hz1L, hz1H, hem, _, hgr, _⟩ := netProfit_objectives_low_high
  rw [Pi.lt_def]
  refine ⟨fun k ↦ ?_, 0, ?_⟩
  · fin_cases k
    · simp only [triObjVec_def]; exact le_of_lt (hz1L.trans hz1H)
    · simp only [triObjVec_def]; exact le_of_eq hem
    · simp only [triObjVec_def]; exact le_of_eq (congrArg Neg.neg hgr)
  · rw [triObjVec_zero, triObjVec_zero]; exact hz1L.trans hz1H

/-- On the two-point feasible family `F = {netProfitLowState, netProfitHighState}`, the values at
`netProfitLowState` are exact Step-1 optima (`IsLeast` for cost and emission, `IsGreatest` for
qualitative green score). -/
theorem netProfit_twoPoint_step1_optima :
    let F : Set (AnchoredDecisionState 4 5 4 3 3) := {netProfitLowState, netProfitHighState}
    IsLeast ((fun st ↦ robustCostObj netProfitBenchmarkParams 15 50 st.base) '' F)
        (robustCostObj netProfitBenchmarkParams 15 50 netProfitLowState.base) ∧
      IsLeast ((fun st ↦ robustEmissionObj netProfitBenchmarkParams 15 50 st.base) '' F)
        (robustEmissionObj netProfitBenchmarkParams 15 50 netProfitLowState.base) ∧
      IsGreatest ((fun st ↦ qualitativeGreenObj netProfitBenchmarkParams st.base) '' F)
        (qualitativeGreenObj netProfitBenchmarkParams netProfitLowState.base) := by
  dsimp only
  obtain ⟨hz1L, hz1H, hem, _, hgr, _⟩ := netProfit_objectives_low_high
  refine ⟨⟨⟨netProfitLowState, Or.inl rfl, rfl⟩, ?_⟩,
    ⟨⟨netProfitLowState, Or.inl rfl, rfl⟩, ?_⟩,
    ⟨⟨netProfitLowState, Or.inl rfl, rfl⟩, ?_⟩⟩
  · rintro _ ⟨st, rfl | rfl, rfl⟩ <;> [exact le_rfl; exact le_of_lt (hz1L.trans hz1H)]
  · rintro _ ⟨st, rfl | rfl, rfl⟩ <;> [exact le_rfl; exact le_of_eq hem]
  · rintro _ ⟨st, rfl | rfl, rfl⟩ <;> [exact le_rfl; exact le_of_eq hgr.symm]

/-- At exact Step-1 optima on `{netProfitLowState, netProfitHighState}`, `netProfitHighState`
satisfies all three Step-1 bounds (`z₁ - z₁* ≥ 0`, `z₂ - z₂* ≥ 0`, `z₃* - z₃ ≥ 0`), yet literal
`evalLiteralTotalObj` evaluates strictly below `0`, strictly prefers `netProfitHighState` over
`netProfitLowState`, and minimizes at the Pareto-dominated `netProfitHighState`. -/
theorem evalLiteralTotalObj_neg_and_dominated_on_netProfit :
    let z1Star := robustCostObj netProfitBenchmarkParams 15 50 netProfitLowState.base
    let z2Star := robustEmissionObj netProfitBenchmarkParams 15 50 netProfitLowState.base
    let z3Star := qualitativeGreenObj netProfitBenchmarkParams netProfitLowState.base
    let F : Set (AnchoredDecisionState 4 5 4 3 3) := {netProfitLowState, netProfitHighState}
    (0 ≤ robustCostObj netProfitBenchmarkParams 15 50 netProfitHighState.base - z1Star ∧
      0 ≤ robustEmissionObj netProfitBenchmarkParams 15 50 netProfitHighState.base - z2Star ∧
      0 ≤ z3Star - qualitativeGreenObj netProfitBenchmarkParams netProfitHighState.base) ∧
      evalLiteralTotalObj netProfitBenchmarkParams 15 15 50 z1Star z2Star z3Star
        netProfitHighState.base < 0 ∧
      evalLiteralTotalObj netProfitBenchmarkParams 15 15 50 z1Star z2Star z3Star
        netProfitHighState.base <
        evalLiteralTotalObj netProfitBenchmarkParams 15 15 50 z1Star z2Star z3Star
          netProfitLowState.base ∧
      IsMinOn (fun st ↦ evalLiteralTotalObj netProfitBenchmarkParams 15 15 50
        z1Star z2Star z3Star st.base) F netProfitHighState ∧
      ¬ Multiobjective.IsEfficient F
        (fun st ↦ triObjVec netProfitBenchmarkParams 15 15 50 st.base) netProfitHighState := by
  dsimp only
  obtain ⟨hz1L, hz1H, hem, _, hgr, _⟩ := netProfit_objectives_low_high
  have hEvalH : evalLiteralTotalObj netProfitBenchmarkParams 15 15 50
      (robustCostObj netProfitBenchmarkParams 15 50 netProfitLowState.base)
      (robustEmissionObj netProfitBenchmarkParams 15 50 netProfitLowState.base)
      (qualitativeGreenObj netProfitBenchmarkParams netProfitLowState.base)
      netProfitHighState.base < 0 := by
    rw [evalLiteralTotalObj_def, literalTotalObj_def, hem, hgr]
    simp only [sub_self, zero_div, add_zero]
    rw [netProfit_z1_low_eq, netProfit_z1_high_eq]; norm_num
  have hEvalL : evalLiteralTotalObj netProfitBenchmarkParams 15 15 50
      (robustCostObj netProfitBenchmarkParams 15 50 netProfitLowState.base)
      (robustEmissionObj netProfitBenchmarkParams 15 50 netProfitLowState.base)
      (qualitativeGreenObj netProfitBenchmarkParams netProfitLowState.base)
      netProfitLowState.base = 0 := by
    rw [evalLiteralTotalObj_def, literalTotalObj_def]; simp
  refine ⟨⟨sub_nonneg.mpr (le_of_lt (hz1L.trans hz1H)), sub_nonneg.mpr (le_of_eq hem),
      sub_nonneg.mpr (le_of_eq hgr.symm)⟩, hEvalH, by linarith, ?_, ?_⟩
  · rintro st (rfl | rfl) <;> [exact le_of_lt (by linarith); exact le_rfl]
  · exact fun heff ↦ heff.not_lt (Or.inl rfl) netProfitLowState_pareto_lt_high

/-- For every choice of reference bounds `(z1Star, z2Star, z3Star)` with
`z1Star ≤ robustCostObj ... netProfitLowState.base` (`< 0`) and nonzero `z2Star, z3Star`,
`evalLiteralTotalObj` strictly prefers the higher-cost dominated state `netProfitHighState` over
`netProfitLowState`. -/
theorem evalLiteralTotalObj_reversal_forall_bounds {z1Star z2Star z3Star : ℝ}
    (hz1 : z1Star ≤ robustCostObj netProfitBenchmarkParams 15 50 netProfitLowState.base)
    (hz2 : z2Star ≠ 0) (hz3 : z3Star ≠ 0) :
    evalLiteralTotalObj netProfitBenchmarkParams 15 15 50 z1Star z2Star z3Star
      netProfitHighState.base <
    evalLiteralTotalObj netProfitBenchmarkParams 15 15 50 z1Star z2Star z3Star
      netProfitLowState.base := by
  obtain ⟨hz1L, hz1H, hem, _, hgr, _⟩ := netProfit_objectives_low_high
  have hz1neg : z1Star < 0 := lt_of_le_of_lt hz1 hz1L
  rw [evalLiteralTotalObj_eq_weightedObj_sub_one _ _ _ _ hz1neg.ne hz2 hz3,
    evalLiteralTotalObj_eq_weightedObj_sub_one _ _ _ _ hz1neg.ne hz2 hz3,
    Multiobjective.weightedObj_apply, Multiobjective.weightedObj_apply]
  simp_rw [Fin.sum_univ_three]
  simp only [triObjVec_zero, triObjVec_one, triObjVec_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hem, hgr]
  have h1 :
      (1 / z1Star) * robustCostObj netProfitBenchmarkParams 15 50 netProfitHighState.base <
        (1 / z1Star) * robustCostObj netProfitBenchmarkParams 15 50 netProfitLowState.base :=
    mul_lt_mul_of_neg_left (hz1L.trans hz1H) (one_div_neg.mpr hz1neg)
  linarith

/-- Repaired Step-2 normalization theorem: for any reference bounds `(z1Star, z2Star, z3Star)`
bounding `{netProfitLowState, netProfitHighState}` with `z1Star ≤ z₁(low) < 0`,
`0 < z2Star ≤ z₂(low)`, and `z₃(low) ≤ z3Star`, `evalAbsNormTotalObj` is nonnegative everywhere,
strictly prefers `netProfitLowState`, and every minimizer on `{netProfitLowState,
netProfitHighState}` is Pareto efficient (`Multiobjective.IsEfficient`). -/
theorem repaired_absNormTotalObj_netProfit {z1Star z2Star z3Star : ℝ}
    (hz1 : z1Star ≤ robustCostObj netProfitBenchmarkParams 15 50 netProfitLowState.base)
    (hz2pos : 0 < z2Star)
    (hz2 : z2Star ≤ robustEmissionObj netProfitBenchmarkParams 15 50 netProfitLowState.base)
    (hz3 : qualitativeGreenObj netProfitBenchmarkParams netProfitLowState.base ≤ z3Star) :
    let F : Set (AnchoredDecisionState 4 5 4 3 3) := {netProfitLowState, netProfitHighState}
    (∀ st ∈ F, 0 ≤ evalAbsNormTotalObj netProfitBenchmarkParams 15 15 50
      z1Star z2Star z3Star st.base) ∧
      evalAbsNormTotalObj netProfitBenchmarkParams 15 15 50 z1Star z2Star z3Star
          netProfitLowState.base <
        evalAbsNormTotalObj netProfitBenchmarkParams 15 15 50 z1Star z2Star z3Star
          netProfitHighState.base ∧
      IsMinOn (fun st ↦ evalAbsNormTotalObj netProfitBenchmarkParams 15 15 50
        z1Star z2Star z3Star st.base) F netProfitLowState ∧
      ∀ stStar ∈ F,
        IsMinOn (fun st ↦ evalAbsNormTotalObj netProfitBenchmarkParams 15 15 50
          z1Star z2Star z3Star st.base) F stStar →
        Multiobjective.IsEfficient F
          (fun st ↦ triObjVec netProfitBenchmarkParams 15 15 50 st.base) stStar := by
  dsimp only
  obtain ⟨hz1L, hz1H, hem, _, hgr, hgrPos⟩ := netProfit_objectives_low_high
  have hz1neg : z1Star < 0 := lt_of_le_of_lt hz1 hz1L
  have hz3pos : 0 < z3Star := lt_of_lt_of_le hgrPos hz3
  have hnonneg : ∀ st ∈ ({netProfitLowState, netProfitHighState} :
      Set (AnchoredDecisionState 4 5 4 3 3)),
      0 ≤ evalAbsNormTotalObj netProfitBenchmarkParams 15 15 50 z1Star z2Star z3Star st.base := by
    rintro st (rfl | rfl)
    · rw [evalAbsNormTotalObj_def]; exact absNormTotalObj_nonneg hz1 hz2 hz3
    · rw [evalAbsNormTotalObj_def]
      exact absNormTotalObj_nonneg (hz1.trans (le_of_lt (hz1L.trans hz1H)))
        (hz2.trans (le_of_eq hem)) (le_trans (le_of_eq hgr.symm) hz3)
  have hlt : evalAbsNormTotalObj netProfitBenchmarkParams 15 15 50 z1Star z2Star z3Star
      netProfitLowState.base <
      evalAbsNormTotalObj netProfitBenchmarkParams 15 15 50 z1Star z2Star z3Star
        netProfitHighState.base := by
    rw [evalAbsNormTotalObj_def, evalAbsNormTotalObj_def, absNormTotalObj_def,
      absNormTotalObj_def, ← hem, ← hgr]
    have hdiv :
        (robustCostObj netProfitBenchmarkParams 15 50 netProfitLowState.base - z1Star) / |z1Star| <
        (robustCostObj netProfitBenchmarkParams 15 50 netProfitHighState.base - z1Star) /
          |z1Star| :=
      div_lt_div_of_pos_right (sub_lt_sub_right (hz1L.trans hz1H) z1Star) (abs_pos.mpr hz1neg.ne)
    linarith
  have hmin : IsMinOn (fun st ↦ evalAbsNormTotalObj netProfitBenchmarkParams 15 15 50
      z1Star z2Star z3Star st.base) {netProfitLowState, netProfitHighState} netProfitLowState := by
    rintro st (rfl | rfl) <;> [exact le_rfl; exact le_of_lt hlt]
  refine ⟨hnonneg, hlt, hmin, fun stStar hmem hminStar ↦ ?_⟩
  exact isEfficient_of_isMinOn_evalAbsNormTotalObj AnchoredDecisionState.base hmem hz1neg.ne
    hz2pos.ne' hz3pos.ne' hminStar

end NormalizedDeviationDiscrepancy

/-! ### 3. Discrepancy 3: Cap-and-trade variable buy/sell nomenclature reversal -/

section CarbonNomenclatureDiscrepancy

/-- General impossibility under literal `IsCapFeasible`: when `P.CAP t < periodEmission P u t s`,
interpreting `0 ≤ u.alpha t` as allowance bought and `u.beta t = 0` as zero allowance sold makes
literal `IsCapFeasible P u` false. -/
theorem not_isCapFeasible_of_excess_emission_beta_zero {I J T K S M : ℕ}
    {P : SupplyChainParams I J T K S M} {u : DecisionState I J T K S}
    {t : Fin T} {s : Fin S} (hexcess : P.CAP t < periodEmission P u t s)
    (halpha : 0 ≤ u.alpha t) (hbeta : u.beta t = 0) :
    ¬ IsCapFeasible P u := by
  intro hcap; rw [isCapFeasible_iff] at hcap; linarith [hcap t s]

/-- Table-2-interior parameter instance with `CEP = 0.011 ∈ (0.006, 0.012)` and
`CAP = 175 ∈ (170, 200)` matching `table2Params` in all other parameters. -/
noncomputable def excessCapBenchmarkParams : SupplyChainParams 4 5 4 3 3 3 :=
  { table2Params with
    CEP := fun _ _ _ ↦ 11 / 1000
    CAP := fun _ ↦ 175 }

/-- Verification of all standing assumptions and strict Table-2 interval bounds on
`excessCapBenchmarkParams`. -/
theorem excessCapBenchmarkParams_standing_assumptions :
    Optimization.IsProbWeights excessCapBenchmarkParams.Pr ∧
      IsCostInflated excessCapBenchmarkParams ∧
      (∀ t, maxBuyerPrice excessCapBenchmarkParams t <
        minSellerPrice excessCapBenchmarkParams t) ∧
      (∀ i j t, excessCapBenchmarkParams.CEP i j t ∈ Set.Ioo (0.006 : ℝ) 0.012) ∧
      (∀ t, excessCapBenchmarkParams.CAP t ∈ Set.Ioo (170 : ℝ) 200) := by
  have hinf : IsCostInflated excessCapBenchmarkParams := by
    rw [isCostInflated_iff_pow]
    exact (isCostInflated_iff_pow table2Params).mp isCostInflated_table2Params
  have hcep : ∀ i j t, excessCapBenchmarkParams.CEP i j t ∈ Set.Ioo (0.006 : ℝ) 0.012 :=
    fun _ _ _ ↦ by change (11 : ℝ) / 1000 ∈ Set.Ioo (0.006 : ℝ) 0.012; norm_num
  have hcap : ∀ t, excessCapBenchmarkParams.CAP t ∈ Set.Ioo (170 : ℝ) 200 :=
    fun _ ↦ by change (175 : ℝ) ∈ Set.Ioo (170 : ℝ) 200; norm_num
  have hgap : ∀ t, maxBuyerPrice excessCapBenchmarkParams t <
      minSellerPrice excessCapBenchmarkParams t := fun t ↦ by
    simpa [excessCapBenchmarkParams, maxBuyerPrice_def, minSellerPrice_def] using
      table2Params_maxBuyerPrice_lt_minSellerPrice t
  exact ⟨isProbWeights_table2Params_Pr, hinf, hgap, hcep, hcap⟩

private lemma table3Orders_t1_val (i : Fin 4) (j : Fin 5) :
    table3Orders i j 1 =
      match i.1, j.1 with
      | 0, 0 => 2617 | 0, 3 => 2506 | 0, 4 => 1627
      | 1, 0 => 381  | 1, 4 => 2340
      | 2, 0 => 2756
      | 3, 0 => 2861
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [table3Orders_def]

/-- On `excessCapBenchmarkParams`, any decision state with `u.x = table3Orders` and nonnegative
truck selection `0 ≤ u.q j 1 k 1` strictly exceeds the period-1 cap `175` in scenario `2`. -/
theorem excessCapBenchmarkParams_periodEmission_gt_cap {u : DecisionState 4 5 4 3 3}
    (hx : u.x = table3Orders) (hq : ∀ j k, 0 ≤ u.q j 1 k 1) :
    excessCapBenchmarkParams.CAP 1 < periodEmission excessCapBenchmarkParams u 1 2 := by
  rw [periodEmission_def, hx]
  have htruck_nn : 0 ≤ ∑ j : Fin 5, excessCapBenchmarkParams.d j *
      ∑ k : Fin 3, excessCapBenchmarkParams.CET j 1 k 1 * u.q j 1 k 1 := by
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (Finset.sum_nonneg fun k _ ↦
      mul_nonneg ?_ (hq j k))
    · rw [show excessCapBenchmarkParams.d j = table2Params.d j from rfl, table2Params_d]
      positivity
    · rw [show excessCapBenchmarkParams.CET j 1 k 1 = table2Params.CET j 1 k 1 from rfl,
        table2Params_CET]
      fin_cases k <;> norm_num
  have hrem : ∑ i, ∑ j, table3Orders i j 1 * excessCapBenchmarkParams.CEP i j 1 +
      ∑ i, (excessCapBenchmarkParams.e 2 i 1 * excessCapBenchmarkParams.u 2 i 1 +
        excessCapBenchmarkParams.p 2 i 1 * excessCapBenchmarkParams.v 2 i 1) *
        excessCapBenchmarkParams.CER i 1 * ∑ j, table3Orders i j 1 = 11416901 / 62500 := by
    have hcep : ∀ i j, excessCapBenchmarkParams.CEP i j 1 = 11 / 1000 := fun _ _ ↦ rfl
    have he : ∀ i, excessCapBenchmarkParams.e 2 i 1 = 9 / 100 := fun i ↦ by
      rw [show excessCapBenchmarkParams.e 2 i 1 = table2Params.e 2 i 1 from rfl, table2Params_e]
      rfl
    have hu : ∀ i, excessCapBenchmarkParams.u 2 i 1 = 4 / 5 := fun i ↦ by
      rw [show excessCapBenchmarkParams.u 2 i 1 = table2Params.u 2 i 1 from rfl, table2Params_u]
      rfl
    have hp : ∀ i, excessCapBenchmarkParams.p 2 i 1 = 3 / 50 := fun i ↦ by
      rw [show excessCapBenchmarkParams.p 2 i 1 = table2Params.p 2 i 1 from rfl, table2Params_p]
      rfl
    have hv : ∀ i, excessCapBenchmarkParams.v 2 i 1 = 17 / 20 := fun i ↦ by
      rw [show excessCapBenchmarkParams.v 2 i 1 = table2Params.v 2 i 1 from rfl, table2Params_v]
      rfl
    have hcer : ∀ i, excessCapBenchmarkParams.CER i 1 = 9 / 1000 := fun i ↦ by
      rw [show excessCapBenchmarkParams.CER i 1 = table2Params.CER i 1 from rfl, table2Params_CER]
    simp_rw [hcep, he, hu, hp, hv, hcer, Fin.sum_univ_four, Fin.sum_univ_five, table3Orders_t1_val]
    norm_num
  have hCAP : excessCapBenchmarkParams.CAP 1 = 175 := by rfl
  linarith

/-- Consequently, no nonnegative state with `u.x = table3Orders` and `u.beta 1 = 0` satisfies
literal `IsCapFeasible excessCapBenchmarkParams u` or `IsCoreConstraintFeasible`. -/
theorem not_isCapFeasible_excessCap_of_beta_zero {u : DecisionState 4 5 4 3 3}
    (hx : u.x = table3Orders) (hnn : IsDecisionNonneg u) (hbeta : u.beta 1 = 0) :
    ¬ IsCapFeasible excessCapBenchmarkParams u ∧
      ¬ IsCoreConstraintFeasible excessCapBenchmarkParams u := by
  have hex := excessCapBenchmarkParams_periodEmission_gt_cap hx
    fun j k ↦ (hnn.q_isBinary j 1 k 1).nonneg
  have hcap := not_isCapFeasible_of_excess_emission_beta_zero hex (hnn.alpha_nonneg 1) hbeta
  exact ⟨hcap, fun hcore ↦ hcap hcore.capFeasible⟩

/-- Standard-nomenclature carbon price detection: buying price `tau = minSellerPrice` and selling
price `phi = maxBuyerPrice`. -/
def IsSwappedPriceDetected {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) : Prop :=
  (∀ t, u.tau t = minSellerPrice P t) ∧ (∀ t, u.phi t = maxBuyerPrice P t)

/-- Definitional equality for `IsSwappedPriceDetected`. -/
lemma isSwappedPriceDetected_def {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsSwappedPriceDetected P u =
      ((∀ t, u.tau t = minSellerPrice P t) ∧ (∀ t, u.phi t = maxBuyerPrice P t)) := by rfl

/-- Logical characterization of `IsSwappedPriceDetected`. -/
@[grind =] lemma isSwappedPriceDetected_iff {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsSwappedPriceDetected P u ↔
      (∀ t, u.tau t = minSellerPrice P t) ∧ (∀ t, u.phi t = maxBuyerPrice P t) := Iff.rfl

/-- Core supply-chain feasibility under standard buy/sell carbon nomenclature (`alpha` bought at
`minSellerPrice`, `beta` sold at `maxBuyerPrice`). -/
def IsSwappedCoreFeasible {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) : Prop :=
  IsDecisionNonneg u ∧ IsYuLiAux P.Pr (swappedCostScenario P u) u.theta1 ∧
    IsYuLiAux P.Pr (emissionScenario P u) u.theta2 ∧ IsSwappedCapFeasible P u ∧
    IsSwappedPriceDetected P u ∧ IsInventoryBalanced P u

/-- Definitional equality for `IsSwappedCoreFeasible`. -/
lemma isSwappedCoreFeasible_def {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsSwappedCoreFeasible P u =
      (IsDecisionNonneg u ∧ IsYuLiAux P.Pr (swappedCostScenario P u) u.theta1 ∧
        IsYuLiAux P.Pr (emissionScenario P u) u.theta2 ∧ IsSwappedCapFeasible P u ∧
        IsSwappedPriceDetected P u ∧ IsInventoryBalanced P u) := by rfl

/-- Logical characterization of `IsSwappedCoreFeasible`. -/
@[grind =] lemma isSwappedCoreFeasible_iff {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsSwappedCoreFeasible P u ↔
      IsDecisionNonneg u ∧ IsYuLiAux P.Pr (swappedCostScenario P u) u.theta1 ∧
        IsYuLiAux P.Pr (emissionScenario P u) u.theta2 ∧ IsSwappedCapFeasible P u ∧
        IsSwappedPriceDetected P u ∧ IsInventoryBalanced P u := Iff.rfl

/-- Full anchored supply-chain feasibility under standard buy/sell carbon nomenclature. -/
def IsSwappedAnchoredFeasible {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 1) S M)
    (st : AnchoredDecisionState I J T (m + 1) S) : Prop :=
  IsSwappedCoreFeasible P st.base ∧ IsAnchoredTruckFeasible P st

/-- Definitional equality for `IsSwappedAnchoredFeasible`. -/
lemma isSwappedAnchoredFeasible_def {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 1) S M)
    (st : AnchoredDecisionState I J T (m + 1) S) :
    IsSwappedAnchoredFeasible P st =
      (IsSwappedCoreFeasible P st.base ∧ IsAnchoredTruckFeasible P st) := by rfl

/-- Logical characterization of `IsSwappedAnchoredFeasible`. -/
@[grind =] lemma isSwappedAnchoredFeasible_iff {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 1) S M)
    (st : AnchoredDecisionState I J T (m + 1) S) :
    IsSwappedAnchoredFeasible P st ↔
      IsSwappedCoreFeasible P st.base ∧ IsAnchoredTruckFeasible P st := Iff.rfl

/-- Linearized robust cost objective under standard buy/sell carbon nomenclature
`swappedCostScenario`. -/
def swappedRobustCostObj {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 omega : ℝ) (u : DecisionState I J T K S) : ℝ :=
  linSolRobust P.Pr lam1 (swappedCostScenario P u) u.theta1 +
    omega * expectedInfeasibility P u

/-- Definitional equality for `swappedRobustCostObj`. -/
lemma swappedRobustCostObj_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 omega : ℝ) (u : DecisionState I J T K S) :
    swappedRobustCostObj P lam1 omega u =
      linSolRobust P.Pr lam1 (swappedCostScenario P u) u.theta1 +
        omega * expectedInfeasibility P u := by rfl

/-- Tri-criterion minimization objective vector under standard buy/sell carbon nomenclature. -/
def swappedTriObjVec {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 lam2 omega : ℝ) (u : DecisionState I J T K S) : Fin 3 → ℝ :=
  ![swappedRobustCostObj P lam1 omega u, robustEmissionObj P lam2 omega u,
    -qualitativeGreenObj P u]

/-- Definitional equality for `swappedTriObjVec`. -/
lemma swappedTriObjVec_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (lam1 lam2 omega : ℝ) (u : DecisionState I J T K S) :
    swappedTriObjVec P lam1 lam2 omega u =
      ![swappedRobustCostObj P lam1 omega u, robustEmissionObj P lam2 omega u,
        -qualitativeGreenObj P u] := by rfl

/-- Coordinate `0` of `swappedTriObjVec` is `swappedRobustCostObj`. -/
@[simp, grind =] lemma swappedTriObjVec_zero {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (lam1 lam2 omega : ℝ) (u : DecisionState I J T K S) :
    swappedTriObjVec P lam1 lam2 omega u 0 = swappedRobustCostObj P lam1 omega u := by rfl

/-- Coordinate `1` of `swappedTriObjVec` is `robustEmissionObj`. -/
@[simp, grind =] lemma swappedTriObjVec_one {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (lam1 lam2 omega : ℝ) (u : DecisionState I J T K S) :
    swappedTriObjVec P lam1 lam2 omega u 1 = robustEmissionObj P lam2 omega u := by rfl

/-- Coordinate `2` of `swappedTriObjVec` is `-qualitativeGreenObj`. -/
@[simp, grind =] lemma swappedTriObjVec_two {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (lam1 lam2 omega : ℝ) (u : DecisionState I J T K S) :
    swappedTriObjVec P lam1 lam2 omega u 2 = -qualitativeGreenObj P u := by rfl

/-- Involutive equivalence on `AnchoredDecisionState` lifting `swapCarbonRoles` on `base` while
preserving `Wanchor`. -/
def swapAnchoredCarbonRoles {I J T K S : ℕ} :
    AnchoredDecisionState I J T K S ≃ AnchoredDecisionState I J T K S where
  toFun st := { st with base := swapCarbonRoles st.base }
  invFun st := { st with base := swapCarbonRoles st.base }
  left_inv st := by cases st; simp
  right_inv st := by cases st; simp

/-- `swapAnchoredCarbonRoles` applies `swapCarbonRoles` to `base`. -/
@[simp, grind =] lemma swapAnchoredCarbonRoles_base {I J T K S : ℕ}
    (st : AnchoredDecisionState I J T K S) :
    (swapAnchoredCarbonRoles st).base = swapCarbonRoles st.base := by rfl

/-- `swapAnchoredCarbonRoles` preserves `Wanchor`. -/
@[simp, grind =] lemma swapAnchoredCarbonRoles_Wanchor {I J T K S : ℕ}
    (st : AnchoredDecisionState I J T K S) :
    (swapAnchoredCarbonRoles st).Wanchor = st.Wanchor := by rfl

/-- `swapAnchoredCarbonRoles` is an involution. -/
@[simp, grind =] lemma swapAnchoredCarbonRoles_swapAnchoredCarbonRoles {I J T K S : ℕ}
    (st : AnchoredDecisionState I J T K S) :
    swapAnchoredCarbonRoles (swapAnchoredCarbonRoles st) = st :=
  swapAnchoredCarbonRoles.left_inv st

/-- Equivalence between `IsSwappedPriceDetected P u` and `IsPriceDetected P (swapCarbonRoles u)`. -/
theorem isSwappedPriceDetected_iff_isPriceDetected_swap {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsSwappedPriceDetected P u ↔ IsPriceDetected P (swapCarbonRoles u) := by
  rw [isSwappedPriceDetected_iff, isPriceDetected_iff, and_comm]
  simp [swapCarbonRoles_tau, swapCarbonRoles_phi]

/-- Equivalence between `IsSwappedCoreFeasible P u` and
`IsCoreConstraintFeasible P (swapCarbonRoles u)`. -/
theorem isSwappedCoreFeasible_iff_isCoreConstraintFeasible_swap {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsSwappedCoreFeasible P u ↔ IsCoreConstraintFeasible P (swapCarbonRoles u) := by
  rw [isSwappedCoreFeasible_iff, isCoreConstraintFeasible_iff]
  have hnn : IsDecisionNonneg u ↔ IsDecisionNonneg (swapCarbonRoles u) := by
    simp only [isDecisionNonneg_iff, swapCarbonRoles_x, swapCarbonRoles_r, swapCarbonRoles_b,
      swapCarbonRoles_alpha, swapCarbonRoles_beta, swapCarbonRoles_deltaPos,
      swapCarbonRoles_deltaNeg, swapCarbonRoles_q]; tauto
  have hcs : swappedCostScenario P u = costScenario P (swapCarbonRoles u) :=
    funext fun s ↦ (costScenario_swapCarbonRoles P u s).symm
  have hem : emissionScenario P u = emissionScenario P (swapCarbonRoles u) :=
    funext fun s ↦ by simp [emissionScenario_def]
  have hbal : IsInventoryBalanced P u ↔ IsInventoryBalanced P (swapCarbonRoles u) := by
    simp [isInventoryBalanced_iff]
  simp only [hnn, hcs, hem, swapCarbonRoles_theta1, swapCarbonRoles_theta2,
    (isCapFeasible_swapCarbonRoles_iff P u).symm,
    isSwappedPriceDetected_iff_isPriceDetected_swap P u, hbal]

/-- Equivalence between `IsSwappedAnchoredFeasible P st` and
`IsAnchoredSupplyChainFeasible P (swapAnchoredCarbonRoles st)`. -/
theorem isSwappedAnchoredFeasible_iff_isAnchoredSupplyChainFeasible_swap {I J T m S M : ℕ}
    [NeZero M] (P : SupplyChainParams I J T (m + 1) S M)
    (st : AnchoredDecisionState I J T (m + 1) S) :
    IsSwappedAnchoredFeasible P st ↔
      IsAnchoredSupplyChainFeasible P (swapAnchoredCarbonRoles st) := by
  rw [isSwappedAnchoredFeasible_iff, isAnchoredSupplyChainFeasible_iff,
    swapAnchoredCarbonRoles_base, isSwappedCoreFeasible_iff_isCoreConstraintFeasible_swap]
  have htruck : IsAnchoredTruckFeasible P st ↔
      IsAnchoredTruckFeasible P (swapAnchoredCarbonRoles st) := by
    simp [isAnchoredTruckFeasible_iff]
  exact and_congr_right fun _ ↦ htruck

/-- Exact equality `swappedRobustCostObj P lam1 omega u = robustCostObj P lam1 omega
(swapCarbonRoles u)`. -/
theorem swappedRobustCostObj_eq_robustCostObj_swap {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (lam1 omega : ℝ) (u : DecisionState I J T K S) :
    swappedRobustCostObj P lam1 omega u = robustCostObj P lam1 omega (swapCarbonRoles u) := by
  rw [swappedRobustCostObj_def, robustCostObj_eq_linSolRobust]
  have hcs : swappedCostScenario P u = costScenario P (swapCarbonRoles u) :=
    funext fun s ↦ (costScenario_swapCarbonRoles P u s).symm
  have hth1 : (swapCarbonRoles u).theta1 = u.theta1 := swapCarbonRoles_theta1 u
  have hexi : expectedInfeasibility P u = expectedInfeasibility P (swapCarbonRoles u) := by
    simp [expectedInfeasibility_def, totalInfeasibility_def]
  rw [hcs, hth1, hexi]

/-- Exact equality of objective vectors under `swapCarbonRoles`. -/
theorem swappedTriObjVec_eq_triObjVec_swap {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (lam1 lam2 omega : ℝ) (u : DecisionState I J T K S) :
    swappedTriObjVec P lam1 lam2 omega u =
      triObjVec P lam1 lam2 omega (swapCarbonRoles u) := by
  ext i; fin_cases i
  · simp only [swappedTriObjVec_def, triObjVec_def]
    exact swappedRobustCostObj_eq_robustCostObj_swap P lam1 omega u
  · simp [robustEmissionObj_def, emissionScenario_def,
      expectedInfeasibility_def, totalInfeasibility_def]
  · simp [qualitativeGreenObj_def]

/-- `swapAnchoredCarbonRoles` maps the swapped-nomenclature feasible set bijectively onto the
literal anchored feasible set. -/
theorem swapAnchoredCarbonRoles_image_feasible {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 1) S M) :
    swapAnchoredCarbonRoles '' {st | IsSwappedAnchoredFeasible P st} =
      {st | IsAnchoredSupplyChainFeasible P st} := by
  ext st
  constructor
  · rintro ⟨st0, hst0, rfl⟩
    exact (isSwappedAnchoredFeasible_iff_isAnchoredSupplyChainFeasible_swap P st0).mp hst0
  · intro hst
    refine ⟨swapAnchoredCarbonRoles st, ?_, swapAnchoredCarbonRoles_swapAnchoredCarbonRoles st⟩
    rw [Set.mem_ofPred_eq, isSwappedAnchoredFeasible_iff_isAnchoredSupplyChainFeasible_swap,
      swapAnchoredCarbonRoles_swapAnchoredCarbonRoles]
    exact hst

/-- The feasible tri-criterion objective image under standard carbon nomenclature coincides with
the feasible tri-criterion image under the literal equations. -/
theorem swappedTriObjVec_image_eq_triObjVec_image {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 1) S M) (lam1 lam2 omega : ℝ) :
    (fun st : AnchoredDecisionState I J T (m + 1) S ↦
        swappedTriObjVec P lam1 lam2 omega st.base) ''
      {st | IsSwappedAnchoredFeasible P st} =
      (fun st : AnchoredDecisionState I J T (m + 1) S ↦
          triObjVec P lam1 lam2 omega st.base) ''
        {st | IsAnchoredSupplyChainFeasible P st} := by
  ext v
  constructor
  · rintro ⟨st, hst, rfl⟩
    refine ⟨swapAnchoredCarbonRoles st,
      (isSwappedAnchoredFeasible_iff_isAnchoredSupplyChainFeasible_swap P st).mp hst, ?_⟩
    exact (swappedTriObjVec_eq_triObjVec_swap P lam1 lam2 omega st.base).symm
  · rintro ⟨st, hst, rfl⟩
    refine ⟨swapAnchoredCarbonRoles st, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, isSwappedAnchoredFeasible_iff_isAnchoredSupplyChainFeasible_swap,
        swapAnchoredCarbonRoles_swapAnchoredCarbonRoles]
      exact hst
    · dsimp only
      rw [swapAnchoredCarbonRoles_base, swappedTriObjVec_eq_triObjVec_swap,
        swapCarbonRoles_swapCarbonRoles]

/-- Anchored feasible state realizing `table3Orders` on `excessCapBenchmarkParams` under the
literal equations (`alpha = 0`, `beta 1 > 0`). -/
noncomputable def excessCapLiteralState : AnchoredDecisionState 4 5 4 3 3 :=
  let b0 := table3AnchoredState.base
  let d := fun s i t ↦ inventoryDiscrepancy excessCapBenchmarkParams b0 s i t
  let bPrimal : DecisionState 4 5 4 3 3 :=
    { b0 with
      alpha := 0
      beta := fun t ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun s ↦ max 0 (periodEmission excessCapBenchmarkParams b0 t s -
          excessCapBenchmarkParams.CAP t))
      tau := maxBuyerPrice excessCapBenchmarkParams
      phi := minSellerPrice excessCapBenchmarkParams
      deltaPos := fun s i j t ↦ if j = 0 then max (d s i t) 0 else 0
      deltaNeg := fun s i j t ↦ if j = 0 then max (-d s i t) 0 else 0 }
  { base := withYuLiTheta excessCapBenchmarkParams bPrimal
    Wanchor := table3AnchoredState.Wanchor }

/-- Standard-nomenclature counterpart `swapAnchoredCarbonRoles excessCapLiteralState` where
`alpha 1 > 0` represents purchased carbon allowance and `beta = 0` represents zero sold allowance.
-/
noncomputable def excessCapSwappedState : AnchoredDecisionState 4 5 4 3 3 :=
  swapAnchoredCarbonRoles excessCapLiteralState

private lemma excessCapLiteralState_base_theta1 :
    excessCapLiteralState.base.theta1 =
      yuLiOptTheta excessCapBenchmarkParams.Pr
        (costScenario excessCapBenchmarkParams excessCapLiteralState.base) := by
  simp only [excessCapLiteralState, withYuLiTheta_theta1]
  exact congrArg (yuLiOptTheta excessCapBenchmarkParams.Pr)
    (funext fun s ↦ (costScenario_withYuLiTheta _ _ s).symm)
private lemma excessCapLiteralState_base_theta2 :
    excessCapLiteralState.base.theta2 =
      yuLiOptTheta excessCapBenchmarkParams.Pr
        (emissionScenario excessCapBenchmarkParams excessCapLiteralState.base) := by
  simp only [excessCapLiteralState, withYuLiTheta_theta2]
  exact congrArg (yuLiOptTheta excessCapBenchmarkParams.Pr)
    (funext fun s ↦ (emissionScenario_withYuLiTheta _ _ s).symm)

private lemma isAnchoredSupplyChainFeasible_excessCapLiteralState :
    IsAnchoredSupplyChainFeasible excessCapBenchmarkParams excessCapLiteralState := by
  have hM : excessCapBenchmarkParams.Mload = table2Params.Mload := rfl
  have htruck : IsAnchoredTruckFeasible excessCapBenchmarkParams excessCapLiteralState := by
    rw [isAnchoredTruckFeasible_iff]
    refine ⟨fun j t ↦ ?_, fun j t ↦ ?_⟩
    · simp only [excessCapLiteralState, withYuLiTheta_x, table3AnchoredState_base_x,
        table3AnchoredState_Wanchor, hM]
      exact (table3Slot_spec (table3Orders_load_mem_Icc j t).1
        (table3Orders_load_mem_Icc j t).2).2
    · simp only [excessCapLiteralState, table3AnchoredState_Wanchor, withYuLiTheta_q,
        table3AnchoredState_base_q]
      exact (table3Slot_spec (table3Orders_load_mem_Icc j t).1
        (table3Orders_load_mem_Icc j t).2).1
  have htruckUnfold :=
    (isAnchoredTruckFeasible_iff excessCapBenchmarkParams excessCapLiteralState).mp htruck
  have hnonneg : IsDecisionNonneg excessCapLiteralState.base := by
    rw [isDecisionNonneg_iff]
    refine ⟨fun i j t ↦ by simp [excessCapLiteralState, table3Orders_nonneg i j t],
      fun _ _ ↦ by simp [excessCapLiteralState],
      fun _ _ ↦ by simp [excessCapLiteralState],
      fun _ ↦ by simp [excessCapLiteralState],
      fun t ↦ by
        simp only [excessCapLiteralState, withYuLiTheta_beta]
        exact le_trans (le_max_left 0 _) (Finset.le_sup' (fun s ↦ max 0
          (periodEmission excessCapBenchmarkParams table3AnchoredState.base t s -
            excessCapBenchmarkParams.CAP t)) (Finset.mem_univ (0 : Fin 3))),
      fun s i j t ↦ by
        simp only [excessCapLiteralState, withYuLiTheta_deltaPos]
        split_ifs <;> [exact le_max_right _ _; exact le_rfl],
      fun s i j t ↦ by
        simp only [excessCapLiteralState, withYuLiTheta_deltaNeg]
        split_ifs <;> [exact le_max_right _ _; exact le_rfl],
      fun j t k n ↦ by
        simpa [excessCapLiteralState] using
          ((isAnchoredTruckSlot_iff _ _).mp (htruckUnfold.2 j t)).2.1 k n⟩
  have hcap : IsCapFeasible excessCapBenchmarkParams excessCapLiteralState.base := by
    rw [isCapFeasible_iff]; intro t s
    have hpe : periodEmission excessCapBenchmarkParams excessCapLiteralState.base t s =
        periodEmission excessCapBenchmarkParams table3AnchoredState.base t s := by
      simp only [periodEmission_def, excessCapLiteralState, withYuLiTheta_q,
        table3AnchoredState_base_q, withYuLiTheta_x, table3AnchoredState_base_x]
    have ha : excessCapLiteralState.base.alpha t = 0 := by simp [excessCapLiteralState]
    have hle : periodEmission excessCapBenchmarkParams table3AnchoredState.base t s -
        excessCapBenchmarkParams.CAP t ≤ excessCapLiteralState.base.beta t := by
      simp only [excessCapLiteralState, withYuLiTheta_beta]
      exact le_trans (le_max_right 0 _) (Finset.le_sup' (fun s' ↦ max 0
        (periodEmission excessCapBenchmarkParams table3AnchoredState.base t s' -
          excessCapBenchmarkParams.CAP t)) (Finset.mem_univ s))
    rw [hpe, ha]; linarith
  have hbal : IsInventoryBalanced excessCapBenchmarkParams excessCapLiteralState.base := by
    rw [isInventoryBalanced_iff_discrepancy]; intro i t s
    have hdisc : inventoryDiscrepancy excessCapBenchmarkParams excessCapLiteralState.base s i t =
        inventoryDiscrepancy excessCapBenchmarkParams table3AnchoredState.base s i t := by
      simp only [inventoryDiscrepancy_def, excessCapLiteralState, withYuLiTheta_x,
        table3AnchoredState_base_x, withYuLiTheta_r, table3AnchoredState_base_r, withYuLiTheta_b,
        table3AnchoredState_base_b]
    have hsumPos : ∑ j : Fin 5, excessCapLiteralState.base.deltaPos s i j t =
        max (inventoryDiscrepancy excessCapBenchmarkParams table3AnchoredState.base s i t) 0 := by
      simp [excessCapLiteralState, Finset.sum_ite_eq']
    have hsumNeg : ∑ j : Fin 5, excessCapLiteralState.base.deltaNeg s i j t =
        max (-inventoryDiscrepancy excessCapBenchmarkParams table3AnchoredState.base s i t) 0 := by
      simp [excessCapLiteralState, Finset.sum_ite_eq']
    rw [hdisc, hsumPos, hsumNeg]
    rcases le_total 0
        (inventoryDiscrepancy excessCapBenchmarkParams table3AnchoredState.base s i t) with
      hge | hle
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge), sub_zero]
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), zero_sub, neg_neg]
  rw [isAnchoredSupplyChainFeasible_iff, isCoreConstraintFeasible_iff, isPriceDetected_iff]
  refine ⟨⟨hnonneg, ?_, ?_, hcap, ⟨fun _ ↦ by simp [excessCapLiteralState],
    fun _ ↦ by simp [excessCapLiteralState]⟩, hbal⟩, htruck⟩
  · rw [excessCapLiteralState_base_theta1]; exact isYuLiAux_yuLiOptTheta _ _
  · rw [excessCapLiteralState_base_theta2]; exact isYuLiAux_yuLiOptTheta _ _

/-- Concrete Discrepancy-3 resolution on `excessCapBenchmarkParams` with `table3Orders`:
`excessCapSwappedState` has `alpha 1 > 0` and `beta = 0`, fails literal `IsCapFeasible`, is
feasible under `IsSwappedAnchoredFeasible`, and maps via `swapAnchoredCarbonRoles` to
`excessCapLiteralState` (`IsAnchoredSupplyChainFeasible` with `beta 1 > 0` raising cost by
`+beta * phi` at `minSellerPrice` and identical `triObjVec`). -/
theorem repaired_excessCap_swapped_and_literal_equivalence :
    excessCapSwappedState.base.x = table3Orders ∧
      (0 < excessCapSwappedState.base.alpha 1 ∧ ∀ t, excessCapSwappedState.base.beta t = 0) ∧
      IsSwappedAnchoredFeasible excessCapBenchmarkParams excessCapSwappedState ∧
      ¬ IsCapFeasible excessCapBenchmarkParams excessCapSwappedState.base ∧
      IsAnchoredSupplyChainFeasible excessCapBenchmarkParams
        (swapAnchoredCarbonRoles excessCapSwappedState) ∧
      0 < (swapAnchoredCarbonRoles excessCapSwappedState).base.beta 1 ∧
      (∀ s, operationalCost excessCapBenchmarkParams
          (swapAnchoredCarbonRoles excessCapSwappedState).base s <
        costScenario excessCapBenchmarkParams
          (swapAnchoredCarbonRoles excessCapSwappedState).base s) ∧
      swappedTriObjVec excessCapBenchmarkParams 15 15 50 excessCapSwappedState.base =
        triObjVec excessCapBenchmarkParams 15 15 50
          (swapAnchoredCarbonRoles excessCapSwappedState).base := by
  have hlit := isAnchoredSupplyChainFeasible_excessCapLiteralState
  have hswap_id : swapAnchoredCarbonRoles excessCapSwappedState = excessCapLiteralState :=
    swapAnchoredCarbonRoles_swapAnchoredCarbonRoles excessCapLiteralState
  have hswapped_feas : IsSwappedAnchoredFeasible excessCapBenchmarkParams excessCapSwappedState :=
    (isSwappedAnchoredFeasible_iff_isAnchoredSupplyChainFeasible_swap
      excessCapBenchmarkParams excessCapSwappedState).mpr (hswap_id ▸ hlit)
  have hx : excessCapSwappedState.base.x = table3Orders := by
    simp [excessCapSwappedState, excessCapLiteralState]
  have hbeta0 : ∀ t, excessCapSwappedState.base.beta t = 0 := fun t ↦ by
    simp [excessCapSwappedState, excessCapLiteralState]
  have hex : excessCapBenchmarkParams.CAP 1 <
      periodEmission excessCapBenchmarkParams table3AnchoredState.base 1 2 :=
    excessCapBenchmarkParams_periodEmission_gt_cap table3AnchoredState_base_x fun j k ↦ by
      simp [table3AnchoredState_base_q]
  have ha_eq : excessCapSwappedState.base.alpha 1 = excessCapLiteralState.base.beta 1 := by
    simp [excessCapSwappedState]
  have halpha_pos : 0 < excessCapSwappedState.base.alpha 1 := by
    have hle : periodEmission excessCapBenchmarkParams table3AnchoredState.base 1 2 -
        excessCapBenchmarkParams.CAP 1 ≤ excessCapSwappedState.base.alpha 1 := by
      rw [ha_eq]; simp only [excessCapLiteralState, withYuLiTheta_beta]
      exact le_trans (le_max_right 0 _) (Finset.le_sup' (fun s ↦ max 0
        (periodEmission excessCapBenchmarkParams table3AnchoredState.base 1 s -
          excessCapBenchmarkParams.CAP 1)) (Finset.mem_univ (2 : Fin 3)))
    linarith
  have hnot_cap : ¬ IsCapFeasible excessCapBenchmarkParams excessCapSwappedState.base :=
    (not_isCapFeasible_excessCap_of_beta_zero hx hswapped_feas.1.1 (hbeta0 1)).1
  have hbeta_lit_pos : 0 < (swapAnchoredCarbonRoles excessCapSwappedState).base.beta 1 := by
    rw [hswap_id, ← ha_eq]; exact halpha_pos
  have hphi_pos : ∀ t : Fin 4, 0 < excessCapLiteralState.base.phi t := fun t ↦ by
    have hsp : excessCapBenchmarkParams.SP t = ![(4005 : ℝ), 4010, 4015] := by
      rw [show excessCapBenchmarkParams.SP t = table2Params.SP t from rfl, table2Params_SP]
    simp only [excessCapLiteralState, withYuLiTheta_phi, minSellerPrice_def, hsp]
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4005)
      ((Finset.le_inf'_iff _ _).mpr fun m _ ↦ ?_)
    fin_cases m <;> norm_num
  have hcost_lt : ∀ s, operationalCost excessCapBenchmarkParams
      (swapAnchoredCarbonRoles excessCapSwappedState).base s <
      costScenario excessCapBenchmarkParams
        (swapAnchoredCarbonRoles excessCapSwappedState).base s := by
    intro s; rw [hswap_id, costScenario_eq_operationalCost_add_trading]
    have ha0 : ∑ t : Fin 4, excessCapLiteralState.base.alpha t *
        excessCapLiteralState.base.tau t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by simp [excessCapLiteralState]
    have hsum_pos : 0 < ∑ t : Fin 4,
        excessCapLiteralState.base.beta t * excessCapLiteralState.base.phi t :=
      lt_of_lt_of_le (mul_pos (ha_eq ▸ halpha_pos) (hphi_pos 1))
        (Finset.single_le_sum (fun t _ ↦
          mul_nonneg (hlit.core.isDecisionNonneg.beta_nonneg t) (hphi_pos t).le)
          (Finset.mem_univ (1 : Fin 4)))
    linarith
  refine ⟨hx, ⟨halpha_pos, hbeta0⟩, hswapped_feas, hnot_cap, hswap_id ▸ hlit,
    hbeta_lit_pos, hcost_lt, ?_⟩
  rw [swapAnchoredCarbonRoles_base]
  exact swappedTriObjVec_eq_triObjVec_swap excessCapBenchmarkParams 15 15 50
    excessCapSwappedState.base

end CarbonNomenclatureDiscrepancy

end Papers.arxiv_2208_02926
