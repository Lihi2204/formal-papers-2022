module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linde Frölke, Eléa Prat, Pierre Pinson,
   Richard M. Lusby, Jalal Kazempour, "On the Efficiency of Energy Markets with Non-Merchant
   Storage", arXiv:2210.05305, https://arxiv.org/abs/2210.05305, DOI:
   https://doi.org/10.1007/s12667-024-00660-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05305.CostRecovery
public import Papers.arxiv_2210_05305.RestoredMarket
public import Papers.arxiv_2210_05305.SplitHorizon

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Illustrative Examples I and II from `arXiv:2210.05305`

Exact verification of Illustrative Example I, Illustrative Example II, and Section V's restored
clearing on Illustrative
Example II (`04b_solving_it.tex:36-40`), verified in Lean with standard axioms.

## Main declarations

- **Illustrative Example I**: `exIMarket`, `exI_nonnegBounds`, `exI_case1_day1_and_day2`,
  `exI_case2_day1_and_day2`, `exI_case3_full_and_split`.
- **Illustrative Example II**: `exIIMarket`, `exIIDispatch`, `exIIDual`, `exIINoStorageMarket`,
  `exIINoStorageDispatch`, `exII_nonnegBounds`, `exII_full_kkt_and_welfare_gain`,
  `exII_split_day1_price_eq`, `exII_split_price_iff`, `exII_split_weak_and_costRecovery`.
- **Section V Restored Example II**: `exII_restored_unique_price_and_efficiency`.

## Source correspondence

Corresponds to `sections/`:
- `03_special_case.tex:22-56` and
  `09_appendix.tex`: Illustrative Example I.
- `04_general_case.tex:42-127` and `09_appendix.tex`: Illustrative Example II.
- `04b_solving_it.tex:36-40`: Restored split-horizon market clearing on Illustrative Example II.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05305

private lemma forall_fin1 {P : Fin 1 → Prop} (h0 : P ⟨0, by decide⟩) : ∀ t, P t := by
  rintro ⟨_ | _, ht⟩
  · exact h0
  · omega

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ t, P t := by
  rintro ⟨_ | _ | _, ht⟩
  · exact h0
  · exact h1
  · omega

/-! ### Illustrative Example I -/

section IllustrativeExampleI

/-- Market data for Illustrative Example I (`T = 4`, two 2-hour days, `\overline{S} = 2.5`,
two generators, one load) from `\label{tab:case-data}`. -/
noncomputable def exIMarket : EnergyMarket (Fin 2) Unit 4 where
  storageCap := 5 / 2
  initEnergy := 0
  genCap _ _ := 2
  loadCap _ t := if (t : ℕ) = 0 then 0 else if (t : ℕ) = 1 then 1 else 3
  genCost g t :=
    if (g : ℕ) = 0 then
      if (t : ℕ) = 0 then 4 else if (t : ℕ) = 1 then 5 else if (t : ℕ) = 2 then 2 else 6
    else
      if (t : ℕ) = 0 then 8 else if (t : ℕ) = 1 then 10 else if (t : ℕ) = 2 then 9 else 11
  loadUtil _ _ := 12

lemma exI_nonnegBounds : IsNonnegBounds exIMarket := by
  rw [isNonnegBounds_iff]
  refine ⟨by dsimp [exIMarket]; norm_num, by dsimp [exIMarket]; norm_num,
    by dsimp [exIMarket]; norm_num, fun _ _ ↦ by dsimp [exIMarket]; norm_num,
    fun _ t ↦ by fin_cases t <;> simp [exIMarket]⟩

private lemma isConstrainedKKT_fin2 {G L : Type*} [Fintype G] [Fintype L]
    {M : EnergyMarket G L 2} {E₁ : ℝ} {x : MarketDispatch G L 2} {ζc : ConstrainedMarketDual G L 2}
    (hbal : ∀ t : Fin 2, (∑ l : L, x.demand l t) + x.charge t - ∑ g : G, x.prod g t = 0)
    (hp : ∀ g (t : Fin 2), 0 ≤ x.prod g t ∧ x.prod g t ≤ M.genCap g t)
    (hd : ∀ l (t : Fin 2), 0 ≤ x.demand l t ∧ x.demand l t ≤ M.loadCap l t)
    (he : ∀ t : Fin 2, 0 ≤ x.energy t ∧ x.energy t ≤ M.storageCap)
    (he0 : x.energy 0 = M.initEnergy + x.charge 0)
    (he1 : x.energy 1 = x.energy 0 + x.charge 1)
    (hend : x.energy 1 = E₁)
    (hg : ∀ g (t : Fin 2), M.genCost g t - ζc.muLo g t + ζc.muHi g t - ζc.price t = 0)
    (hl : ∀ l (t : Fin 2), -M.loadUtil l t - ζc.chiLo l t + ζc.chiHi l t + ζc.price t = 0)
    (hr : ∀ t : Fin 2, -ζc.rho t + ζc.price t = 0)
    (htl : -ζc.nuLo 0 + ζc.nuHi 0 + ζc.rho 0 - ζc.rho 1 = 0)
    (htlLast : -ζc.nuLo 1 + ζc.nuHi 1 + ζc.rho 1 - ζc.xi = 0)
    (hmu : ∀ g (t : Fin 2), 0 ≤ ζc.muLo g t ∧ 0 ≤ ζc.muHi g t)
    (hchi : ∀ l (t : Fin 2), 0 ≤ ζc.chiLo l t ∧ 0 ≤ ζc.chiHi l t)
    (hnu : ∀ t : Fin 2, 0 ≤ ζc.nuLo t ∧ 0 ≤ ζc.nuHi t)
    (hcs_g : ∀ g (t : Fin 2),
      x.prod g t * ζc.muLo g t = 0 ∧ (M.genCap g t - x.prod g t) * ζc.muHi g t = 0)
    (hcs_l : ∀ l (t : Fin 2),
      x.demand l t * ζc.chiLo l t = 0 ∧ (M.loadCap l t - x.demand l t) * ζc.chiHi l t = 0)
    (hcs_e : ∀ t : Fin 2,
      x.energy t * ζc.nuLo t = 0 ∧ (M.storageCap - x.energy t) * ζc.nuHi t = 0) :
    IsConstrainedKKT M E₁ x ζc := by
  rw [isConstrainedKKT_iff, isConstrainedPrimalFeasible_iff, isEnergyBalanced_iff,
    isUnitBounded_iff, isConstrainedStorageFeasible_iff, isFreeStorageFeasible_iff,
    isConstrainedDualFeasible_iff, isConstrainedCompSlack_iff, isFreeCompSlack_iff]
  simp only [ConstrainedMarketDual.toFreeDual_muLo, ConstrainedMarketDual.toFreeDual_muHi,
    ConstrainedMarketDual.toFreeDual_chiLo, ConstrainedMarketDual.toFreeDual_chiHi,
    ConstrainedMarketDual.toFreeDual_nuLo, ConstrainedMarketDual.toFreeDual_nuHi]
  refine ⟨⟨hbal, ⟨hp, hd⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ⟨hg, hl, hr, ?_, ?_, hmu, hchi, hnu⟩,
    ⟨fun g t ↦ (hcs_g g t).1, fun g t ↦ (hcs_g g t).2,
     fun l t ↦ (hcs_l l t).1, fun l t ↦ (hcs_l l t).2,
     fun t ↦ (hcs_e t).1, fun t ↦ (hcs_e t).2⟩⟩
  · simpa [MarketDispatch.toStorageDispatch_energy] using he
  · intro t ht; fin_cases t
    · simpa [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
        using he0
    · simp at ht
  · intro t t' htt'; fin_cases t <;> fin_cases t' <;> simp at htt'
    simpa [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
      using he1
  · intro t ht; fin_cases t <;> simp at ht
    simpa [MarketDispatch.toStorageDispatch_energy] using hend
  · intro t t' htt'; fin_cases t <;> fin_cases t' <;> simp at htt'
    exact htl
  · intro t ht; fin_cases t <;> simp at ht
    exact htlLast

private lemma isFreeKKT_fin2 {G L : Type*} [Fintype G] [Fintype L]
    {M : EnergyMarket G L 2} {x : MarketDispatch G L 2} {ζ : FreeMarketDual G L 2}
    (hbal : ∀ t : Fin 2, (∑ l : L, x.demand l t) + x.charge t - ∑ g : G, x.prod g t = 0)
    (hp : ∀ g (t : Fin 2), 0 ≤ x.prod g t ∧ x.prod g t ≤ M.genCap g t)
    (hd : ∀ l (t : Fin 2), 0 ≤ x.demand l t ∧ x.demand l t ≤ M.loadCap l t)
    (he : ∀ t : Fin 2, 0 ≤ x.energy t ∧ x.energy t ≤ M.storageCap)
    (he0 : x.energy 0 = M.initEnergy + x.charge 0)
    (he1 : x.energy 1 = x.energy 0 + x.charge 1)
    (hg : ∀ g (t : Fin 2), M.genCost g t - ζ.muLo g t + ζ.muHi g t - ζ.price t = 0)
    (hl : ∀ l (t : Fin 2), -M.loadUtil l t - ζ.chiLo l t + ζ.chiHi l t + ζ.price t = 0)
    (hr : ∀ t : Fin 2, -ζ.rho t + ζ.price t = 0)
    (htl : -ζ.nuLo 0 + ζ.nuHi 0 + ζ.rho 0 - ζ.rho 1 = 0)
    (htlLast : -ζ.nuLo 1 + ζ.nuHi 1 + ζ.rho 1 = 0)
    (hmu : ∀ g (t : Fin 2), 0 ≤ ζ.muLo g t ∧ 0 ≤ ζ.muHi g t)
    (hchi : ∀ l (t : Fin 2), 0 ≤ ζ.chiLo l t ∧ 0 ≤ ζ.chiHi l t)
    (hnu : ∀ t : Fin 2, 0 ≤ ζ.nuLo t ∧ 0 ≤ ζ.nuHi t)
    (hcs_g : ∀ g (t : Fin 2),
      x.prod g t * ζ.muLo g t = 0 ∧ (M.genCap g t - x.prod g t) * ζ.muHi g t = 0)
    (hcs_l : ∀ l (t : Fin 2),
      x.demand l t * ζ.chiLo l t = 0 ∧ (M.loadCap l t - x.demand l t) * ζ.chiHi l t = 0)
    (hcs_e : ∀ t : Fin 2,
      x.energy t * ζ.nuLo t = 0 ∧ (M.storageCap - x.energy t) * ζ.nuHi t = 0) :
    IsFreeKKT M x ζ := by
  rw [isFreeKKT_iff, isFreePrimalFeasible_iff, isEnergyBalanced_iff, isUnitBounded_iff,
    isFreeStorageFeasible_iff, isFreeDualFeasible_iff, isFreeCompSlack_iff]
  refine ⟨⟨hbal, ⟨hp, hd⟩, ?_, ?_, ?_⟩, ⟨hg, hl, hr, ?_, ?_, hmu, hchi, hnu⟩,
    ⟨fun g t ↦ (hcs_g g t).1, fun g t ↦ (hcs_g g t).2,
     fun l t ↦ (hcs_l l t).1, fun l t ↦ (hcs_l l t).2,
     fun t ↦ (hcs_e t).1, fun t ↦ (hcs_e t).2⟩⟩
  · simpa [MarketDispatch.toStorageDispatch_energy] using he
  · intro t ht; fin_cases t
    · simpa [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
        using he0
    · simp at ht
  · intro t t' htt'; fin_cases t <;> fin_cases t' <;> simp at htt'
    simpa [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
      using he1
  · intro t t' htt'; fin_cases t <;> fin_cases t' <;> simp at htt'
    exact htl
  · intro t ht; fin_cases t <;> simp at ht
    exact htlLast

/-- **Illustrative Example I, Case 1 (`\label{tab:profit}`, col. 1)**: with `E^{init} = 0` and
`E^{end} = 0` on Day 1 and free final level on Day 2, both days satisfy KKT optimality with
hourly storage profits `(-4, 4)` and `(-11, 11)`, daily storage profits `0`, and total social
welfare `8 + 38 = 46`. -/
theorem exI_case1_day1_and_day2 :
    ∃ (x₁ : MarketDispatch (Fin 2) Unit 2) (ζ₁ : ConstrainedMarketDual (Fin 2) Unit 2)
      (x₂ : MarketDispatch (Fin 2) Unit 2) (ζ₂ : FreeMarketDual (Fin 2) Unit 2),
      let M₁ := day1Market exIMarket 2 (by decide)
      let M₂ := day2Market exIMarket 2 0
      IsConstrainedKKT M₁ 0 x₁ ζ₁ ∧
      IsFreeKKT M₂ x₂ ζ₂ ∧
      -ζ₁.price 0 * x₁.charge 0 = -4 ∧ -ζ₁.price 1 * x₁.charge 1 = 4 ∧
      storageProfit ζ₁.price x₁.toStorageDispatch = 0 ∧
      HasCostRecovery M₁ ζ₁.price x₁ ∧
      socialWelfare M₁ x₁ = 8 ∧
      -ζ₂.price 0 * x₂.charge 0 = -11 ∧ -ζ₂.price 1 * x₂.charge 1 = 11 ∧
      storageProfit ζ₂.price x₂.toStorageDispatch = 0 ∧
      HasCostRecovery M₂ ζ₂.price x₂ ∧
      socialWelfare M₂ x₂ = 38 ∧
      socialWelfare M₁ x₁ + socialWelfare M₂ x₂ = 46 := by
  let M₁ := day1Market exIMarket 2 (by decide)
  let M₂ := day2Market exIMarket 2 0
  let x₁ : MarketDispatch (Fin 2) Unit 2 :=
    { prod := fun g t ↦ if (g : ℕ) = 0 ∧ (t : ℕ) = 0 then 1 else 0
      demand := fun _ t ↦ if (t : ℕ) = 0 then 0 else 1
      charge := fun t ↦ if (t : ℕ) = 0 then 1 else -1
      energy := fun t ↦ if (t : ℕ) = 0 then 1 else 0 }
  let ζ₁ : ConstrainedMarketDual (Fin 2) Unit 2 :=
    { price := fun _ ↦ 4
      muLo := fun g t ↦
        if (g : ℕ) = 0 then if (t : ℕ) = 0 then 0 else 1
        else if (t : ℕ) = 0 then 4 else 6
      muHi := fun _ _ ↦ 0
      chiLo := fun _ _ ↦ 0
      chiHi := fun _ _ ↦ 8
      rho := fun _ ↦ 4
      nuLo := fun t ↦ if (t : ℕ) = 0 then 0 else 4
      nuHi := fun _ ↦ 0
      xi := 0 }
  let x₂ : MarketDispatch (Fin 2) Unit 2 :=
    { prod := fun g t ↦ if (g : ℕ) = 0 then 2 else if (t : ℕ) = 0 then 2 else 0
      demand := fun _ _ ↦ 3
      charge := fun t ↦ if (t : ℕ) = 0 then 1 else -1
      energy := fun t ↦ if (t : ℕ) = 0 then 1 else 0 }
  let ζ₂ : FreeMarketDual (Fin 2) Unit 2 :=
    { price := fun _ ↦ 11
      muLo := fun _ _ ↦ 0
      muHi := fun g t ↦
        if (g : ℕ) = 0 then if (t : ℕ) = 0 then 9 else 5
        else if (t : ℕ) = 0 then 2 else 0
      chiLo := fun _ _ ↦ 0
      chiHi := fun _ _ ↦ 1
      rho := fun _ ↦ 11
      nuLo := fun t ↦ if (t : ℕ) = 0 then 0 else 11
      nuHi := fun _ ↦ 0 }
  have hkkt₁ : IsConstrainedKKT M₁ 0 x₁ ζ₁ := by
    refine isConstrainedKKT_fin2
      (fun t ↦ by fin_cases t <;> simp [x₁])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [M₁, exIMarket, x₁])
      (fun _ t ↦ by fin_cases t <;> simp [M₁, exIMarket, x₁])
      (fun t ↦ by fin_cases t <;> simp [M₁, exIMarket, x₁] <;> norm_num)
      (by simp [M₁, exIMarket, x₁]) (by simp [x₁]) (by simp [x₁])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [M₁, exIMarket, ζ₁] <;> norm_num)
      (fun _ t ↦ by fin_cases t <;> simp [M₁, exIMarket, ζ₁] <;> norm_num)
      (fun t ↦ by fin_cases t <;> simp [ζ₁])
      (by simp [ζ₁]) (by simp [ζ₁])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [ζ₁])
      (fun _ t ↦ by fin_cases t <;> simp [ζ₁])
      (fun t ↦ by fin_cases t <;> simp [ζ₁])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [M₁, exIMarket, x₁, ζ₁])
      (fun _ t ↦ by fin_cases t <;> simp [M₁, exIMarket, x₁, ζ₁])
      (fun t ↦ by fin_cases t <;> simp [M₁, exIMarket, x₁, ζ₁])
  have hkkt₂ : IsFreeKKT M₂ x₂ ζ₂ := by
    refine isFreeKKT_fin2
      (fun t ↦ by fin_cases t <;> simp [x₂] <;> norm_num)
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [M₂, exIMarket, x₂])
      (fun _ t ↦ by fin_cases t <;> simp [M₂, exIMarket, x₂])
      (fun t ↦ by fin_cases t <;> simp [M₂, exIMarket, x₂] <;> norm_num)
      (by simp [M₂, x₂]) (by simp [x₂])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [M₂, exIMarket, ζ₂] <;> norm_num)
      (fun _ t ↦ by fin_cases t <;> simp [M₂, exIMarket, ζ₂] <;> norm_num)
      (fun t ↦ by fin_cases t <;> simp [ζ₂])
      (by simp [ζ₂]) (by simp [ζ₂])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [ζ₂])
      (fun _ t ↦ by fin_cases t <;> simp [ζ₂])
      (fun t ↦ by fin_cases t <;> simp [ζ₂])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [M₂, exIMarket, x₂, ζ₂])
      (fun _ t ↦ by fin_cases t <;> simp [M₂, exIMarket, x₂, ζ₂])
      (fun t ↦ by fin_cases t <;> simp [M₂, exIMarket, x₂, ζ₂])
  refine ⟨x₁, ζ₁, x₂, ζ₂, hkkt₁, hkkt₂, ?_, ?_, ?_,
    hkkt₁.hasCostRecovery_of_eq (by decide) (day1Market_initEnergy exIMarket 2 (by decide)), ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x₁, ζ₁]
  · simp [x₁, ζ₁]
  · rw [storageProfit_def, Fin.sum_univ_two]; dsimp [x₁, ζ₁]; norm_num
  · rw [socialWelfare_def, Fin.sum_univ_two]; dsimp [M₁, exIMarket, x₁]; norm_num
  · simp [x₂, ζ₂]
  · simp [x₂, ζ₂]
  · rw [storageProfit_def, Fin.sum_univ_two]; dsimp [x₂, ζ₂]; norm_num
  · exact hkkt₂.hasCostRecovery (by
      rw [isNonnegBounds_iff]
      refine ⟨by rw [day2Market_storageCap]; norm_num [exIMarket],
        by rw [day2Market_initEnergy],
        by rw [day2Market_storageCap, day2Market_initEnergy]; norm_num [exIMarket],
        fun _ _ ↦ by rw [day2Market_genCap]; norm_num [exIMarket],
        fun _ t ↦ by fin_cases t <;> simp [exIMarket]⟩)
  · rw [socialWelfare_def, Fin.sum_univ_two]; dsimp [M₂, exIMarket, x₂]; norm_num
  · rw [socialWelfare_def, socialWelfare_def, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [M₁, M₂, exIMarket, x₁, x₂]; norm_num

/-- **Illustrative Example I, Case 2 (`\label{tab:profit}`, col. 2)**: with `E^{init} = E^{end}
= 1.25` (`5 / 4`) on both days, both daily problems satisfy KKT optimality with hourly storage
profits `(-4, 4)` and `(-11, 11)` and daily/total storage profits `0`. -/
theorem exI_case2_day1_and_day2 :
    ∃ (x₁ : MarketDispatch (Fin 2) Unit 2) (ζ₁ : ConstrainedMarketDual (Fin 2) Unit 2)
      (x₂ : MarketDispatch (Fin 2) Unit 2) (ζ₂ : ConstrainedMarketDual (Fin 2) Unit 2),
      let M₁ := { day1Market exIMarket 2 (by decide) with initEnergy := 5 / 4 }
      let M₂ := day2Market exIMarket 2 (5 / 4)
      IsConstrainedKKT M₁ (5 / 4) x₁ ζ₁ ∧
      IsConstrainedKKT M₂ (5 / 4) x₂ ζ₂ ∧
      -ζ₁.price 0 * x₁.charge 0 = -4 ∧ -ζ₁.price 1 * x₁.charge 1 = 4 ∧
      storageProfit ζ₁.price x₁.toStorageDispatch = 0 ∧
      HasCostRecovery M₁ ζ₁.price x₁ ∧
      -ζ₂.price 0 * x₂.charge 0 = -11 ∧ -ζ₂.price 1 * x₂.charge 1 = 11 ∧
      storageProfit ζ₂.price x₂.toStorageDispatch = 0 ∧
      HasCostRecovery M₂ ζ₂.price x₂ := by
  let M₁ := { day1Market exIMarket 2 (by decide) with initEnergy := (5 / 4 : ℝ) }
  let M₂ := day2Market exIMarket 2 (5 / 4)
  let x₁ : MarketDispatch (Fin 2) Unit 2 :=
    { prod := fun g t ↦ if (g : ℕ) = 0 ∧ (t : ℕ) = 0 then 1 else 0
      demand := fun _ t ↦ if (t : ℕ) = 0 then 0 else 1
      charge := fun t ↦ if (t : ℕ) = 0 then 1 else -1
      energy := fun t ↦ if (t : ℕ) = 0 then 9 / 4 else 5 / 4 }
  let ζ₁ : ConstrainedMarketDual (Fin 2) Unit 2 :=
    { price := fun _ ↦ 4
      muLo := fun g t ↦
        if (g : ℕ) = 0 then if (t : ℕ) = 0 then 0 else 1
        else if (t : ℕ) = 0 then 4 else 6
      muHi := fun _ _ ↦ 0
      chiLo := fun _ _ ↦ 0
      chiHi := fun _ _ ↦ 8
      rho := fun _ ↦ 4
      nuLo := fun _ ↦ 0
      nuHi := fun _ ↦ 0
      xi := 4 }
  let x₂ : MarketDispatch (Fin 2) Unit 2 :=
    { prod := fun g t ↦ if (g : ℕ) = 0 then 2 else if (t : ℕ) = 0 then 2 else 0
      demand := fun _ _ ↦ 3
      charge := fun t ↦ if (t : ℕ) = 0 then 1 else -1
      energy := fun t ↦ if (t : ℕ) = 0 then 9 / 4 else 5 / 4 }
  let ζ₂ : ConstrainedMarketDual (Fin 2) Unit 2 :=
    { price := fun _ ↦ 11
      muLo := fun _ _ ↦ 0
      muHi := fun g t ↦
        if (g : ℕ) = 0 then if (t : ℕ) = 0 then 9 else 5
        else if (t : ℕ) = 0 then 2 else 0
      chiLo := fun _ _ ↦ 0
      chiHi := fun _ _ ↦ 1
      rho := fun _ ↦ 11
      nuLo := fun _ ↦ 0
      nuHi := fun _ ↦ 0
      xi := 11 }
  have hkkt₁ : IsConstrainedKKT M₁ (5 / 4) x₁ ζ₁ := by
    refine isConstrainedKKT_fin2
      (fun t ↦ by fin_cases t <;> simp [x₁])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [M₁, exIMarket, x₁])
      (fun _ t ↦ by fin_cases t <;> simp [M₁, exIMarket, x₁])
      (fun t ↦ by fin_cases t <;> simp [M₁, exIMarket, x₁] <;> norm_num)
      (by simp [M₁, x₁]; norm_num) (by simp [x₁]; norm_num) (by simp [x₁])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [M₁, exIMarket, ζ₁] <;> norm_num)
      (fun _ t ↦ by fin_cases t <;> simp [M₁, exIMarket, ζ₁] <;> norm_num)
      (fun t ↦ by fin_cases t <;> simp [ζ₁])
      (by simp [ζ₁]) (by simp [ζ₁])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [ζ₁])
      (fun _ t ↦ by fin_cases t <;> simp [ζ₁])
      (fun t ↦ by fin_cases t <;> simp [ζ₁])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [M₁, exIMarket, x₁, ζ₁])
      (fun _ t ↦ by fin_cases t <;> simp [M₁, exIMarket, x₁, ζ₁])
      (fun t ↦ by fin_cases t <;> simp [M₁, exIMarket, x₁, ζ₁])
  have hkkt₂ : IsConstrainedKKT M₂ (5 / 4) x₂ ζ₂ := by
    refine isConstrainedKKT_fin2
      (fun t ↦ by fin_cases t <;> simp [x₂] <;> norm_num)
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [M₂, exIMarket, x₂])
      (fun _ t ↦ by fin_cases t <;> simp [M₂, exIMarket, x₂])
      (fun t ↦ by fin_cases t <;> simp [M₂, exIMarket, x₂] <;> norm_num)
      (by simp [M₂, x₂]; norm_num) (by simp [x₂]; norm_num) (by simp [x₂])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [M₂, exIMarket, ζ₂] <;> norm_num)
      (fun _ t ↦ by fin_cases t <;> simp [M₂, exIMarket, ζ₂] <;> norm_num)
      (fun t ↦ by fin_cases t <;> simp [ζ₂])
      (by simp [ζ₂]) (by simp [ζ₂])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [ζ₂])
      (fun _ t ↦ by fin_cases t <;> simp [ζ₂])
      (fun t ↦ by fin_cases t <;> simp [ζ₂])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [M₂, exIMarket, x₂, ζ₂])
      (fun _ t ↦ by fin_cases t <;> simp [M₂, exIMarket, x₂, ζ₂])
      (fun t ↦ by fin_cases t <;> simp [M₂, exIMarket, x₂, ζ₂])
  refine ⟨x₁, ζ₁, x₂, ζ₂, hkkt₁, hkkt₂, ?_, ?_, ?_,
    hkkt₁.hasCostRecovery_of_eq (by decide) rfl, ?_, ?_, ?_,
    hkkt₂.hasCostRecovery_of_eq (by decide) (day2Market_initEnergy exIMarket 2 (5 / 4))⟩
  · simp [x₁, ζ₁]
  · simp [x₁, ζ₁]
  · rw [storageProfit_def, Fin.sum_univ_two]; dsimp [x₁, ζ₁]; norm_num
  · simp [x₂, ζ₂]
  · simp [x₂, ζ₂]
  · rw [storageProfit_def, Fin.sum_univ_two]; dsimp [x₂, ζ₂]; norm_num

/-- **Illustrative Example I, Case 3 (`\label{tab:profit}`, col. 3; `03_special_case.tex:54`)**:
setting `E^{end} = 2.5` on Day 1 matches the full-horizon optimum `F(4)`: Day 1 earns negative
storage profit `-10 + (-2.5) = -12.5` (`¬ HasCostRecovery`), Day 2 earns `6 + 9 = 15`, total
storage profit is `2.5`, and total social welfare is `-3.5 + 59 = 55.5 > 46`. -/
theorem exI_case3_full_and_split :
    ∃ (x : MarketDispatch (Fin 2) Unit 4) (ζ : FreeMarketDual (Fin 2) Unit 4)
      (ζc : ConstrainedMarketDual (Fin 2) Unit 2),
      let M₁ := day1Market exIMarket 2 (by decide)
      let M₂ := day2Market exIMarket 2 (5 / 2)
      let x₁ := day1Dispatch x 2 (by decide)
      let x₂ := day2Dispatch x 2
      let ζ₂ := day2DualOfFull ζ 2
      IsFreeKKT exIMarket x ζ ∧
      IsFreePrimalOptimal exIMarket x ∧
      IsConstrainedKKT M₁ (5 / 2) x₁ ζc ∧
      IsFreeKKT M₂ x₂ ζ₂ ∧
      -ζc.price 0 * x₁.charge 0 = -10 ∧ -ζc.price 1 * x₁.charge 1 = -2.5 ∧
      storageProfit ζc.price x₁.toStorageDispatch = -12.5 ∧
      ¬ HasCostRecovery M₁ ζc.price x₁ ∧
      socialWelfare M₁ x₁ = -3.5 ∧
      -ζ₂.price 0 * x₂.charge 0 = 6 ∧ -ζ₂.price 1 * x₂.charge 1 = 9 ∧
      storageProfit ζ₂.price x₂.toStorageDispatch = 15 ∧
      HasCostRecovery M₂ ζ₂.price x₂ ∧
      socialWelfare M₂ x₂ = 59 ∧
      storageProfit ζ.price x.toStorageDispatch = 2.5 ∧
      socialWelfare exIMarket x = 55.5 := by
  let x : MarketDispatch (Fin 2) Unit 4 :=
    { prod := fun g t ↦
        if (g : ℕ) = 0 then
          if (t : ℕ) = 0 then 2 else if (t : ℕ) = 1 then 3 / 2
          else if (t : ℕ) = 2 then 2 else 3 / 2
        else 0
      demand := fun _ t ↦ if (t : ℕ) = 0 then 0 else if (t : ℕ) = 1 then 1 else 3
      charge := fun t ↦
        if (t : ℕ) = 0 then 2 else if (t : ℕ) = 1 then 1 / 2
        else if (t : ℕ) = 2 then -1 else -3 / 2
      energy := fun t ↦
        if (t : ℕ) = 0 then 2 else if (t : ℕ) = 1 then 5 / 2
        else if (t : ℕ) = 2 then 3 / 2 else 0 }
  let ζ : FreeMarketDual (Fin 2) Unit 4 :=
    { price := fun t ↦ if (t : ℕ) ≤ 1 then 5 else 6
      muLo := fun g t ↦
        if (g : ℕ) = 0 then 0
        else if (t : ℕ) = 0 then 3 else if (t : ℕ) = 1 then 5
        else if (t : ℕ) = 2 then 3 else 5
      muHi := fun g t ↦
        if (g : ℕ) = 0 then
          if (t : ℕ) = 0 then 1 else if (t : ℕ) = 2 then 4 else 0
        else 0
      chiLo := fun _ _ ↦ 0
      chiHi := fun _ t ↦ if (t : ℕ) ≤ 1 then 7 else 6
      rho := fun t ↦ if (t : ℕ) ≤ 1 then 5 else 6
      nuLo := fun t ↦ if (t : ℕ) = 3 then 6 else 0
      nuHi := fun t ↦ if (t : ℕ) = 1 then 1 else 0 }
  have hkkt : IsFreeKKT exIMarket x ζ := by
    rw [isFreeKKT_iff, isFreePrimalFeasible_iff, isEnergyBalanced_iff, isUnitBounded_iff,
      isFreeStorageFeasible_iff, isFreeDualFeasible_iff, isFreeCompSlack_iff]
    refine ⟨⟨fun t ↦ by fin_cases t <;> simp [x] <;> norm_num,
        ⟨fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [exIMarket, x] <;> norm_num,
         fun _ t ↦ by fin_cases t <;> simp [exIMarket, x]⟩,
        fun t ↦ by fin_cases t <;> simp [exIMarket, x] <;> norm_num,
        fun t ht ↦ by fin_cases t <;> simp [exIMarket, x] at ht ⊢,
        fun t t' htt' ↦ by
          fin_cases t <;> fin_cases t' <;> simp [x] at htt' ⊢ <;> norm_num⟩,
      ⟨fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [exIMarket, ζ] <;> norm_num,
       fun _ t ↦ by fin_cases t <;> simp [exIMarket, ζ] <;> norm_num,
       fun t ↦ by fin_cases t <;> simp [ζ],
       fun t t' htt' ↦ by
         fin_cases t <;> fin_cases t' <;> simp [ζ] at htt' ⊢; norm_num,
       fun t ht ↦ by fin_cases t <;> simp [ζ] at ht ⊢,
       fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [ζ],
       fun _ t ↦ by fin_cases t <;> simp [ζ],
       fun t ↦ by fin_cases t <;> simp [ζ]⟩,
      ⟨fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [x, ζ],
       fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [exIMarket, x, ζ],
       fun _ t ↦ by fin_cases t <;> simp [x, ζ],
       fun _ t ↦ by fin_cases t <;> simp [exIMarket, x, ζ],
       fun t ↦ by fin_cases t <;> simp [x, ζ],
       fun t ↦ by fin_cases t <;> simp [exIMarket, x, ζ]⟩⟩
  have hsplit := lemma2_admit_dual (by decide : 0 < 2) (by decide : 2 < 4) hkkt
  have he : x.energy ⟨1, by decide⟩ = 5 / 2 := by simp [x]
  rw [he] at hsplit
  let ζc := day1DualOfFull ζ 2 (by decide) (ζ.rho ⟨2, by decide⟩)
  refine ⟨x, ζ, ζc, hkkt, hkkt.to_isFreePrimalOptimal, hsplit.day1, hsplit.day2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ζc, ζ, x]; norm_num
  · simp [ζc, ζ, x]; norm_num
  · rw [storageProfit_def, Fin.sum_univ_two]; simp [ζc, ζ, x]; norm_num
  · intro hcr
    have hn := hcr.storageProfit_nonneg
    rw [storageProfit_def, Fin.sum_univ_two] at hn
    simp [ζc, ζ, x] at hn; norm_num at hn
  · rw [socialWelfare_def, Fin.sum_univ_two]; simp [exIMarket, x]; norm_num
  · simp [ζ, x]
  · simp [ζ, x]; norm_num
  · rw [storageProfit_def, Fin.sum_univ_two]; simp [ζ, x]; norm_num
  · exact hsplit.day2.hasCostRecovery (by
      rw [isNonnegBounds_iff]
      refine ⟨by simp [exIMarket]; norm_num, by norm_num, by simp [exIMarket],
        fun _ _ ↦ by simp [exIMarket], fun _ t ↦ by fin_cases t <;> simp [exIMarket]⟩)
  · rw [socialWelfare_def, Fin.sum_univ_two]; simp [exIMarket, x]; norm_num
  · rw [storageProfit_def, Fin.sum_univ_four]; simp [ζ, x]; norm_num
  · rw [socialWelfare_def, Fin.sum_univ_four]; simp [exIMarket, x]; norm_num

end IllustrativeExampleI

/-! ### Illustrative Example II -/

section IllustrativeExampleII

/-- Market data for Illustrative Example II (`T = 2`, `\overline{S} = 2.5`, `E^{init} = 0`,
two generators, one load) from `\label{tab:time-inputs}`. -/
noncomputable def exIIMarket : EnergyMarket (Fin 2) Unit 2 where
  storageCap := 5 / 2
  initEnergy := 0
  genCap _ _ := 2
  loadCap _ t := if (t : ℕ) = 0 then 0 else 3
  genCost g t :=
    if (g : ℕ) = 0 then if (t : ℕ) = 0 then 5 else 2
    else if (t : ℕ) = 0 then 10 else 9
  loadUtil _ _ := 12

/-- Optimal primal dispatch `x*` for Illustrative Example II (`e* = [1, 0]`, `d* = [0, 3]`,
`p₁* = [1, 2]`, `p₂* = [0, 0]`). -/
def exIIDispatch : MarketDispatch (Fin 2) Unit 2 where
  prod g t := if (g : ℕ) = 0 then if (t : ℕ) = 0 then 1 else 2 else 0
  demand _ t := if (t : ℕ) = 0 then 0 else 3
  charge t := if (t : ℕ) = 0 then 1 else -1
  energy t := if (t : ℕ) = 0 then 1 else 0

/-- Optimal full-horizon dual `ζ*` for Illustrative Example II (`λ* = [5, 5]`). -/
def exIIDual : FreeMarketDual (Fin 2) Unit 2 where
  price _ := 5
  muLo g t := if (g : ℕ) = 0 then 0 else if (t : ℕ) = 0 then 5 else 4
  muHi g t := if (g : ℕ) = 0 ∧ (t : ℕ) = 1 then 3 else 0
  chiLo _ _ := 0
  chiHi _ _ := 7
  rho _ := 5
  nuLo t := if (t : ℕ) = 0 then 0 else 5
  nuHi _ := 0

/-- Zero-storage baseline market for Illustrative Example II (`\overline{S} = 0`,
`04_general_case.tex:117`). -/
noncomputable def exIINoStorageMarket : EnergyMarket (Fin 2) Unit 2 :=
  { exIIMarket with storageCap := 0 }

/-- Optimal dispatch in the zero-storage baseline (`p₁ = [0, 2]`, `p₂ = [0, 1]`, `d = [0, 3]`). -/
def exIINoStorageDispatch : MarketDispatch (Fin 2) Unit 2 where
  prod g t := if (t : ℕ) = 0 then 0 else if (g : ℕ) = 0 then 2 else 1
  demand _ t := if (t : ℕ) = 0 then 0 else 3
  charge _ := 0
  energy _ := 0

/-- Parametric split-horizon dual `ζ'(p)` for Illustrative Example II (`H = 1`, `λ₁' = 5`,
`λ₂' = p`). -/
def exIISplitDual (p : ℝ) : SplitMarketDual (Fin 2) Unit 1 2 where
  day1 :=
    { price := fun _ ↦ 5
      muLo := fun g _ ↦ if (g : ℕ) = 0 then 0 else 5
      muHi := fun _ _ ↦ 0
      chiLo := fun _ _ ↦ 0
      chiHi := fun _ _ ↦ 7
      rho := fun _ ↦ 5
      nuLo := fun _ ↦ 0
      nuHi := fun _ ↦ 0
      xi := 5 }
  day2 :=
    { price := fun _ ↦ p
      muLo := fun g _ ↦ if (g : ℕ) = 0 then 0 else 9 - p
      muHi := fun g _ ↦ if (g : ℕ) = 0 then p - 2 else 0
      chiLo := fun _ _ ↦ 0
      chiHi := fun _ _ ↦ 12 - p
      rho := fun _ ↦ p
      nuLo := fun _ ↦ p
      nuHi := fun _ ↦ 0 }

lemma exII_nonnegBounds : IsNonnegBounds exIIMarket := by
  rw [isNonnegBounds_iff]
  refine ⟨by dsimp [exIIMarket]; norm_num, by dsimp [exIIMarket]; norm_num,
    by dsimp [exIIMarket]; norm_num, fun _ _ ↦ by dsimp [exIIMarket]; norm_num,
    fun _ t ↦ by fin_cases t <;> simp [exIIMarket]⟩

/-- Full-horizon KKT optimality, market efficiency, cost recovery, revenue adequacy, and `+4`
storage welfare gain over the zero-storage baseline for Illustrative Example II
(`04_general_case.tex:116-118`). -/
theorem exII_full_kkt_and_welfare_gain :
    ∃ ζ₀ : FreeMarketDual (Fin 2) Unit 2,
      IsFreeKKT exIIMarket exIIDispatch exIIDual ∧
      IsFreePrimalOptimal exIIMarket exIIDispatch ∧
      IsMarketEfficient exIIMarket exIIDual.price exIIDispatch ∧
      HasCostRecovery exIIMarket exIIDual.price exIIDispatch ∧
      IsRevenueAdequate exIIDual.price exIIDispatch ∧
      socialWelfare exIIMarket exIIDispatch = 27 ∧
      IsFreeKKT exIINoStorageMarket exIINoStorageDispatch ζ₀ ∧
      IsFreePrimalOptimal exIINoStorageMarket exIINoStorageDispatch ∧
      socialWelfare exIINoStorageMarket exIINoStorageDispatch = 23 ∧
      socialWelfare exIIMarket exIIDispatch -
        socialWelfare exIINoStorageMarket exIINoStorageDispatch = 4 := by
  let ζ₀ : FreeMarketDual (Fin 2) Unit 2 :=
    { price := fun t ↦ if (t : ℕ) = 0 then 5 else 9
      muLo := fun g t ↦ if (g : ℕ) = 0 then 0 else if (t : ℕ) = 0 then 5 else 0
      muHi := fun g t ↦ if (g : ℕ) = 0 ∧ (t : ℕ) = 1 then 7 else 0
      chiLo := fun _ _ ↦ 0
      chiHi := fun _ t ↦ if (t : ℕ) = 0 then 7 else 3
      rho := fun t ↦ if (t : ℕ) = 0 then 5 else 9
      nuLo := fun t ↦ if (t : ℕ) = 0 then 0 else 9
      nuHi := fun t ↦ if (t : ℕ) = 0 then 4 else 0 }
  have hkkt : IsFreeKKT exIIMarket exIIDispatch exIIDual := by
    refine isFreeKKT_fin2
      (fun t ↦ by fin_cases t <;> simp [exIIDispatch]; norm_num)
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [exIIMarket, exIIDispatch])
      (fun _ t ↦ by fin_cases t <;> simp [exIIMarket, exIIDispatch])
      (fun t ↦ by fin_cases t <;> simp [exIIMarket, exIIDispatch] <;> norm_num)
      (by simp [exIIMarket, exIIDispatch]) (by simp [exIIDispatch])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [exIIMarket, exIIDual] <;> norm_num)
      (fun _ t ↦ by fin_cases t <;> simp [exIIMarket, exIIDual] <;> norm_num)
      (fun t ↦ by fin_cases t <;> simp [exIIDual])
      (by simp [exIIDual]) (by simp [exIIDual])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [exIIDual])
      (fun _ t ↦ by fin_cases t <;> simp [exIIDual])
      (fun t ↦ by fin_cases t <;> simp [exIIDual])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [exIIMarket, exIIDispatch, exIIDual])
      (fun _ t ↦ by fin_cases t <;> simp [exIIMarket, exIIDispatch, exIIDual])
      (fun t ↦ by fin_cases t <;> simp [exIIMarket, exIIDispatch, exIIDual])
  have hkkt₀ : IsFreeKKT exIINoStorageMarket exIINoStorageDispatch ζ₀ := by
    refine isFreeKKT_fin2
      (fun t ↦ by fin_cases t <;> simp [exIINoStorageDispatch]; norm_num)
      (fun g t ↦ by
        fin_cases g <;> fin_cases t <;>
          simp [exIINoStorageMarket, exIIMarket, exIINoStorageDispatch])
      (fun _ t ↦ by fin_cases t <;> simp [exIINoStorageMarket, exIIMarket, exIINoStorageDispatch])
      (fun t ↦ by fin_cases t <;> simp [exIINoStorageMarket, exIINoStorageDispatch])
      (by simp [exIINoStorageMarket, exIIMarket, exIINoStorageDispatch])
      (by simp [exIINoStorageDispatch])
      (fun g t ↦ by
        fin_cases g <;> fin_cases t <;> simp [exIINoStorageMarket, exIIMarket, ζ₀] <;> norm_num)
      (fun _ t ↦ by fin_cases t <;> simp [exIINoStorageMarket, exIIMarket, ζ₀] <;> norm_num)
      (fun t ↦ by fin_cases t <;> simp [ζ₀])
      (by simp [ζ₀]; norm_num) (by simp [ζ₀])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [ζ₀])
      (fun _ t ↦ by fin_cases t <;> simp [ζ₀])
      (fun t ↦ by fin_cases t <;> simp [ζ₀])
      (fun g t ↦ by
        fin_cases g <;> fin_cases t <;> simp [exIINoStorageMarket, exIIMarket,
          exIINoStorageDispatch, ζ₀])
      (fun _ t ↦ by
        fin_cases t <;> simp [exIINoStorageMarket, exIIMarket, exIINoStorageDispatch, ζ₀])
      (fun t ↦ by fin_cases t <;> simp [exIINoStorageMarket, exIINoStorageDispatch, ζ₀])
  have hw : socialWelfare exIIMarket exIIDispatch = 27 := by
    rw [socialWelfare_def, Fin.sum_univ_two]; dsimp [exIIMarket, exIIDispatch]; norm_num
  have hw₀ : socialWelfare exIINoStorageMarket exIINoStorageDispatch = 23 := by
    rw [socialWelfare_def, Fin.sum_univ_two]
    dsimp [exIINoStorageMarket, exIIMarket, exIINoStorageDispatch]; norm_num
  exact ⟨ζ₀, hkkt, hkkt.to_isFreePrimalOptimal, hkkt.isMarketEfficient,
    hkkt.hasCostRecovery exII_nonnegBounds, hkkt.isRevenueAdequate, hw,
    hkkt₀, hkkt₀.to_isFreePrimalOptimal, hw₀, by linarith⟩

private lemma exII_split_kkt_of_mem {p : ℝ} (hp : p ∈ Set.Icc 2 9) :
    IsSplitKKT exIIMarket 1 (by decide) 1 exIIDispatch (exIISplitDual p) := by
  rw [isSplitKKT_iff, isConstrainedKKT_iff, isFreeKKT_iff,
    isConstrainedPrimalFeasible_iff, isFreePrimalFeasible_iff,
    isConstrainedDualFeasible_iff, isFreeDualFeasible_iff,
    isConstrainedCompSlack_iff, isFreeCompSlack_iff, isFreeCompSlack_iff,
    isConstrainedStorageFeasible_iff, isFreeStorageFeasible_iff, isFreeStorageFeasible_iff,
    isEnergyBalanced_iff, isEnergyBalanced_iff, isUnitBounded_iff, isUnitBounded_iff]
  simp only [ConstrainedMarketDual.toFreeDual_muLo, ConstrainedMarketDual.toFreeDual_muHi,
    ConstrainedMarketDual.toFreeDual_chiLo, ConstrainedMarketDual.toFreeDual_chiHi,
    ConstrainedMarketDual.toFreeDual_nuLo, ConstrainedMarketDual.toFreeDual_nuHi]
  refine ⟨⟨⟨forall_fin1 ?_, ⟨fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_⟩,
      ⟨⟨forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩, forall_fin1 ?_⟩⟩,
      ⟨fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_,
        forall_fin1 ?_, fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_⟩,
      ⟨fun g ↦ forall_fin1 ?_, fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_,
        fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩⟩,
    ⟨⟨forall_fin1 ?_, ⟨fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_⟩,
      forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩,
      ⟨fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_,
        forall_fin1 ?_, fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_⟩,
      ⟨fun g ↦ forall_fin1 ?_, fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_,
        fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩⟩⟩
  all_goals try (fin_cases g)
  all_goals dsimp [exIIMarket, exIIDispatch, exIISplitDual,
    MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
  all_goals simp
  all_goals linarith [hp.1, hp.2]

/-- In Illustrative Example II, any split-horizon KKT dual uniquely
forces `λ₁' = 5` on Day 1. -/
theorem exII_split_day1_price_eq (ζ' : SplitMarketDual (Fin 2) Unit 1 2)
    (hkkt : IsSplitKKT exIIMarket 1 (by decide) 1 exIIDispatch ζ') :
    ζ'.day1.price 0 = 5 := by
  have hd₁ := hkkt.day1.to_isConstrainedDualFeasible
  have hcs₁ := hkkt.day1.to_isConstrainedCompSlack
  have hg₀ := hd₁.genStat 0 0
  have hmuLo : ζ'.day1.muLo 0 0 = 0 :=
    (mul_eq_zero.mp (hcs₁.prod_muLo 0 0)).resolve_left
      (by simp [day1Dispatch_prod, exIIDispatch])
  have hmuHi : ζ'.day1.muHi 0 0 = 0 :=
    (mul_eq_zero.mp (hcs₁.genCap_sub_prod_muHi 0 0)).resolve_left
      (by simp [day1Market_genCap, day1Dispatch_prod, exIIMarket, exIIDispatch]; norm_num)
  rw [day1Market_genCost] at hg₀
  simp only [exIIMarket] at hg₀
  dsimp at hg₀
  linarith

/-- Exact characterization of split-horizon KKT prices in Illustrative Example II: Day 1
uniquely forces `λ₁' = 5`, while
Day 2 admits a KKT dual with price `p` if and only if `p ∈ [2, 9]`. -/
theorem exII_split_price_iff (p : ℝ) :
    (∃ ζ' : SplitMarketDual (Fin 2) Unit 1 2,
      IsSplitKKT exIIMarket 1 (by decide) 1 exIIDispatch ζ' ∧
      ζ'.day1.price 0 = 5 ∧ ζ'.day2.price 0 = p) ↔
    p ∈ Set.Icc 2 9 := by
  constructor
  · rintro ⟨ζ', hkkt, _, hp₂⟩
    have hd₂ := hkkt.day2.to_isFreeDualFeasible
    have hcs₂ := hkkt.day2.to_isFreeCompSlack
    have hg0 := hd₂.genStat 0 0
    have hg1 := hd₂.genStat 1 0
    have hmu0_hi := hd₂.muHi_nonneg 0 0
    have hmu1_nn := hd₂.muLo_nonneg 1 0
    have hmuLo0 : ζ'.day2.muLo 0 0 = 0 :=
      (mul_eq_zero.mp (hcs₂.prod_muLo 0 0)).resolve_left
        (by simp [day2Dispatch_prod, exIIDispatch])
    have hmuHi1 : ζ'.day2.muHi 1 0 = 0 :=
      (mul_eq_zero.mp (hcs₂.genCap_sub_prod_muHi 1 0)).resolve_left
        (by simp [day2Market_genCap, day2Dispatch_prod, exIIMarket, exIIDispatch])
    rw [day2Market_genCost] at hg0 hg1
    simp only [exIIMarket] at hg0 hg1
    dsimp at hg0 hg1
    rw [hp₂] at hg0 hg1
    exact ⟨by linarith, by linarith⟩
  · intro hp
    exact ⟨exIISplitDual p, exII_split_kkt_of_mem hp, rfl, rfl⟩

/-- In Illustrative Example II (`04_general_case.tex:122-124`), any `p ∈ [2, 9]` gives an optimal
split-horizon dual `exIISplitDual p` where:
1. every `p ≠ 5` yields a weak dual failing storage dispatch support and market efficiency;
2. every `p ∈ [2, 5)` yields negative storage profit `p - 5 < 0` and fails `HasCostRecovery`;
3. `p = 5` restores dispatch support, market efficiency, cost recovery, and revenue adequacy. -/
theorem exII_split_weak_and_costRecovery (p : ℝ) (hp : p ∈ Set.Icc 2 9) :
    let ζ' := exIISplitDual p
    IsSplitKKT exIIMarket 1 (by decide) 1 exIIDispatch ζ' ∧
    (p ≠ 5 →
      IsWeakDual exIIMarket 1 (by decide) (by decide) exIIDispatch ζ' ∧
      ¬ IsStorageDispatchSupporting exIIMarket (splitPrice ζ') exIIDispatch ∧
      ¬ IsMarketEfficient exIIMarket (splitPrice ζ') exIIDispatch) ∧
    (p ∈ Set.Ico 2 5 →
      storageProfit (splitPrice ζ') exIIDispatch.toStorageDispatch = p - 5 ∧
      storageProfit (splitPrice ζ') exIIDispatch.toStorageDispatch < 0 ∧
      ¬ HasCostRecovery exIIMarket (splitPrice ζ') exIIDispatch) ∧
    (p = 5 →
      IsStorageDispatchSupporting exIIMarket (splitPrice ζ') exIIDispatch ∧
      IsMarketEfficient exIIMarket (splitPrice ζ') exIIDispatch ∧
      HasCostRecovery exIIMarket (splitPrice ζ') exIIDispatch ∧
      IsRevenueAdequate (splitPrice ζ') exIIDispatch) := by
  have hkkt : IsSplitKKT exIIMarket 1 (by decide) 1 exIIDispatch (exIISplitDual p) :=
    exII_split_kkt_of_mem hp
  have hprof : storageProfit (splitPrice (exIISplitDual p)) exIIDispatch.toStorageDispatch =
      p - 5 := by
    rw [storageProfit_def, Fin.sum_univ_two,
      splitPrice_of_lt _ (by decide), splitPrice_of_ge _ (by decide)]
    simp [exIISplitDual, exIIDispatch]
    ring
  refine ⟨hkkt, ?_, ?_, ?_⟩
  · intro hne
    have hweak :
        IsWeakDual exIIMarket 1 (by decide) (by decide) exIIDispatch (exIISplitDual p) := by
      rw [isWeakDual_iff]
      left
      refine ⟨by simp [exIIDispatch], by simp [exIIMarket, exIIDispatch]; norm_num, ?_⟩
      simpa [exIISplitDual] using hne.symm
    have hnsupp : ¬ IsStorageDispatchSupporting exIIMarket (splitPrice (exIISplitDual p))
        exIIDispatch :=
      (isWeakDual_iff_not_isStorageDispatchSupporting (by decide) (by decide)
        (by dsimp [exIIMarket]; norm_num) hkkt).mp hweak
    exact ⟨hweak, hnsupp, fun heff ↦
      hnsupp heff.to_isDispatchSupporting.to_isStorageDispatchSupporting⟩
  · intro hico
    refine ⟨hprof, by linarith [hico.2], fun hcr ↦ by linarith [hcr.storageProfit_nonneg, hico.2]⟩
  · rintro rfl
    have hprice : splitPrice (exIISplitDual 5) = exIIDual.price := by
      ext t; fin_cases t
      · rw [splitPrice_of_lt _ (by decide)]; simp [exIISplitDual, exIIDual]
      · rw [splitPrice_of_ge _ (by decide)]; simp [exIISplitDual, exIIDual]
    rw [hprice]
    obtain ⟨_, hfkkt, _, heff, hcr, hrev, _⟩ := exII_full_kkt_and_welfare_gain
    exact ⟨heff.to_isDispatchSupporting.to_isStorageDispatchSupporting, heff, hcr, hrev⟩

end IllustrativeExampleII

/-! ### Section V restored clearing on Illustrative Example II (`04b_solving_it.tex:36-40`) -/

section RestoredExampleII

/-- **Restored split-horizon clearing on Illustrative Example II (`04b_solving_it.tex:36-40`)**:
given perfect foresight `rhoNext = 5`:
1. Day 1 has KKT solution `(x₁, ζ₁)` with `x₁.energy 0 = 1` and `ζ₁.rho 0 = 5`, `ζ₁.nuLo 0 = 0`,
   `ζ₁.nuHi 0 = 0`;
2. Any modified Day 2 KKT pair `(r₂, ζ₂)` uniquely forces `ζ₂.rho 0 = 5` and `ζ₂.price 0 = 5`;
3. The explicit Day 1 and Day 2 KKT solutions combine to `exIIDispatch` with prices `[5, 5]`,
   restoring market efficiency, participant cost recovery, and revenue adequacy. -/
theorem exII_restored_unique_price_and_efficiency :
    ∃ (x₁ : MarketDispatch (Fin 2) Unit 1) (ζ₁ : FreeMarketDual (Fin 2) Unit 1)
      (r₂ : RestoredDay2Primal (Fin 2) Unit 1) (ζ₂ : FreeMarketDual (Fin 2) Unit 1),
      IsRestoredDay1KKT (restoredDay1Market exIIMarket 1 (by decide)) 5 x₁ ζ₁ ∧
      x₁.energy 0 = 1 ∧ ζ₁.price 0 = 5 ∧ ζ₁.rho 0 = 5 ∧ ζ₁.nuLo 0 = 0 ∧ ζ₁.nuHi 0 = 0 ∧
      (∀ (r₂' : RestoredDay2Primal (Fin 2) Unit 1) (ζ₂' : FreeMarketDual (Fin 2) Unit 1),
        IsRestoredDay2KKT exIIMarket 1 5 r₂' ζ₂' →
        ζ₂'.rho 0 = 5 ∧ ζ₂'.price 0 = 5) ∧
      IsRestoredDay2KKT exIIMarket 1
        (ζ₁.rho 0 - ζ₁.nuLo 0 + ζ₁.nuHi 0) r₂ ζ₂ ∧
      r₂.initVar = x₁.energy 0 ∧
      restoredCombineDispatch (T := 2) x₁ r₂.dispatch = exIIDispatch ∧
      restoredPrice (T := 2) ζ₁.price ζ₂.price = exIIDual.price ∧
      IsMarketEfficient exIIMarket (restoredPrice (T := 2) ζ₁.price ζ₂.price)
        (restoredCombineDispatch (T := 2) x₁ r₂.dispatch) ∧
      HasCostRecovery exIIMarket (restoredPrice (T := 2) ζ₁.price ζ₂.price)
        (restoredCombineDispatch (T := 2) x₁ r₂.dispatch) ∧
      IsRevenueAdequate (restoredPrice (T := 2) ζ₁.price ζ₂.price)
        (restoredCombineDispatch (T := 2) x₁ r₂.dispatch) := by
  have hkkt_full : IsFreeKKT exIIMarket exIIDispatch exIIDual :=
    exII_full_kkt_and_welfare_gain.choose_spec.1
  obtain ⟨h1, h2, hlink⟩ := fullKKT_to_restoredKKT Nat.one_pos (by decide : 1 < 2) hkkt_full
  let x₁ := restoredProjDay1Dispatch exIIDispatch 1 (by decide)
  let ζ₁ := restoredProjDay1Dual exIIDual 1 (by decide)
  let r₂ := restoredProjDay2Primal exIIDispatch 1 Nat.one_pos (by decide)
  let ζ₂ := restoredProjDay2Dual exIIDual 1
  have h1' : IsRestoredDay1KKT (restoredDay1Market exIIMarket 1 (by decide)) 5 x₁ ζ₁ := by
    simpa [x₁, ζ₁, exIIDual] using h1
  have h2' : IsRestoredDay2KKT exIIMarket 1
      (ζ₁.rho 0 - ζ₁.nuLo 0 + ζ₁.nuHi 0) r₂ ζ₂ := by
    simpa [x₁, ζ₁, r₂, ζ₂] using h2
  have heff_all := restoredKKT_isMarketEfficient_and_hasCostRecovery
    Nat.one_pos (by decide : 1 < 2) exII_nonnegBounds h1' h2' hlink
  have hcomb_d : restoredCombineDispatch (T := 2) x₁ r₂.dispatch = exIIDispatch := by
    refine MarketDispatch.ext (funext₂ fun g t ↦ ?_) (funext₂ fun l t ↦ ?_)
      (funext fun t ↦ ?_) (funext fun t ↦ ?_)
    · fin_cases g <;> fin_cases t
      · rw [restoredCombineDispatch_prod_of_lt _ _ _ (by decide)]
        simp [x₁, exIIDispatch]
      · rw [restoredCombineDispatch_prod_of_ge _ _ _ (by decide)]
        simp [r₂, exIIDispatch]
      · rw [restoredCombineDispatch_prod_of_lt _ _ _ (by decide)]
        simp [x₁, exIIDispatch]
      · rw [restoredCombineDispatch_prod_of_ge _ _ _ (by decide)]
        simp [r₂, exIIDispatch]
    · fin_cases l; fin_cases t
      · rw [restoredCombineDispatch_demand_of_lt _ _ _ (by decide)]
        simp [x₁, exIIDispatch]
      · rw [restoredCombineDispatch_demand_of_ge _ _ _ (by decide)]
        simp [r₂, exIIDispatch]
    · fin_cases t
      · rw [restoredCombineDispatch_charge_of_lt _ _ (by decide)]
        simp [x₁, exIIDispatch]
      · rw [restoredCombineDispatch_charge_of_ge _ _ (by decide)]
        simp [r₂, exIIDispatch]
    · fin_cases t
      · rw [restoredCombineDispatch_energy_of_lt _ _ (by decide)]
        simp [x₁, exIIDispatch]
      · rw [restoredCombineDispatch_energy_of_ge _ _ (by decide)]
        simp [r₂, exIIDispatch]
  have hcomb_p : restoredPrice (T := 2) ζ₁.price ζ₂.price = exIIDual.price := by
    ext t; fin_cases t
    · rw [restoredPrice_of_lt _ _ (by decide)]; simp [ζ₁, exIIDual]
    · rw [restoredPrice_of_ge _ _ (by decide)]; simp [ζ₂, exIIDual]
  refine ⟨x₁, ζ₁, r₂, ζ₂, h1', by simp [x₁, exIIDispatch],
    by simp [ζ₁, exIIDual], by simp [ζ₁, exIIDual],
    by simp [ζ₁, exIIDual], by simp [ζ₁, exIIDual],
    ?_, h2', hlink, hcomb_d, hcomb_p, heff_all.1, heff_all.2.1, heff_all.2.2⟩
  intro r₂' ζ₂' hkkt₂'
  have hfeas₂' := isRestoredDay2DualFeasible_iff.mp (isRestoredDay2KKT_iff.mp hkkt₂').2.1
  have hρ : ζ₂'.rho 0 = 5 := by
    have h0 := hfeas₂'.2 Nat.one_pos
    change -ζ₂'.rho 0 + 5 = 0 at h0
    linarith
  have hp : ζ₂'.price 0 = 5 := by
    have hp0 := hfeas₂'.1.rho_eq_price 0
    linarith
  exact ⟨hρ, hp⟩

end RestoredExampleII

end Papers.arxiv_2210_05305
