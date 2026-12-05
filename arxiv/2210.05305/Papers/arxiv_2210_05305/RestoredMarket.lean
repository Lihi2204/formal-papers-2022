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

public import Papers.arxiv_2210_05305.MarketDuality
public import Papers.arxiv_2210_05305.TimeZones

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restored Split-Horizon Market Clearing, Dual Equivalence, and Foresight Analysis

Formalization of the modified sequential market-clearing mechanism proposed in Section V of
`arXiv:2210.05305` (*On the Efficiency of Energy Markets with Non-Merchant Storage* by Linde
Frölke, Eléa Prat, Pierre Pinson, Richard M. Lusby, and Jalal Kazempour), verified in Lean with
standard axioms.

## Main declarations

- **Submarket restrictions, projections, and horizon gluing**: `restoredDay2Idx`,
  `restoredDay1Market`, `restoredDay2Market`, `restoredProjDay1Dispatch`,
  `restoredProjDay2Dispatch`, `restoredProjDay2Primal`, `restoredProjDay1Dual`,
  `restoredProjDay2Dual`, `restoredCombineDispatch`, `restoredCombineDual`, `restoredPrice`.
- **Modified Day 1 market clearing**: `restoredDay1Obj`, `IsRestoredDay1Optimal`,
  `IsRestoredDay1DualFeasible`, `IsRestoredDay1KKT`, `restoredDay1_weak_duality`,
  `IsRestoredDay1KKT.to_isRestoredDay1Optimal`.
- **Modified Day 2 market clearing**: `IsRestoredDay2PrimalFeasible`, `restoredDay2Obj`,
  `IsRestoredDay2Optimal`, `IsRestoredDay2DualFeasible`, `IsRestoredDay2KKT`,
  `restoredDay2_weak_duality`, `IsRestoredDay2KKT.to_isRestoredDay2Optimal`.
- **Perfect-foresight full-horizon ↔ restored split-horizon KKT equivalence**:
  `fullKKT_to_restoredKKT`, `restoredKKT_to_fullKKT`,
  `restoredKKT_isMarketEfficient_and_hasCostRecovery`,
  `not_isFreePrimalFeasible_restoredCombineDispatch_of_ne`.
- **Erratum 2 & imperfect foresight**: `buggyDay2Obj`, `IsBuggyDay2Optimal`,
  `IsBuggyDay2DualFeasible`, `IsBuggyDay2KKT`, `erratum2_buggy_day2_wrong_price_sign`,
  `imperfect_foresight_infeasible_and_inefficient`.

## Source correspondence

Corresponds to `sections/04b_solving_it.tex`:
- `\label{sec:5}`, `\label{eq:missing_dualrel}`–`\label{eq:restored_rel_d2}`: modified Day 1 and
  Day 2 market clearings, weak duality, KKT sufficiency, and full-horizon ↔ restored KKT
  equivalence under perfect foresight.
- Subsection "Illustrative Example" & Subsection "Imperfect Foresight":
  `erratum2_buggy_day2_wrong_price_sign` and `imperfect_foresight_infeasible_and_inefficient`.

## Formalization Notes

- **Erratum 2 (`04b_solving_it.tex:29-33`)**: The source prose states that in the modified Day 2
  maximization problem one adds `+ e_H (\rho_H^* - \underline{\nu}_H^* + \overline{\nu}_H^*)` to
  the objective function, and then claims this yields the dual constraint
  `-\rho_{H+1} + \rho_H'' - \underline{\nu}_H'' + \overline{\nu}_H'' = 0`. In fact, adding `+
  e_H c_2` to the maximization objective yields
  `-\rho_{H+1} - c_2 = 0` (`\rho_{H+1} = -c_2`, opposite sign), whereas subtracting
  `- e_H (\rho_H'' - \underline{\nu}_H'' + \overline{\nu}_H'')` yields the intended constraint
  `-\rho_{H+1} + \rho_H'' - \underline{\nu}_H'' + \overline{\nu}_H'' = 0`. Both the corrected
  formulation (`restoredDay2Obj`) and the sign counterexample
  (`erratum2_buggy_day2_wrong_price_sign`) are formalized below.
-/

public section

namespace Papers.arxiv_2210_05305

/-! ### Submarket restrictions, projections, and horizon gluing -/

section SubmarketsAndGluing

/-- Maps a Day 2 period `k : Fin (T - H)` to the full-horizon period `H + k : Fin T`. -/
def restoredDay2Idx {H T : ℕ} (hHT : H ≤ T) (k : Fin (T - H)) : Fin T :=
  ⟨H + k.1, by omega⟩

lemma restoredDay2Idx_def {H T : ℕ} (hHT : H ≤ T) (k : Fin (T - H)) :
    restoredDay2Idx hHT k = ⟨H + k.1, by omega⟩ := by rfl

@[simp] lemma restoredDay2Idx_val {H T : ℕ} (hHT : H ≤ T) (k : Fin (T - H)) :
    ((restoredDay2Idx hHT k : Fin T) : ℕ) = H + k.1 := by rfl

/-- Submarket of `M : EnergyMarket G L T` restricted to the first `H` periods (`H ≤ T`). -/
def restoredDay1Market {G L : Type*} {T : ℕ} (M : EnergyMarket G L T) (H : ℕ) (hHT : H ≤ T) :
    EnergyMarket G L H where
  storageCap := M.storageCap
  initEnergy := M.initEnergy
  genCap g t := M.genCap g (Fin.castLE hHT t)
  loadCap l t := M.loadCap l (Fin.castLE hHT t)
  genCost g t := M.genCost g (Fin.castLE hHT t)
  loadUtil l t := M.loadUtil l (Fin.castLE hHT t)

@[simp] lemma restoredDay1Market_storageCap {G L : Type*} {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (hHT : H ≤ T) :
    (restoredDay1Market M H hHT).storageCap = M.storageCap := by rfl
@[simp] lemma restoredDay1Market_initEnergy {G L : Type*} {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (hHT : H ≤ T) :
    (restoredDay1Market M H hHT).initEnergy = M.initEnergy := by rfl

/-- Submarket of `M : EnergyMarket G L T` restricted to the remaining `T - H` periods,
parameterized by initial storage energy `init₂ : ℝ`. -/
def restoredDay2Market {G L : Type*} {T : ℕ} (M : EnergyMarket G L T) (H : ℕ)
    (init₂ : ℝ) : EnergyMarket G L (T - H) where
  storageCap := M.storageCap
  initEnergy := init₂
  genCap g k := M.genCap g ⟨H + k.1, by omega⟩
  loadCap l k := M.loadCap l ⟨H + k.1, by omega⟩
  genCost g k := M.genCost g ⟨H + k.1, by omega⟩
  loadUtil l k := M.loadUtil l ⟨H + k.1, by omega⟩

@[simp] lemma restoredDay2Market_storageCap {G L : Type*} {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (init₂ : ℝ) :
    (restoredDay2Market M H init₂).storageCap = M.storageCap := by rfl
@[simp] lemma restoredDay2Market_initEnergy {G L : Type*} {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (init₂ : ℝ) :
    (restoredDay2Market M H init₂).initEnergy = init₂ := by rfl
@[simp] lemma restoredDay2Market_genCap {G L : Type*} {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (init₂ : ℝ) (g : G) (k : Fin (T - H)) :
    (restoredDay2Market M H init₂).genCap g k = M.genCap g ⟨H + k.1, by omega⟩ := by rfl
@[simp] lemma restoredDay2Market_loadCap {G L : Type*} {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (init₂ : ℝ) (l : L) (k : Fin (T - H)) :
    (restoredDay2Market M H init₂).loadCap l k = M.loadCap l ⟨H + k.1, by omega⟩ := by rfl
@[simp] lemma restoredDay2Market_genCost {G L : Type*} {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (init₂ : ℝ) (g : G) (k : Fin (T - H)) :
    (restoredDay2Market M H init₂).genCost g k = M.genCost g ⟨H + k.1, by omega⟩ := by rfl
@[simp] lemma restoredDay2Market_loadUtil {G L : Type*} {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (init₂ : ℝ) (l : L) (k : Fin (T - H)) :
    (restoredDay2Market M H init₂).loadUtil l k = M.loadUtil l ⟨H + k.1, by omega⟩ := by rfl

/-- Projects a full-horizon dispatch onto the first `H` periods (`H ≤ T`). -/
def restoredProjDay1Dispatch {G L : Type*} {T : ℕ} (x : MarketDispatch G L T)
    (H : ℕ) (hHT : H ≤ T) : MarketDispatch G L H where
  prod g t := x.prod g (Fin.castLE hHT t)
  demand l t := x.demand l (Fin.castLE hHT t)
  charge t := x.charge (Fin.castLE hHT t)
  energy t := x.energy (Fin.castLE hHT t)

@[simp] lemma restoredProjDay1Dispatch_prod {G L : Type*} {T : ℕ} (x : MarketDispatch G L T)
    (H : ℕ) (hHT : H ≤ T) (g : G) (t : Fin H) :
    (restoredProjDay1Dispatch x H hHT).prod g t = x.prod g (Fin.castLE hHT t) := by rfl
@[simp] lemma restoredProjDay1Dispatch_demand {G L : Type*} {T : ℕ} (x : MarketDispatch G L T)
    (H : ℕ) (hHT : H ≤ T) (l : L) (t : Fin H) :
    (restoredProjDay1Dispatch x H hHT).demand l t = x.demand l (Fin.castLE hHT t) := by rfl
@[simp] lemma restoredProjDay1Dispatch_charge {G L : Type*} {T : ℕ} (x : MarketDispatch G L T)
    (H : ℕ) (hHT : H ≤ T) (t : Fin H) :
    (restoredProjDay1Dispatch x H hHT).charge t = x.charge (Fin.castLE hHT t) := by rfl
@[simp] lemma restoredProjDay1Dispatch_energy {G L : Type*} {T : ℕ} (x : MarketDispatch G L T)
    (H : ℕ) (hHT : H ≤ T) (t : Fin H) :
    (restoredProjDay1Dispatch x H hHT).energy t = x.energy (Fin.castLE hHT t) := by rfl

/-- Projects a full-horizon dispatch onto the remaining `T - H` periods. -/
def restoredProjDay2Dispatch {G L : Type*} {T : ℕ} (x : MarketDispatch G L T)
    (H : ℕ) : MarketDispatch G L (T - H) where
  prod g k := x.prod g ⟨H + k.1, by omega⟩
  demand l k := x.demand l ⟨H + k.1, by omega⟩
  charge k := x.charge ⟨H + k.1, by omega⟩
  energy k := x.energy ⟨H + k.1, by omega⟩

@[simp] lemma restoredProjDay2Dispatch_prod {G L : Type*} {T : ℕ} (x : MarketDispatch G L T)
    (H : ℕ) (g : G) (k : Fin (T - H)) :
    (restoredProjDay2Dispatch x H).prod g k = x.prod g ⟨H + k.1, by omega⟩ := by rfl
@[simp] lemma restoredProjDay2Dispatch_demand {G L : Type*} {T : ℕ} (x : MarketDispatch G L T)
    (H : ℕ) (l : L) (k : Fin (T - H)) :
    (restoredProjDay2Dispatch x H).demand l k = x.demand l ⟨H + k.1, by omega⟩ := by rfl
@[simp] lemma restoredProjDay2Dispatch_charge {G L : Type*} {T : ℕ} (x : MarketDispatch G L T)
    (H : ℕ) (k : Fin (T - H)) :
    (restoredProjDay2Dispatch x H).charge k = x.charge ⟨H + k.1, by omega⟩ := by rfl
@[simp] lemma restoredProjDay2Dispatch_energy {G L : Type*} {T : ℕ} (x : MarketDispatch G L T)
    (H : ℕ) (k : Fin (T - H)) :
    (restoredProjDay2Dispatch x H).energy k = x.energy ⟨H + k.1, by omega⟩ := by rfl

/-- Projects a full-horizon dispatch onto a modified Day 2 primal tuple `(e_{H-1}, x_2)`. -/
def restoredProjDay2Primal {G L : Type*} {T : ℕ} (x : MarketDispatch G L T)
    (H : ℕ) (hH : 0 < H) (hHT : H ≤ T) : RestoredDay2Primal G L (T - H) where
  initVar := x.energy ⟨H - 1, by omega⟩
  dispatch := restoredProjDay2Dispatch x H

@[simp] lemma restoredProjDay2Primal_initVar {G L : Type*} {T : ℕ} (x : MarketDispatch G L T)
    (H : ℕ) (hH : 0 < H) (hHT : H ≤ T) :
    (restoredProjDay2Primal x H hH hHT).initVar = x.energy ⟨H - 1, by omega⟩ := by rfl
@[simp] lemma restoredProjDay2Primal_dispatch {G L : Type*} {T : ℕ} (x : MarketDispatch G L T)
    (H : ℕ) (hH : 0 < H) (hHT : H ≤ T) :
    (restoredProjDay2Primal x H hH hHT).dispatch = restoredProjDay2Dispatch x H := by rfl

/-- Projects a full-horizon free dual onto the first `H` periods (`H ≤ T`). -/
def restoredProjDay1Dual {G L : Type*} {T : ℕ} (ζ : FreeMarketDual G L T)
    (H : ℕ) (hHT : H ≤ T) : FreeMarketDual G L H where
  price t := ζ.price (Fin.castLE hHT t)
  muLo g t := ζ.muLo g (Fin.castLE hHT t)
  muHi g t := ζ.muHi g (Fin.castLE hHT t)
  chiLo l t := ζ.chiLo l (Fin.castLE hHT t)
  chiHi l t := ζ.chiHi l (Fin.castLE hHT t)
  rho t := ζ.rho (Fin.castLE hHT t)
  nuLo t := ζ.nuLo (Fin.castLE hHT t)
  nuHi t := ζ.nuHi (Fin.castLE hHT t)

@[simp] lemma restoredProjDay1Dual_price {G L : Type*} {T : ℕ} (ζ : FreeMarketDual G L T)
    (H : ℕ) (hHT : H ≤ T) (t : Fin H) :
    (restoredProjDay1Dual ζ H hHT).price t = ζ.price (Fin.castLE hHT t) := by rfl
@[simp] lemma restoredProjDay1Dual_rho {G L : Type*} {T : ℕ} (ζ : FreeMarketDual G L T)
    (H : ℕ) (hHT : H ≤ T) (t : Fin H) :
    (restoredProjDay1Dual ζ H hHT).rho t = ζ.rho (Fin.castLE hHT t) := by rfl
@[simp] lemma restoredProjDay1Dual_nuLo {G L : Type*} {T : ℕ} (ζ : FreeMarketDual G L T)
    (H : ℕ) (hHT : H ≤ T) (t : Fin H) :
    (restoredProjDay1Dual ζ H hHT).nuLo t = ζ.nuLo (Fin.castLE hHT t) := by rfl
@[simp] lemma restoredProjDay1Dual_nuHi {G L : Type*} {T : ℕ} (ζ : FreeMarketDual G L T)
    (H : ℕ) (hHT : H ≤ T) (t : Fin H) :
    (restoredProjDay1Dual ζ H hHT).nuHi t = ζ.nuHi (Fin.castLE hHT t) := by rfl

/-- Projects a full-horizon free dual onto the remaining `T - H` periods. -/
def restoredProjDay2Dual {G L : Type*} {T : ℕ} (ζ : FreeMarketDual G L T)
    (H : ℕ) : FreeMarketDual G L (T - H) where
  price k := ζ.price ⟨H + k.1, by omega⟩
  muLo g k := ζ.muLo g ⟨H + k.1, by omega⟩
  muHi g k := ζ.muHi g ⟨H + k.1, by omega⟩
  chiLo l k := ζ.chiLo l ⟨H + k.1, by omega⟩
  chiHi l k := ζ.chiHi l ⟨H + k.1, by omega⟩
  rho k := ζ.rho ⟨H + k.1, by omega⟩
  nuLo k := ζ.nuLo ⟨H + k.1, by omega⟩
  nuHi k := ζ.nuHi ⟨H + k.1, by omega⟩

@[simp] lemma restoredProjDay2Dual_price {G L : Type*} {T : ℕ} (ζ : FreeMarketDual G L T)
    (H : ℕ) (k : Fin (T - H)) :
    (restoredProjDay2Dual ζ H).price k = ζ.price ⟨H + k.1, by omega⟩ := by rfl
@[simp] lemma restoredProjDay2Dual_rho {G L : Type*} {T : ℕ} (ζ : FreeMarketDual G L T)
    (H : ℕ) (k : Fin (T - H)) :
    (restoredProjDay2Dual ζ H).rho k = ζ.rho ⟨H + k.1, by omega⟩ := by rfl
@[simp] lemma restoredProjDay2Dual_nuLo {G L : Type*} {T : ℕ} (ζ : FreeMarketDual G L T)
    (H : ℕ) (k : Fin (T - H)) :
    (restoredProjDay2Dual ζ H).nuLo k = ζ.nuLo ⟨H + k.1, by omega⟩ := by rfl
@[simp] lemma restoredProjDay2Dual_nuHi {G L : Type*} {T : ℕ} (ζ : FreeMarketDual G L T)
    (H : ℕ) (k : Fin (T - H)) :
    (restoredProjDay2Dual ζ H).nuHi k = ζ.nuHi ⟨H + k.1, by omega⟩ := by rfl

/-- Concatenates a Day 1 dispatch (`Fin H`) and a Day 2 dispatch (`Fin (T - H)`) into `Fin T`. -/
def restoredCombineDispatch {G L : Type*} {H T : ℕ}
    (x₁ : MarketDispatch G L H) (x₂ : MarketDispatch G L (T - H)) :
    MarketDispatch G L T where
  prod g t := if h : (t : ℕ) < H then x₁.prod g ⟨t.1, h⟩ else x₂.prod g ⟨t.1 - H, by omega⟩
  demand l t := if h : (t : ℕ) < H then x₁.demand l ⟨t.1, h⟩ else x₂.demand l ⟨t.1 - H, by omega⟩
  charge t := if h : (t : ℕ) < H then x₁.charge ⟨t.1, h⟩ else x₂.charge ⟨t.1 - H, by omega⟩
  energy t := if h : (t : ℕ) < H then x₁.energy ⟨t.1, h⟩ else x₂.energy ⟨t.1 - H, by omega⟩

lemma restoredCombineDispatch_def {G L : Type*} {H T : ℕ}
    (x₁ : MarketDispatch G L H) (x₂ : MarketDispatch G L (T - H)) :
    restoredCombineDispatch x₁ x₂ =
      ⟨fun g t ↦ if h : (t : ℕ) < H then x₁.prod g ⟨t.1, h⟩ else x₂.prod g ⟨t.1 - H, by omega⟩,
        fun l t ↦
          if h : (t : ℕ) < H then x₁.demand l ⟨t.1, h⟩ else x₂.demand l ⟨t.1 - H, by omega⟩,
        fun t ↦ if h : (t : ℕ) < H then x₁.charge ⟨t.1, h⟩ else x₂.charge ⟨t.1 - H, by omega⟩,
        fun t ↦
          if h : (t : ℕ) < H then x₁.energy ⟨t.1, h⟩ else x₂.energy ⟨t.1 - H, by omega⟩⟩ := by
  rfl

@[simp] lemma restoredCombineDispatch_prod_of_lt {G L : Type*} {H T : ℕ}
    (x₁ : MarketDispatch G L H) (x₂ : MarketDispatch G L (T - H)) (g : G)
    {t : Fin T} (ht : (t : ℕ) < H) :
    (restoredCombineDispatch x₁ x₂).prod g t = x₁.prod g ⟨t.1, ht⟩ := by
  simp only [restoredCombineDispatch_def, ht, ↓reduceDIte]

@[simp] lemma restoredCombineDispatch_prod_of_ge {G L : Type*} {H T : ℕ}
    (x₁ : MarketDispatch G L H) (x₂ : MarketDispatch G L (T - H)) (g : G)
    {t : Fin T} (ht : H ≤ (t : ℕ)) :
    (restoredCombineDispatch x₁ x₂).prod g t = x₂.prod g ⟨t.1 - H, by omega⟩ := by
  simp only [restoredCombineDispatch_def, not_lt_of_ge ht, ↓reduceDIte]

@[simp] lemma restoredCombineDispatch_demand_of_lt {G L : Type*} {H T : ℕ}
    (x₁ : MarketDispatch G L H) (x₂ : MarketDispatch G L (T - H)) (l : L)
    {t : Fin T} (ht : (t : ℕ) < H) :
    (restoredCombineDispatch x₁ x₂).demand l t = x₁.demand l ⟨t.1, ht⟩ := by
  simp only [restoredCombineDispatch_def, ht, ↓reduceDIte]

@[simp] lemma restoredCombineDispatch_demand_of_ge {G L : Type*} {H T : ℕ}
    (x₁ : MarketDispatch G L H) (x₂ : MarketDispatch G L (T - H)) (l : L)
    {t : Fin T} (ht : H ≤ (t : ℕ)) :
    (restoredCombineDispatch x₁ x₂).demand l t = x₂.demand l ⟨t.1 - H, by omega⟩ := by
  simp only [restoredCombineDispatch_def, not_lt_of_ge ht, ↓reduceDIte]

@[simp] lemma restoredCombineDispatch_charge_of_lt {G L : Type*} {H T : ℕ}
    (x₁ : MarketDispatch G L H) (x₂ : MarketDispatch G L (T - H))
    {t : Fin T} (ht : (t : ℕ) < H) :
    (restoredCombineDispatch x₁ x₂).charge t = x₁.charge ⟨t.1, ht⟩ := by
  simp only [restoredCombineDispatch_def, ht, ↓reduceDIte]

@[simp] lemma restoredCombineDispatch_charge_of_ge {G L : Type*} {H T : ℕ}
    (x₁ : MarketDispatch G L H) (x₂ : MarketDispatch G L (T - H))
    {t : Fin T} (ht : H ≤ (t : ℕ)) :
    (restoredCombineDispatch x₁ x₂).charge t = x₂.charge ⟨t.1 - H, by omega⟩ := by
  simp only [restoredCombineDispatch_def, not_lt_of_ge ht, ↓reduceDIte]

@[simp] lemma restoredCombineDispatch_energy_of_lt {G L : Type*} {H T : ℕ}
    (x₁ : MarketDispatch G L H) (x₂ : MarketDispatch G L (T - H))
    {t : Fin T} (ht : (t : ℕ) < H) :
    (restoredCombineDispatch x₁ x₂).energy t = x₁.energy ⟨t.1, ht⟩ := by
  simp only [restoredCombineDispatch_def, ht, ↓reduceDIte]

@[simp] lemma restoredCombineDispatch_energy_of_ge {G L : Type*} {H T : ℕ}
    (x₁ : MarketDispatch G L H) (x₂ : MarketDispatch G L (T - H))
    {t : Fin T} (ht : H ≤ (t : ℕ)) :
    (restoredCombineDispatch x₁ x₂).energy t = x₂.energy ⟨t.1 - H, by omega⟩ := by
  simp only [restoredCombineDispatch_def, not_lt_of_ge ht, ↓reduceDIte]

/-- Concatenates a Day 1 price profile (`Fin H`) and a Day 2 price profile (`Fin (T - H)`). -/
def restoredPrice {H T : ℕ} (p₁ : Fin H → ℝ) (p₂ : Fin (T - H) → ℝ) (t : Fin T) : ℝ :=
  if h : (t : ℕ) < H then p₁ ⟨t.1, h⟩ else p₂ ⟨t.1 - H, by omega⟩

lemma restoredPrice_def {H T : ℕ} (p₁ : Fin H → ℝ) (p₂ : Fin (T - H) → ℝ) (t : Fin T) :
    restoredPrice p₁ p₂ t =
      if h : (t : ℕ) < H then p₁ ⟨t.1, h⟩ else p₂ ⟨t.1 - H, by omega⟩ := by rfl

@[simp] lemma restoredPrice_of_lt {H T : ℕ} (p₁ : Fin H → ℝ) (p₂ : Fin (T - H) → ℝ)
    {t : Fin T} (ht : (t : ℕ) < H) :
    restoredPrice p₁ p₂ t = p₁ ⟨t.1, ht⟩ := by
  simp only [restoredPrice_def, ht, ↓reduceDIte]

@[simp] lemma restoredPrice_of_ge {H T : ℕ} (p₁ : Fin H → ℝ) (p₂ : Fin (T - H) → ℝ)
    {t : Fin T} (ht : H ≤ (t : ℕ)) :
    restoredPrice p₁ p₂ t = p₂ ⟨t.1 - H, by omega⟩ := by
  simp only [restoredPrice_def, not_lt_of_ge ht, ↓reduceDIte]

/-- Concatenates a Day 1 free dual (`Fin H`) and a Day 2 free dual (`Fin (T - H)`) into `Fin T`. -/
def restoredCombineDual {G L : Type*} {H T : ℕ}
    (ζ₁ : FreeMarketDual G L H) (ζ₂ : FreeMarketDual G L (T - H)) :
    FreeMarketDual G L T where
  price t := if h : (t : ℕ) < H then ζ₁.price ⟨t.1, h⟩ else ζ₂.price ⟨t.1 - H, by omega⟩
  muLo g t := if h : (t : ℕ) < H then ζ₁.muLo g ⟨t.1, h⟩ else ζ₂.muLo g ⟨t.1 - H, by omega⟩
  muHi g t := if h : (t : ℕ) < H then ζ₁.muHi g ⟨t.1, h⟩ else ζ₂.muHi g ⟨t.1 - H, by omega⟩
  chiLo l t := if h : (t : ℕ) < H then ζ₁.chiLo l ⟨t.1, h⟩ else ζ₂.chiLo l ⟨t.1 - H, by omega⟩
  chiHi l t := if h : (t : ℕ) < H then ζ₁.chiHi l ⟨t.1, h⟩ else ζ₂.chiHi l ⟨t.1 - H, by omega⟩
  rho t := if h : (t : ℕ) < H then ζ₁.rho ⟨t.1, h⟩ else ζ₂.rho ⟨t.1 - H, by omega⟩
  nuLo t := if h : (t : ℕ) < H then ζ₁.nuLo ⟨t.1, h⟩ else ζ₂.nuLo ⟨t.1 - H, by omega⟩
  nuHi t := if h : (t : ℕ) < H then ζ₁.nuHi ⟨t.1, h⟩ else ζ₂.nuHi ⟨t.1 - H, by omega⟩

@[simp] lemma restoredCombineDual_price {G L : Type*} {H T : ℕ}
    (ζ₁ : FreeMarketDual G L H) (ζ₂ : FreeMarketDual G L (T - H)) :
    (restoredCombineDual ζ₁ ζ₂).price = restoredPrice ζ₁.price ζ₂.price := by rfl

end SubmarketsAndGluing

/-! ### Modified Day 1 market clearing -/

section ModifiedDay1

/-- Modified Day 1 objective function, adding the terminal storage valuation
`e_H \cdot \rho_{H+1}^*` to social welfare over the first `H` periods. -/
def restoredDay1Obj {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    (M₁ : EnergyMarket G L H) (rhoNext : ℝ) (x₁ : MarketDispatch G L H) : ℝ :=
  socialWelfare M₁ x₁ +
    (if h : 0 < H then x₁.energy ⟨H - 1, Nat.sub_lt h Nat.one_pos⟩ * rhoNext else 0)

lemma restoredDay1Obj_def {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    (M₁ : EnergyMarket G L H) (rhoNext : ℝ) (x₁ : MarketDispatch G L H) :
    restoredDay1Obj M₁ rhoNext x₁ = socialWelfare M₁ x₁ +
      (if h : 0 < H then x₁.energy ⟨H - 1, Nat.sub_lt h Nat.one_pos⟩ * rhoNext else 0) := by
  rfl

@[simp] lemma restoredDay1Obj_of_pos {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    (hH : 0 < H) (M₁ : EnergyMarket G L H) (rhoNext : ℝ) (x₁ : MarketDispatch G L H) :
    restoredDay1Obj M₁ rhoNext x₁ =
      socialWelfare M₁ x₁ + x₁.energy ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ * rhoNext := by
  simp only [restoredDay1Obj_def, hH, ↓reduceDIte]

@[simp] lemma restoredDay1Obj_zero {G L : Type*} [Fintype G] [Fintype L]
    (M₁ : EnergyMarket G L 0) (rhoNext : ℝ) (x₁ : MarketDispatch G L 0) :
    restoredDay1Obj M₁ rhoNext x₁ = 0 := by
  rw [restoredDay1Obj_def]; simp

/-- Primal optimality of `x₁` for the modified Day 1 market-clearing problem with terminal
storage valuation `rhoNext`. -/
def IsRestoredDay1Optimal {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    (M₁ : EnergyMarket G L H) (rhoNext : ℝ) (x₁ : MarketDispatch G L H) : Prop :=
  IsFreePrimalFeasible M₁ x₁ ∧
    ∀ x', IsFreePrimalFeasible M₁ x' →
      restoredDay1Obj M₁ rhoNext x' ≤ restoredDay1Obj M₁ rhoNext x₁

lemma isRestoredDay1Optimal_def {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    (M₁ : EnergyMarket G L H) (rhoNext : ℝ) (x₁ : MarketDispatch G L H) :
    IsRestoredDay1Optimal M₁ rhoNext x₁ = (IsFreePrimalFeasible M₁ x₁ ∧
      ∀ x', IsFreePrimalFeasible M₁ x' →
        restoredDay1Obj M₁ rhoNext x' ≤ restoredDay1Obj M₁ rhoNext x₁) := by rfl

@[simp, grind =] lemma isRestoredDay1Optimal_iff {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    {M₁ : EnergyMarket G L H} {rhoNext : ℝ} {x₁ : MarketDispatch G L H} :
    IsRestoredDay1Optimal M₁ rhoNext x₁ ↔ IsFreePrimalFeasible M₁ x₁ ∧
      ∀ x', IsFreePrimalFeasible M₁ x' →
        restoredDay1Obj M₁ rhoNext x' ≤ restoredDay1Obj M₁ rhoNext x₁ := by
  rw [isRestoredDay1Optimal_def]

/-- Dual feasibility for the modified Day 1 market-clearing problem,
replacing the terminal storage dual condition at `t = H` with
`-\underline{\nu}_H + \overline{\nu}_H + \rho_H - \rho_{H+1}^* = 0`. -/
def IsRestoredDay1DualFeasible {G L : Type*} {H : ℕ}
    (M₁ : EnergyMarket G L H) (rhoNext : ℝ) (ζ₁ : FreeMarketDual G L H) : Prop :=
  (∀ g t, M₁.genCost g t - ζ₁.muLo g t + ζ₁.muHi g t - ζ₁.price t = 0) ∧
    (∀ l t, -M₁.loadUtil l t - ζ₁.chiLo l t + ζ₁.chiHi l t + ζ₁.price t = 0) ∧
    (∀ t, -ζ₁.rho t + ζ₁.price t = 0) ∧
    (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 →
      -ζ₁.nuLo t + ζ₁.nuHi t + ζ₁.rho t - ζ₁.rho t' = 0) ∧
    (∀ t : Fin H, (t : ℕ) + 1 = H → -ζ₁.nuLo t + ζ₁.nuHi t + ζ₁.rho t - rhoNext = 0) ∧
    (∀ g t, 0 ≤ ζ₁.muLo g t ∧ 0 ≤ ζ₁.muHi g t) ∧
    (∀ l t, 0 ≤ ζ₁.chiLo l t ∧ 0 ≤ ζ₁.chiHi l t) ∧
    (∀ t, 0 ≤ ζ₁.nuLo t ∧ 0 ≤ ζ₁.nuHi t)

lemma isRestoredDay1DualFeasible_def {G L : Type*} {H : ℕ}
    (M₁ : EnergyMarket G L H) (rhoNext : ℝ) (ζ₁ : FreeMarketDual G L H) :
    IsRestoredDay1DualFeasible M₁ rhoNext ζ₁ =
      ((∀ g t, M₁.genCost g t - ζ₁.muLo g t + ζ₁.muHi g t - ζ₁.price t = 0) ∧
        (∀ l t, -M₁.loadUtil l t - ζ₁.chiLo l t + ζ₁.chiHi l t + ζ₁.price t = 0) ∧
        (∀ t, -ζ₁.rho t + ζ₁.price t = 0) ∧
        (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 →
          -ζ₁.nuLo t + ζ₁.nuHi t + ζ₁.rho t - ζ₁.rho t' = 0) ∧
        (∀ t : Fin H, (t : ℕ) + 1 = H → -ζ₁.nuLo t + ζ₁.nuHi t + ζ₁.rho t - rhoNext = 0) ∧
        (∀ g t, 0 ≤ ζ₁.muLo g t ∧ 0 ≤ ζ₁.muHi g t) ∧
        (∀ l t, 0 ≤ ζ₁.chiLo l t ∧ 0 ≤ ζ₁.chiHi l t) ∧
        (∀ t, 0 ≤ ζ₁.nuLo t ∧ 0 ≤ ζ₁.nuHi t)) := by rfl

@[simp, grind =] lemma isRestoredDay1DualFeasible_iff {G L : Type*} {H : ℕ}
    {M₁ : EnergyMarket G L H} {rhoNext : ℝ} {ζ₁ : FreeMarketDual G L H} :
    IsRestoredDay1DualFeasible M₁ rhoNext ζ₁ ↔
      (∀ g t, M₁.genCost g t - ζ₁.muLo g t + ζ₁.muHi g t - ζ₁.price t = 0) ∧
        (∀ l t, -M₁.loadUtil l t - ζ₁.chiLo l t + ζ₁.chiHi l t + ζ₁.price t = 0) ∧
        (∀ t, -ζ₁.rho t + ζ₁.price t = 0) ∧
        (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 →
          -ζ₁.nuLo t + ζ₁.nuHi t + ζ₁.rho t - ζ₁.rho t' = 0) ∧
        (∀ t : Fin H, (t : ℕ) + 1 = H → -ζ₁.nuLo t + ζ₁.nuHi t + ζ₁.rho t - rhoNext = 0) ∧
        (∀ g t, 0 ≤ ζ₁.muLo g t ∧ 0 ≤ ζ₁.muHi g t) ∧
        (∀ l t, 0 ≤ ζ₁.chiLo l t ∧ 0 ≤ ζ₁.chiHi l t) ∧
        (∀ t, 0 ≤ ζ₁.nuLo t ∧ 0 ≤ ζ₁.nuHi t) := by
  rw [isRestoredDay1DualFeasible_def]

/-- Karush–Kuhn–Tucker optimality conditions for the modified Day 1 market clearing. -/
def IsRestoredDay1KKT {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    (M₁ : EnergyMarket G L H) (rhoNext : ℝ) (x₁ : MarketDispatch G L H)
    (ζ₁ : FreeMarketDual G L H) : Prop :=
  IsFreePrimalFeasible M₁ x₁ ∧ IsRestoredDay1DualFeasible M₁ rhoNext ζ₁ ∧ IsFreeCompSlack M₁ x₁ ζ₁

lemma isRestoredDay1KKT_def {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    (M₁ : EnergyMarket G L H) (rhoNext : ℝ) (x₁ : MarketDispatch G L H)
    (ζ₁ : FreeMarketDual G L H) :
    IsRestoredDay1KKT M₁ rhoNext x₁ ζ₁ =
      (IsFreePrimalFeasible M₁ x₁ ∧ IsRestoredDay1DualFeasible M₁ rhoNext ζ₁ ∧
        IsFreeCompSlack M₁ x₁ ζ₁) := by rfl

@[simp, grind =] lemma isRestoredDay1KKT_iff {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    {M₁ : EnergyMarket G L H} {rhoNext : ℝ} {x₁ : MarketDispatch G L H}
    {ζ₁ : FreeMarketDual G L H} :
    IsRestoredDay1KKT M₁ rhoNext x₁ ζ₁ ↔
      IsFreePrimalFeasible M₁ x₁ ∧ IsRestoredDay1DualFeasible M₁ rhoNext ζ₁ ∧
        IsFreeCompSlack M₁ x₁ ζ₁ := by
  rw [isRestoredDay1KKT_def]

private def attachXi {G L : Type*} {H : ℕ} (ζ₁ : FreeMarketDual G L H) (xiVal : ℝ) :
    ConstrainedMarketDual G L H :=
  ⟨ζ₁.price, ζ₁.muLo, ζ₁.muHi, ζ₁.chiLo, ζ₁.chiHi, ζ₁.rho, ζ₁.nuLo, ζ₁.nuHi, xiVal⟩

private lemma attachXi_toFreeDual {G L : Type*} {H : ℕ}
    (ζ₁ : FreeMarketDual G L H) (xiVal : ℝ) :
    (attachXi ζ₁ xiVal).toFreeDual = ζ₁ := by
  rw [ConstrainedMarketDual.toFreeDual_def]; rfl

private lemma isConstrainedDualFeasible_attachXi {G L : Type*} {H : ℕ}
    {M₁ : EnergyMarket G L H} {rhoNext : ℝ} {ζ₁ : FreeMarketDual G L H}
    (hζ₁ : IsRestoredDay1DualFeasible M₁ rhoNext ζ₁) :
    IsConstrainedDualFeasible M₁ (attachXi ζ₁ rhoNext) := by
  rw [isRestoredDay1DualFeasible_iff] at hζ₁
  rw [isConstrainedDualFeasible_iff]
  exact hζ₁

/-- Weak duality for the modified Day 1 market-clearing problem. -/
theorem restoredDay1_weak_duality {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    {M₁ : EnergyMarket G L H} {rhoNext : ℝ} {x₁ : MarketDispatch G L H}
    {ζ₁ : FreeMarketDual G L H}
    (hx₁ : IsFreePrimalFeasible M₁ x₁) (hζ₁ : IsRestoredDay1DualFeasible M₁ rhoNext ζ₁) :
    restoredDay1Obj M₁ rhoNext x₁ ≤ freeDualObj M₁ ζ₁ := by
  cases H with
  | zero => simp [restoredDay1Obj_zero, freeDualObj_zero]
  | succ n =>
    have hH : 0 < n + 1 := Nat.succ_pos n
    let eLast := x₁.energy ⟨n + 1 - 1, Nat.sub_lt hH Nat.one_pos⟩
    have hcp : IsConstrainedPrimalFeasible M₁ eLast x₁ :=
      isConstrainedPrimalFeasible_iff_free_and_end.mpr ⟨hx₁, fun t ht ↦ by
        have hteq : t = ⟨n + 1 - 1, Nat.sub_lt hH Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        rw [hteq]⟩
    have hweak := constrained_weak_duality hH hcp (isConstrainedDualFeasible_attachXi hζ₁)
    rw [constrainedDualObj_def, attachXi_toFreeDual] at hweak
    dsimp only [attachXi] at hweak
    rw [restoredDay1Obj_of_pos hH]
    linarith

/-- Zero duality gap for any modified Day 1 KKT pair `(x₁, ζ₁)`. -/
theorem IsRestoredDay1KKT.restoredDay1Obj_eq_freeDualObj {G L : Type*} [Fintype G] [Fintype L]
    {H : ℕ} {M₁ : EnergyMarket G L H} {rhoNext : ℝ} {x₁ : MarketDispatch G L H}
    {ζ₁ : FreeMarketDual G L H} (hkkt : IsRestoredDay1KKT M₁ rhoNext x₁ ζ₁) :
    restoredDay1Obj M₁ rhoNext x₁ = freeDualObj M₁ ζ₁ := by
  obtain ⟨hx₁, hζ₁, hcs₁⟩ := isRestoredDay1KKT_iff.mp hkkt
  cases H with
  | zero => simp [restoredDay1Obj_zero, freeDualObj_zero]
  | succ n =>
    have hH : 0 < n + 1 := Nat.succ_pos n
    let eLast := x₁.energy ⟨n + 1 - 1, Nat.sub_lt hH Nat.one_pos⟩
    have hcp : IsConstrainedPrimalFeasible M₁ eLast x₁ :=
      isConstrainedPrimalFeasible_iff_free_and_end.mpr ⟨hx₁, fun t ht ↦ by
        have hteq : t = ⟨n + 1 - 1, Nat.sub_lt hH Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        rw [hteq]⟩
    have hckkt : IsConstrainedKKT M₁ eLast x₁ (attachXi ζ₁ rhoNext) :=
      isConstrainedKKT_iff.mpr ⟨hcp, isConstrainedDualFeasible_attachXi hζ₁,
        isConstrainedCompSlack_iff.mpr (by rw [attachXi_toFreeDual]; exact hcs₁)⟩
    have hgap := hckkt.socialWelfare_eq_constrainedDualObj hH
    rw [constrainedDualObj_def, attachXi_toFreeDual] at hgap
    dsimp only [attachXi] at hgap
    rw [restoredDay1Obj_of_pos hH]
    linarith

/-- **KKT sufficiency for modified Day 1 optimality**: any KKT pair `(x₁, ζ₁)` for the modified
Day 1 market clearing is primal optimal for `restoredDay1Obj`. -/
theorem IsRestoredDay1KKT.to_isRestoredDay1Optimal {G L : Type*} [Fintype G] [Fintype L]
    {H : ℕ} {M₁ : EnergyMarket G L H} {rhoNext : ℝ} {x₁ : MarketDispatch G L H}
    {ζ₁ : FreeMarketDual G L H} (hkkt : IsRestoredDay1KKT M₁ rhoNext x₁ ζ₁) :
    IsRestoredDay1Optimal M₁ rhoNext x₁ :=
  isRestoredDay1Optimal_iff.mpr ⟨(isRestoredDay1KKT_iff.mp hkkt).1, fun _ hx' ↦
    (restoredDay1_weak_duality hx' (isRestoredDay1KKT_iff.mp hkkt).2.1).trans_eq
      hkkt.restoredDay1Obj_eq_freeDualObj.symm⟩

end ModifiedDay1

/-! ### Modified Day 2 market clearing with corrected sign -/

section ModifiedDay2

/-- Primal feasibility for the modified Day 2 market-clearing problem, where `r₂.initVar`
is the initial storage energy entering Day 2 constrained to `[0, M.storageCap]`. -/
def IsRestoredDay2PrimalFeasible {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (r₂ : RestoredDay2Primal G L (T - H)) : Prop :=
  0 ≤ r₂.initVar ∧ r₂.initVar ≤ M.storageCap ∧
    IsFreePrimalFeasible (restoredDay2Market M H r₂.initVar) r₂.dispatch

lemma isRestoredDay2PrimalFeasible_def {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (r₂ : RestoredDay2Primal G L (T - H)) :
    IsRestoredDay2PrimalFeasible M H r₂ =
      (0 ≤ r₂.initVar ∧ r₂.initVar ≤ M.storageCap ∧
        IsFreePrimalFeasible (restoredDay2Market M H r₂.initVar) r₂.dispatch) := by rfl

@[simp, grind =] lemma isRestoredDay2PrimalFeasible_iff {G L : Type*} [Fintype G] [Fintype L]
    {T : ℕ} {M : EnergyMarket G L T} {H : ℕ} {r₂ : RestoredDay2Primal G L (T - H)} :
    IsRestoredDay2PrimalFeasible M H r₂ ↔
      0 ≤ r₂.initVar ∧ r₂.initVar ≤ M.storageCap ∧
        IsFreePrimalFeasible (restoredDay2Market M H r₂.initVar) r₂.dispatch := by
  rw [isRestoredDay2PrimalFeasible_def]

/-- Modified Day 2 objective function (`\label{sec:5}` with corrected sign), maximizing
Day 2 social welfare minus `r₂.initVar * c₂` where
`c₂ = \rho_H'' - \underline{\nu}_H'' + \overline{\nu}_H''`. -/
def restoredDay2Obj {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (r₂ : RestoredDay2Primal G L (T - H)) : ℝ :=
  socialWelfare (restoredDay2Market M H r₂.initVar) r₂.dispatch - r₂.initVar * c₂

lemma restoredDay2Obj_def {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (r₂ : RestoredDay2Primal G L (T - H)) :
    restoredDay2Obj M H c₂ r₂ =
      socialWelfare (restoredDay2Market M H r₂.initVar) r₂.dispatch - r₂.initVar * c₂ := by rfl

@[simp] lemma restoredDay2Obj_apply {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (r₂ : RestoredDay2Primal G L (T - H)) :
    restoredDay2Obj M H c₂ r₂ =
      socialWelfare (restoredDay2Market M H r₂.initVar) r₂.dispatch - r₂.initVar * c₂ := by rfl

/-- Primal optimality of `r₂` for the modified Day 2 market-clearing problem with initial
storage shadow price `c₂`. -/
def IsRestoredDay2Optimal {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (r₂ : RestoredDay2Primal G L (T - H)) : Prop :=
  IsRestoredDay2PrimalFeasible M H r₂ ∧
    ∀ r', IsRestoredDay2PrimalFeasible M H r' →
      restoredDay2Obj M H c₂ r' ≤ restoredDay2Obj M H c₂ r₂

lemma isRestoredDay2Optimal_def {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (r₂ : RestoredDay2Primal G L (T - H)) :
    IsRestoredDay2Optimal M H c₂ r₂ = (IsRestoredDay2PrimalFeasible M H r₂ ∧
      ∀ r', IsRestoredDay2PrimalFeasible M H r' →
        restoredDay2Obj M H c₂ r' ≤ restoredDay2Obj M H c₂ r₂) := by rfl

@[simp, grind =] lemma isRestoredDay2Optimal_iff {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    {M : EnergyMarket G L T} {H : ℕ} {c₂ : ℝ} {r₂ : RestoredDay2Primal G L (T - H)} :
    IsRestoredDay2Optimal M H c₂ r₂ ↔ IsRestoredDay2PrimalFeasible M H r₂ ∧
      ∀ r', IsRestoredDay2PrimalFeasible M H r' →
        restoredDay2Obj M H c₂ r' ≤ restoredDay2Obj M H c₂ r₂ := by
  rw [isRestoredDay2Optimal_def]

/-- Dual feasibility for the modified Day 2 market clearing,
enforcing `-\rho_{H+1} + c_2 = 0` where
`c_2 = \rho_H'' - \underline{\nu}_H'' + \overline{\nu}_H''`. -/
def IsRestoredDay2DualFeasible {G L : Type*} {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (ζ₂ : FreeMarketDual G L (T - H)) : Prop :=
  IsFreeDualFeasible (restoredDay2Market M H 0) ζ₂ ∧
    ∀ hK : 0 < T - H, -ζ₂.rho ⟨0, hK⟩ + c₂ = 0

lemma isRestoredDay2DualFeasible_def {G L : Type*} {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (ζ₂ : FreeMarketDual G L (T - H)) :
    IsRestoredDay2DualFeasible M H c₂ ζ₂ =
      (IsFreeDualFeasible (restoredDay2Market M H 0) ζ₂ ∧
        ∀ hK : 0 < T - H, -ζ₂.rho ⟨0, hK⟩ + c₂ = 0) := by rfl

@[simp, grind =] lemma isRestoredDay2DualFeasible_iff {G L : Type*} {T : ℕ}
    {M : EnergyMarket G L T} {H : ℕ} {c₂ : ℝ} {ζ₂ : FreeMarketDual G L (T - H)} :
    IsRestoredDay2DualFeasible M H c₂ ζ₂ ↔
      IsFreeDualFeasible (restoredDay2Market M H 0) ζ₂ ∧
        ∀ hK : 0 < T - H, -ζ₂.rho ⟨0, hK⟩ + c₂ = 0 := by
  rw [isRestoredDay2DualFeasible_def]

/-- Karush–Kuhn–Tucker optimality conditions for the modified Day 2 market clearing. -/
def IsRestoredDay2KKT {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (r₂ : RestoredDay2Primal G L (T - H))
    (ζ₂ : FreeMarketDual G L (T - H)) : Prop :=
  IsRestoredDay2PrimalFeasible M H r₂ ∧ IsRestoredDay2DualFeasible M H c₂ ζ₂ ∧
    IsFreeCompSlack (restoredDay2Market M H r₂.initVar) r₂.dispatch ζ₂

lemma isRestoredDay2KKT_def {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (r₂ : RestoredDay2Primal G L (T - H))
    (ζ₂ : FreeMarketDual G L (T - H)) :
    IsRestoredDay2KKT M H c₂ r₂ ζ₂ =
      (IsRestoredDay2PrimalFeasible M H r₂ ∧ IsRestoredDay2DualFeasible M H c₂ ζ₂ ∧
        IsFreeCompSlack (restoredDay2Market M H r₂.initVar) r₂.dispatch ζ₂) := by rfl

@[simp, grind =] lemma isRestoredDay2KKT_iff {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    {M : EnergyMarket G L T} {H : ℕ} {c₂ : ℝ} {r₂ : RestoredDay2Primal G L (T - H)}
    {ζ₂ : FreeMarketDual G L (T - H)} :
    IsRestoredDay2KKT M H c₂ r₂ ζ₂ ↔
      IsRestoredDay2PrimalFeasible M H r₂ ∧ IsRestoredDay2DualFeasible M H c₂ ζ₂ ∧
        IsFreeCompSlack (restoredDay2Market M H r₂.initVar) r₂.dispatch ζ₂ := by
  rw [isRestoredDay2KKT_def]

private lemma isFreeDualFeasible_restoredDay2Market_iff {G L : Type*} {T : ℕ}
    {M : EnergyMarket G L T} {H : ℕ} {init₂ : ℝ} {ζ₂ : FreeMarketDual G L (T - H)} :
    IsFreeDualFeasible (restoredDay2Market M H init₂) ζ₂ ↔
      IsFreeDualFeasible (restoredDay2Market M H 0) ζ₂ := by
  simp only [isFreeDualFeasible_iff, restoredDay2Market_genCost, restoredDay2Market_loadUtil]

private lemma freeDualObj_restoredDay2Market_eq {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (init₂ : ℝ) (ζ₂ : FreeMarketDual G L (T - H)) :
    freeDualObj (restoredDay2Market M H init₂) ζ₂ =
      freeDualObj (restoredDay2Market M H 0) ζ₂ + initTerm init₂ ζ₂.rho := by
  simp only [freeDualObj_def, restoredDay2Market_genCap, restoredDay2Market_loadCap,
    restoredDay2Market_storageCap, restoredDay2Market_initEnergy, initTerm_def, zero_mul,
    ite_self, Finset.sum_const_zero, add_zero]

/-- Weak duality for the modified Day 2 market-clearing problem (`H < T`). -/
theorem restoredDay2_weak_duality {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    {M : EnergyMarket G L T} {H : ℕ} {c₂ : ℝ} {r₂ : RestoredDay2Primal G L (T - H)}
    {ζ₂ : FreeMarketDual G L (T - H)} (hHT : H < T)
    (hr₂ : IsRestoredDay2PrimalFeasible M H r₂) (hζ₂ : IsRestoredDay2DualFeasible M H c₂ ζ₂) :
    restoredDay2Obj M H c₂ r₂ ≤ freeDualObj (restoredDay2Market M H 0) ζ₂ := by
  have hK : 0 < T - H := Nat.sub_pos_of_lt hHT
  obtain ⟨_, _, hfp⟩ := isRestoredDay2PrimalFeasible_iff.mp hr₂
  obtain ⟨hfd, hrho0⟩ := isRestoredDay2DualFeasible_iff.mp hζ₂
  have hweak := free_weak_duality hfp (isFreeDualFeasible_restoredDay2Market_iff.mpr hfd)
  have hrhoEq : ζ₂.rho ⟨0, hK⟩ = c₂ := eq_of_neg_add_eq_zero (hrho0 hK)
  rw [freeDualObj_restoredDay2Market_eq, initTerm_of_pos r₂.initVar ζ₂.rho hK, hrhoEq] at hweak
  rw [restoredDay2Obj_apply]
  linarith

/-- Zero duality gap for any modified Day 2 KKT pair `(r₂, ζ₂)` (`H < T`). -/
theorem IsRestoredDay2KKT.restoredDay2Obj_eq_freeDualObj {G L : Type*} [Fintype G] [Fintype L]
    {T : ℕ} {M : EnergyMarket G L T} {H : ℕ} {c₂ : ℝ} {r₂ : RestoredDay2Primal G L (T - H)}
    {ζ₂ : FreeMarketDual G L (T - H)} (hHT : H < T) (hkkt : IsRestoredDay2KKT M H c₂ r₂ ζ₂) :
    restoredDay2Obj M H c₂ r₂ = freeDualObj (restoredDay2Market M H 0) ζ₂ := by
  have hK : 0 < T - H := Nat.sub_pos_of_lt hHT
  obtain ⟨hr₂, hζ₂, hcs₂⟩ := isRestoredDay2KKT_iff.mp hkkt
  obtain ⟨_, _, hfp⟩ := isRestoredDay2PrimalFeasible_iff.mp hr₂
  obtain ⟨hfd, hrho0⟩ := isRestoredDay2DualFeasible_iff.mp hζ₂
  have hfkkt : IsFreeKKT (restoredDay2Market M H r₂.initVar) r₂.dispatch ζ₂ :=
    isFreeKKT_iff.mpr ⟨hfp, isFreeDualFeasible_restoredDay2Market_iff.mpr hfd, hcs₂⟩
  have hgap := hfkkt.socialWelfare_eq_freeDualObj
  have hrhoEq : ζ₂.rho ⟨0, hK⟩ = c₂ := eq_of_neg_add_eq_zero (hrho0 hK)
  rw [freeDualObj_restoredDay2Market_eq, initTerm_of_pos r₂.initVar ζ₂.rho hK, hrhoEq] at hgap
  rw [restoredDay2Obj_apply]
  linarith

/-- **KKT sufficiency for modified Day 2 optimality**: any KKT pair `(r₂, ζ₂)` for the modified
Day 2 market clearing (`H < T`) is primal optimal for `restoredDay2Obj`. -/
theorem IsRestoredDay2KKT.to_isRestoredDay2Optimal {G L : Type*} [Fintype G] [Fintype L]
    {T : ℕ} {M : EnergyMarket G L T} {H : ℕ} {c₂ : ℝ} {r₂ : RestoredDay2Primal G L (T - H)}
    {ζ₂ : FreeMarketDual G L (T - H)} (hHT : H < T) (hkkt : IsRestoredDay2KKT M H c₂ r₂ ζ₂) :
    IsRestoredDay2Optimal M H c₂ r₂ :=
  isRestoredDay2Optimal_iff.mpr ⟨(isRestoredDay2KKT_iff.mp hkkt).1, fun _ hr' ↦
    (restoredDay2_weak_duality hHT hr' (isRestoredDay2KKT_iff.mp hkkt).2.1).trans_eq
      (hkkt.restoredDay2Obj_eq_freeDualObj hHT).symm⟩

end ModifiedDay2

/-! ### Full-horizon ↔ restored split-horizon KKT equivalence (`04b_solving_it.tex:9-40`) -/

section PerfectForesightEquivalence

/-- **Full-horizon KKT → Restored split-horizon KKT (`04b_solving_it.tex:9-40`)**:
under perfect foresight of `\rho_{H+1}^*` and the realized Day 1 storage multipliers
`c_2 = \rho_H'' - \underline{\nu}_H'' + \overline{\nu}_H''`, the restrictions of any full-horizon
KKT pair `(x^*, \zeta^*)` solve the modified Day 1 and modified Day 2 KKT systems with matching
inter-day storage boundary state. -/
theorem fullKKT_to_restoredKKT {G L : Type*} [Fintype G] [Fintype L] {H T : ℕ}
    {M : EnergyMarket G L T} {xStar : MarketDispatch G L T} {ζStar : FreeMarketDual G L T}
    (hH : 0 < H) (hHT : H < T) (hkkt : IsFreeKKT M xStar ζStar) :
    IsRestoredDay1KKT (restoredDay1Market M H (le_of_lt hHT)) (ζStar.rho ⟨H, hHT⟩)
        (restoredProjDay1Dispatch xStar H (le_of_lt hHT))
        (restoredProjDay1Dual ζStar H (le_of_lt hHT)) ∧
      IsRestoredDay2KKT M H
        ((restoredProjDay1Dual ζStar H (le_of_lt hHT)).rho ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ -
          (restoredProjDay1Dual ζStar H (le_of_lt hHT)).nuLo ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ +
          (restoredProjDay1Dual ζStar H (le_of_lt hHT)).nuHi ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩)
        (restoredProjDay2Primal xStar H hH (le_of_lt hHT))
        (restoredProjDay2Dual ζStar H) ∧
      (restoredProjDay2Primal xStar H hH (le_of_lt hHT)).initVar =
        (restoredProjDay1Dispatch xStar H (le_of_lt hHT)).energy
          ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ := by
  have hp := hkkt.to_isFreePrimalFeasible
  have hd := hkkt.to_isFreeDualFeasible
  have hcs := hkkt.to_isFreeCompSlack
  have hle : H ≤ T := le_of_lt hHT
  refine ⟨?_, ?_, rfl⟩
  · refine isRestoredDay1KKT_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [isFreePrimalFeasible_iff, isEnergyBalanced_iff, isUnitBounded_iff,
        isFreeStorageFeasible_iff]
      refine ⟨fun t ↦ hp.to_isEnergyBalanced.eq (Fin.castLE hle t),
        ⟨fun g t ↦ ⟨hp.to_isUnitBounded.prod_nonneg g (Fin.castLE hle t),
          hp.to_isUnitBounded.prod_le g (Fin.castLE hle t)⟩,
         fun l t ↦ ⟨hp.to_isUnitBounded.demand_nonneg l (Fin.castLE hle t),
          hp.to_isUnitBounded.demand_le l (Fin.castLE hle t)⟩⟩,
        ⟨fun t ↦ ⟨by
            rw [MarketDispatch.toStorageDispatch_energy]; dsimp only [restoredProjDay1Dispatch]
            simpa using hp.to_isFreeStorageFeasible.energy_nonneg (Fin.castLE hle t),
          by
            rw [MarketDispatch.toStorageDispatch_energy]; dsimp only [restoredProjDay1Dispatch]
            simpa using hp.to_isFreeStorageFeasible.energy_le (Fin.castLE hle t)⟩,
         fun t ht0 ↦ by
          rw [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
          dsimp only [restoredProjDay1Dispatch]
          simpa using hp.to_isFreeStorageFeasible.energy_zero (t := Fin.castLE hle t) ht0,
         fun t t' htt' ↦ by
          rw [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
          dsimp only [restoredProjDay1Dispatch]
          simpa using hp.to_isFreeStorageFeasible.energy_succ
            (t := Fin.castLE hle t) (t' := Fin.castLE hle t') htt'⟩⟩
    · rw [isRestoredDay1DualFeasible_iff]
      refine ⟨fun g t ↦ hd.genStat g (Fin.castLE hle t),
        fun l t ↦ hd.loadStat l (Fin.castLE hle t),
        fun t ↦ by
          have := hd.rho_eq_price (Fin.castLE hle t); dsimp [restoredProjDay1Dual]; linarith,
        fun t t' htt' ↦ hd.timelink (t := Fin.castLE hle t) (t' := Fin.castLE hle t') htt',
        fun t hlast ↦ hd.timelink (t := Fin.castLE hle t) (t' := ⟨H, hHT⟩) (by dsimp; omega),
        fun g t ↦ ⟨hd.muLo_nonneg g (Fin.castLE hle t), hd.muHi_nonneg g (Fin.castLE hle t)⟩,
        fun l t ↦ ⟨hd.chiLo_nonneg l (Fin.castLE hle t), hd.chiHi_nonneg l (Fin.castLE hle t)⟩,
        fun t ↦ ⟨hd.nuLo_nonneg (Fin.castLE hle t), hd.nuHi_nonneg (Fin.castLE hle t)⟩⟩
    · rw [isFreeCompSlack_iff]
      exact ⟨fun g t ↦ hcs.prod_muLo g (Fin.castLE hle t),
        fun g t ↦ hcs.genCap_sub_prod_muHi g (Fin.castLE hle t),
        fun l t ↦ hcs.demand_chiLo l (Fin.castLE hle t),
        fun l t ↦ hcs.loadCap_sub_demand_chiHi l (Fin.castLE hle t),
        fun t ↦ hcs.energy_nuLo (Fin.castLE hle t),
        fun t ↦ hcs.storageCap_sub_energy_nuHi (Fin.castLE hle t)⟩
  · refine isRestoredDay2KKT_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [isRestoredDay2PrimalFeasible_iff, isFreePrimalFeasible_iff, isEnergyBalanced_iff,
        isUnitBounded_iff, isFreeStorageFeasible_iff]
      refine ⟨by
          dsimp only [restoredProjDay2Primal]
          simpa using hp.to_isFreeStorageFeasible.energy_nonneg ⟨H - 1, by omega⟩,
        by
          dsimp only [restoredProjDay2Primal]
          simpa using hp.to_isFreeStorageFeasible.energy_le ⟨H - 1, by omega⟩,
        ⟨fun k ↦ hp.to_isEnergyBalanced.eq ⟨H + k.1, by omega⟩,
         ⟨fun g k ↦ ⟨hp.to_isUnitBounded.prod_nonneg g ⟨H + k.1, by omega⟩,
            hp.to_isUnitBounded.prod_le g ⟨H + k.1, by omega⟩⟩,
          fun l k ↦ ⟨hp.to_isUnitBounded.demand_nonneg l ⟨H + k.1, by omega⟩,
            hp.to_isUnitBounded.demand_le l ⟨H + k.1, by omega⟩⟩⟩,
         ⟨fun k ↦ ⟨by
            rw [MarketDispatch.toStorageDispatch_energy]
            dsimp only [restoredProjDay2Primal, restoredProjDay2Dispatch]
            simpa using hp.to_isFreeStorageFeasible.energy_nonneg ⟨H + k.1, by omega⟩,
          by
            rw [MarketDispatch.toStorageDispatch_energy]
            dsimp only [restoredProjDay2Primal, restoredProjDay2Dispatch]
            simpa using hp.to_isFreeStorageFeasible.energy_le ⟨H + k.1, by omega⟩⟩,
          fun k hk0 ↦ by
            rw [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
            dsimp only [restoredProjDay2Primal, restoredProjDay2Dispatch]
            simpa using hp.to_isFreeStorageFeasible.energy_succ
              (t := ⟨H - 1, by omega⟩) (t' := ⟨H + k.1, by omega⟩) (by dsimp; omega),
          fun k k' hkk' ↦ by
            rw [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
            dsimp only [restoredProjDay2Primal, restoredProjDay2Dispatch]
            simpa using hp.to_isFreeStorageFeasible.energy_succ
              (t := ⟨H + k.1, by omega⟩) (t' := ⟨H + k'.1, by omega⟩) (by dsimp; omega)⟩⟩⟩
    · rw [isRestoredDay2DualFeasible_iff, isFreeDualFeasible_iff]
      refine ⟨⟨fun g k ↦ hd.genStat g ⟨H + k.1, by omega⟩,
        fun l k ↦ hd.loadStat l ⟨H + k.1, by omega⟩,
        fun k ↦ by
          have := hd.rho_eq_price ⟨H + k.1, by omega⟩; dsimp [restoredProjDay2Dual]; linarith,
        fun k k' hkk' ↦ hd.timelink (t := ⟨H + k.1, by omega⟩) (t' := ⟨H + k'.1, by omega⟩)
          (by dsimp; omega),
        fun k hklast ↦ hd.timelinkLast (t := ⟨H + k.1, by omega⟩) (by dsimp at hklast ⊢; omega),
        fun g k ↦ ⟨hd.muLo_nonneg g ⟨H + k.1, by omega⟩, hd.muHi_nonneg g ⟨H + k.1, by omega⟩⟩,
        fun l k ↦ ⟨hd.chiLo_nonneg l ⟨H + k.1, by omega⟩, hd.chiHi_nonneg l ⟨H + k.1, by omega⟩⟩,
        fun k ↦ ⟨hd.nuLo_nonneg ⟨H + k.1, by omega⟩, hd.nuHi_nonneg ⟨H + k.1, by omega⟩⟩⟩,
        fun hK ↦ ?_⟩
      have hlink := hd.timelink (t := ⟨H - 1, by omega⟩) (t' := ⟨H, hHT⟩) (by dsimp; omega)
      have h0eq : (⟨H + 0, by omega⟩ : Fin T) = ⟨H, hHT⟩ := Fin.ext (by simp)
      dsimp only [restoredProjDay2Dual, restoredProjDay1Dual, Fin.castLE_mk]
      rw [h0eq]; linarith
    · rw [isFreeCompSlack_iff]
      exact ⟨fun g k ↦ hcs.prod_muLo g ⟨H + k.1, by omega⟩,
        fun g k ↦ hcs.genCap_sub_prod_muHi g ⟨H + k.1, by omega⟩,
        fun l k ↦ hcs.demand_chiLo l ⟨H + k.1, by omega⟩,
        fun l k ↦ hcs.loadCap_sub_demand_chiHi l ⟨H + k.1, by omega⟩,
        fun k ↦ hcs.energy_nuLo ⟨H + k.1, by omega⟩,
        fun k ↦ hcs.storageCap_sub_energy_nuHi ⟨H + k.1, by omega⟩⟩

private lemma sub_add_fin {H T : ℕ} (t : Fin T) (ht : ¬ (t : ℕ) < H) :
    (⟨H + (t.1 - H), by omega⟩ : Fin T) = t := Fin.ext (by dsimp; omega)

/-- **Restored split-horizon KKT → Full-horizon KKT (`04b_solving_it.tex:9-40`)**:
any coupled pair of modified Day 1 and modified Day 2 KKT solutions with matching boundary
storage state `r₂.initVar = x₁.energy ⟨H - 1, _⟩` concatenates to a full-horizon KKT pair of
`F(T)`. -/
theorem restoredKKT_to_fullKKT {G L : Type*} [Fintype G] [Fintype L] {H T : ℕ}
    {M : EnergyMarket G L T} {rhoNext : ℝ} {x₁ : MarketDispatch G L H}
    {ζ₁ : FreeMarketDual G L H} {r₂ : RestoredDay2Primal G L (T - H)}
    {ζ₂ : FreeMarketDual G L (T - H)}
    (hH : 0 < H) (hHT : H < T)
    (hkkt₁ : IsRestoredDay1KKT (restoredDay1Market M H (le_of_lt hHT)) rhoNext x₁ ζ₁)
    (hkkt₂ : IsRestoredDay2KKT M H
      (ζ₁.rho ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ -
        ζ₁.nuLo ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ +
        ζ₁.nuHi ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩) r₂ ζ₂)
    (hlink : r₂.initVar = x₁.energy ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩) :
    IsFreeKKT M (restoredCombineDispatch x₁ r₂.dispatch) (restoredCombineDual ζ₁ ζ₂) := by
  obtain ⟨hp₁, hd₁r, hcs₁⟩ := isRestoredDay1KKT_iff.mp hkkt₁
  obtain ⟨hd₁_gen, hd₁_load, hd₁_rho, hd₁_link, _, hd₁_mu, hd₁_chi, hd₁_nu⟩ :=
    isRestoredDay1DualFeasible_iff.mp hd₁r
  obtain ⟨hr₂, hd₂r, hcs₂⟩ := isRestoredDay2KKT_iff.mp hkkt₂
  obtain ⟨_, _, hp₂⟩ := isRestoredDay2PrimalFeasible_iff.mp hr₂
  obtain ⟨hd₂, hrho0⟩ := isRestoredDay2DualFeasible_iff.mp hd₂r
  have hK : 0 < T - H := Nat.sub_pos_of_lt hHT
  refine isFreeKKT_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [isFreePrimalFeasible_iff, isEnergyBalanced_iff, isUnitBounded_iff,
      isFreeStorageFeasible_iff]
    refine ⟨fun t ↦ ?_, ⟨fun g t ↦ ?_, fun l t ↦ ?_⟩, ⟨fun t ↦ ?_, fun t ht0 ↦ ?_,
      fun t t' htt' ↦ ?_⟩⟩
    · dsimp only [restoredCombineDispatch]; split_ifs with ht
      · exact hp₁.to_isEnergyBalanced.eq ⟨t.1, ht⟩
      · exact hp₂.to_isEnergyBalanced.eq ⟨t.1 - H, by omega⟩
    · dsimp only [restoredCombineDispatch]; split_ifs with ht
      · exact ⟨hp₁.to_isUnitBounded.prod_nonneg g ⟨t.1, ht⟩,
          hp₁.to_isUnitBounded.prod_le g ⟨t.1, ht⟩⟩
      · rw [show M.genCap g t = (restoredDay2Market M H r₂.initVar).genCap g ⟨t.1 - H, by omega⟩
          by rw [restoredDay2Market_genCap, sub_add_fin t ht]]
        exact ⟨hp₂.to_isUnitBounded.prod_nonneg g ⟨t.1 - H, by omega⟩,
          hp₂.to_isUnitBounded.prod_le g ⟨t.1 - H, by omega⟩⟩
    · dsimp only [restoredCombineDispatch]; split_ifs with ht
      · exact ⟨hp₁.to_isUnitBounded.demand_nonneg l ⟨t.1, ht⟩,
          hp₁.to_isUnitBounded.demand_le l ⟨t.1, ht⟩⟩
      · rw [show M.loadCap l t = (restoredDay2Market M H r₂.initVar).loadCap l ⟨t.1 - H, by omega⟩
          by rw [restoredDay2Market_loadCap, sub_add_fin t ht]]
        exact ⟨hp₂.to_isUnitBounded.demand_nonneg l ⟨t.1 - H, by omega⟩,
          hp₂.to_isUnitBounded.demand_le l ⟨t.1 - H, by omega⟩⟩
    · rw [MarketDispatch.toStorageDispatch_energy]
      dsimp only [restoredCombineDispatch]; split_ifs with ht
      · exact ⟨by simpa using hp₁.to_isFreeStorageFeasible.energy_nonneg ⟨t.1, ht⟩,
          by simpa using hp₁.to_isFreeStorageFeasible.energy_le ⟨t.1, ht⟩⟩
      · exact ⟨by simpa using hp₂.to_isFreeStorageFeasible.energy_nonneg ⟨t.1 - H, by omega⟩,
          by simpa using hp₂.to_isFreeStorageFeasible.energy_le ⟨t.1 - H, by omega⟩⟩
    · rw [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
      have htH : (t : ℕ) < H := by omega
      simp only [restoredCombineDispatch, htH, ↓reduceDIte]
      simpa using hp₁.to_isFreeStorageFeasible.energy_zero (t := ⟨t.1, htH⟩) ht0
    · rw [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
      by_cases ht'H : (t' : ℕ) < H
      · have htH : (t : ℕ) < H := by omega
        simp only [restoredCombineDispatch, htH, ht'H, ↓reduceDIte]
        simpa using hp₁.to_isFreeStorageFeasible.energy_succ
          (t := ⟨t.1, htH⟩) (t' := ⟨t'.1, ht'H⟩) htt'
      · by_cases htH : (t : ℕ) < H
        · have htEq : (⟨t.1, htH⟩ : Fin H) = ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ :=
            Fin.ext (by dsimp; omega)
          have h0 := hp₂.to_isFreeStorageFeasible.energy_zero
            (t := ⟨t'.1 - H, by omega⟩) (by dsimp; omega)
          simp only [MarketDispatch.toStorageDispatch_energy,
            MarketDispatch.toStorageDispatch_charge, restoredDay2Market_initEnergy, hlink] at h0
          simp only [restoredCombineDispatch, htH, ht'H, ↓reduceDIte, htEq]; exact h0
        · simp only [restoredCombineDispatch, htH, ht'H, ↓reduceDIte]
          simpa using hp₂.to_isFreeStorageFeasible.energy_succ
            (t := ⟨t.1 - H, by omega⟩) (t' := ⟨t'.1 - H, by omega⟩) (by dsimp; omega)
  · rw [isFreeDualFeasible_iff]
    refine ⟨fun g t ↦ ?_, fun l t ↦ ?_, fun t ↦ ?_, fun t t' htt' ↦ ?_, fun t hlast ↦ ?_,
      fun g t ↦ ?_, fun l t ↦ ?_, fun t ↦ ?_⟩
    · dsimp only [restoredCombineDual]; split_ifs with ht
      · exact hd₁_gen g ⟨t.1, ht⟩
      · rw [show M.genCost g t = (restoredDay2Market M H 0).genCost g ⟨t.1 - H, by omega⟩
          by rw [restoredDay2Market_genCost, sub_add_fin t ht]]
        exact hd₂.genStat g ⟨t.1 - H, by omega⟩
    · dsimp only [restoredCombineDual]; split_ifs with ht
      · exact hd₁_load l ⟨t.1, ht⟩
      · rw [show M.loadUtil l t = (restoredDay2Market M H 0).loadUtil l ⟨t.1 - H, by omega⟩
          by rw [restoredDay2Market_loadUtil, sub_add_fin t ht]]
        exact hd₂.loadStat l ⟨t.1 - H, by omega⟩
    · dsimp only [restoredCombineDual]; split_ifs with ht
      · exact hd₁_rho ⟨t.1, ht⟩
      · simp [hd₂.rho_eq_price ⟨t.1 - H, by omega⟩]
    · by_cases ht'H : (t' : ℕ) < H
      · have htH : (t : ℕ) < H := by omega
        simp only [restoredCombineDual, htH, ht'H, ↓reduceDIte]
        exact hd₁_link ⟨t.1, htH⟩ ⟨t'.1, ht'H⟩ htt'
      · by_cases htH : (t : ℕ) < H
        · have htEq : (⟨t.1, htH⟩ : Fin H) = ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ :=
            Fin.ext (by dsimp; omega)
          have ht'Eq : (⟨t'.1 - H, by omega⟩ : Fin (T - H)) = ⟨0, hK⟩ :=
            Fin.ext (by dsimp; omega)
          have hbridge : ζ₂.rho ⟨0, hK⟩ = _ := eq_of_neg_add_eq_zero (hrho0 hK)
          simp only [restoredCombineDual, htH, ht'H, ↓reduceDIte, htEq, ht'Eq]; linarith
        · simp only [restoredCombineDual, htH, ht'H, ↓reduceDIte]
          exact hd₂.timelink (t := ⟨t.1 - H, by omega⟩) (t' := ⟨t'.1 - H, by omega⟩)
            (by dsimp; omega)
    · have htH : ¬ (t : ℕ) < H := by omega
      simp only [restoredCombineDual, htH, ↓reduceDIte]
      exact hd₂.timelinkLast (t := ⟨t.1 - H, by omega⟩) (by dsimp; omega)
    · dsimp only [restoredCombineDual]; split_ifs with ht
      · exact hd₁_mu g ⟨t.1, ht⟩
      · exact ⟨hd₂.muLo_nonneg g ⟨t.1 - H, by omega⟩, hd₂.muHi_nonneg g ⟨t.1 - H, by omega⟩⟩
    · dsimp only [restoredCombineDual]; split_ifs with ht
      · exact hd₁_chi l ⟨t.1, ht⟩
      · exact ⟨hd₂.chiLo_nonneg l ⟨t.1 - H, by omega⟩, hd₂.chiHi_nonneg l ⟨t.1 - H, by omega⟩⟩
    · dsimp only [restoredCombineDual]; split_ifs with ht
      · exact hd₁_nu ⟨t.1, ht⟩
      · exact ⟨hd₂.nuLo_nonneg ⟨t.1 - H, by omega⟩, hd₂.nuHi_nonneg ⟨t.1 - H, by omega⟩⟩
  · rw [isFreeCompSlack_iff]
    refine ⟨fun g t ↦ ?_, fun g t ↦ ?_, fun l t ↦ ?_, fun l t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · dsimp only [restoredCombineDispatch, restoredCombineDual]; split_ifs with ht
      · exact hcs₁.prod_muLo g ⟨t.1, ht⟩
      · exact hcs₂.prod_muLo g ⟨t.1 - H, by omega⟩
    · dsimp only [restoredCombineDispatch, restoredCombineDual]; split_ifs with ht
      · exact hcs₁.genCap_sub_prod_muHi g ⟨t.1, ht⟩
      · rw [show M.genCap g t = (restoredDay2Market M H r₂.initVar).genCap g ⟨t.1 - H, by omega⟩
          by rw [restoredDay2Market_genCap, sub_add_fin t ht]]
        exact hcs₂.genCap_sub_prod_muHi g ⟨t.1 - H, by omega⟩
    · dsimp only [restoredCombineDispatch, restoredCombineDual]; split_ifs with ht
      · exact hcs₁.demand_chiLo l ⟨t.1, ht⟩
      · exact hcs₂.demand_chiLo l ⟨t.1 - H, by omega⟩
    · dsimp only [restoredCombineDispatch, restoredCombineDual]; split_ifs with ht
      · exact hcs₁.loadCap_sub_demand_chiHi l ⟨t.1, ht⟩
      · rw [show M.loadCap l t = (restoredDay2Market M H r₂.initVar).loadCap l ⟨t.1 - H, by omega⟩
          by rw [restoredDay2Market_loadCap, sub_add_fin t ht]]
        exact hcs₂.loadCap_sub_demand_chiHi l ⟨t.1 - H, by omega⟩
    · dsimp only [restoredCombineDispatch, restoredCombineDual]; split_ifs with ht
      · exact hcs₁.energy_nuLo ⟨t.1, ht⟩
      · exact hcs₂.energy_nuLo ⟨t.1 - H, by omega⟩
    · dsimp only [restoredCombineDispatch, restoredCombineDual]; split_ifs with ht
      · exact hcs₁.storageCap_sub_energy_nuHi ⟨t.1, ht⟩
      · exact hcs₂.storageCap_sub_energy_nuHi ⟨t.1 - H, by omega⟩

private def storageLiftMarket {H : ℕ} (S E₀ : ℝ) (price cap : Fin H → ℝ) :
    EnergyMarket Unit Unit H where
  storageCap := S; initEnergy := E₀; genCap _ t := cap t; loadCap _ t := cap t
  genCost _ t := price t; loadUtil _ t := price t

private def storageLiftDispatch {H : ℕ} (s : StorageDispatch H) : MarketDispatch Unit Unit H where
  prod _ t := max (s.charge t) 0; demand _ t := max (-s.charge t) 0
  charge := s.charge; energy := s.energy

private def storageLiftDual {H : ℕ} (price : Fin H → ℝ) (ψ : StorageDual H) :
    FreeMarketDual Unit Unit H where
  price := price; muLo _ _ := 0; muHi _ _ := 0; chiLo _ _ := 0; chiHi _ _ := 0
  rho := ψ.rho; nuLo := ψ.nuLo; nuHi := ψ.nuHi

private lemma socialWelfare_storageLift {H : ℕ} (S E₀ : ℝ) (price cap : Fin H → ℝ)
    (s : StorageDispatch H) :
    socialWelfare (storageLiftMarket S E₀ price cap) (storageLiftDispatch s) =
      storageProfit price s := by
  rw [socialWelfare_def, storageProfit_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [storageLiftMarket, storageLiftDispatch, Fintype.sum_unique]
  rcases le_total 0 (s.charge t) with hb | hb <;> simp [hb]

private lemma isFreePrimalFeasible_storageLift {H : ℕ} {S E₀ : ℝ} {price cap : Fin H → ℝ}
    {s : StorageDispatch H} (hs : IsFreeStorageFeasible S E₀ s)
    (hcap : ∀ t, |s.charge t| ≤ cap t) :
    IsFreePrimalFeasible (storageLiftMarket S E₀ price cap) (storageLiftDispatch s) := by
  rw [isFreePrimalFeasible_iff, isEnergyBalanced_iff, isUnitBounded_iff,
    isFreeStorageFeasible_iff]
  refine ⟨fun t ↦ ?_, ⟨fun _ t ↦ ?_, fun _ t ↦ ?_⟩,
    ⟨fun t ↦ by
       rw [MarketDispatch.toStorageDispatch_energy]; exact ⟨hs.energy_nonneg t, hs.energy_le t⟩,
     fun t ht0 ↦ by
       rw [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
       exact hs.energy_zero ht0,
     fun t t' htt' ↦ by
       rw [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
       exact hs.energy_succ htt'⟩⟩
  · simp only [storageLiftDispatch, Fintype.sum_unique]
    rcases le_total 0 (s.charge t) with hb | hb <;> simp [hb]
  · change 0 ≤ max (s.charge t) 0 ∧ max (s.charge t) 0 ≤ cap t
    simp only [le_max_right, true_and, max_le_iff]
    exact ⟨(le_abs_self _).trans (hcap t), (abs_nonneg _).trans (hcap t)⟩
  · change 0 ≤ max (-s.charge t) 0 ∧ max (-s.charge t) 0 ≤ cap t
    simp only [le_max_right, true_and, max_le_iff]
    exact ⟨(neg_le_abs _).trans (hcap t), (abs_nonneg _).trans (hcap t)⟩

private lemma isGenDispatchSupporting_of_freeKKT {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    {M : EnergyMarket G L T} {x : MarketDispatch G L T} {ζ : FreeMarketDual G L T}
    (hkkt : IsFreeKKT M x ζ) : IsGenDispatchSupporting M ζ.price x := by
  rw [isGenDispatchSupporting_iff]; intro g
  refine ⟨fun t ↦ ⟨hkkt.to_isFreePrimalFeasible.to_isUnitBounded.prod_nonneg g t,
      hkkt.to_isFreePrimalFeasible.to_isUnitBounded.prod_le g t⟩, fun p hp ↦ ?_⟩
  rw [genProfit_def, genProfit_def, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  have hstat := hkkt.to_isFreeDualFeasible.genStat g t
  have hcsLo := hkkt.to_isFreeCompSlack.prod_muLo g t
  have hcsHi := hkkt.to_isFreeCompSlack.genCap_sub_prod_muHi g t
  have h1 : 0 ≤ p t * ζ.muLo g t := mul_nonneg (hp t).1 (hkkt.to_isFreeDualFeasible.muLo_nonneg g t)
  have h2 : 0 ≤ (M.genCap g t - p t) * ζ.muHi g t :=
    mul_nonneg (sub_nonneg.mpr (hp t).2) (hkkt.to_isFreeDualFeasible.muHi_nonneg g t)
  have hid : (ζ.price t - M.genCost g t) * x.prod g t - (ζ.price t - M.genCost g t) * p t =
      -(M.genCost g t - ζ.muLo g t + ζ.muHi g t - ζ.price t) * (x.prod g t - p t) -
        x.prod g t * ζ.muLo g t + p t * ζ.muLo g t -
        (M.genCap g t - x.prod g t) * ζ.muHi g t + (M.genCap g t - p t) * ζ.muHi g t := by ring
  rw [hid, hstat, hcsLo, hcsHi]; linarith

private lemma isLoadDispatchSupporting_of_freeKKT {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    {M : EnergyMarket G L T} {x : MarketDispatch G L T} {ζ : FreeMarketDual G L T}
    (hkkt : IsFreeKKT M x ζ) : IsLoadDispatchSupporting M ζ.price x := by
  rw [isLoadDispatchSupporting_iff]; intro l
  refine ⟨fun t ↦ ⟨hkkt.to_isFreePrimalFeasible.to_isUnitBounded.demand_nonneg l t,
      hkkt.to_isFreePrimalFeasible.to_isUnitBounded.demand_le l t⟩, fun d hd ↦ ?_⟩
  rw [loadSurplus_def, loadSurplus_def, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  have hstat := hkkt.to_isFreeDualFeasible.loadStat l t
  have hcsLo := hkkt.to_isFreeCompSlack.demand_chiLo l t
  have hcsHi := hkkt.to_isFreeCompSlack.loadCap_sub_demand_chiHi l t
  have h1 : 0 ≤ d t * ζ.chiLo l t :=
    mul_nonneg (hd t).1 (hkkt.to_isFreeDualFeasible.chiLo_nonneg l t)
  have h2 : 0 ≤ (M.loadCap l t - d t) * ζ.chiHi l t :=
    mul_nonneg (sub_nonneg.mpr (hd t).2) (hkkt.to_isFreeDualFeasible.chiHi_nonneg l t)
  have hid : (M.loadUtil l t - ζ.price t) * x.demand l t - (M.loadUtil l t - ζ.price t) * d t =
      -(-M.loadUtil l t - ζ.chiLo l t + ζ.chiHi l t + ζ.price t) * (x.demand l t - d t) -
        x.demand l t * ζ.chiLo l t + d t * ζ.chiLo l t -
        (M.loadCap l t - x.demand l t) * ζ.chiHi l t +
        (M.loadCap l t - d t) * ζ.chiHi l t := by ring
  rw [hid, hstat, hcsLo, hcsHi]; linarith

private lemma isStorageDispatchSupporting_of_freeKKT {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    {M : EnergyMarket G L T} {x : MarketDispatch G L T} {ζ : FreeMarketDual G L T}
    (hkkt : IsFreeKKT M x ζ) : IsStorageDispatchSupporting M ζ.price x := by
  rw [isStorageDispatchSupporting_iff, isFreeStorageOptimal_iff]
  refine ⟨hkkt.to_isFreePrimalFeasible.to_isFreeStorageFeasible, fun s' hs' ↦ ?_⟩
  let cap : Fin T → ℝ := fun t ↦ max |x.charge t| |s'.charge t| + 1
  let Ms := storageLiftMarket M.storageCap M.initEnergy ζ.price cap
  have hskkt : IsFreeKKT Ms (storageLiftDispatch x.toStorageDispatch)
      (storageLiftDual ζ.price ζ.toStorageDual) := by
    have hsd := hkkt.to_isFreeDualFeasible.toStorageDual
    have hscs := hkkt.to_isFreeCompSlack.toStorageCompSlack
    refine isFreeKKT_iff.mpr
      ⟨isFreePrimalFeasible_storageLift hkkt.to_isFreePrimalFeasible.to_isFreeStorageFeasible
          (fun t ↦ by
            rw [MarketDispatch.toStorageDispatch_charge]
            dsimp [cap]; linarith [le_max_left |x.charge t| |s'.charge t|]),
       isFreeDualFeasible_iff.mpr ⟨fun _ _ ↦ by simp [Ms, storageLiftMarket, storageLiftDual],
          fun _ _ ↦ by simp [Ms, storageLiftMarket, storageLiftDual],
          fun t ↦ by have := hsd.price_sub_rho t; dsimp [storageLiftDual]; linarith,
          fun _ _ htt' ↦ by simpa [storageLiftDual] using hsd.timelink htt',
          fun _ ht ↦ by simpa [storageLiftDual] using hsd.timelinkLast ht,
          fun _ _ ↦ by simp [storageLiftDual], fun _ _ ↦ by simp [storageLiftDual],
          fun t ↦ ⟨by simpa [storageLiftDual] using hsd.nuLo_nonneg t,
            by simpa [storageLiftDual] using hsd.nuHi_nonneg t⟩⟩,
       isFreeCompSlack_iff.mpr ⟨fun _ _ ↦ by simp [storageLiftDual],
          fun _ _ ↦ by simp [storageLiftDual], fun _ _ ↦ by simp [storageLiftDual],
          fun _ _ ↦ by simp [storageLiftDual],
          fun t ↦ by simpa [storageLiftDispatch, storageLiftDual] using hscs.energy_nuLo t,
          fun t ↦ by
            simpa [Ms, storageLiftMarket, storageLiftDispatch, storageLiftDual] using
              hscs.storageCap_sub_energy_nuHi t⟩⟩
  have hle := hskkt.to_isFreePrimalOptimal.le_socialWelfare
    (isFreePrimalFeasible_storageLift hs' (fun t ↦ by
      dsimp [cap]; linarith [le_max_right |x.charge t| |s'.charge t|]))
  simpa [Ms, socialWelfare_storageLift] using hle

/-- **Restored split-horizon market efficiency, cost recovery, and revenue adequacy
(`04b_solving_it.tex:39-40`)**: under physical parameter bounds `IsNonnegBounds M`, the combined
dispatch and prices produced by coupled modified Day 1 and Day 2 KKT solutions are full-horizon
market efficient, satisfy cost recovery for all participants, and are revenue adequate. -/
theorem restoredKKT_isMarketEfficient_and_hasCostRecovery {G L : Type*} [Fintype G] [Fintype L]
    {H T : ℕ} {M : EnergyMarket G L T} {rhoNext : ℝ} {x₁ : MarketDispatch G L H}
    {ζ₁ : FreeMarketDual G L H} {r₂ : RestoredDay2Primal G L (T - H)}
    {ζ₂ : FreeMarketDual G L (T - H)}
    (hH : 0 < H) (hHT : H < T) (hb : IsNonnegBounds M)
    (hkkt₁ : IsRestoredDay1KKT (restoredDay1Market M H (le_of_lt hHT)) rhoNext x₁ ζ₁)
    (hkkt₂ : IsRestoredDay2KKT M H
      (ζ₁.rho ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ -
        ζ₁.nuLo ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ +
        ζ₁.nuHi ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩) r₂ ζ₂)
    (hlink : r₂.initVar = x₁.energy ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩) :
    IsMarketEfficient M (restoredPrice ζ₁.price ζ₂.price)
        (restoredCombineDispatch x₁ r₂.dispatch) ∧
      HasCostRecovery M (restoredPrice ζ₁.price ζ₂.price)
        (restoredCombineDispatch x₁ r₂.dispatch) ∧
      IsRevenueAdequate (restoredPrice ζ₁.price ζ₂.price)
        (restoredCombineDispatch x₁ r₂.dispatch) := by
  have hkkt := restoredKKT_to_fullKKT hH hHT hkkt₁ hkkt₂ hlink
  rw [← restoredCombineDual_price]
  have hgen := isGenDispatchSupporting_of_freeKKT hkkt
  have hload := isLoadDispatchSupporting_of_freeKKT hkkt
  have hstor := isStorageDispatchSupporting_of_freeKKT hkkt
  refine ⟨isMarketEfficient_iff.mpr ⟨hkkt.to_isFreePrimalOptimal,
      isDispatchSupporting_iff.mpr ⟨hgen, hload, hstor⟩⟩,
    hasCostRecovery_iff.mpr ⟨fun g ↦ ?_, fun l ↦ ?_, ?_⟩,
    hkkt.to_isFreePrimalFeasible.to_isEnergyBalanced.isRevenueAdequate _⟩
  · have h0 := (isGenDispatchSupporting_iff.mp hgen g).2 (fun _ ↦ 0)
      (fun t ↦ ⟨le_rfl, hb.genCap_nonneg g t⟩)
    simpa [genProfit_def] using h0
  · have h0 := (isLoadDispatchSupporting_iff.mp hload l).2 (fun _ ↦ 0)
      (fun t ↦ ⟨le_rfl, hb.loadCap_nonneg l t⟩)
    simpa [loadSurplus_def] using h0
  · have h0 := (isFreeStorageOptimal_iff.mp (isStorageDispatchSupporting_iff.mp hstor)).2
      ⟨fun _ ↦ 0, fun _ ↦ M.initEnergy⟩
      (isFreeStorageFeasible_iff.mpr
        ⟨fun _ ↦ ⟨hb.initEnergy_nonneg, hb.initEnergy_le_storageCap⟩,
         fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩)
    simpa [storageProfit_def] using h0

/-- Whenever Day 1 and Day 2 disagree on the boundary storage energy `e_H`, the combined dispatch
violates full-horizon storage dynamics and is primal infeasible for `F(T)`. -/
theorem not_isFreePrimalFeasible_restoredCombineDispatch_of_ne {G L : Type*} [Fintype G]
    [Fintype L] {H T : ℕ} {M : EnergyMarket G L T} {x₁ : MarketDispatch G L H}
    {r₂ : RestoredDay2Primal G L (T - H)} (hH : 0 < H) (hHT : H < T)
    (hr₂ : IsRestoredDay2PrimalFeasible M H r₂)
    (hne : r₂.initVar ≠ x₁.energy ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩) :
    ¬ IsFreePrimalFeasible M (restoredCombineDispatch x₁ r₂.dispatch) := by
  intro hfeas
  have hK : 0 < T - H := Nat.sub_pos_of_lt hHT
  have hsucc := hfeas.to_isFreeStorageFeasible.energy_succ
    (t := ⟨H - 1, by omega⟩) (t' := ⟨H, hHT⟩) (by dsimp; omega)
  have h0 :=
    (isRestoredDay2PrimalFeasible_iff.mp hr₂).2.2.to_isFreeStorageFeasible.energy_zero
      (t := ⟨0, hK⟩) rfl
  simp only [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge,
    restoredDay2Market_initEnergy] at h0
  simp only [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge,
    restoredCombineDispatch, show H - 1 < H by omega, Nat.lt_irrefl H, ↓reduceDIte,
    Nat.sub_self] at hsucc
  exact hne (by linarith)

end PerfectForesightEquivalence

/-! ### Erratum 2 (`04b_solving_it.tex:29-33`) and imperfect foresight
(`04b_solving_it.tex:41-43`) -/

section Erratum2AndForesight

/-- Uncorrected Day 2 objective from `04b_solving_it.tex:29`, adding `+ r₂.initVar * c₂` instead
of subtracting it. -/
def buggyDay2Obj {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (r₂ : RestoredDay2Primal G L (T - H)) : ℝ :=
  socialWelfare (restoredDay2Market M H r₂.initVar) r₂.dispatch + r₂.initVar * c₂

lemma buggyDay2Obj_def {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (r₂ : RestoredDay2Primal G L (T - H)) :
    buggyDay2Obj M H c₂ r₂ =
      socialWelfare (restoredDay2Market M H r₂.initVar) r₂.dispatch + r₂.initVar * c₂ := by rfl

@[simp] lemma buggyDay2Obj_apply {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (r₂ : RestoredDay2Primal G L (T - H)) :
    buggyDay2Obj M H c₂ r₂ =
      socialWelfare (restoredDay2Market M H r₂.initVar) r₂.dispatch + r₂.initVar * c₂ := by rfl

/-- Primal optimality for the uncorrected Day 2 objective `buggyDay2Obj`. -/
def IsBuggyDay2Optimal {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (r₂ : RestoredDay2Primal G L (T - H)) : Prop :=
  IsRestoredDay2PrimalFeasible M H r₂ ∧
    ∀ r', IsRestoredDay2PrimalFeasible M H r' →
      buggyDay2Obj M H c₂ r' ≤ buggyDay2Obj M H c₂ r₂

lemma isBuggyDay2Optimal_def {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (r₂ : RestoredDay2Primal G L (T - H)) :
    IsBuggyDay2Optimal M H c₂ r₂ = (IsRestoredDay2PrimalFeasible M H r₂ ∧
      ∀ r', IsRestoredDay2PrimalFeasible M H r' →
        buggyDay2Obj M H c₂ r' ≤ buggyDay2Obj M H c₂ r₂) := by rfl

@[simp, grind =] lemma isBuggyDay2Optimal_iff {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    {M : EnergyMarket G L T} {H : ℕ} {c₂ : ℝ} {r₂ : RestoredDay2Primal G L (T - H)} :
    IsBuggyDay2Optimal M H c₂ r₂ ↔ IsRestoredDay2PrimalFeasible M H r₂ ∧
      ∀ r', IsRestoredDay2PrimalFeasible M H r' →
        buggyDay2Obj M H c₂ r' ≤ buggyDay2Obj M H c₂ r₂ := by
  rw [isBuggyDay2Optimal_def]

/-- Dual feasibility induced by the uncorrected Day 2 objective `buggyDay2Obj`, yielding
`-\rho_{H+1} - c_2 = 0` (`\rho_{H+1} = -c_2`, opposite sign to `\label{eq:restored_rel_d2}`). -/
def IsBuggyDay2DualFeasible {G L : Type*} {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (ζ₂ : FreeMarketDual G L (T - H)) : Prop :=
  IsFreeDualFeasible (restoredDay2Market M H 0) ζ₂ ∧
    ∀ hK : 0 < T - H, -ζ₂.rho ⟨0, hK⟩ - c₂ = 0

lemma isBuggyDay2DualFeasible_def {G L : Type*} {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (ζ₂ : FreeMarketDual G L (T - H)) :
    IsBuggyDay2DualFeasible M H c₂ ζ₂ =
      (IsFreeDualFeasible (restoredDay2Market M H 0) ζ₂ ∧
        ∀ hK : 0 < T - H, -ζ₂.rho ⟨0, hK⟩ - c₂ = 0) := by rfl

@[simp, grind =] lemma isBuggyDay2DualFeasible_iff {G L : Type*} {T : ℕ}
    {M : EnergyMarket G L T} {H : ℕ} {c₂ : ℝ} {ζ₂ : FreeMarketDual G L (T - H)} :
    IsBuggyDay2DualFeasible M H c₂ ζ₂ ↔
      IsFreeDualFeasible (restoredDay2Market M H 0) ζ₂ ∧
        ∀ hK : 0 < T - H, -ζ₂.rho ⟨0, hK⟩ - c₂ = 0 := by
  rw [isBuggyDay2DualFeasible_def]

/-- KKT conditions induced by the uncorrected Day 2 objective `buggyDay2Obj`. -/
def IsBuggyDay2KKT {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (r₂ : RestoredDay2Primal G L (T - H))
    (ζ₂ : FreeMarketDual G L (T - H)) : Prop :=
  IsRestoredDay2PrimalFeasible M H r₂ ∧ IsBuggyDay2DualFeasible M H c₂ ζ₂ ∧
    IsFreeCompSlack (restoredDay2Market M H r₂.initVar) r₂.dispatch ζ₂

lemma isBuggyDay2KKT_def {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    (M : EnergyMarket G L T) (H : ℕ) (c₂ : ℝ) (r₂ : RestoredDay2Primal G L (T - H))
    (ζ₂ : FreeMarketDual G L (T - H)) :
    IsBuggyDay2KKT M H c₂ r₂ ζ₂ =
      (IsRestoredDay2PrimalFeasible M H r₂ ∧ IsBuggyDay2DualFeasible M H c₂ ζ₂ ∧
        IsFreeCompSlack (restoredDay2Market M H r₂.initVar) r₂.dispatch ζ₂) := by rfl

@[simp, grind =] lemma isBuggyDay2KKT_iff {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}
    {M : EnergyMarket G L T} {H : ℕ} {c₂ : ℝ} {r₂ : RestoredDay2Primal G L (T - H)}
    {ζ₂ : FreeMarketDual G L (T - H)} :
    IsBuggyDay2KKT M H c₂ r₂ ζ₂ ↔
      IsRestoredDay2PrimalFeasible M H r₂ ∧ IsBuggyDay2DualFeasible M H c₂ ζ₂ ∧
        IsFreeCompSlack (restoredDay2Market M H r₂.initVar) r₂.dispatch ζ₂ := by
  rw [isBuggyDay2KKT_def]

private def exIIMarket : EnergyMarket (Fin 2) Unit 2 where
  storageCap := 2.5; initEnergy := 0; genCap _ _ := 2
  loadCap _ t := if (t : ℕ) = 0 then 0 else 3
  genCost g t :=
    if (t : ℕ) = 0 then (if (g : ℕ) = 0 then 5 else 10) else (if (g : ℕ) = 0 then 2 else 9)
  loadUtil _ _ := 12

private def exIIDay1Dispatch (e₁ : ℝ) : MarketDispatch (Fin 2) Unit 1 where
  prod g _ := if (g : ℕ) = 0 then e₁ else 0; demand _ _ := 0; charge _ := e₁; energy _ := e₁

private def exIIDay1Dual (p₁ muLo₀ muLo₁ : ℝ) : FreeMarketDual (Fin 2) Unit 1 where
  price _ := p₁; muLo g _ := if (g : ℕ) = 0 then muLo₀ else muLo₁; muHi _ _ := 0
  chiLo _ _ := 0; chiHi _ _ := 12 - p₁; rho _ := p₁; nuLo _ := 0; nuHi _ := 0

private def exIIDay2Primal (init₂ p₀ : ℝ) : RestoredDay2Primal (Fin 2) Unit 1 where
  initVar := init₂
  dispatch :=
    { prod := fun g _ ↦ if (g : ℕ) = 0 then p₀ else 0, demand := fun _ _ ↦ 3,
      charge := fun _ ↦ p₀ - 3, energy := fun _ ↦ init₂ + p₀ - 3 }

private def exIIDay2Dual (p₂ nuLo₀ muHi₀ : ℝ) : FreeMarketDual (Fin 2) Unit 1 where
  price _ := p₂; muLo g _ := if (g : ℕ) = 0 then 0 else 9 - p₂
  muHi g _ := if (g : ℕ) = 0 then muHi₀ else 0
  chiLo _ _ := 0; chiHi _ _ := 12 - p₂; rho _ := p₂; nuLo _ := nuLo₀; nuHi _ := 0

private lemma exII_day1_kkt (e₁ p₁ muLo₀ muLo₁ : ℝ) (he₀ : 0 ≤ e₁) (he₂ : e₁ ≤ 2)
    (h0 : 0 ≤ muLo₀) (h1 : 0 ≤ muLo₁) (hg₀ : 5 - muLo₀ - p₁ = 0) (hg₁ : 10 - muLo₁ - p₁ = 0)
    (hc₀ : e₁ * muLo₀ = 0) :
    IsRestoredDay1KKT (restoredDay1Market exIIMarket 1 (by omega)) p₁
      (exIIDay1Dispatch e₁) (exIIDay1Dual p₁ muLo₀ muLo₁) := by
  rw [isRestoredDay1KKT_iff, isFreePrimalFeasible_iff, isEnergyBalanced_iff, isUnitBounded_iff,
    isFreeStorageFeasible_iff, isRestoredDay1DualFeasible_iff, isFreeCompSlack_iff]
  refine ⟨⟨fun t ↦ by fin_cases t; simp [exIIDay1Dispatch],
    ⟨fun g t ↦ by
      fin_cases g <;> fin_cases t
      · dsimp only [restoredDay1Market, exIIDay1Dispatch, exIIMarket]; exact ⟨he₀, he₂⟩
      · simp [restoredDay1Market, exIIDay1Dispatch, exIIMarket],
     fun l t ↦ by
      fin_cases l; fin_cases t; simp [restoredDay1Market, exIIDay1Dispatch, exIIMarket]⟩,
    ⟨fun t ↦ by
      fin_cases t; rw [MarketDispatch.toStorageDispatch_energy]
      dsimp only [restoredDay1Market, exIIDay1Dispatch, exIIMarket]; exact ⟨he₀, by linarith⟩,
     fun t _ ↦ by fin_cases t; simp [restoredDay1Market, exIIDay1Dispatch, exIIMarket],
     fun t t' htt' ↦ by fin_cases t; fin_cases t'; simp at htt'⟩⟩,
    ⟨fun g t ↦ by
      fin_cases g <;> fin_cases t <;>
        simp only [restoredDay1Market, exIIDay1Dual, exIIMarket, Fin.castLE_mk, Fin.mk_one,
          Fin.val_one, one_ne_zero, ↓reduceIte, add_zero] <;> assumption,
     fun l t ↦ by
      fin_cases l; fin_cases t; simp [restoredDay1Market, exIIDay1Dual, exIIMarket]; ring,
     fun t ↦ by fin_cases t; simp [exIIDay1Dual],
     fun t t' htt' ↦ by fin_cases t; fin_cases t'; simp at htt',
     fun t _ ↦ by fin_cases t; simp [exIIDay1Dual],
     fun g t ↦ by
      fin_cases g <;> fin_cases t <;>
        simp only [exIIDay1Dual, Fin.mk_one, Fin.val_one, one_ne_zero, ↓reduceIte, le_refl,
          and_true] <;> assumption,
     fun l t ↦ by
      fin_cases l; fin_cases t; simp only [exIIDay1Dual, le_refl, true_and]; linarith,
     fun t ↦ by fin_cases t; simp [exIIDay1Dual]⟩,
    ⟨fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [exIIDay1Dispatch, exIIDay1Dual, hc₀],
     fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [exIIDay1Dispatch, exIIDay1Dual],
     fun l t ↦ by fin_cases l; fin_cases t; simp [exIIDay1Dispatch, exIIDay1Dual],
     fun l t ↦ by
      fin_cases l; fin_cases t
      simp [restoredDay1Market, exIIDay1Dispatch, exIIDay1Dual, exIIMarket],
     fun t ↦ by fin_cases t; simp [exIIDay1Dispatch, exIIDay1Dual],
     fun t ↦ by fin_cases t; simp [exIIDay1Dispatch, exIIDay1Dual]⟩⟩

private lemma exII_day2_primal_feas (init₂ p₀ : ℝ) (hi₀ : 0 ≤ init₂) (hiS : init₂ ≤ 2.5)
    (hp₀ : 0 ≤ p₀) (hp₂ : p₀ ≤ 2) (he₀ : 0 ≤ init₂ + p₀ - 3) (_heS : init₂ + p₀ - 3 ≤ 2.5) :
    IsRestoredDay2PrimalFeasible exIIMarket 1 (exIIDay2Primal init₂ p₀) := by
  rw [isRestoredDay2PrimalFeasible_iff, isFreePrimalFeasible_iff, isEnergyBalanced_iff,
    isUnitBounded_iff, isFreeStorageFeasible_iff]
  refine ⟨hi₀, hiS,
    ⟨fun k ↦ by fin_cases k; simp [exIIDay2Primal],
     ⟨fun g k ↦ by
        fin_cases g <;> fin_cases k
        · dsimp only [exIIDay2Primal, exIIMarket]; exact ⟨hp₀, hp₂⟩
        · simp [exIIDay2Primal, exIIMarket],
      fun l k ↦ by fin_cases l; fin_cases k; simp [exIIDay2Primal, exIIMarket]⟩,
     ⟨fun k ↦ by
        fin_cases k; rw [MarketDispatch.toStorageDispatch_energy]
        dsimp only [restoredDay2Market, exIIDay2Primal, exIIMarket]
        exact ⟨by linarith, by linarith⟩,
      fun k _ ↦ by fin_cases k; simp [exIIDay2Primal, exIIMarket]; ring,
      fun k k' hkk' ↦ by fin_cases k; fin_cases k'; simp at hkk'⟩⟩⟩

/-- **Erratum 2 (`04b_solving_it.tex:29-33`)**: on Illustrative Example II (`T = 2, H = 1,
\overline{S} = 2.5, E^{\mathrm{init}} = 0, c_2 = 5`), if Day 2 uses the uncorrected objective
`buggyDay2Obj` (adding `+ e_H c_2` instead of subtracting it) at the full-horizon optimum
`r₂.initVar = 1`, then:
1. any KKT dual `ζ₂` for `buggyDay2Obj` satisfies `ζ₂.rho 0 = -5 ≠ 5`, violating
   `\label{eq:restored_rel_d2}` and failing `IsFreeKKT` on the combined horizon; and
2. `r₂` with `r₂.initVar = 1` is not even primal optimal for `buggyDay2Obj`. -/
theorem erratum2_buggy_day2_wrong_price_sign :
    ∃ (M : EnergyMarket (Fin 2) Unit 2) (x₁ : MarketDispatch (Fin 2) Unit 1)
      (ζ₁ : FreeMarketDual (Fin 2) Unit 1) (r₂ : RestoredDay2Primal (Fin 2) Unit 1),
      IsNonnegBounds M ∧ M.storageCap = 2.5 ∧ M.initEnergy = 0 ∧
      x₁.energy ⟨0, Nat.one_pos⟩ = 1 ∧ r₂.initVar = 1 ∧
      IsRestoredDay1KKT (restoredDay1Market M 1 (by omega)) 5 x₁ ζ₁ ∧
      (∀ ζ₂ : FreeMarketDual (Fin 2) Unit 1, IsBuggyDay2KKT M 1 5 r₂ ζ₂ →
        ζ₂.rho ⟨0, Nat.one_pos⟩ = -5 ∧ ζ₂.rho ⟨0, Nat.one_pos⟩ ≠ 5 ∧
        ¬ IsRestoredDay2DualFeasible M 1 5 ζ₂ ∧
        ¬ IsFreeKKT M (restoredCombineDispatch x₁ r₂.dispatch) (restoredCombineDual ζ₁ ζ₂)) ∧
      ¬ IsBuggyDay2Optimal M 1 5 r₂ := by
  have hb : IsNonnegBounds exIIMarket := by
    rw [isNonnegBounds_iff]
    refine ⟨by norm_num [exIIMarket], by norm_num [exIIMarket], by norm_num [exIIMarket],
      fun g t ↦ by norm_num [exIIMarket], fun l t ↦ ?_⟩
    fin_cases t <;> norm_num [exIIMarket]
  refine ⟨exIIMarket, exIIDay1Dispatch 1, exIIDay1Dual 5 0 5, exIIDay2Primal 1 2,
    hb, rfl, rfl, rfl, rfl,
    exII_day1_kkt 1 5 0 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_⟩
  · intro ζ₂ hbkkt
    have hbd := (isBuggyDay2KKT_iff.mp hbkkt).2.1
    have hrho : ζ₂.rho ⟨0, Nat.one_pos⟩ = -5 := by
      have h := (isBuggyDay2DualFeasible_iff.mp hbd).2 Nat.one_pos; linarith
    refine ⟨hrho, by linarith, fun hrd ↦ ?_, fun hfkkt ↦ ?_⟩
    · have h := (isRestoredDay2DualFeasible_iff.mp hrd).2 Nat.one_pos; linarith
    · have hlink := (isFreeKKT_iff.mp hfkkt).2.1.timelink
        (t := ⟨0, by decide⟩) (t' := ⟨1, by decide⟩) rfl
      simp only [restoredCombineDual, show (0 : ℕ) < 1 by decide, Nat.lt_irrefl 1,
        ↓reduceDIte, Nat.sub_self, exIIDay1Dual] at hlink
      linarith
  · intro hopt
    have hle := (isBuggyDay2Optimal_iff.mp hopt).2 (exIIDay2Primal 2.5 0.5)
      (exII_day2_primal_feas 2.5 0.5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
    simp only [buggyDay2Obj_apply, socialWelfare_def, exIIDay2Primal, restoredDay2Market,
      exIIMarket, Fintype.sum_unique, Fin.sum_univ_two] at hle
    norm_num at hle

/-- **Imperfect foresight infeasibility and inefficiency (`04b_solving_it.tex:41-43`)**:
on Illustrative Example II (`T = 2, H = 1, \overline{S} = 2.5, E^{\mathrm{init}} = 0`), when the
operator mispredicts `\rho_{H+1} = 3 \neq 5 = \rho_2^*`, Day 1 optimally chooses `e_1 = 0` while
Day 2 optimally chooses `r_2.\mathrm{initVar} = 1`, yielding a combined dispatch that is both
primal infeasible and primal suboptimal for `F(T)`. -/
theorem imperfect_foresight_infeasible_and_inefficient :
    ∃ (M : EnergyMarket (Fin 2) Unit 2) (rhoNext : ℝ) (x₁ : MarketDispatch (Fin 2) Unit 1)
      (ζ₁ : FreeMarketDual (Fin 2) Unit 1) (r₂ : RestoredDay2Primal (Fin 2) Unit 1)
      (ζ₂ : FreeMarketDual (Fin 2) Unit 1),
      M.storageCap = 2.5 ∧ M.initEnergy = 0 ∧ rhoNext ≠ 5 ∧
      IsRestoredDay1KKT (restoredDay1Market M 1 (by omega)) rhoNext x₁ ζ₁ ∧
      IsRestoredDay1Optimal (restoredDay1Market M 1 (by omega)) rhoNext x₁ ∧
      IsRestoredDay2KKT M 1
        (ζ₁.rho ⟨0, Nat.one_pos⟩ - ζ₁.nuLo ⟨0, Nat.one_pos⟩ + ζ₁.nuHi ⟨0, Nat.one_pos⟩)
        r₂ ζ₂ ∧
      IsRestoredDay2Optimal M 1
        (ζ₁.rho ⟨0, Nat.one_pos⟩ - ζ₁.nuLo ⟨0, Nat.one_pos⟩ + ζ₁.nuHi ⟨0, Nat.one_pos⟩)
        r₂ ∧
      r₂.initVar ≠ x₁.energy ⟨0, Nat.one_pos⟩ ∧
      ¬ IsFreePrimalFeasible M (restoredCombineDispatch x₁ r₂.dispatch) ∧
      ¬ IsFreePrimalOptimal M (restoredCombineDispatch x₁ r₂.dispatch) := by
  have hkkt₁ : IsRestoredDay1KKT (restoredDay1Market exIIMarket 1 (by omega)) 3
      (exIIDay1Dispatch 0) (exIIDay1Dual 3 2 7) :=
    exII_day1_kkt 0 3 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hc₂ : (exIIDay1Dual 3 2 7).rho ⟨0, Nat.one_pos⟩ -
      (exIIDay1Dual 3 2 7).nuLo ⟨0, Nat.one_pos⟩ +
      (exIIDay1Dual 3 2 7).nuHi ⟨0, Nat.one_pos⟩ = 3 := by
    simp [exIIDay1Dual]
  have hkkt₂ : IsRestoredDay2KKT exIIMarket 1 3 (exIIDay2Primal 1 2) (exIIDay2Dual 3 3 1) := by
    rw [isRestoredDay2KKT_iff, isRestoredDay2DualFeasible_iff, isFreeDualFeasible_iff,
      isFreeCompSlack_iff]
    refine ⟨exII_day2_primal_feas 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num),
      ⟨⟨fun g k ↦ by fin_cases g <;> fin_cases k <;> simp [exIIDay2Dual, exIIMarket]; norm_num,
        fun l k ↦ by fin_cases l; fin_cases k; simp [exIIDay2Dual, exIIMarket]; norm_num,
        fun k ↦ by fin_cases k; simp [exIIDay2Dual],
        fun k k' hkk' ↦ by fin_cases k; fin_cases k'; simp at hkk',
        fun k _ ↦ by fin_cases k; simp [exIIDay2Dual],
        fun g k ↦ by fin_cases g <;> fin_cases k <;> simp [exIIDay2Dual]; norm_num,
        fun l k ↦ by fin_cases l; fin_cases k; simp [exIIDay2Dual]; norm_num,
        fun k ↦ by fin_cases k; simp [exIIDay2Dual]⟩,
       fun _ ↦ by simp [exIIDay2Dual]⟩,
      ⟨fun g k ↦ by fin_cases g <;> fin_cases k <;> simp [exIIDay2Primal, exIIDay2Dual],
       fun g k ↦ by fin_cases g <;> fin_cases k <;> simp [exIIDay2Primal, exIIDay2Dual, exIIMarket],
       fun l k ↦ by fin_cases l; fin_cases k; simp [exIIDay2Primal, exIIDay2Dual],
       fun l k ↦ by fin_cases l; fin_cases k; simp [exIIDay2Primal, exIIDay2Dual, exIIMarket],
       fun k ↦ by fin_cases k; simp [exIIDay2Primal, exIIDay2Dual]; norm_num,
       fun k ↦ by fin_cases k; simp [exIIDay2Primal, exIIDay2Dual]⟩⟩
  have hinfeas : ¬ IsFreePrimalFeasible exIIMarket
      (restoredCombineDispatch (exIIDay1Dispatch 0) (exIIDay2Primal 1 2).dispatch) :=
    not_isFreePrimalFeasible_restoredCombineDispatch_of_ne Nat.one_pos (by decide)
      (isRestoredDay2KKT_iff.mp hkkt₂).1 (by simp [exIIDay1Dispatch, exIIDay2Primal])
  refine ⟨exIIMarket, 3, exIIDay1Dispatch 0, exIIDay1Dual 3 2 7, exIIDay2Primal 1 2,
    exIIDay2Dual 3 3 1, rfl, rfl, by norm_num, hkkt₁, hkkt₁.to_isRestoredDay1Optimal,
    by convert hkkt₂ using 2,
    by convert hkkt₂.to_isRestoredDay2Optimal (by decide) using 2,
    by simp [exIIDay1Dispatch, exIIDay2Primal], hinfeas,
    fun hopt ↦ hinfeas hopt.to_isFreePrimalFeasible⟩

end Erratum2AndForesight

end Papers.arxiv_2210_05305
