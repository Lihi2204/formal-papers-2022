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
public import Papers.arxiv_2210_05305.StorageDuality
public import Papers.arxiv_2210_05305.TimeZones

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Split-Horizon Market Clearing, Primal Equivalence, Dual Admissibility, and Weak Duals

Restriction and concatenation operators for decomposing a finite-horizon market clearing into Day 1
(terminal-constrained) and Day 2 (terminal-free) subproblems, primal optimality equivalence under
perfect foresight, admissibility of full-horizon KKT multipliers in the split-horizon formulation,
and the boundary-multiplier characterization of weak (non-dispatch-supporting) split-horizon
duals from `arXiv:2210.05305`, verified in Lean with standard axioms.

## Main declarations

- **Split-horizon market & dispatch operators**: `day1Market`, `day2Market`, `day1Dispatch`,
  `day2Dispatch`, `combineDispatch`, `combineDispatch_day1_day2`, `day1Dispatch_combineDispatch`,
  `day2Dispatch_combineDispatch`, `socialWelfare_eq_day1_add_day2`,
  `socialWelfare_combineDispatch`.
- **Split-horizon feasibility, optimality, and KKT**: `IsSplitPrimalFeasible`,
  `IsSplitPrimalOptimal`, `IsSplitKKT`, `splitPrice`,
  `isSplitPrimalFeasible_iff_free_and_energy`,
  `isSplitPrimalFeasible_iff_isConstrainedPrimalFeasible`.
- **Primal equivalence & erratum witness**: `lemma1_primal_equiv`, `lemma1_split_to_full`,
  `erratum1_split_optimal_set_ne_full_optimal_set`.
- **Dual admissibility**: `day1DualOfFull`, `day2DualOfFull`, `lemma2_admit_dual`,
  `lemma2_splitPrice_eq`, `IsSplitKKT.to_isSplitPrimalOptimal`, `lemma2_admit_dual_of_optimal`.
- **Weak duals**: `IsWeakDual`, `isWeakDual_iff_not_isStorageDispatchSupporting`,
  `exists_weakDual_storageDispatchSupporting_of_storageCap_zero`.

## Source correspondence

Corresponds to `sections/04_general_case.tex` and
`09_appendix.tex`:
- `\label{sec:def4}`: `day1Market`, `day2Market`, `day1Dispatch`, `day2Dispatch`,
  `combineDispatch`, `IsSplitPrimalFeasible`, `IsSplitPrimalOptimal`, `IsSplitKKT`, `splitPrice`.
- `\label{sec:primalequiv}`, `\label{ap:equivprimal}`:
  `lemma1_primal_equiv`, `lemma1_split_to_full`.
- `\label{lem:admitdual}`, `\label{ap:splitKKT}`:
  `day1DualOfFull`, `day2DualOfFull`, `lemma2_admit_dual`, `lemma2_splitPrice_eq`.
- `\label{def:dual}`: `IsWeakDual`, `isWeakDual_iff_not_isStorageDispatchSupporting`.

## Formalization Notes

1. **Set-equality overstatement in the proof of Lemma 1**: When the
   full-horizon problem admits multiple primal optima with distinct Day-1 terminal storage levels
   `e_H^*`, fixing `E^{\mathrm{end}} = e_H^*` restricts the split-horizon optimal set to those
   full-horizon optima whose period-`H` state equals `e_H^*`; `lemma1_primal_equiv` includes the
   exact endpoint agreement hypothesis, and `erratum1_split_optimal_set_ne_full_optimal_set`
   exhibits a two-period counterexample with `IsNonnegBounds M` and `0 < M.storageCap`.

## Formalization notes

- **Positive storage capacity in Definition 2**: The equivalence between the
  boundary multiplier inequalities and failure of storage dispatch support uses the tacit physical
  non-degeneracy assumption `0 < M.storageCap`; when `M.storageCap = 0`,
  `exists_weakDual_storageDispatchSupporting_of_storageCap_zero` records that `IsWeakDual` can hold
  while the singleton storage dispatch `{0}` remains supported.
-/

public section

namespace Papers.arxiv_2210_05305

/-! ### Split-horizon market operators and dispatch restriction/concatenation -/

section SplitOperators
variable {G L : Type*} {T : ℕ}

/-- Restriction of a market `M` of horizon `T` to the Day-1 horizon `H ≤ T`. -/
def day1Market (M : EnergyMarket G L T) (H : ℕ) (hHT : H ≤ T) : EnergyMarket G L H where
  storageCap := M.storageCap
  initEnergy := M.initEnergy
  genCap g t := M.genCap g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩
  loadCap l t := M.loadCap l ⟨t.1, lt_of_lt_of_le t.2 hHT⟩
  genCost g t := M.genCost g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩
  loadUtil l t := M.loadUtil l ⟨t.1, lt_of_lt_of_le t.2 hHT⟩

lemma day1Market_def (M : EnergyMarket G L T) (H : ℕ) (hHT : H ≤ T) :
    day1Market M H hHT =
      ⟨M.storageCap, M.initEnergy,
        fun g t ↦ M.genCap g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩,
        fun l t ↦ M.loadCap l ⟨t.1, lt_of_lt_of_le t.2 hHT⟩,
        fun g t ↦ M.genCost g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩,
        fun l t ↦ M.loadUtil l ⟨t.1, lt_of_lt_of_le t.2 hHT⟩⟩ := by rfl

@[simp, grind =] lemma day1Market_storageCap (M : EnergyMarket G L T) (H : ℕ) (hHT : H ≤ T) :
    (day1Market M H hHT).storageCap = M.storageCap := by rfl

@[simp, grind =] lemma day1Market_initEnergy (M : EnergyMarket G L T) (H : ℕ) (hHT : H ≤ T) :
    (day1Market M H hHT).initEnergy = M.initEnergy := by rfl

@[simp, grind =] lemma day1Market_genCap (M : EnergyMarket G L T) (H : ℕ) (hHT : H ≤ T)
    (g : G) (t : Fin H) :
    (day1Market M H hHT).genCap g t = M.genCap g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

@[simp, grind =] lemma day1Market_loadCap (M : EnergyMarket G L T) (H : ℕ) (hHT : H ≤ T)
    (l : L) (t : Fin H) :
    (day1Market M H hHT).loadCap l t = M.loadCap l ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

@[simp, grind =] lemma day1Market_genCost (M : EnergyMarket G L T) (H : ℕ) (hHT : H ≤ T)
    (g : G) (t : Fin H) :
    (day1Market M H hHT).genCost g t = M.genCost g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

@[simp, grind =] lemma day1Market_loadUtil (M : EnergyMarket G L T) (H : ℕ) (hHT : H ≤ T)
    (l : L) (t : Fin H) :
    (day1Market M H hHT).loadUtil l t = M.loadUtil l ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

/-- Restriction of a market `M` of horizon `T` to the Day-2 horizon `T - H` starting from
storage level `endEnergy`. -/
def day2Market (M : EnergyMarket G L T) (H : ℕ) (endEnergy : ℝ) :
    EnergyMarket G L (T - H) where
  storageCap := M.storageCap
  initEnergy := endEnergy
  genCap g t := M.genCap g ⟨H + t.1, by omega⟩
  loadCap l t := M.loadCap l ⟨H + t.1, by omega⟩
  genCost g t := M.genCost g ⟨H + t.1, by omega⟩
  loadUtil l t := M.loadUtil l ⟨H + t.1, by omega⟩

lemma day2Market_def (M : EnergyMarket G L T) (H : ℕ) (endEnergy : ℝ) :
    day2Market M H endEnergy =
      ⟨M.storageCap, endEnergy,
        fun g t ↦ M.genCap g ⟨H + t.1, by omega⟩,
        fun l t ↦ M.loadCap l ⟨H + t.1, by omega⟩,
        fun g t ↦ M.genCost g ⟨H + t.1, by omega⟩,
        fun l t ↦ M.loadUtil l ⟨H + t.1, by omega⟩⟩ := by rfl

@[simp, grind =] lemma day2Market_storageCap (M : EnergyMarket G L T) (H : ℕ) (endEnergy : ℝ) :
    (day2Market M H endEnergy).storageCap = M.storageCap := by rfl

@[simp, grind =] lemma day2Market_initEnergy (M : EnergyMarket G L T) (H : ℕ) (endEnergy : ℝ) :
    (day2Market M H endEnergy).initEnergy = endEnergy := by rfl

@[simp, grind =] lemma day2Market_genCap (M : EnergyMarket G L T) (H : ℕ) (endEnergy : ℝ)
    (g : G) (t : Fin (T - H)) :
    (day2Market M H endEnergy).genCap g t = M.genCap g ⟨H + t.1, by omega⟩ := by rfl

@[simp, grind =] lemma day2Market_loadCap (M : EnergyMarket G L T) (H : ℕ) (endEnergy : ℝ)
    (l : L) (t : Fin (T - H)) :
    (day2Market M H endEnergy).loadCap l t = M.loadCap l ⟨H + t.1, by omega⟩ := by rfl

@[simp, grind =] lemma day2Market_genCost (M : EnergyMarket G L T) (H : ℕ) (endEnergy : ℝ)
    (g : G) (t : Fin (T - H)) :
    (day2Market M H endEnergy).genCost g t = M.genCost g ⟨H + t.1, by omega⟩ := by rfl

@[simp, grind =] lemma day2Market_loadUtil (M : EnergyMarket G L T) (H : ℕ) (endEnergy : ℝ)
    (l : L) (t : Fin (T - H)) :
    (day2Market M H endEnergy).loadUtil l t = M.loadUtil l ⟨H + t.1, by omega⟩ := by rfl

/-- Restriction of a full-horizon dispatch `x` to the Day-1 horizon `H ≤ T`. -/
def day1Dispatch (x : MarketDispatch G L T) (H : ℕ) (hHT : H ≤ T) : MarketDispatch G L H where
  prod g t := x.prod g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩
  demand l t := x.demand l ⟨t.1, lt_of_lt_of_le t.2 hHT⟩
  charge t := x.charge ⟨t.1, lt_of_lt_of_le t.2 hHT⟩
  energy t := x.energy ⟨t.1, lt_of_lt_of_le t.2 hHT⟩

lemma day1Dispatch_def (x : MarketDispatch G L T) (H : ℕ) (hHT : H ≤ T) :
    day1Dispatch x H hHT =
      ⟨fun g t ↦ x.prod g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩,
        fun l t ↦ x.demand l ⟨t.1, lt_of_lt_of_le t.2 hHT⟩,
        fun t ↦ x.charge ⟨t.1, lt_of_lt_of_le t.2 hHT⟩,
        fun t ↦ x.energy ⟨t.1, lt_of_lt_of_le t.2 hHT⟩⟩ := by rfl

@[simp, grind =] lemma day1Dispatch_prod (x : MarketDispatch G L T) (H : ℕ) (hHT : H ≤ T)
    (g : G) (t : Fin H) :
    (day1Dispatch x H hHT).prod g t = x.prod g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

@[simp, grind =] lemma day1Dispatch_demand (x : MarketDispatch G L T) (H : ℕ) (hHT : H ≤ T)
    (l : L) (t : Fin H) :
    (day1Dispatch x H hHT).demand l t = x.demand l ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

@[simp, grind =] lemma day1Dispatch_charge (x : MarketDispatch G L T) (H : ℕ) (hHT : H ≤ T)
    (t : Fin H) :
    (day1Dispatch x H hHT).charge t = x.charge ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

@[simp, grind =] lemma day1Dispatch_energy (x : MarketDispatch G L T) (H : ℕ) (hHT : H ≤ T)
    (t : Fin H) :
    (day1Dispatch x H hHT).energy t = x.energy ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

/-- Restriction of a full-horizon dispatch `x` to the Day-2 horizon `T - H`. -/
def day2Dispatch (x : MarketDispatch G L T) (H : ℕ) : MarketDispatch G L (T - H) where
  prod g t := x.prod g ⟨H + t.1, by omega⟩
  demand l t := x.demand l ⟨H + t.1, by omega⟩
  charge t := x.charge ⟨H + t.1, by omega⟩
  energy t := x.energy ⟨H + t.1, by omega⟩

lemma day2Dispatch_def (x : MarketDispatch G L T) (H : ℕ) :
    day2Dispatch x H =
      ⟨fun g t ↦ x.prod g ⟨H + t.1, by omega⟩,
        fun l t ↦ x.demand l ⟨H + t.1, by omega⟩,
        fun t ↦ x.charge ⟨H + t.1, by omega⟩,
        fun t ↦ x.energy ⟨H + t.1, by omega⟩⟩ := by rfl

@[simp, grind =] lemma day2Dispatch_prod (x : MarketDispatch G L T) (H : ℕ)
    (g : G) (t : Fin (T - H)) :
    (day2Dispatch x H).prod g t = x.prod g ⟨H + t.1, by omega⟩ := by rfl

@[simp, grind =] lemma day2Dispatch_demand (x : MarketDispatch G L T) (H : ℕ)
    (l : L) (t : Fin (T - H)) :
    (day2Dispatch x H).demand l t = x.demand l ⟨H + t.1, by omega⟩ := by rfl

@[simp, grind =] lemma day2Dispatch_charge (x : MarketDispatch G L T) (H : ℕ)
    (t : Fin (T - H)) :
    (day2Dispatch x H).charge t = x.charge ⟨H + t.1, by omega⟩ := by rfl

@[simp, grind =] lemma day2Dispatch_energy (x : MarketDispatch G L T) (H : ℕ)
    (t : Fin (T - H)) :
    (day2Dispatch x H).energy t = x.energy ⟨H + t.1, by omega⟩ := by rfl

/-- Concatenation of a Day-1 dispatch `x₁` of length `H` and a Day-2 dispatch `x₂` of length
`T - H` into a full-horizon dispatch of length `T`. -/
def combineDispatch {H : ℕ} (x₁ : MarketDispatch G L H) (x₂ : MarketDispatch G L (T - H)) :
    MarketDispatch G L T where
  prod g t := if h : (t : ℕ) < H then x₁.prod g ⟨t.1, h⟩ else x₂.prod g ⟨t.1 - H, by omega⟩
  demand l t := if h : (t : ℕ) < H then x₁.demand l ⟨t.1, h⟩ else x₂.demand l ⟨t.1 - H, by omega⟩
  charge t := if h : (t : ℕ) < H then x₁.charge ⟨t.1, h⟩ else x₂.charge ⟨t.1 - H, by omega⟩
  energy t := if h : (t : ℕ) < H then x₁.energy ⟨t.1, h⟩ else x₂.energy ⟨t.1 - H, by omega⟩

lemma combineDispatch_def {H : ℕ} (x₁ : MarketDispatch G L H)
    (x₂ : MarketDispatch G L (T - H)) :
    combineDispatch x₁ x₂ =
      ⟨fun g t ↦ if h : (t : ℕ) < H then x₁.prod g ⟨t.1, h⟩ else x₂.prod g ⟨t.1 - H, by omega⟩,
        fun l t ↦
          if h : (t : ℕ) < H then x₁.demand l ⟨t.1, h⟩ else x₂.demand l ⟨t.1 - H, by omega⟩,
        fun t ↦ if h : (t : ℕ) < H then x₁.charge ⟨t.1, h⟩ else x₂.charge ⟨t.1 - H, by omega⟩,
        fun t ↦ if h : (t : ℕ) < H then x₁.energy ⟨t.1, h⟩ else x₂.energy ⟨t.1 - H, by omega⟩⟩ := by
  rfl

@[simp] lemma combineDispatch_prod_of_lt {H : ℕ} (x₁ : MarketDispatch G L H)
    (x₂ : MarketDispatch G L (T - H)) (g : G) {t : Fin T} (ht : (t : ℕ) < H) :
    (combineDispatch x₁ x₂).prod g t = x₁.prod g ⟨t.1, ht⟩ := by
  simp only [combineDispatch_def, ht, ↓reduceDIte]

@[simp] lemma combineDispatch_prod_of_ge {H : ℕ} (x₁ : MarketDispatch G L H)
    (x₂ : MarketDispatch G L (T - H)) (g : G) {t : Fin T} (ht : H ≤ (t : ℕ)) :
    (combineDispatch x₁ x₂).prod g t = x₂.prod g ⟨t.1 - H, by omega⟩ := by
  simp only [combineDispatch_def, not_lt_of_ge ht, ↓reduceDIte]

@[simp] lemma combineDispatch_demand_of_lt {H : ℕ} (x₁ : MarketDispatch G L H)
    (x₂ : MarketDispatch G L (T - H)) (l : L) {t : Fin T} (ht : (t : ℕ) < H) :
    (combineDispatch x₁ x₂).demand l t = x₁.demand l ⟨t.1, ht⟩ := by
  simp only [combineDispatch_def, ht, ↓reduceDIte]

@[simp] lemma combineDispatch_demand_of_ge {H : ℕ} (x₁ : MarketDispatch G L H)
    (x₂ : MarketDispatch G L (T - H)) (l : L) {t : Fin T} (ht : H ≤ (t : ℕ)) :
    (combineDispatch x₁ x₂).demand l t = x₂.demand l ⟨t.1 - H, by omega⟩ := by
  simp only [combineDispatch_def, not_lt_of_ge ht, ↓reduceDIte]

@[simp] lemma combineDispatch_charge_of_lt {H : ℕ} (x₁ : MarketDispatch G L H)
    (x₂ : MarketDispatch G L (T - H)) {t : Fin T} (ht : (t : ℕ) < H) :
    (combineDispatch x₁ x₂).charge t = x₁.charge ⟨t.1, ht⟩ := by
  simp only [combineDispatch_def, ht, ↓reduceDIte]

@[simp] lemma combineDispatch_charge_of_ge {H : ℕ} (x₁ : MarketDispatch G L H)
    (x₂ : MarketDispatch G L (T - H)) {t : Fin T} (ht : H ≤ (t : ℕ)) :
    (combineDispatch x₁ x₂).charge t = x₂.charge ⟨t.1 - H, by omega⟩ := by
  simp only [combineDispatch_def, not_lt_of_ge ht, ↓reduceDIte]

@[simp] lemma combineDispatch_energy_of_lt {H : ℕ} (x₁ : MarketDispatch G L H)
    (x₂ : MarketDispatch G L (T - H)) {t : Fin T} (ht : (t : ℕ) < H) :
    (combineDispatch x₁ x₂).energy t = x₁.energy ⟨t.1, ht⟩ := by
  simp only [combineDispatch_def, ht, ↓reduceDIte]

@[simp] lemma combineDispatch_energy_of_ge {H : ℕ} (x₁ : MarketDispatch G L H)
    (x₂ : MarketDispatch G L (T - H)) {t : Fin T} (ht : H ≤ (t : ℕ)) :
    (combineDispatch x₁ x₂).energy t = x₂.energy ⟨t.1 - H, by omega⟩ := by
  simp only [combineDispatch_def, not_lt_of_ge ht, ↓reduceDIte]

/-- Concatenating the Day-1 and Day-2 restrictions of a dispatch `x` recovers `x`. -/
@[simp] theorem combineDispatch_day1_day2 (x : MarketDispatch G L T) (H : ℕ) (hHT : H ≤ T) :
    combineDispatch (day1Dispatch x H hHT) (day2Dispatch x H) = x := by
  refine MarketDispatch.ext (funext₂ fun g t ↦ ?_) (funext₂ fun l t ↦ ?_)
    (funext fun t ↦ ?_) (funext fun t ↦ ?_)
  · by_cases h : (t : ℕ) < H
    · simp [h]
    · simp only [combineDispatch_prod_of_ge _ _ _ (not_lt.mp h), day2Dispatch_prod]
      congr 1; ext; dsimp; omega
  · by_cases h : (t : ℕ) < H
    · simp [h]
    · simp only [combineDispatch_demand_of_ge _ _ _ (not_lt.mp h), day2Dispatch_demand]
      congr 1; ext; dsimp; omega
  · by_cases h : (t : ℕ) < H
    · simp [h]
    · simp only [combineDispatch_charge_of_ge _ _ (not_lt.mp h), day2Dispatch_charge]
      congr 1; ext; dsimp; omega
  · by_cases h : (t : ℕ) < H
    · simp [h]
    · simp only [combineDispatch_energy_of_ge _ _ (not_lt.mp h), day2Dispatch_energy]
      congr 1; ext; dsimp; omega

/-- Restricting a combined dispatch to Day 1 recovers its first component. -/
@[simp] theorem day1Dispatch_combineDispatch {H : ℕ} (x₁ : MarketDispatch G L H)
    (x₂ : MarketDispatch G L (T - H)) (hHT : H ≤ T) :
    day1Dispatch (combineDispatch x₁ x₂) H hHT = x₁ := by
  refine MarketDispatch.ext (funext₂ fun g t ↦ ?_) (funext₂ fun l t ↦ ?_)
    (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;> simp [t.2]

/-- Restricting a combined dispatch to Day 2 recovers its second component. -/
@[simp] theorem day2Dispatch_combineDispatch {H : ℕ} (x₁ : MarketDispatch G L H)
    (x₂ : MarketDispatch G L (T - H)) :
    day2Dispatch (combineDispatch x₁ x₂) H = x₂ := by
  refine MarketDispatch.ext (funext₂ fun g t ↦ ?_) (funext₂ fun l t ↦ ?_)
    (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;> simp [show H ≤ H + (t : ℕ) by omega]

private lemma sum_fin_split {H : ℕ} (hHT : H ≤ T) (f : Fin T → ℝ) :
    (∑ t : Fin T, f t) =
      (∑ t : Fin H, f ⟨t.1, lt_of_lt_of_le t.2 hHT⟩) +
        (∑ t : Fin (T - H), f ⟨H + t.1, by omega⟩) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hHT
  rw [Fin.sum_univ_add]
  congr 1
  refine Finset.sum_bij (fun (t : Fin K) _ ↦ (⟨t.1, by omega⟩ : Fin (H + K - H)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hab ↦ Fin.ext (congrArg (Fin.val (n := H + K - H)) hab))
    (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Total social welfare decomposes additively into Day-1 and Day-2 social welfare. -/
theorem socialWelfare_eq_day1_add_day2 [Fintype G] [Fintype L]
    (M : EnergyMarket G L T) (x : MarketDispatch G L T) (H : ℕ) (hHT : H ≤ T)
    (endEnergy : ℝ) :
    socialWelfare M x =
      socialWelfare (day1Market M H hHT) (day1Dispatch x H hHT) +
        socialWelfare (day2Market M H endEnergy) (day2Dispatch x H) := by
  rw [socialWelfare_def, socialWelfare_def, socialWelfare_def, sum_fin_split hHT]
  rfl

/-- Social welfare of a combined dispatch equals the sum of Day-1 and Day-2 welfares. -/
theorem socialWelfare_combineDispatch [Fintype G] [Fintype L]
    (M : EnergyMarket G L T) (H : ℕ) (hHT : H ≤ T) (endEnergy : ℝ)
    (x₁ : MarketDispatch G L H) (x₂ : MarketDispatch G L (T - H)) :
    socialWelfare M (combineDispatch x₁ x₂) =
      socialWelfare (day1Market M H hHT) x₁ + socialWelfare (day2Market M H endEnergy) x₂ := by
  rw [socialWelfare_eq_day1_add_day2 M (combineDispatch x₁ x₂) H hHT endEnergy,
    day1Dispatch_combineDispatch x₁ x₂ hHT, day2Dispatch_combineDispatch x₁ x₂]

end SplitOperators

/-! ### Split-horizon feasibility, optimality, and KKT conditions -/

section SplitFormulation
variable {G L : Type*} {H T : ℕ}

/-- Primal feasibility of a full-horizon dispatch `x` for the split-horizon problem with Day-1
horizon `H ≤ T` and Day-1 terminal storage target `endEnergy`. -/
def IsSplitPrimalFeasible [Fintype G] [Fintype L] (M : EnergyMarket G L T) (H : ℕ)
    (hHT : H ≤ T) (endEnergy : ℝ) (x : MarketDispatch G L T) : Prop :=
  IsConstrainedPrimalFeasible (day1Market M H hHT) endEnergy (day1Dispatch x H hHT) ∧
    IsFreePrimalFeasible (day2Market M H endEnergy) (day2Dispatch x H)

lemma isSplitPrimalFeasible_def [Fintype G] [Fintype L] (M : EnergyMarket G L T) (H : ℕ)
    (hHT : H ≤ T) (endEnergy : ℝ) (x : MarketDispatch G L T) :
    IsSplitPrimalFeasible M H hHT endEnergy x =
      (IsConstrainedPrimalFeasible (day1Market M H hHT) endEnergy (day1Dispatch x H hHT) ∧
        IsFreePrimalFeasible (day2Market M H endEnergy) (day2Dispatch x H)) := by rfl

/-- Primal optimality of `x` for the split-horizon problem with Day-1 horizon `H ≤ T` and Day-1
terminal storage target `endEnergy`. -/
def IsSplitPrimalOptimal [Fintype G] [Fintype L] (M : EnergyMarket G L T) (H : ℕ)
    (hHT : H ≤ T) (endEnergy : ℝ) (x : MarketDispatch G L T) : Prop :=
  IsSplitPrimalFeasible M H hHT endEnergy x ∧
    ∀ x', IsSplitPrimalFeasible M H hHT endEnergy x' → socialWelfare M x' ≤ socialWelfare M x

lemma isSplitPrimalOptimal_def [Fintype G] [Fintype L] (M : EnergyMarket G L T) (H : ℕ)
    (hHT : H ≤ T) (endEnergy : ℝ) (x : MarketDispatch G L T) :
    IsSplitPrimalOptimal M H hHT endEnergy x =
      (IsSplitPrimalFeasible M H hHT endEnergy x ∧
        ∀ x', IsSplitPrimalFeasible M H hHT endEnergy x' →
          socialWelfare M x' ≤ socialWelfare M x) := by rfl

/-- Joint Karush–Kuhn–Tucker conditions for the split-horizon market-clearing problem. -/
def IsSplitKKT [Fintype G] [Fintype L] (M : EnergyMarket G L T) (H : ℕ)
    (hHT : H ≤ T) (endEnergy : ℝ) (x : MarketDispatch G L T)
    (ζ' : SplitMarketDual G L H T) : Prop :=
  IsConstrainedKKT (day1Market M H hHT) endEnergy (day1Dispatch x H hHT) ζ'.day1 ∧
    IsFreeKKT (day2Market M H endEnergy) (day2Dispatch x H) ζ'.day2

lemma isSplitKKT_def [Fintype G] [Fintype L] (M : EnergyMarket G L T) (H : ℕ)
    (hHT : H ≤ T) (endEnergy : ℝ) (x : MarketDispatch G L T)
    (ζ' : SplitMarketDual G L H T) :
    IsSplitKKT M H hHT endEnergy x ζ' =
      (IsConstrainedKKT (day1Market M H hHT) endEnergy (day1Dispatch x H hHT) ζ'.day1 ∧
        IsFreeKKT (day2Market M H endEnergy) (day2Dispatch x H) ζ'.day2) := by rfl

/-- Full-horizon hourly price profile assembled from a split-horizon dual `ζ'`. -/
def splitPrice (ζ' : SplitMarketDual G L H T) : Fin T → ℝ :=
  fun t ↦ if h : (t : ℕ) < H then ζ'.day1.price ⟨t.1, h⟩ else ζ'.day2.price ⟨t.1 - H, by omega⟩

lemma splitPrice_def (ζ' : SplitMarketDual G L H T) :
    splitPrice ζ' =
      (fun t : Fin T ↦ if h : (t : ℕ) < H then ζ'.day1.price ⟨t.1, h⟩
        else ζ'.day2.price ⟨t.1 - H, by omega⟩) := by rfl

@[simp] lemma splitPrice_of_lt (ζ' : SplitMarketDual G L H T) {t : Fin T} (ht : (t : ℕ) < H) :
    splitPrice ζ' t = ζ'.day1.price ⟨t.1, ht⟩ := by
  simp only [splitPrice_def, ht, ↓reduceDIte]

@[simp] lemma splitPrice_of_ge (ζ' : SplitMarketDual G L H T) {t : Fin T} (ht : H ≤ (t : ℕ)) :
    splitPrice ζ' t = ζ'.day2.price ⟨t.1 - H, by omega⟩ := by
  simp only [splitPrice_def, not_lt_of_ge ht, ↓reduceDIte]

section
variable [Fintype G] [Fintype L] {hHT : H ≤ T} {M : EnergyMarket G L T} {endEnergy : ℝ}
  {x : MarketDispatch G L T} {ζ' : SplitMarketDual G L H T}

@[simp, grind =] lemma isSplitPrimalFeasible_iff :
    IsSplitPrimalFeasible M H hHT endEnergy x ↔
      IsConstrainedPrimalFeasible (day1Market M H hHT) endEnergy (day1Dispatch x H hHT) ∧
        IsFreePrimalFeasible (day2Market M H endEnergy) (day2Dispatch x H) := by
  rw [isSplitPrimalFeasible_def]

lemma IsSplitPrimalFeasible.day1 (h : IsSplitPrimalFeasible M H hHT endEnergy x) :
    IsConstrainedPrimalFeasible (day1Market M H hHT) endEnergy (day1Dispatch x H hHT) := by
  exact h.1

lemma IsSplitPrimalFeasible.day2 (h : IsSplitPrimalFeasible M H hHT endEnergy x) :
    IsFreePrimalFeasible (day2Market M H endEnergy) (day2Dispatch x H) := by
  exact h.2

@[simp, grind =] lemma isSplitPrimalOptimal_iff :
    IsSplitPrimalOptimal M H hHT endEnergy x ↔
      IsSplitPrimalFeasible M H hHT endEnergy x ∧
        ∀ x', IsSplitPrimalFeasible M H hHT endEnergy x' →
          socialWelfare M x' ≤ socialWelfare M x := by
  rw [isSplitPrimalOptimal_def]

lemma IsSplitPrimalOptimal.to_isSplitPrimalFeasible
    (h : IsSplitPrimalOptimal M H hHT endEnergy x) :
    IsSplitPrimalFeasible M H hHT endEnergy x := by exact h.1

lemma IsSplitPrimalOptimal.le_socialWelfare
    (h : IsSplitPrimalOptimal M H hHT endEnergy x) {x' : MarketDispatch G L T}
    (hx' : IsSplitPrimalFeasible M H hHT endEnergy x') :
    socialWelfare M x' ≤ socialWelfare M x := by exact h.2 x' hx'

@[simp, grind =] lemma isSplitKKT_iff :
    IsSplitKKT M H hHT endEnergy x ζ' ↔
      IsConstrainedKKT (day1Market M H hHT) endEnergy (day1Dispatch x H hHT) ζ'.day1 ∧
        IsFreeKKT (day2Market M H endEnergy) (day2Dispatch x H) ζ'.day2 := by
  rw [isSplitKKT_def]

lemma IsSplitKKT.day1 (h : IsSplitKKT M H hHT endEnergy x ζ') :
    IsConstrainedKKT (day1Market M H hHT) endEnergy (day1Dispatch x H hHT) ζ'.day1 := by
  exact h.1

lemma IsSplitKKT.day2 (h : IsSplitKKT M H hHT endEnergy x ζ') :
    IsFreeKKT (day2Market M H endEnergy) (day2Dispatch x H) ζ'.day2 := by
  exact h.2

/-- Split-horizon primal feasibility (`0 < H ≤ T`) is equivalent to full-horizon free primal
feasibility together with the Day-1 terminal storage level `x.energy (H - 1) = endEnergy`. -/
theorem isSplitPrimalFeasible_iff_free_and_energy (hH : 0 < H) (hHT : H ≤ T) :
    IsSplitPrimalFeasible M H hHT endEnergy x ↔
      IsFreePrimalFeasible M x ∧
        x.energy ⟨H - 1, lt_of_lt_of_le (Nat.sub_lt hH Nat.one_pos) hHT⟩ = endEnergy := by
  rw [isSplitPrimalFeasible_iff, isConstrainedPrimalFeasible_iff, isFreePrimalFeasible_iff,
    isFreePrimalFeasible_iff, isConstrainedStorageFeasible_iff, isFreeStorageFeasible_iff,
    isFreeStorageFeasible_iff, isFreeStorageFeasible_iff,
    isEnergyBalanced_iff, isEnergyBalanced_iff, isEnergyBalanced_iff,
    isUnitBounded_iff, isUnitBounded_iff, isUnitBounded_iff]
  simp only [day1Market_storageCap, day1Market_initEnergy, day1Market_genCap, day1Market_loadCap,
    day2Market_storageCap, day2Market_initEnergy, day2Market_genCap, day2Market_loadCap,
    day1Dispatch_prod, day1Dispatch_demand, day1Dispatch_charge, day1Dispatch_energy,
    day2Dispatch_prod, day2Dispatch_demand, day2Dispatch_charge, day2Dispatch_energy,
    MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
  let tH : Fin T := ⟨H - 1, lt_of_lt_of_le (Nat.sub_lt hH Nat.one_pos) hHT⟩
  constructor
  · rintro ⟨⟨hbal1, ⟨hp1, hd1⟩, ⟨heb1, he0_1, hesucc1⟩, hend1⟩,
      ⟨hbal2, ⟨hp2, hd2⟩, heb2, he0_2, hesucc2⟩⟩
    have hendH : x.energy tH = endEnergy :=
      hend1 ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ (Nat.sub_add_cancel hH)
    refine ⟨⟨fun t ↦ ?_, ⟨fun g t ↦ ?_, fun l t ↦ ?_⟩,
      fun t ↦ ?_, fun t ht0 ↦ ?_, fun t t' htt' ↦ ?_⟩, hendH⟩
    · by_cases ht : (t : ℕ) < H
      · exact hbal1 ⟨t.1, ht⟩
      · have hge : H ≤ (t : ℕ) := not_lt.mp ht
        have hteq : (⟨H + (t.1 - H), by omega⟩ : Fin T) = t := Fin.ext (by dsimp; omega)
        simpa [hteq] using hbal2 ⟨t.1 - H, by omega⟩
    · by_cases ht : (t : ℕ) < H
      · exact hp1 g ⟨t.1, ht⟩
      · have hge : H ≤ (t : ℕ) := not_lt.mp ht
        have hteq : (⟨H + (t.1 - H), by omega⟩ : Fin T) = t := Fin.ext (by dsimp; omega)
        simpa [hteq] using hp2 g ⟨t.1 - H, by omega⟩
    · by_cases ht : (t : ℕ) < H
      · exact hd1 l ⟨t.1, ht⟩
      · have hge : H ≤ (t : ℕ) := not_lt.mp ht
        have hteq : (⟨H + (t.1 - H), by omega⟩ : Fin T) = t := Fin.ext (by dsimp; omega)
        simpa [hteq] using hd2 l ⟨t.1 - H, by omega⟩
    · by_cases ht : (t : ℕ) < H
      · exact heb1 ⟨t.1, ht⟩
      · have hge : H ≤ (t : ℕ) := not_lt.mp ht
        have hteq : (⟨H + (t.1 - H), by omega⟩ : Fin T) = t := Fin.ext (by dsimp; omega)
        simpa [hteq] using heb2 ⟨t.1 - H, by omega⟩
    · exact he0_1 ⟨t.1, by omega⟩ ht0
    · by_cases ht' : (t' : ℕ) < H
      · exact hesucc1 ⟨t.1, by omega⟩ ⟨t'.1, ht'⟩ htt'
      · by_cases ht : (t : ℕ) < H
        · have ht_eq : t = tH := Fin.ext (by dsimp [tH]; omega)
          have ht'_eq : (⟨H + 0, by omega⟩ : Fin T) = t' := Fin.ext (by dsimp; omega)
          have h0 := he0_2 ⟨0, by omega⟩ rfl
          rw [ht'_eq, ← hendH, ← ht_eq] at h0
          exact h0
        · have ht_eq : (⟨H + (t.1 - H), by omega⟩ : Fin T) = t := Fin.ext (by dsimp; omega)
          have ht'_eq : (⟨H + (t'.1 - H), by omega⟩ : Fin T) = t' := Fin.ext (by dsimp; omega)
          have hs2 := hesucc2 ⟨t.1 - H, by omega⟩ ⟨t'.1 - H, by omega⟩ (by dsimp; omega)
          simpa [ht_eq, ht'_eq] using hs2
  · rintro ⟨⟨hbal, ⟨hp, hd⟩, heb, he0, hesucc⟩, hendH⟩
    refine ⟨⟨fun t ↦ hbal _, ⟨fun g t ↦ hp g _, fun l t ↦ hd l _⟩,
      ⟨fun t ↦ heb _, fun t ht0 ↦ he0 _ ht0, fun t t' htt' ↦ hesucc _ _ htt'⟩,
        fun t ht ↦ ?_⟩,
      ⟨fun t ↦ hbal _, ⟨fun g t ↦ hp g _, fun l t ↦ hd l _⟩,
        fun t ↦ heb _, fun t ht0 ↦ ?_, fun t t' htt' ↦ hesucc _ _ (by dsimp; omega)⟩⟩
    · have hteq : (⟨t.1, lt_of_lt_of_le t.2 hHT⟩ : Fin T) = tH := Fin.ext (by dsimp [tH]; omega)
      rw [hteq]; exact hendH
    · have ht0' : (⟨H + t.1, by omega⟩ : Fin T) = ⟨H, by omega⟩ := Fin.ext (by dsimp; omega)
      have hs := hesucc tH ⟨H, by omega⟩ (by dsimp [tH]; omega)
      rw [ht0', hs, hendH]

/-- When `H = T`, split-horizon primal feasibility coincides with constrained primal feasibility
on the full horizon. -/
theorem isSplitPrimalFeasible_iff_isConstrainedPrimalFeasible (hT : 0 < T) :
    IsSplitPrimalFeasible M T le_rfl endEnergy x ↔
      IsConstrainedPrimalFeasible M endEnergy x := by
  rw [isSplitPrimalFeasible_iff_free_and_energy hT le_rfl,
    isConstrainedPrimalFeasible_iff_free_and_end]
  refine ⟨fun ⟨hf, he⟩ ↦ ⟨hf, fun t ht ↦ ?_⟩, fun ⟨hf, he⟩ ↦ ⟨hf, he _ (Nat.sub_add_cancel hT)⟩⟩
  have hteq : t = ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
  rw [hteq]; exact he

end

end SplitFormulation

/-! ### Lemma 1: Primal optimality equivalence and set-equality erratum -/

section Lemma1
variable {G L : Type*} [Fintype G] [Fintype L] {T : ℕ}

/-- **Lemma 1**: Given any full-horizon primal optimum `xStar`, a
full-horizon dispatch `x` sharing the same Day-1 terminal storage level `x.energy (H - 1) =
xStar.energy (H - 1)` is free primal optimal for the full horizon if and only if it is primal
optimal for the split-horizon problem with `endEnergy = xStar.energy (H - 1)`. -/
theorem lemma1_primal_equiv {M : EnergyMarket G L T} {H : ℕ} (hH : 0 < H) (hHT : H ≤ T)
    {xStar : MarketDispatch G L T} (hxStar : IsFreePrimalOptimal M xStar) :
    ∀ x,
      x.energy ⟨H - 1, lt_of_lt_of_le (Nat.sub_lt hH Nat.one_pos) hHT⟩ =
        xStar.energy ⟨H - 1, lt_of_lt_of_le (Nat.sub_lt hH Nat.one_pos) hHT⟩ →
      (IsFreePrimalOptimal M x ↔
        IsSplitPrimalOptimal M H hHT
          (xStar.energy ⟨H - 1, lt_of_lt_of_le (Nat.sub_lt hH Nat.one_pos) hHT⟩) x) := by
  let eH := xStar.energy ⟨H - 1, lt_of_lt_of_le (Nat.sub_lt hH Nat.one_pos) hHT⟩
  intro x hx_end
  constructor
  · intro hx
    rw [isSplitPrimalOptimal_iff, isSplitPrimalFeasible_iff_free_and_energy hH hHT]
    refine ⟨⟨hx.to_isFreePrimalFeasible, hx_end⟩, fun x' hx' ↦ ?_⟩
    rw [isSplitPrimalFeasible_iff_free_and_energy hH hHT] at hx'
    exact hx.le_socialWelfare hx'.1
  · intro hx
    rw [isFreePrimalOptimal_iff]
    have hx_free : IsFreePrimalFeasible M x :=
      ((isSplitPrimalFeasible_iff_free_and_energy hH hHT).mp hx.to_isSplitPrimalFeasible).1
    have hxStar_split : IsSplitPrimalFeasible M H hHT eH xStar :=
      (isSplitPrimalFeasible_iff_free_and_energy hH hHT).mpr
        ⟨hxStar.to_isFreePrimalFeasible, rfl⟩
    refine ⟨hx_free, fun x' hx' ↦
      (hxStar.le_socialWelfare hx').trans (hx.le_socialWelfare hxStar_split)⟩

/-- Every split-horizon primal optimum under perfect foresight `endEnergy = xStar.energy (H - 1)`
is also a full-horizon free primal optimum. -/
theorem lemma1_split_to_full {M : EnergyMarket G L T} {H : ℕ} (hH : 0 < H) (hHT : H ≤ T)
    {xStar : MarketDispatch G L T} (hxStar : IsFreePrimalOptimal M xStar)
    {x' : MarketDispatch G L T}
    (hx' : IsSplitPrimalOptimal M H hHT
      (xStar.energy ⟨H - 1, lt_of_lt_of_le (Nat.sub_lt hH Nat.one_pos) hHT⟩) x') :
    IsFreePrimalOptimal M x' := by
  have hx'_end :=
    ((isSplitPrimalFeasible_iff_free_and_energy hH hHT).mp hx'.to_isSplitPrimalFeasible).2
  exact (lemma1_primal_equiv hH hHT hxStar x' hx'_end).mpr hx'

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

/-- **Erratum 1 counterexample**: In a two-period market (`T = 2`,
`H = 1`) with `M.storageCap = 2 > 0`, both `x₁` (with `e₀ = 0`) and `x₂` (with `e₀ = 1`) are
full-horizon primal optima with social welfare `7`, yet `x₁` is not primal optimal (nor even
feasible) for the split-horizon problem with `endEnergy = x₂.energy 0 = 1`. -/
theorem erratum1_split_optimal_set_ne_full_optimal_set :
    ∃ (M : EnergyMarket Unit Unit 2) (x₁ x₂ : MarketDispatch Unit Unit 2),
      IsNonnegBounds M ∧
      0 < M.storageCap ∧
      IsFreePrimalOptimal M x₁ ∧
      IsFreePrimalOptimal M x₂ ∧
      ¬ IsSplitPrimalOptimal M 1 (by decide) (x₂.energy ⟨0, by decide⟩) x₁ ∧
      {x | IsSplitPrimalOptimal M 1 (by decide) (x₂.energy ⟨0, by decide⟩) x} ≠
        {x | IsFreePrimalOptimal M x} := by
  let M : EnergyMarket Unit Unit 2 :=
    { storageCap := 2
      initEnergy := 0
      genCap := fun _ _ ↦ 2
      loadCap := fun _ t ↦ if (t : ℕ) = 0 then 0 else 1
      genCost := fun _ _ ↦ 5
      loadUtil := fun _ _ ↦ 12 }
  let x₁ : MarketDispatch Unit Unit 2 :=
    { prod := fun _ t ↦ if (t : ℕ) = 0 then 0 else 1
      demand := fun _ t ↦ if (t : ℕ) = 0 then 0 else 1
      charge := fun _ ↦ 0
      energy := fun _ ↦ 0 }
  let x₂ : MarketDispatch Unit Unit 2 :=
    { prod := fun _ t ↦ if (t : ℕ) = 0 then 1 else 0
      demand := fun _ t ↦ if (t : ℕ) = 0 then 0 else 1
      charge := fun t ↦ if (t : ℕ) = 0 then 1 else -1
      energy := fun t ↦ if (t : ℕ) = 0 then 1 else 0 }
  have hbound : ∀ x', IsFreePrimalFeasible M x' → socialWelfare M x' ≤ 7 := by
    intro x' hx'
    rw [isFreePrimalFeasible_iff, isEnergyBalanced_iff, isUnitBounded_iff,
      isFreeStorageFeasible_iff] at hx'
    rcases hx' with ⟨hbal, ⟨_, hd⟩, heb, he0, hesucc⟩
    have hb0 := hbal ⟨0, by decide⟩
    have hb1 := hbal ⟨1, by decide⟩
    have hd0 := hd () ⟨0, by decide⟩
    have hd1 := hd () ⟨1, by decide⟩
    have he_init := he0 ⟨0, by decide⟩ rfl
    have he_step := hesucc ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
    have he1_nn := (heb ⟨1, by decide⟩).1
    rw [socialWelfare_def]
    simp [Fin.sum_univ_two, M, MarketDispatch.toStorageDispatch_energy,
      MarketDispatch.toStorageDispatch_charge] at hb0 hb1 hd0 hd1 he_init he_step he1_nn ⊢
    linarith
  have hx₁_feas : IsFreePrimalFeasible M x₁ := by
    rw [isFreePrimalFeasible_iff, isEnergyBalanced_iff, isUnitBounded_iff,
      isFreeStorageFeasible_iff]
    refine ⟨forall_fin2 ?_ ?_, ⟨fun _ ↦ forall_fin2 ?_ ?_, fun _ ↦ forall_fin2 ?_ ?_⟩,
      forall_fin2 ?_ ?_, forall_fin2 ?_ ?_, forall_fin2 ?_ ?_⟩
    all_goals try exact forall_fin2 (by simp [x₁]) (by simp [x₁])
    all_goals simp [M, x₁]
  have hx₂_feas : IsFreePrimalFeasible M x₂ := by
    rw [isFreePrimalFeasible_iff, isEnergyBalanced_iff, isUnitBounded_iff,
      isFreeStorageFeasible_iff]
    refine ⟨forall_fin2 ?_ ?_, ⟨fun _ ↦ forall_fin2 ?_ ?_, fun _ ↦ forall_fin2 ?_ ?_⟩,
      forall_fin2 ?_ ?_, forall_fin2 ?_ ?_, forall_fin2 ?_ ?_⟩
    all_goals try exact forall_fin2 (by simp [x₂]) (by simp [x₂])
    all_goals simp [M, x₂]
  have hw₁ : socialWelfare M x₁ = 7 := by
    rw [socialWelfare_def]; simp [Fin.sum_univ_two, M, x₁]; norm_num
  have hw₂ : socialWelfare M x₂ = 7 := by
    rw [socialWelfare_def]; simp [Fin.sum_univ_two, M, x₂]; norm_num
  have hnb : IsNonnegBounds M := by
    rw [isNonnegBounds_iff]
    refine ⟨by simp [M], by simp [M], by simp [M],
      fun _ ↦ forall_fin2 (by simp [M]) (by simp [M]),
      fun _ ↦ forall_fin2 (by simp [M]) (by simp [M])⟩
  have hx₁_opt : IsFreePrimalOptimal M x₁ :=
    isFreePrimalOptimal_iff.mpr ⟨hx₁_feas, fun x' hx' ↦ (hbound x' hx').trans_eq hw₁.symm⟩
  have hx₂_opt : IsFreePrimalOptimal M x₂ :=
    isFreePrimalOptimal_iff.mpr ⟨hx₂_feas, fun x' hx' ↦ (hbound x' hx').trans_eq hw₂.symm⟩
  have hnot : ¬ IsSplitPrimalOptimal M 1 (by decide) (x₂.energy ⟨0, by decide⟩) x₁ := by
    intro hsplit
    have hend :=
      ((isSplitPrimalFeasible_iff_free_and_energy (by decide : 0 < 1) (by decide : 1 ≤ 2)).mp
        hsplit.to_isSplitPrimalFeasible).2
    simp [x₁, x₂] at hend
  refine ⟨M, x₁, x₂, hnb, by simp [M], hx₁_opt, hx₂_opt, hnot, fun heq ↦ ?_⟩
  have hx₁_mem : x₁ ∈ {x | IsFreePrimalOptimal M x} := hx₁_opt
  rw [← heq] at hx₁_mem
  exact hnot hx₁_mem

end Lemma1

/-! ### Lemma 2: Admissibility of full-horizon duals in the split-horizon problem -/

section Lemma2
variable {G L : Type*} {T : ℕ}

/-- Restriction of a full-horizon free dual `ζ` to a Day-1 constrained market dual with terminal
multiplier `xiVal`. -/
def day1DualOfFull (ζ : FreeMarketDual G L T) (H : ℕ) (hHT : H ≤ T) (xiVal : ℝ) :
    ConstrainedMarketDual G L H where
  price t := ζ.price ⟨t.1, lt_of_lt_of_le t.2 hHT⟩
  muLo g t := ζ.muLo g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩
  muHi g t := ζ.muHi g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩
  chiLo l t := ζ.chiLo l ⟨t.1, lt_of_lt_of_le t.2 hHT⟩
  chiHi l t := ζ.chiHi l ⟨t.1, lt_of_lt_of_le t.2 hHT⟩
  rho t := ζ.rho ⟨t.1, lt_of_lt_of_le t.2 hHT⟩
  nuLo t := ζ.nuLo ⟨t.1, lt_of_lt_of_le t.2 hHT⟩
  nuHi t := ζ.nuHi ⟨t.1, lt_of_lt_of_le t.2 hHT⟩
  xi := xiVal

lemma day1DualOfFull_def (ζ : FreeMarketDual G L T) (H : ℕ) (hHT : H ≤ T) (xiVal : ℝ) :
    day1DualOfFull ζ H hHT xiVal =
      ⟨fun t ↦ ζ.price ⟨t.1, lt_of_lt_of_le t.2 hHT⟩,
        fun g t ↦ ζ.muLo g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩,
        fun g t ↦ ζ.muHi g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩,
        fun l t ↦ ζ.chiLo l ⟨t.1, lt_of_lt_of_le t.2 hHT⟩,
        fun l t ↦ ζ.chiHi l ⟨t.1, lt_of_lt_of_le t.2 hHT⟩,
        fun t ↦ ζ.rho ⟨t.1, lt_of_lt_of_le t.2 hHT⟩,
        fun t ↦ ζ.nuLo ⟨t.1, lt_of_lt_of_le t.2 hHT⟩,
        fun t ↦ ζ.nuHi ⟨t.1, lt_of_lt_of_le t.2 hHT⟩,
        xiVal⟩ := by rfl

@[simp, grind =] lemma day1DualOfFull_price (ζ : FreeMarketDual G L T) (H : ℕ) (hHT : H ≤ T)
    (xiVal : ℝ) (t : Fin H) :
    (day1DualOfFull ζ H hHT xiVal).price t = ζ.price ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

@[simp, grind =] lemma day1DualOfFull_muLo (ζ : FreeMarketDual G L T) (H : ℕ) (hHT : H ≤ T)
    (xiVal : ℝ) (g : G) (t : Fin H) :
    (day1DualOfFull ζ H hHT xiVal).muLo g t = ζ.muLo g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

@[simp, grind =] lemma day1DualOfFull_muHi (ζ : FreeMarketDual G L T) (H : ℕ) (hHT : H ≤ T)
    (xiVal : ℝ) (g : G) (t : Fin H) :
    (day1DualOfFull ζ H hHT xiVal).muHi g t = ζ.muHi g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

@[simp, grind =] lemma day1DualOfFull_chiLo (ζ : FreeMarketDual G L T) (H : ℕ) (hHT : H ≤ T)
    (xiVal : ℝ) (l : L) (t : Fin H) :
    (day1DualOfFull ζ H hHT xiVal).chiLo l t = ζ.chiLo l ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

@[simp, grind =] lemma day1DualOfFull_chiHi (ζ : FreeMarketDual G L T) (H : ℕ) (hHT : H ≤ T)
    (xiVal : ℝ) (l : L) (t : Fin H) :
    (day1DualOfFull ζ H hHT xiVal).chiHi l t = ζ.chiHi l ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

@[simp, grind =] lemma day1DualOfFull_rho (ζ : FreeMarketDual G L T) (H : ℕ) (hHT : H ≤ T)
    (xiVal : ℝ) (t : Fin H) :
    (day1DualOfFull ζ H hHT xiVal).rho t = ζ.rho ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

@[simp, grind =] lemma day1DualOfFull_nuLo (ζ : FreeMarketDual G L T) (H : ℕ) (hHT : H ≤ T)
    (xiVal : ℝ) (t : Fin H) :
    (day1DualOfFull ζ H hHT xiVal).nuLo t = ζ.nuLo ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

@[simp, grind =] lemma day1DualOfFull_nuHi (ζ : FreeMarketDual G L T) (H : ℕ) (hHT : H ≤ T)
    (xiVal : ℝ) (t : Fin H) :
    (day1DualOfFull ζ H hHT xiVal).nuHi t = ζ.nuHi ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by rfl

@[simp, grind =] lemma day1DualOfFull_xi (ζ : FreeMarketDual G L T) (H : ℕ) (hHT : H ≤ T)
    (xiVal : ℝ) :
    (day1DualOfFull ζ H hHT xiVal).xi = xiVal := by rfl

/-- Restriction of a full-horizon free dual `ζ` to the Day-2 free market dual of length `T - H`. -/
def day2DualOfFull (ζ : FreeMarketDual G L T) (H : ℕ) : FreeMarketDual G L (T - H) where
  price t := ζ.price ⟨H + t.1, by omega⟩
  muLo g t := ζ.muLo g ⟨H + t.1, by omega⟩
  muHi g t := ζ.muHi g ⟨H + t.1, by omega⟩
  chiLo l t := ζ.chiLo l ⟨H + t.1, by omega⟩
  chiHi l t := ζ.chiHi l ⟨H + t.1, by omega⟩
  rho t := ζ.rho ⟨H + t.1, by omega⟩
  nuLo t := ζ.nuLo ⟨H + t.1, by omega⟩
  nuHi t := ζ.nuHi ⟨H + t.1, by omega⟩

lemma day2DualOfFull_def (ζ : FreeMarketDual G L T) (H : ℕ) :
    day2DualOfFull ζ H =
      ⟨fun t ↦ ζ.price ⟨H + t.1, by omega⟩,
        fun g t ↦ ζ.muLo g ⟨H + t.1, by omega⟩,
        fun g t ↦ ζ.muHi g ⟨H + t.1, by omega⟩,
        fun l t ↦ ζ.chiLo l ⟨H + t.1, by omega⟩,
        fun l t ↦ ζ.chiHi l ⟨H + t.1, by omega⟩,
        fun t ↦ ζ.rho ⟨H + t.1, by omega⟩,
        fun t ↦ ζ.nuLo ⟨H + t.1, by omega⟩,
        fun t ↦ ζ.nuHi ⟨H + t.1, by omega⟩⟩ := by rfl

@[simp, grind =] lemma day2DualOfFull_price (ζ : FreeMarketDual G L T) (H : ℕ)
    (t : Fin (T - H)) :
    (day2DualOfFull ζ H).price t = ζ.price ⟨H + t.1, by omega⟩ := by rfl

@[simp, grind =] lemma day2DualOfFull_muLo (ζ : FreeMarketDual G L T) (H : ℕ)
    (g : G) (t : Fin (T - H)) :
    (day2DualOfFull ζ H).muLo g t = ζ.muLo g ⟨H + t.1, by omega⟩ := by rfl

@[simp, grind =] lemma day2DualOfFull_muHi (ζ : FreeMarketDual G L T) (H : ℕ)
    (g : G) (t : Fin (T - H)) :
    (day2DualOfFull ζ H).muHi g t = ζ.muHi g ⟨H + t.1, by omega⟩ := by rfl

@[simp, grind =] lemma day2DualOfFull_chiLo (ζ : FreeMarketDual G L T) (H : ℕ)
    (l : L) (t : Fin (T - H)) :
    (day2DualOfFull ζ H).chiLo l t = ζ.chiLo l ⟨H + t.1, by omega⟩ := by rfl

@[simp, grind =] lemma day2DualOfFull_chiHi (ζ : FreeMarketDual G L T) (H : ℕ)
    (l : L) (t : Fin (T - H)) :
    (day2DualOfFull ζ H).chiHi l t = ζ.chiHi l ⟨H + t.1, by omega⟩ := by rfl

@[simp, grind =] lemma day2DualOfFull_rho (ζ : FreeMarketDual G L T) (H : ℕ)
    (t : Fin (T - H)) :
    (day2DualOfFull ζ H).rho t = ζ.rho ⟨H + t.1, by omega⟩ := by rfl

@[simp, grind =] lemma day2DualOfFull_nuLo (ζ : FreeMarketDual G L T) (H : ℕ)
    (t : Fin (T - H)) :
    (day2DualOfFull ζ H).nuLo t = ζ.nuLo ⟨H + t.1, by omega⟩ := by rfl

@[simp, grind =] lemma day2DualOfFull_nuHi (ζ : FreeMarketDual G L T) (H : ℕ)
    (t : Fin (T - H)) :
    (day2DualOfFull ζ H).nuHi t = ζ.nuHi ⟨H + t.1, by omega⟩ := by rfl

/-- The split-horizon dual induced by a full-horizon dual `ζ` has the same hourly price profile
as `ζ`. -/
theorem lemma2_splitPrice_eq (ζStar : FreeMarketDual G L T) (H : ℕ) (hHT : H < T) :
    splitPrice ⟨day1DualOfFull ζStar H (le_of_lt hHT) (ζStar.rho ⟨H, hHT⟩),
      day2DualOfFull ζStar H⟩ = ζStar.price := by
  ext t
  by_cases h : (t : ℕ) < H
  · simp [h]
  · simp only [splitPrice_of_ge _ (not_lt.mp h), day2DualOfFull_price]
    congr 1; ext; dsimp; omega

/-- **Lemma 2**: Any full-horizon KKT primal–dual pair `(xStar, ζStar)`
projects to a KKT primal–dual pair for the split-horizon problem with
`endEnergy = xStar.energy (H - 1)` and Day-1 terminal multiplier `xi' = ζStar.rho H`. -/
theorem lemma2_admit_dual [Fintype G] [Fintype L]
    {M : EnergyMarket G L T} {H : ℕ} (hH : 0 < H) (hHT : H < T)
    {xStar : MarketDispatch G L T} {ζStar : FreeMarketDual G L T}
    (hkkt : IsFreeKKT M xStar ζStar) :
    IsSplitKKT M H (le_of_lt hHT)
      (xStar.energy ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩) xStar
      ⟨day1DualOfFull ζStar H (le_of_lt hHT) (ζStar.rho ⟨H, hHT⟩),
        day2DualOfFull ζStar H⟩ := by
  have hfeas : IsSplitPrimalFeasible M H (le_of_lt hHT)
      (xStar.energy ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩) xStar :=
    (isSplitPrimalFeasible_iff_free_and_energy hH (le_of_lt hHT)).mpr
      ⟨hkkt.to_isFreePrimalFeasible, rfl⟩
  have hd := hkkt.to_isFreeDualFeasible
  have hcs := hkkt.to_isFreeCompSlack
  rw [isSplitKKT_iff, isConstrainedKKT_iff, isFreeKKT_iff, isConstrainedDualFeasible_iff,
    isFreeDualFeasible_iff, isConstrainedCompSlack_iff, isFreeCompSlack_iff,
    isFreeCompSlack_iff]
  simp only [ConstrainedMarketDual.toFreeDual_muLo, ConstrainedMarketDual.toFreeDual_muHi,
    ConstrainedMarketDual.toFreeDual_chiLo, ConstrainedMarketDual.toFreeDual_chiHi,
    ConstrainedMarketDual.toFreeDual_nuLo, ConstrainedMarketDual.toFreeDual_nuHi]
  refine ⟨⟨hfeas.day1, ⟨fun g t ↦ hd.genStat g _, fun l t ↦ hd.loadStat l _,
      fun t ↦ (isFreeDualFeasible_iff.mp hd).2.2.1 _,
      fun t t' htt' ↦ hd.timelink (t' := ⟨t'.1, lt_of_lt_of_le t'.2 (le_of_lt hHT)⟩) htt',
      fun t ht ↦ ?_,
      fun g t ↦ ⟨hd.muLo_nonneg g _, hd.muHi_nonneg g _⟩,
      fun l t ↦ ⟨hd.chiLo_nonneg l _, hd.chiHi_nonneg l _⟩,
      fun t ↦ ⟨hd.nuLo_nonneg _, hd.nuHi_nonneg _⟩⟩,
    ⟨fun g t ↦ hcs.prod_muLo g _, fun g t ↦ hcs.genCap_sub_prod_muHi g _,
      fun l t ↦ hcs.demand_chiLo l _, fun l t ↦ hcs.loadCap_sub_demand_chiHi l _,
      fun t ↦ hcs.energy_nuLo _, fun t ↦ hcs.storageCap_sub_energy_nuHi _⟩⟩,
    ⟨hfeas.day2, ⟨fun g t ↦ hd.genStat g _, fun l t ↦ hd.loadStat l _,
      fun t ↦ (isFreeDualFeasible_iff.mp hd).2.2.1 _,
      fun t t' htt' ↦ hd.timelink (t' := ⟨H + t'.1, by omega⟩) (by dsimp; omega),
      fun t ht ↦ hd.timelinkLast (by dsimp; omega),
      fun g t ↦ ⟨hd.muLo_nonneg g _, hd.muHi_nonneg g _⟩,
      fun l t ↦ ⟨hd.chiLo_nonneg l _, hd.chiHi_nonneg l _⟩,
      fun t ↦ ⟨hd.nuLo_nonneg _, hd.nuHi_nonneg _⟩⟩,
    ⟨fun g t ↦ hcs.prod_muLo g _, fun g t ↦ hcs.genCap_sub_prod_muHi g _,
      fun l t ↦ hcs.demand_chiLo l _, fun l t ↦ hcs.loadCap_sub_demand_chiHi l _,
      fun t ↦ hcs.energy_nuLo _, fun t ↦ hcs.storageCap_sub_energy_nuHi _⟩⟩⟩
  simpa using hd.timelink (t := ⟨t.1, lt_of_lt_of_le t.2 (le_of_lt hHT)⟩)
    (t' := ⟨H, hHT⟩) (by dsimp; omega)

/-- **Split-horizon KKT sufficiency**: any split-horizon KKT pair `(x, ζ')` (`0 < H ≤ T`) is
split-horizon primal optimal. -/
theorem IsSplitKKT.to_isSplitPrimalOptimal [Fintype G] [Fintype L]
    {M : EnergyMarket G L T} {H : ℕ} (hH : 0 < H) {hHT : H ≤ T} {endEnergy : ℝ}
    {x : MarketDispatch G L T} {ζ' : SplitMarketDual G L H T}
    (hkkt : IsSplitKKT M H hHT endEnergy x ζ') :
    IsSplitPrimalOptimal M H hHT endEnergy x := by
  have h1 := hkkt.day1.to_isConstrainedPrimalOptimal hH
  have h2 := hkkt.day2.to_isFreePrimalOptimal
  rw [isSplitPrimalOptimal_iff]
  refine ⟨⟨h1.to_isConstrainedPrimalFeasible, h2.to_isFreePrimalFeasible⟩, fun x' hx' ↦ ?_⟩
  rw [socialWelfare_eq_day1_add_day2 M x' H hHT endEnergy,
    socialWelfare_eq_day1_add_day2 M x H hHT endEnergy]
  exact add_le_add (h1.le_socialWelfare hx'.day1) (h2.le_socialWelfare hx'.day2)

/-- **Lemma 2 (`\label{lem:admitdual}`, optimality-pair form)**: Any optimal primal–dual pair
`(xStar, ζStar)` of the full-horizon problem projects (with `xi' = ζStar.rho H`) to an optimal
split-horizon primal–dual solution satisfying `IsSplitKKT`, `IsSplitPrimalOptimal`,
`IsConstrainedDualOptimal` on Day 1, and `IsFreeDualOptimal` on Day 2. -/
theorem lemma2_admit_dual_of_optimal [Fintype G] [Fintype L]
    {M : EnergyMarket G L T} {H : ℕ} (hH : 0 < H) (hHT : H < T)
    {xStar : MarketDispatch G L T} {ζStar : FreeMarketDual G L T}
    (hxStar : IsFreePrimalOptimal M xStar) (hζStar : IsFreeDualOptimal M ζStar) :
    let ζ' : SplitMarketDual G L H T :=
      ⟨day1DualOfFull ζStar H (le_of_lt hHT) (ζStar.rho ⟨H, hHT⟩),
        day2DualOfFull ζStar H⟩
    IsSplitKKT M H (le_of_lt hHT)
        (xStar.energy ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩) xStar ζ' ∧
      IsSplitPrimalOptimal M H (le_of_lt hHT)
        (xStar.energy ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩) xStar ∧
      IsConstrainedDualOptimal (day1Market M H (le_of_lt hHT))
        (xStar.energy ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩) ζ'.day1 ∧
      IsFreeDualOptimal
        (day2Market M H (xStar.energy ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩))
        ζ'.day2 := by
  have hkkt := lemma2_admit_dual hH hHT (isFreeKKT_iff_optimal.mpr ⟨hxStar, hζStar⟩)
  exact ⟨hkkt, hkkt.to_isSplitPrimalOptimal hH,
    hkkt.day1.to_isConstrainedDualOptimal hH, hkkt.day2.to_isFreeDualOptimal⟩

end Lemma2

/-! ### Definition 2: Weak duals and storage dispatch support -/

section WeakDuals
variable {G L : Type*} {H T : ℕ}

/-- **Definition 2**: A split-horizon dual `ζ'` is **weak** (or boundary-
inconsistent) at split time `H` (`0 < H < T`) relative to `x` if the boundary storage energy
`e_H = x.energy (H - 1)` lies strictly inside `(0, M.storageCap)` with `ρ_H' ≠ ρ_{H+1}'`, at `0`
with `ρ_H' < ρ_{H+1}'`, or at `M.storageCap` with `ρ_H' > ρ_{H+1}'`. -/
def IsWeakDual (M : EnergyMarket G L T) (H : ℕ) (hH : 0 < H) (hHT : H < T)
    (x : MarketDispatch G L T) (ζ' : SplitMarketDual G L H T) : Prop :=
  let eH := x.energy ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩
  let ρH := ζ'.day1.rho ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩
  let ρH1 := ζ'.day2.rho ⟨0, Nat.sub_pos_of_lt hHT⟩
  (0 < eH ∧ eH < M.storageCap ∧ ρH ≠ ρH1) ∨
    (eH = 0 ∧ ρH < ρH1) ∨
    (eH = M.storageCap ∧ ρH > ρH1)

lemma isWeakDual_def (M : EnergyMarket G L T) (H : ℕ) (hH : 0 < H) (hHT : H < T)
    (x : MarketDispatch G L T) (ζ' : SplitMarketDual G L H T) :
    IsWeakDual M H hH hHT x ζ' =
      (let eH := x.energy ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩
       let ρH := ζ'.day1.rho ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩
       let ρH1 := ζ'.day2.rho ⟨0, Nat.sub_pos_of_lt hHT⟩
       (0 < eH ∧ eH < M.storageCap ∧ ρH ≠ ρH1) ∨
         (eH = 0 ∧ ρH < ρH1) ∨
         (eH = M.storageCap ∧ ρH > ρH1)) := by rfl

@[simp, grind =] lemma isWeakDual_iff (M : EnergyMarket G L T) (H : ℕ) (hH : 0 < H) (hHT : H < T)
    (x : MarketDispatch G L T) (ζ' : SplitMarketDual G L H T) :
    IsWeakDual M H hH hHT x ζ' ↔
      (let eH := x.energy ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩
       let ρH := ζ'.day1.rho ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩
       let ρH1 := ζ'.day2.rho ⟨0, Nat.sub_pos_of_lt hHT⟩
       (0 < eH ∧ eH < M.storageCap ∧ ρH ≠ ρH1) ∨
         (eH = 0 ∧ ρH < ρH1) ∨
         (eH = M.storageCap ∧ ρH > ρH1)) := by rw [isWeakDual_def]

/-- **Characterization of weak duals**: When `0 < M.storageCap`, a split-
horizon KKT dual `ζ'` is weak if and only if the induced hourly prices `splitPrice ζ'` fail to
support the storage dispatch `x.toStorageDispatch`. -/
theorem isWeakDual_iff_not_isStorageDispatchSupporting [Fintype G] [Fintype L]
    {M : EnergyMarket G L T} {H : ℕ} (hH : 0 < H) (hHT : H < T)
    (hS : 0 < M.storageCap) {endEnergy : ℝ}
    {x : MarketDispatch G L T} {ζ' : SplitMarketDual G L H T}
    (hkkt : IsSplitKKT M H (le_of_lt hHT) endEnergy x ζ') :
    IsWeakDual M H hH hHT x ζ' ↔ ¬ IsStorageDispatchSupporting M (splitPrice ζ') x := by
  let tH : Fin T := ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩
  let tH1 : Fin T := ⟨H, hHT⟩
  let eH := x.energy tH
  let ρH := ζ'.day1.rho ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩
  let ρH1 := ζ'.day2.rho ⟨0, Nat.sub_pos_of_lt hHT⟩
  have hpH : splitPrice ζ' tH = ρH := by
    rw [splitPrice_of_lt _ (by dsimp [tH]; omega),
      ← hkkt.day1.to_isConstrainedDualFeasible.rho_eq_price]
  have hpH1 : splitPrice ζ' tH1 = ρH1 := by
    have hge : H ≤ (tH1 : ℕ) := le_rfl
    have h0 : (⟨(tH1 : ℕ) - H, by omega⟩ : Fin (T - H)) = ⟨0, Nat.sub_pos_of_lt hHT⟩ :=
      Fin.ext (by dsimp [tH1]; omega)
    rw [splitPrice_of_ge _ hge, h0, ← hkkt.day2.to_isFreeDualFeasible.rho_eq_price]
  have htt' : (tH1 : ℕ) = (tH : ℕ) + 1 := by dsimp [tH, tH1]; omega
  rw [isWeakDual_iff, isStorageDispatchSupporting_iff]
  constructor
  · intro hweak hopt
    obtain ⟨ψ, hψ⟩ := exists_isFreeStorageKKT_of_isFreeStorageOptimal hopt
    obtain ⟨hgt, hlt⟩ := hψ.energy_eq_of_price_ne htt'
    rw [hpH, hpH1, MarketDispatch.toStorageDispatch_energy] at hgt hlt
    rcases hweak with ⟨he0, heS, hne⟩ | ⟨he0, hltρ⟩ | ⟨heS, hgtρ⟩
    · rcases lt_or_gt_of_ne hne with hltρ | hgtρ
      · linarith [hlt hltρ]
      · linarith [hgt hgtρ]
    · linarith [hlt hltρ]
    · linarith [hgt hgtρ]
  · intro hnot_opt
    by_contra hnot_weak
    apply hnot_opt
    have hfree_and_end :=
      (isSplitPrimalFeasible_iff_free_and_energy hH (le_of_lt hHT)).mp
        ⟨hkkt.day1.to_isConstrainedPrimalFeasible, hkkt.day2.to_isFreePrimalFeasible⟩
    have he_bounds : 0 ≤ x.energy tH ∧ x.energy tH ≤ M.storageCap := by
      simpa using (isFreeStorageFeasible_iff.mp hfree_and_end.1.to_isFreeStorageFeasible).1 tH
    have hex_nu : ∃ νLoH νHiH : ℝ,
        0 ≤ νLoH ∧ 0 ≤ νHiH ∧ -νLoH + νHiH + ρH - ρH1 = 0 ∧
          eH * νLoH = 0 ∧ (M.storageCap - eH) * νHiH = 0 := by
      rcases eq_or_lt_of_le he_bounds.1 with he0 | he0_pos
      · have hle : ρH1 ≤ ρH := not_lt.mp fun hltρ ↦ hnot_weak (Or.inr (Or.inl ⟨he0.symm, hltρ⟩))
        refine ⟨ρH - ρH1, 0, sub_nonneg.mpr hle, le_rfl, by ring, ?_, mul_zero _⟩
        dsimp only [eH]; rw [← he0, zero_mul]
      · rcases eq_or_lt_of_le he_bounds.2 with heS | heS_lt
        · have hge : ρH ≤ ρH1 := not_lt.mp fun hgtρ ↦ hnot_weak (Or.inr (Or.inr ⟨heS, hgtρ⟩))
          refine ⟨0, ρH1 - ρH, le_rfl, sub_nonneg.mpr hge, by ring, mul_zero _, ?_⟩
          dsimp only [eH]; rw [heS, sub_self, zero_mul]
        · have heq : ρH = ρH1 := by
            by_contra hne
            exact hnot_weak (Or.inl ⟨he0_pos, heS_lt, hne⟩)
          exact ⟨0, 0, le_rfl, le_rfl, by linarith, mul_zero _, mul_zero _⟩
    obtain ⟨νLoH, νHiH, hνLo_nn, hνHi_nn, hlink_H, hcsLo_H, hcsHi_H⟩ := hex_nu
    let ψ : StorageDual T :=
      { rho := splitPrice ζ'
        nuLo := fun t ↦
          if h : (t : ℕ) < H then
            if (t : ℕ) = H - 1 then νLoH else ζ'.day1.nuLo ⟨t.1, h⟩
          else ζ'.day2.nuLo ⟨t.1 - H, by omega⟩
        nuHi := fun t ↦
          if h : (t : ℕ) < H then
            if (t : ℕ) = H - 1 then νHiH else ζ'.day1.nuHi ⟨t.1, h⟩
          else ζ'.day2.nuHi ⟨t.1 - H, by omega⟩ }
    have hd1 := hkkt.day1.to_isConstrainedDualFeasible
    have hd2 := hkkt.day2.to_isFreeDualFeasible
    have hcs1 := hkkt.day1.to_isConstrainedCompSlack
    have hcs2 := hkkt.day2.to_isFreeCompSlack
    have hψ_dual : IsFreeStorageDualFeasible (splitPrice ζ') ψ := by
      rw [isFreeStorageDualFeasible_iff]
      refine ⟨fun _ ↦ sub_self _, fun t t' htt' ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_⟩
      · by_cases htH : (t : ℕ) < H
        · by_cases ht_last : (t : ℕ) = H - 1
          · have ht_eq : t = tH := Fin.ext ht_last
            have ht'_eq : t' = tH1 := Fin.ext (by dsimp [tH1]; omega)
            rw [ht_eq, ht'_eq]
            dsimp [ψ]
            split_ifs with h1 h2 <;> try (dsimp [tH] at *; omega)
            rw [hpH, hpH1]
            exact hlink_H
          · have ht'H : (t' : ℕ) < H := by omega
            have hp_t : splitPrice ζ' t = ζ'.day1.rho ⟨t.1, htH⟩ := by
              rw [splitPrice_of_lt _ htH, hd1.rho_eq_price]
            have hp_t' : splitPrice ζ' t' = ζ'.day1.rho ⟨t'.1, ht'H⟩ := by
              rw [splitPrice_of_lt _ ht'H, hd1.rho_eq_price]
            dsimp [ψ]
            split_ifs
            rw [hp_t, hp_t']
            exact hd1.timelink (t := ⟨t.1, htH⟩) (t' := ⟨t'.1, ht'H⟩) htt'
        · have ht_ge : H ≤ (t : ℕ) := not_lt.mp htH
          have ht'_ge : H ≤ (t' : ℕ) := by omega
          have hp_t : splitPrice ζ' t = ζ'.day2.rho ⟨t.1 - H, by omega⟩ := by
            rw [splitPrice_of_ge _ ht_ge, hd2.rho_eq_price]
          have hp_t' : splitPrice ζ' t' = ζ'.day2.rho ⟨t'.1 - H, by omega⟩ := by
            rw [splitPrice_of_ge _ ht'_ge, hd2.rho_eq_price]
          dsimp [ψ]
          split_ifs
          rw [hp_t, hp_t']
          exact hd2.timelink (t := ⟨t.1 - H, by omega⟩) (t' := ⟨t'.1 - H, by omega⟩)
            (by dsimp; omega)
      · have ht_ge : H ≤ (t : ℕ) := by omega
        have ht_ne : (t : ℕ) ≠ H - 1 := by omega
        have hp_t : splitPrice ζ' t = ζ'.day2.rho ⟨t.1 - H, by omega⟩ := by
          rw [splitPrice_of_ge _ ht_ge, hd2.rho_eq_price]
        dsimp [ψ]
        split_ifs with h1 <;> try omega
        rw [hp_t]
        exact hd2.timelinkLast (t := ⟨t.1 - H, by omega⟩) (by dsimp; omega)
      · dsimp [ψ]
        split_ifs with h1 h2
        · exact ⟨hνLo_nn, hνHi_nn⟩
        · exact ⟨hd1.nuLo_nonneg ⟨t.1, h1⟩, hd1.nuHi_nonneg ⟨t.1, h1⟩⟩
        · exact ⟨hd2.nuLo_nonneg ⟨t.1 - H, by omega⟩, hd2.nuHi_nonneg ⟨t.1 - H, by omega⟩⟩
    have hψ_cs : IsFreeStorageCompSlack M.storageCap x.toStorageDispatch ψ := by
      rw [isFreeStorageCompSlack_iff]
      refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
      · rw [MarketDispatch.toStorageDispatch_energy]
        dsimp [ψ]
        split_ifs with h1 h2
        · have hteq : t = tH := Fin.ext h2
          rw [hteq]; exact hcsLo_H
        · exact hcs1.energy_nuLo ⟨t.1, h1⟩
        · have hteq : (⟨H + (t.1 - H), by omega⟩ : Fin T) = t := Fin.ext (by dsimp; omega)
          have h2' := hcs2.energy_nuLo ⟨t.1 - H, by omega⟩
          simp only [day2Dispatch_energy, hteq] at h2'
          exact h2'
      · rw [MarketDispatch.toStorageDispatch_energy]
        dsimp [ψ]
        split_ifs with h1 h2
        · have hteq : t = tH := Fin.ext h2
          rw [hteq]; exact hcsHi_H
        · exact hcs1.storageCap_sub_energy_nuHi ⟨t.1, h1⟩
        · have hteq : (⟨H + (t.1 - H), by omega⟩ : Fin T) = t := Fin.ext (by dsimp; omega)
          have h2' := hcs2.storageCap_sub_energy_nuHi ⟨t.1 - H, by omega⟩
          simp only [day2Market_storageCap, day2Dispatch_energy, hteq] at h2'
          exact h2'
    have hkkt_stor : IsFreeStorageKKT M.storageCap M.initEnergy (splitPrice ζ')
        x.toStorageDispatch ψ :=
      isFreeStorageKKT_iff.mpr ⟨hfree_and_end.1.to_isFreeStorageFeasible, hψ_dual, hψ_cs⟩
    exact hkkt_stor.to_isFreeStorageOptimal

/-- **Zero-capacity boundary witness**: When `M.storageCap = 0`, a
split-horizon KKT dual can satisfy `IsWeakDual` (`e₀ = 0` with `ρ₀' = 2 < 5 = ρ₁'`) while
`splitPrice ζ'` still supports the storage dispatch because the feasible storage set is the
singleton `{0}`. -/
theorem exists_weakDual_storageDispatchSupporting_of_storageCap_zero :
    ∃ (M : EnergyMarket Unit Unit 2) (x : MarketDispatch Unit Unit 2)
      (ζ' : SplitMarketDual Unit Unit 1 2),
      M.storageCap = 0 ∧
      IsSplitKKT M 1 (by decide) 0 x ζ' ∧
      IsWeakDual M 1 (by decide) (by decide) x ζ' ∧
      IsStorageDispatchSupporting M (splitPrice ζ') x := by
  let M : EnergyMarket Unit Unit 2 :=
    { storageCap := 0
      initEnergy := 0
      genCap := fun _ _ ↦ 1
      loadCap := fun _ _ ↦ 1
      genCost := fun _ t ↦ if (t : ℕ) = 0 then 2 else 5
      loadUtil := fun _ _ ↦ 10 }
  let x : MarketDispatch Unit Unit 2 :=
    { prod := fun _ _ ↦ 1
      demand := fun _ _ ↦ 1
      charge := fun _ ↦ 0
      energy := fun _ ↦ 0 }
  let ζ' : SplitMarketDual Unit Unit 1 2 :=
    { day1 :=
        { price := fun _ ↦ 2
          muLo := fun _ _ ↦ 0
          muHi := fun _ _ ↦ 0
          chiLo := fun _ _ ↦ 0
          chiHi := fun _ _ ↦ 8
          rho := fun _ ↦ 2
          nuLo := fun _ ↦ 0
          nuHi := fun _ ↦ 0
          xi := 2 }
      day2 :=
        { price := fun _ ↦ 5
          muLo := fun _ _ ↦ 0
          muHi := fun _ _ ↦ 0
          chiLo := fun _ _ ↦ 0
          chiHi := fun _ _ ↦ 5
          rho := fun _ ↦ 5
          nuLo := fun _ ↦ 5
          nuHi := fun _ ↦ 0 } }
  refine ⟨M, x, ζ', rfl, ?_, ?_, ?_⟩
  · rw [isSplitKKT_iff, isConstrainedKKT_iff, isFreeKKT_iff,
      isConstrainedPrimalFeasible_iff, isFreePrimalFeasible_iff,
      isConstrainedDualFeasible_iff, isFreeDualFeasible_iff,
      isConstrainedCompSlack_iff, isFreeCompSlack_iff, isFreeCompSlack_iff,
      isConstrainedStorageFeasible_iff, isFreeStorageFeasible_iff, isFreeStorageFeasible_iff,
      isEnergyBalanced_iff, isEnergyBalanced_iff,
      isUnitBounded_iff, isUnitBounded_iff]
    simp only [ConstrainedMarketDual.toFreeDual_muLo, ConstrainedMarketDual.toFreeDual_muHi,
      ConstrainedMarketDual.toFreeDual_chiLo, ConstrainedMarketDual.toFreeDual_chiHi,
      ConstrainedMarketDual.toFreeDual_nuLo, ConstrainedMarketDual.toFreeDual_nuHi]
    refine ⟨⟨⟨forall_fin1 ?_, ⟨fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_⟩,
        ⟨forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩, forall_fin1 ?_⟩,
        ⟨fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_,
          forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_⟩,
        ⟨fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_,
          fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩⟩,
      ⟨⟨forall_fin1 ?_, ⟨fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_⟩,
        forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩,
        ⟨fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_,
          forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_⟩,
        ⟨fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_,
          fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩⟩⟩
    all_goals try exact forall_fin1 (by simp [x, ζ'])
    all_goals simp [M, x, ζ']
    all_goals norm_num
  · rw [isWeakDual_iff]
    right; left
    simp [x, ζ']
    norm_num
  · rw [isStorageDispatchSupporting_iff, isFreeStorageOptimal_iff, isFreeStorageFeasible_iff]
    refine ⟨⟨forall_fin2 ?_ ?_, forall_fin2 ?_ ?_, forall_fin2 ?_ ?_⟩, fun s' hs' ↦ ?_⟩
    · simp [M, x]
    · simp [M, x]
    · simp [M, x]
    · simp [M, x]
    · exact forall_fin2 (by simp [x]) (by simp [x])
    · exact forall_fin2 (by simp [x]) (by simp [x])
    · rw [isFreeStorageFeasible_iff] at hs'
      rcases hs' with ⟨heb, he0, hesucc⟩
      have he_zero := (heb ⟨0, by decide⟩).1
      have he_zero' := (heb ⟨0, by decide⟩).2
      have he_one := (heb ⟨1, by decide⟩).1
      have he_one' := (heb ⟨1, by decide⟩).2
      have hc0 := he0 ⟨0, by decide⟩ rfl
      have hc1 := hesucc ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
      rw [storageProfit_def, storageProfit_def]
      simp [Fin.sum_univ_two, M, x, MarketDispatch.toStorageDispatch_charge]
        at he_zero he_zero' he_one he_one' hc0 hc1 ⊢
      linarith

end WeakDuals

end Papers.arxiv_2210_05305
