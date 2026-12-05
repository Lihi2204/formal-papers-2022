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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

/-!
# Energy Market Model, Primal Variables, and Physical Feasibility

Core data structures, projections, parameter bounds, storage constraints, and primal market
formulations from `arXiv:2210.05305` (*On the Efficiency of Energy Markets with Non-Merchant
Storage* by Linde Frölke, Eléa Prat, Pierre Pinson, Richard M. Lusby, and Jalal Kazempour),
verified in Lean with standard axioms.

## Main declarations

- **Structures & projections**: `EnergyMarket`, `StorageDispatch`, `MarketDispatch`, `StorageDual`,
  `ConstrainedStorageDual`, `FreeMarketDual`, `ConstrainedMarketDual`, `SplitMarketDual`,
  `RestoredDay2Primal`; `MarketDispatch.toStorageDispatch`,
  `ConstrainedStorageDual.toStorageDual`, `FreeMarketDual.toStorageDual`,
  `ConstrainedMarketDual.toConstrainedStorageDual`, `ConstrainedMarketDual.toFreeDual`.
- **Physical bounds & storage feasibility**: `IsNonnegBounds`, `IsFreeStorageFeasible`,
  `IsConstrainedStorageFeasible`.
- **Primal market clearing**: `IsUnitBounded`, `socialWelfare`, `IsEnergyBalanced`,
  `IsFreePrimalFeasible`, `IsConstrainedPrimalFeasible`, `IsFreePrimalOptimal`,
  `IsConstrainedPrimalOptimal`.

## Source correspondence

Corresponds to `sections/02_formulation.tex`,
`04_general_case.tex`, and `04b_solving_it.tex`:
- `\label{sec:stormod}`, `\label{prob:storage}` (`\label{eq:stor_bound}`–`\label{eq:stor_end}`):
  `StorageDispatch`, `IsNonnegBounds`, `IsFreeStorageFeasible`, `IsConstrainedStorageFeasible`.
- `\label{sec:marketmod}`, `\label{prob:simplified_dispatch}`
  (`\label{eq:mc_obj}`–`\label{eq:load_bound}`): `EnergyMarket`, `MarketDispatch`,
  `socialWelfare`, `IsEnergyBalanced`, `IsUnitBounded`, `IsFreePrimalFeasible`,
  `IsConstrainedPrimalFeasible`, `IsFreePrimalOptimal`, `IsConstrainedPrimalOptimal`.
- `\label{sec:dual}`: `StorageDual`, `ConstrainedStorageDual`, `FreeMarketDual`,
  `ConstrainedMarketDual`.
- `\label{sec:def4}`, `\label{sec:5}`: `SplitMarketDual`, `RestoredDay2Primal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05305

/-! ### Data structures and projections -/

/-- Parameters defining a single-bus energy market clearing problem with generator set `G`,
load set `L`, and finite time horizon of length `H`. -/
@[ext] structure EnergyMarket (G L : Type*) (H : ℕ) where
  /-- Maximum state of energy of the storage system. -/
  storageCap : ℝ
  /-- Initial state of energy of the storage system before the first time period. -/
  initEnergy : ℝ
  /-- Maximum production capacity of generator `g` at time `t`. -/
  genCap : G → Fin H → ℝ
  /-- Maximum consumption capacity of load `l` at time `t`. -/
  loadCap : L → Fin H → ℝ
  /-- Marginal generation cost bid of generator `g` at time `t`. -/
  genCost : G → Fin H → ℝ
  /-- Marginal consumption utility bid of load `l` at time `t`. -/
  loadUtil : L → Fin H → ℝ

/-- Primal decision variables for the storage subsystem over a horizon of length `H`. -/
@[ext] structure StorageDispatch (H : ℕ) where
  /-- Energy charged (if nonnegative) or discharged (if nonpositive) at time `t`. -/
  charge : Fin H → ℝ
  /-- State of energy of the storage system at the end of time `t`. -/
  energy : Fin H → ℝ

/-- Primal decision variables for a market clearing with generator set `G`, load set `L`,
and horizon length `H`. -/
@[ext] structure MarketDispatch (G L : Type*) (H : ℕ) where
  /-- Production scheduled for generator `g` at time `t`. -/
  prod : G → Fin H → ℝ
  /-- Consumption scheduled for load `l` at time `t`. -/
  demand : L → Fin H → ℝ
  /-- Energy charged (if nonnegative) or discharged (if nonpositive) by storage at time `t`. -/
  charge : Fin H → ℝ
  /-- State of energy of the storage system at the end of time `t`. -/
  energy : Fin H → ℝ

/-- Dual variables for the free storage profit-maximization problem over horizon `H`. -/
@[ext] structure StorageDual (H : ℕ) where
  /-- Dual variable associated with the storage energy balance at time `t`. -/
  rho : Fin H → ℝ
  /-- Dual variable associated with the lower state-of-energy bound at time `t`. -/
  nuLo : Fin H → ℝ
  /-- Dual variable associated with the upper state-of-energy bound at time `t`. -/
  nuHi : Fin H → ℝ

/-- Dual variables for the constrained storage profit-maximization problem over horizon `H`. -/
@[ext] structure ConstrainedStorageDual (H : ℕ) where
  /-- Dual variable associated with the storage energy balance at time `t`. -/
  rho : Fin H → ℝ
  /-- Dual variable associated with the lower state-of-energy bound at time `t`. -/
  nuLo : Fin H → ℝ
  /-- Dual variable associated with the upper state-of-energy bound at time `t`. -/
  nuHi : Fin H → ℝ
  /-- Dual variable associated with the terminal state-of-energy equality constraint. -/
  xi : ℝ

/-- Dual variables for the free market-clearing problem over generator set `G`, load set `L`,
and horizon length `H`. -/
@[ext] structure FreeMarketDual (G L : Type*) (H : ℕ) where
  /-- Market-clearing price (energy-balance dual variable) at time `t`. -/
  price : Fin H → ℝ
  /-- Dual variable for the generator lower production bound `0 ≤ p_{gt}`. -/
  muLo : G → Fin H → ℝ
  /-- Dual variable for the generator upper production bound `p_{gt} ≤ \overline{P}_{gt}`. -/
  muHi : G → Fin H → ℝ
  /-- Dual variable for the load lower consumption bound `0 ≤ d_{lt}`. -/
  chiLo : L → Fin H → ℝ
  /-- Dual variable for the load upper consumption bound `d_{lt} ≤ \overline{D}_{lt}`. -/
  chiHi : L → Fin H → ℝ
  /-- Dual variable associated with the storage energy balance at time `t`. -/
  rho : Fin H → ℝ
  /-- Dual variable associated with the storage lower energy bound at time `t`. -/
  nuLo : Fin H → ℝ
  /-- Dual variable associated with the storage upper energy bound at time `t`. -/
  nuHi : Fin H → ℝ

/-- Dual variables for the constrained market-clearing problem with a fixed final storage level,
over generator set `G`, load set `L`, and horizon length `H`. -/
@[ext] structure ConstrainedMarketDual (G L : Type*) (H : ℕ) where
  /-- Market-clearing price (energy-balance dual variable) at time `t`. -/
  price : Fin H → ℝ
  /-- Dual variable for the generator lower production bound `0 ≤ p_{gt}`. -/
  muLo : G → Fin H → ℝ
  /-- Dual variable for the generator upper production bound `p_{gt} ≤ \overline{P}_{gt}`. -/
  muHi : G → Fin H → ℝ
  /-- Dual variable for the load lower consumption bound `0 ≤ d_{lt}`. -/
  chiLo : L → Fin H → ℝ
  /-- Dual variable for the load upper consumption bound `d_{lt} ≤ \overline{D}_{lt}`. -/
  chiHi : L → Fin H → ℝ
  /-- Dual variable associated with the storage energy balance at time `t`. -/
  rho : Fin H → ℝ
  /-- Dual variable associated with the storage lower energy bound at time `t`. -/
  nuLo : Fin H → ℝ
  /-- Dual variable associated with the storage upper energy bound at time `t`. -/
  nuHi : Fin H → ℝ
  /-- Dual variable associated with the terminal state-of-energy equality constraint. -/
  xi : ℝ

/-- Dual variables for the split-horizon market clearing combining a constrained Day 1 market
of length `H` and a free Day 2 market of length `T - H`. -/
@[ext] structure SplitMarketDual (G L : Type*) (H T : ℕ) where
  /-- Constrained market-clearing dual variables for the first interval. -/
  day1 : ConstrainedMarketDual G L H
  /-- Free market-clearing dual variables for the second interval. -/
  day2 : FreeMarketDual G L (T - H)

/-- Primal decision variables for the restored Day 2 market-clearing problem over horizon `K`,
treating the initial storage level entering Day 2 as a free scalar variable `initVar`. -/
@[ext] structure RestoredDay2Primal (G L : Type*) (K : ℕ) where
  /-- Decision variable representing the storage energy state entering the second interval. -/
  initVar : ℝ
  /-- Market dispatch variables over the second interval of length `K`. -/
  dispatch : MarketDispatch G L K

section Projections
variable {G L : Type*} {H : ℕ}

/-- Projects a full market dispatch onto its storage charge and energy components. -/
def MarketDispatch.toStorageDispatch (x : MarketDispatch G L H) : StorageDispatch H :=
  ⟨x.charge, x.energy⟩

lemma MarketDispatch.toStorageDispatch_def (x : MarketDispatch G L H) :
    x.toStorageDispatch = ⟨x.charge, x.energy⟩ := by rfl

@[simp, grind =] lemma MarketDispatch.toStorageDispatch_charge (x : MarketDispatch G L H) :
    x.toStorageDispatch.charge = x.charge := by rfl

@[simp, grind =] lemma MarketDispatch.toStorageDispatch_energy (x : MarketDispatch G L H) :
    x.toStorageDispatch.energy = x.energy := by rfl

/-- Projects a constrained storage dual onto its underlying free storage dual variables. -/
def ConstrainedStorageDual.toStorageDual (ψ : ConstrainedStorageDual H) : StorageDual H :=
  ⟨ψ.rho, ψ.nuLo, ψ.nuHi⟩

lemma ConstrainedStorageDual.toStorageDual_def (ψ : ConstrainedStorageDual H) :
    ψ.toStorageDual = ⟨ψ.rho, ψ.nuLo, ψ.nuHi⟩ := by rfl

@[simp, grind =] lemma ConstrainedStorageDual.toStorageDual_rho
    (ψ : ConstrainedStorageDual H) : ψ.toStorageDual.rho = ψ.rho := by rfl

@[simp, grind =] lemma ConstrainedStorageDual.toStorageDual_nuLo
    (ψ : ConstrainedStorageDual H) : ψ.toStorageDual.nuLo = ψ.nuLo := by rfl

@[simp, grind =] lemma ConstrainedStorageDual.toStorageDual_nuHi
    (ψ : ConstrainedStorageDual H) : ψ.toStorageDual.nuHi = ψ.nuHi := by rfl

/-- Projects a free market dual onto its storage dual variables. -/
def FreeMarketDual.toStorageDual (ζ : FreeMarketDual G L H) : StorageDual H :=
  ⟨ζ.rho, ζ.nuLo, ζ.nuHi⟩

lemma FreeMarketDual.toStorageDual_def (ζ : FreeMarketDual G L H) :
    ζ.toStorageDual = ⟨ζ.rho, ζ.nuLo, ζ.nuHi⟩ := by rfl

@[simp, grind =] lemma FreeMarketDual.toStorageDual_rho (ζ : FreeMarketDual G L H) :
    ζ.toStorageDual.rho = ζ.rho := by rfl

@[simp, grind =] lemma FreeMarketDual.toStorageDual_nuLo (ζ : FreeMarketDual G L H) :
    ζ.toStorageDual.nuLo = ζ.nuLo := by rfl

@[simp, grind =] lemma FreeMarketDual.toStorageDual_nuHi (ζ : FreeMarketDual G L H) :
    ζ.toStorageDual.nuHi = ζ.nuHi := by rfl

/-- Projects a constrained market dual onto its constrained storage dual variables. -/
def ConstrainedMarketDual.toConstrainedStorageDual (ζ : ConstrainedMarketDual G L H) :
    ConstrainedStorageDual H := ⟨ζ.rho, ζ.nuLo, ζ.nuHi, ζ.xi⟩

lemma ConstrainedMarketDual.toConstrainedStorageDual_def (ζ : ConstrainedMarketDual G L H) :
    ζ.toConstrainedStorageDual = ⟨ζ.rho, ζ.nuLo, ζ.nuHi, ζ.xi⟩ := by rfl

@[simp, grind =] lemma ConstrainedMarketDual.toConstrainedStorageDual_rho
    (ζ : ConstrainedMarketDual G L H) : ζ.toConstrainedStorageDual.rho = ζ.rho := by rfl

@[simp, grind =] lemma ConstrainedMarketDual.toConstrainedStorageDual_nuLo
    (ζ : ConstrainedMarketDual G L H) : ζ.toConstrainedStorageDual.nuLo = ζ.nuLo := by rfl

@[simp, grind =] lemma ConstrainedMarketDual.toConstrainedStorageDual_nuHi
    (ζ : ConstrainedMarketDual G L H) : ζ.toConstrainedStorageDual.nuHi = ζ.nuHi := by rfl

@[simp, grind =] lemma ConstrainedMarketDual.toConstrainedStorageDual_xi
    (ζ : ConstrainedMarketDual G L H) : ζ.toConstrainedStorageDual.xi = ζ.xi := by rfl

/-- Projects a constrained market dual onto its underlying free market dual by forgetting `xi`. -/
def ConstrainedMarketDual.toFreeDual (ζ : ConstrainedMarketDual G L H) :
    FreeMarketDual G L H :=
  ⟨ζ.price, ζ.muLo, ζ.muHi, ζ.chiLo, ζ.chiHi, ζ.rho, ζ.nuLo, ζ.nuHi⟩

lemma ConstrainedMarketDual.toFreeDual_def (ζ : ConstrainedMarketDual G L H) :
    ζ.toFreeDual = ⟨ζ.price, ζ.muLo, ζ.muHi, ζ.chiLo, ζ.chiHi, ζ.rho, ζ.nuLo, ζ.nuHi⟩ := by rfl

@[simp, grind =] lemma ConstrainedMarketDual.toFreeDual_price
    (ζ : ConstrainedMarketDual G L H) : ζ.toFreeDual.price = ζ.price := by rfl

@[simp, grind =] lemma ConstrainedMarketDual.toFreeDual_muLo
    (ζ : ConstrainedMarketDual G L H) : ζ.toFreeDual.muLo = ζ.muLo := by rfl

@[simp, grind =] lemma ConstrainedMarketDual.toFreeDual_muHi
    (ζ : ConstrainedMarketDual G L H) : ζ.toFreeDual.muHi = ζ.muHi := by rfl

@[simp, grind =] lemma ConstrainedMarketDual.toFreeDual_chiLo
    (ζ : ConstrainedMarketDual G L H) : ζ.toFreeDual.chiLo = ζ.chiLo := by rfl

@[simp, grind =] lemma ConstrainedMarketDual.toFreeDual_chiHi
    (ζ : ConstrainedMarketDual G L H) : ζ.toFreeDual.chiHi = ζ.chiHi := by rfl

@[simp, grind =] lemma ConstrainedMarketDual.toFreeDual_rho
    (ζ : ConstrainedMarketDual G L H) : ζ.toFreeDual.rho = ζ.rho := by rfl

@[simp, grind =] lemma ConstrainedMarketDual.toFreeDual_nuLo
    (ζ : ConstrainedMarketDual G L H) : ζ.toFreeDual.nuLo = ζ.nuLo := by rfl

@[simp, grind =] lemma ConstrainedMarketDual.toFreeDual_nuHi
    (ζ : ConstrainedMarketDual G L H) : ζ.toFreeDual.nuHi = ζ.nuHi := by rfl

/-- Compatibility between constrained storage projection and free dual projection. -/
lemma ConstrainedMarketDual.toConstrainedStorageDual_toStorageDual
    (ζ : ConstrainedMarketDual G L H) :
    ζ.toConstrainedStorageDual.toStorageDual = ζ.toFreeDual.toStorageDual := by rfl

end Projections

/-! ### Physical bounds and storage operational constraints -/

section BoundsAndStorage
variable {G L : Type*} {H : ℕ}

/-- Nonnegativity and physical capacity bounds on the parameters of an `EnergyMarket`. -/
def IsNonnegBounds (M : EnergyMarket G L H) : Prop :=
  0 ≤ M.storageCap ∧ 0 ≤ M.initEnergy ∧ M.initEnergy ≤ M.storageCap ∧
    (∀ g t, 0 ≤ M.genCap g t) ∧ (∀ l t, 0 ≤ M.loadCap l t)

lemma isNonnegBounds_def (M : EnergyMarket G L H) :
    IsNonnegBounds M = (0 ≤ M.storageCap ∧ 0 ≤ M.initEnergy ∧ M.initEnergy ≤ M.storageCap ∧
      (∀ g t, 0 ≤ M.genCap g t) ∧ (∀ l t, 0 ≤ M.loadCap l t)) := by rfl

/-- Feasibility of a storage dispatch `s` in the free-endpoint storage model. -/
def IsFreeStorageFeasible (storageCap initEnergy : ℝ) (s : StorageDispatch H) : Prop :=
  (∀ t : Fin H, 0 ≤ s.energy t ∧ s.energy t ≤ storageCap) ∧
    (∀ t : Fin H, (t : ℕ) = 0 → s.energy t = initEnergy + s.charge t) ∧
    (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 → s.energy t' = s.energy t + s.charge t')

lemma isFreeStorageFeasible_def (S E₀ : ℝ) (s : StorageDispatch H) :
    IsFreeStorageFeasible S E₀ s = ((∀ t : Fin H, 0 ≤ s.energy t ∧ s.energy t ≤ S) ∧
      (∀ t : Fin H, (t : ℕ) = 0 → s.energy t = E₀ + s.charge t) ∧
      (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 → s.energy t' = s.energy t + s.charge t')) := by rfl

/-- Feasibility of a storage dispatch `s` in the constrained-endpoint storage model. -/
def IsConstrainedStorageFeasible (storageCap initEnergy endEnergy : ℝ)
    (s : StorageDispatch H) : Prop :=
  IsFreeStorageFeasible storageCap initEnergy s ∧
    ∀ t : Fin H, (t : ℕ) + 1 = H → s.energy t = endEnergy

lemma isConstrainedStorageFeasible_def (S E₀ E₁ : ℝ) (s : StorageDispatch H) :
    IsConstrainedStorageFeasible S E₀ E₁ s =
      (IsFreeStorageFeasible S E₀ s ∧ ∀ t : Fin H, (t : ℕ) + 1 = H → s.energy t = E₁) := by rfl

variable {M : EnergyMarket G L H} {S E₀ E₁ : ℝ} {s : StorageDispatch H}

@[simp, grind =] lemma isNonnegBounds_iff :
    IsNonnegBounds M ↔ 0 ≤ M.storageCap ∧ 0 ≤ M.initEnergy ∧ M.initEnergy ≤ M.storageCap ∧
      (∀ g t, 0 ≤ M.genCap g t) ∧ (∀ l t, 0 ≤ M.loadCap l t) := by rw [isNonnegBounds_def]

lemma IsNonnegBounds.storageCap_nonneg (h : IsNonnegBounds M) : 0 ≤ M.storageCap := by
  exact h.1
lemma IsNonnegBounds.initEnergy_nonneg (h : IsNonnegBounds M) : 0 ≤ M.initEnergy := by
  exact h.2.1
lemma IsNonnegBounds.initEnergy_le_storageCap (h : IsNonnegBounds M) :
    M.initEnergy ≤ M.storageCap := by exact h.2.2.1
lemma IsNonnegBounds.genCap_nonneg (h : IsNonnegBounds M) (g : G) (t : Fin H) :
    0 ≤ M.genCap g t := by exact h.2.2.2.1 g t
lemma IsNonnegBounds.loadCap_nonneg (h : IsNonnegBounds M) (l : L) (t : Fin H) :
    0 ≤ M.loadCap l t := by exact h.2.2.2.2 l t

@[simp, grind =] lemma isFreeStorageFeasible_iff :
    IsFreeStorageFeasible S E₀ s ↔ (∀ t : Fin H, 0 ≤ s.energy t ∧ s.energy t ≤ S) ∧
      (∀ t : Fin H, (t : ℕ) = 0 → s.energy t = E₀ + s.charge t) ∧
      (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 → s.energy t' = s.energy t + s.charge t') := by
  rw [isFreeStorageFeasible_def]

lemma IsFreeStorageFeasible.energy_nonneg (hs : IsFreeStorageFeasible S E₀ s) (t : Fin H) :
    0 ≤ s.energy t := by exact (hs.1 t).1
lemma IsFreeStorageFeasible.energy_le (hs : IsFreeStorageFeasible S E₀ s) (t : Fin H) :
    s.energy t ≤ S := by exact (hs.1 t).2
lemma IsFreeStorageFeasible.energy_zero (hs : IsFreeStorageFeasible S E₀ s) {t : Fin H}
    (ht : (t : ℕ) = 0) : s.energy t = E₀ + s.charge t := by exact hs.2.1 t ht
lemma IsFreeStorageFeasible.energy_succ (hs : IsFreeStorageFeasible S E₀ s) {t t' : Fin H}
    (htt' : (t' : ℕ) = (t : ℕ) + 1) : s.energy t' = s.energy t + s.charge t' := by
  exact hs.2.2 t t' htt'

@[simp, grind =] lemma isConstrainedStorageFeasible_iff :
    IsConstrainedStorageFeasible S E₀ E₁ s ↔
      IsFreeStorageFeasible S E₀ s ∧ ∀ t : Fin H, (t : ℕ) + 1 = H → s.energy t = E₁ := by
  rw [isConstrainedStorageFeasible_def]

lemma IsConstrainedStorageFeasible.to_isFreeStorageFeasible
    (hs : IsConstrainedStorageFeasible S E₀ E₁ s) : IsFreeStorageFeasible S E₀ s := by exact hs.1
lemma IsConstrainedStorageFeasible.energy_last (hs : IsConstrainedStorageFeasible S E₀ E₁ s)
    {t : Fin H} (ht : (t : ℕ) + 1 = H) : s.energy t = E₁ := by exact hs.2 t ht

end BoundsAndStorage

/-! ### Market-clearing primal formulation -/

section Primal
variable {G L : Type*} {H : ℕ}

/-- Generator and load capacity bounds for a market dispatch `x` relative to `M`. -/
def IsUnitBounded (M : EnergyMarket G L H) (x : MarketDispatch G L H) : Prop :=
  (∀ g t, 0 ≤ x.prod g t ∧ x.prod g t ≤ M.genCap g t) ∧
    (∀ l t, 0 ≤ x.demand l t ∧ x.demand l t ≤ M.loadCap l t)

lemma isUnitBounded_def (M : EnergyMarket G L H) (x : MarketDispatch G L H) :
    IsUnitBounded M x = ((∀ g t, 0 ≤ x.prod g t ∧ x.prod g t ≤ M.genCap g t) ∧
      (∀ l t, 0 ≤ x.demand l t ∧ x.demand l t ≤ M.loadCap l t)) := by rfl

section
variable {M : EnergyMarket G L H} {x : MarketDispatch G L H}

@[simp, grind =] lemma isUnitBounded_iff :
    IsUnitBounded M x ↔ (∀ g t, 0 ≤ x.prod g t ∧ x.prod g t ≤ M.genCap g t) ∧
      (∀ l t, 0 ≤ x.demand l t ∧ x.demand l t ≤ M.loadCap l t) := by rw [isUnitBounded_def]

lemma IsUnitBounded.prod_nonneg (h : IsUnitBounded M x) (g : G) (t : Fin H) :
    0 ≤ x.prod g t := by exact (h.1 g t).1
lemma IsUnitBounded.prod_le (h : IsUnitBounded M x) (g : G) (t : Fin H) :
    x.prod g t ≤ M.genCap g t := by exact (h.1 g t).2
lemma IsUnitBounded.demand_nonneg (h : IsUnitBounded M x) (l : L) (t : Fin H) :
    0 ≤ x.demand l t := by exact (h.2 l t).1
lemma IsUnitBounded.demand_le (h : IsUnitBounded M x) (l : L) (t : Fin H) :
    x.demand l t ≤ M.loadCap l t := by exact (h.2 l t).2

end

variable [Fintype G] [Fintype L]

/-- Total social welfare of market dispatch `x` in market `M`, defined as total load utility
minus total generation cost over the horizon. -/
def socialWelfare (M : EnergyMarket G L H) (x : MarketDispatch G L H) : ℝ :=
  ∑ t : Fin H, ((∑ l : L, M.loadUtil l t * x.demand l t) - ∑ g : G, M.genCost g t * x.prod g t)

lemma socialWelfare_def (M : EnergyMarket G L H) (x : MarketDispatch G L H) :
    socialWelfare M x = ∑ t : Fin H,
      ((∑ l : L, M.loadUtil l t * x.demand l t) - ∑ g : G, M.genCost g t * x.prod g t) := by rfl

@[simp] lemma socialWelfare_zero (M : EnergyMarket G L 0) (x : MarketDispatch G L 0) :
    socialWelfare M x = 0 := by rw [socialWelfare_def]; simp

/-- Power/energy balance at every time period `t`. -/
def IsEnergyBalanced (x : MarketDispatch G L H) : Prop :=
  ∀ t, (∑ l : L, x.demand l t) + x.charge t - (∑ g : G, x.prod g t) = 0

lemma isEnergyBalanced_def (x : MarketDispatch G L H) :
    IsEnergyBalanced x =
      (∀ t, (∑ l : L, x.demand l t) + x.charge t - (∑ g : G, x.prod g t) = 0) := by rfl

/-- Primal feasibility of `x` for the free market-clearing problem `F(T)`. -/
def IsFreePrimalFeasible (M : EnergyMarket G L H) (x : MarketDispatch G L H) : Prop :=
  IsEnergyBalanced x ∧ IsUnitBounded M x ∧
    IsFreeStorageFeasible M.storageCap M.initEnergy x.toStorageDispatch

lemma isFreePrimalFeasible_def (M : EnergyMarket G L H) (x : MarketDispatch G L H) :
    IsFreePrimalFeasible M x = (IsEnergyBalanced x ∧ IsUnitBounded M x ∧
      IsFreeStorageFeasible M.storageCap M.initEnergy x.toStorageDispatch) := by rfl

/-- Primal feasibility of `x` for the constrained market-clearing problem `C(T)`. -/
def IsConstrainedPrimalFeasible (M : EnergyMarket G L H) (endEnergy : ℝ)
    (x : MarketDispatch G L H) : Prop :=
  IsEnergyBalanced x ∧ IsUnitBounded M x ∧
    IsConstrainedStorageFeasible M.storageCap M.initEnergy endEnergy x.toStorageDispatch

lemma isConstrainedPrimalFeasible_def (M : EnergyMarket G L H) (E₁ : ℝ)
    (x : MarketDispatch G L H) : IsConstrainedPrimalFeasible M E₁ x = (IsEnergyBalanced x ∧
      IsUnitBounded M x ∧ IsConstrainedStorageFeasible M.storageCap M.initEnergy E₁
        x.toStorageDispatch) := by rfl

/-- Primal optimality of `x` for the free market-clearing problem `F(T)`. -/
def IsFreePrimalOptimal (M : EnergyMarket G L H) (x : MarketDispatch G L H) : Prop :=
  IsFreePrimalFeasible M x ∧
    ∀ x', IsFreePrimalFeasible M x' → socialWelfare M x' ≤ socialWelfare M x

lemma isFreePrimalOptimal_def (M : EnergyMarket G L H) (x : MarketDispatch G L H) :
    IsFreePrimalOptimal M x = (IsFreePrimalFeasible M x ∧
      ∀ x', IsFreePrimalFeasible M x' → socialWelfare M x' ≤ socialWelfare M x) := by rfl

/-- Primal optimality of `x` for the constrained market-clearing problem `C(T)`. -/
def IsConstrainedPrimalOptimal (M : EnergyMarket G L H) (endEnergy : ℝ)
    (x : MarketDispatch G L H) : Prop :=
  IsConstrainedPrimalFeasible M endEnergy x ∧
    ∀ x', IsConstrainedPrimalFeasible M endEnergy x' → socialWelfare M x' ≤ socialWelfare M x

lemma isConstrainedPrimalOptimal_def (M : EnergyMarket G L H) (E₁ : ℝ)
    (x : MarketDispatch G L H) : IsConstrainedPrimalOptimal M E₁ x =
      (IsConstrainedPrimalFeasible M E₁ x ∧
        ∀ x', IsConstrainedPrimalFeasible M E₁ x' → socialWelfare M x' ≤ socialWelfare M x) := by
  rfl

variable {M : EnergyMarket G L H} {endEnergy : ℝ} {x : MarketDispatch G L H}

@[simp, grind =] lemma isEnergyBalanced_iff :
    IsEnergyBalanced x ↔
      ∀ t, (∑ l : L, x.demand l t) + x.charge t - (∑ g : G, x.prod g t) = 0 := by
  rw [isEnergyBalanced_def]

lemma IsEnergyBalanced.eq (hx : IsEnergyBalanced x) (t : Fin H) :
    (∑ l : L, x.demand l t) + x.charge t - (∑ g : G, x.prod g t) = 0 := by exact hx t

lemma IsEnergyBalanced.sum_demand_add_charge_eq (hx : IsEnergyBalanced x) (t : Fin H) :
    (∑ l : L, x.demand l t) + x.charge t = ∑ g : G, x.prod g t := sub_eq_zero.mp (hx.eq t)

@[simp, grind =] lemma isFreePrimalFeasible_iff :
    IsFreePrimalFeasible M x ↔ IsEnergyBalanced x ∧ IsUnitBounded M x ∧
      IsFreeStorageFeasible M.storageCap M.initEnergy x.toStorageDispatch := by
  rw [isFreePrimalFeasible_def]

lemma IsFreePrimalFeasible.to_isEnergyBalanced (hx : IsFreePrimalFeasible M x) :
    IsEnergyBalanced x := by exact hx.1
lemma IsFreePrimalFeasible.to_isUnitBounded (hx : IsFreePrimalFeasible M x) :
    IsUnitBounded M x := by exact hx.2.1
lemma IsFreePrimalFeasible.to_isFreeStorageFeasible (hx : IsFreePrimalFeasible M x) :
    IsFreeStorageFeasible M.storageCap M.initEnergy x.toStorageDispatch := by exact hx.2.2

@[simp, grind =] lemma isConstrainedPrimalFeasible_iff :
    IsConstrainedPrimalFeasible M endEnergy x ↔ IsEnergyBalanced x ∧ IsUnitBounded M x ∧
      IsConstrainedStorageFeasible M.storageCap M.initEnergy endEnergy x.toStorageDispatch := by
  rw [isConstrainedPrimalFeasible_def]

lemma IsConstrainedPrimalFeasible.to_isEnergyBalanced
    (hx : IsConstrainedPrimalFeasible M endEnergy x) : IsEnergyBalanced x := by exact hx.1
lemma IsConstrainedPrimalFeasible.to_isUnitBounded
    (hx : IsConstrainedPrimalFeasible M endEnergy x) : IsUnitBounded M x := by exact hx.2.1
lemma IsConstrainedPrimalFeasible.to_isConstrainedStorageFeasible
    (hx : IsConstrainedPrimalFeasible M endEnergy x) :
    IsConstrainedStorageFeasible M.storageCap M.initEnergy endEnergy x.toStorageDispatch := by
  exact hx.2.2
lemma IsConstrainedPrimalFeasible.to_isFreePrimalFeasible
    (hx : IsConstrainedPrimalFeasible M endEnergy x) : IsFreePrimalFeasible M x :=
  ⟨hx.to_isEnergyBalanced, hx.to_isUnitBounded,
    hx.to_isConstrainedStorageFeasible.to_isFreeStorageFeasible⟩
lemma IsConstrainedPrimalFeasible.energy_last (hx : IsConstrainedPrimalFeasible M endEnergy x)
    {t : Fin H} (ht : (t : ℕ) + 1 = H) : x.energy t = endEnergy :=
  hx.to_isConstrainedStorageFeasible.energy_last ht

/-- Constrained primal feasibility equals free primal feasibility plus the terminal storage
constraint. -/
theorem isConstrainedPrimalFeasible_iff_free_and_end :
    IsConstrainedPrimalFeasible M endEnergy x ↔
      IsFreePrimalFeasible M x ∧ ∀ t : Fin H, (t : ℕ) + 1 = H → x.energy t = endEnergy := by
  rw [isConstrainedPrimalFeasible_iff, isFreePrimalFeasible_iff, isConstrainedStorageFeasible_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

@[simp, grind =] lemma isFreePrimalOptimal_iff :
    IsFreePrimalOptimal M x ↔ IsFreePrimalFeasible M x ∧
      ∀ x', IsFreePrimalFeasible M x' → socialWelfare M x' ≤ socialWelfare M x := by
  rw [isFreePrimalOptimal_def]

lemma IsFreePrimalOptimal.to_isFreePrimalFeasible (hx : IsFreePrimalOptimal M x) :
    IsFreePrimalFeasible M x := by exact hx.1
lemma IsFreePrimalOptimal.le_socialWelfare (hx : IsFreePrimalOptimal M x)
    {x' : MarketDispatch G L H} (hx' : IsFreePrimalFeasible M x') :
    socialWelfare M x' ≤ socialWelfare M x := by exact hx.2 x' hx'

@[simp, grind =] lemma isConstrainedPrimalOptimal_iff :
    IsConstrainedPrimalOptimal M endEnergy x ↔ IsConstrainedPrimalFeasible M endEnergy x ∧
      ∀ x', IsConstrainedPrimalFeasible M endEnergy x' →
        socialWelfare M x' ≤ socialWelfare M x := by
  rw [isConstrainedPrimalOptimal_def]

lemma IsConstrainedPrimalOptimal.to_isConstrainedPrimalFeasible
    (hx : IsConstrainedPrimalOptimal M endEnergy x) :
    IsConstrainedPrimalFeasible M endEnergy x := by exact hx.1
lemma IsConstrainedPrimalOptimal.le_socialWelfare (hx : IsConstrainedPrimalOptimal M endEnergy x)
    {x' : MarketDispatch G L H} (hx' : IsConstrainedPrimalFeasible M endEnergy x') :
    socialWelfare M x' ≤ socialWelfare M x := by exact hx.2 x' hx'

end Primal

end Papers.arxiv_2210_05305
