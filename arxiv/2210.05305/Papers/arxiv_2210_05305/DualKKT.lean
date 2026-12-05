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

public import Papers.arxiv_2210_05305.Defs

/-!
# Dual Problems, KKT Conditions, and Storage Profit Maximization

Dual market-clearing formulations (`FD(T)` and `CD(T)`), complementary slackness and Karush–Kuhn–
Tucker conditions, standalone storage profit-maximization formulations, and market-to-storage
projection bridges from `arXiv:2210.05305`, verified in Lean with standard axioms.

## Main declarations

- **Market duals**: `initTerm`, `freeDualObj`, `constrainedDualObj`, `IsFreeDualFeasible`,
  `IsConstrainedDualFeasible`, `IsFreeDualOptimal`, `IsConstrainedDualOptimal`.
- **Market KKT**: `IsFreeCompSlack`, `IsConstrainedCompSlack`, `IsFreeKKT`, `IsConstrainedKKT`.
- **Storage profit maximization**: `storageProfit`, `IsFreeStorageOptimal`,
  `IsConstrainedStorageOptimal`, `freeStorageDualObj`, `constrainedStorageDualObj`,
  `IsFreeStorageDualFeasible`, `IsConstrainedStorageDualFeasible`, `IsFreeStorageDualOptimal`,
  `IsConstrainedStorageDualOptimal`, `IsFreeStorageCompSlack`, `IsFreeStorageKKT`,
  `IsConstrainedStorageCompSlack`, `IsConstrainedStorageKKT`, and projection bridges from market
  duals/KKT to storage duals/KKT.

## Source correspondence

Corresponds to `sections/02_formulation.tex`,
`03_special_case.tex`, and `09_appendix.tex`:
- `\label{sec:dual}`, `\label{prob:simplified_dispatch_dual}`
  (`\label{eq:dual_gens}`–`\label{eq:dual_timelink_H}`): `initTerm`, `freeDualObj`,
  `constrainedDualObj`, `IsFreeDualFeasible`, `IsConstrainedDualFeasible`, `IsFreeDualOptimal`,
  `IsConstrainedDualOptimal`.
- `\label{prob:prof}`: `storageProfit`, `IsFreeStorageOptimal`, `IsConstrainedStorageOptimal`,
  `freeStorageDualObj`, `constrainedStorageDualObj`, `IsFreeStorageDualFeasible`,
  `IsConstrainedStorageDualFeasible`, `IsFreeStorageDualOptimal`,
  `IsConstrainedStorageDualOptimal`, `IsFreeStorageCompSlack`, `IsFreeStorageKKT`,
  `IsConstrainedStorageCompSlack`, `IsConstrainedStorageKKT`.
- `\label{ap:KKT}`,
  `\label{prob:simplified_dispatch_KKTs_D1}`: `IsFreeCompSlack`, `IsFreeKKT`,
  `IsConstrainedCompSlack`, `IsConstrainedKKT`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05305

/-! ### Market-clearing dual formulation -/

section Dual
variable {G L : Type*} {H : ℕ}

/-- Initial storage dual objective contribution `E^{\mathrm{init}} \cdot \rho_0` when `0 < H`,
and `0` when `H = 0`, defined without `0 < H` or `Nat.sub` guards. -/
def initTerm (initEnergy : ℝ) (rho : Fin H → ℝ) : ℝ :=
  ∑ t : Fin H, if (t : ℕ) = 0 then initEnergy * rho t else 0

lemma initTerm_def (initEnergy : ℝ) (rho : Fin H → ℝ) :
    initTerm initEnergy rho =
      ∑ t : Fin H, if (t : ℕ) = 0 then initEnergy * rho t else 0 := by rfl

@[simp] lemma initTerm_of_pos (initEnergy : ℝ) (rho : Fin H → ℝ) (hH : 0 < H) :
    initTerm initEnergy rho = initEnergy * rho ⟨0, hH⟩ := by
  rw [initTerm_def, Finset.sum_eq_single ⟨0, hH⟩]
  · simp
  · intro t _ ht; simp [show (t : ℕ) ≠ 0 from fun h0 ↦ ht (Fin.ext h0)]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

@[simp] lemma initTerm_zero (initEnergy : ℝ) (rho : Fin 0 → ℝ) :
    initTerm initEnergy rho = 0 := by
  rw [initTerm_def]; simp

/-- Dual feasibility for the free market-clearing dual problem `FD(T)`. -/
def IsFreeDualFeasible (M : EnergyMarket G L H) (ζ : FreeMarketDual G L H) : Prop :=
  (∀ g t, M.genCost g t - ζ.muLo g t + ζ.muHi g t - ζ.price t = 0) ∧
    (∀ l t, -M.loadUtil l t - ζ.chiLo l t + ζ.chiHi l t + ζ.price t = 0) ∧
    (∀ t, -ζ.rho t + ζ.price t = 0) ∧
    (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 → -ζ.nuLo t + ζ.nuHi t + ζ.rho t - ζ.rho t' = 0) ∧
    (∀ t : Fin H, (t : ℕ) + 1 = H → -ζ.nuLo t + ζ.nuHi t + ζ.rho t = 0) ∧
    (∀ g t, 0 ≤ ζ.muLo g t ∧ 0 ≤ ζ.muHi g t) ∧ (∀ l t, 0 ≤ ζ.chiLo l t ∧ 0 ≤ ζ.chiHi l t) ∧
    (∀ t, 0 ≤ ζ.nuLo t ∧ 0 ≤ ζ.nuHi t)

lemma isFreeDualFeasible_def (M : EnergyMarket G L H) (ζ : FreeMarketDual G L H) :
    IsFreeDualFeasible M ζ =
      ((∀ g t, M.genCost g t - ζ.muLo g t + ζ.muHi g t - ζ.price t = 0) ∧
        (∀ l t, -M.loadUtil l t - ζ.chiLo l t + ζ.chiHi l t + ζ.price t = 0) ∧
        (∀ t, -ζ.rho t + ζ.price t = 0) ∧
        (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 → -ζ.nuLo t + ζ.nuHi t + ζ.rho t - ζ.rho t' = 0) ∧
        (∀ t : Fin H, (t : ℕ) + 1 = H → -ζ.nuLo t + ζ.nuHi t + ζ.rho t = 0) ∧
        (∀ g t, 0 ≤ ζ.muLo g t ∧ 0 ≤ ζ.muHi g t) ∧ (∀ l t, 0 ≤ ζ.chiLo l t ∧ 0 ≤ ζ.chiHi l t) ∧
        (∀ t, 0 ≤ ζ.nuLo t ∧ 0 ≤ ζ.nuHi t)) := by rfl

/-- Dual feasibility for the constrained market-clearing dual problem `CD(T)`. -/
def IsConstrainedDualFeasible (M : EnergyMarket G L H) (ζ : ConstrainedMarketDual G L H) : Prop :=
  (∀ g t, M.genCost g t - ζ.muLo g t + ζ.muHi g t - ζ.price t = 0) ∧
    (∀ l t, -M.loadUtil l t - ζ.chiLo l t + ζ.chiHi l t + ζ.price t = 0) ∧
    (∀ t, -ζ.rho t + ζ.price t = 0) ∧
    (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 → -ζ.nuLo t + ζ.nuHi t + ζ.rho t - ζ.rho t' = 0) ∧
    (∀ t : Fin H, (t : ℕ) + 1 = H → -ζ.nuLo t + ζ.nuHi t + ζ.rho t - ζ.xi = 0) ∧
    (∀ g t, 0 ≤ ζ.muLo g t ∧ 0 ≤ ζ.muHi g t) ∧ (∀ l t, 0 ≤ ζ.chiLo l t ∧ 0 ≤ ζ.chiHi l t) ∧
    (∀ t, 0 ≤ ζ.nuLo t ∧ 0 ≤ ζ.nuHi t)

lemma isConstrainedDualFeasible_def (M : EnergyMarket G L H) (ζ : ConstrainedMarketDual G L H) :
    IsConstrainedDualFeasible M ζ =
      ((∀ g t, M.genCost g t - ζ.muLo g t + ζ.muHi g t - ζ.price t = 0) ∧
        (∀ l t, -M.loadUtil l t - ζ.chiLo l t + ζ.chiHi l t + ζ.price t = 0) ∧
        (∀ t, -ζ.rho t + ζ.price t = 0) ∧
        (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 → -ζ.nuLo t + ζ.nuHi t + ζ.rho t - ζ.rho t' = 0) ∧
        (∀ t : Fin H, (t : ℕ) + 1 = H → -ζ.nuLo t + ζ.nuHi t + ζ.rho t - ζ.xi = 0) ∧
        (∀ g t, 0 ≤ ζ.muLo g t ∧ 0 ≤ ζ.muHi g t) ∧ (∀ l t, 0 ≤ ζ.chiLo l t ∧ 0 ≤ ζ.chiHi l t) ∧
        (∀ t, 0 ≤ ζ.nuLo t ∧ 0 ≤ ζ.nuHi t)) := by rfl

section
variable {M : EnergyMarket G L H} {ζ : FreeMarketDual G L H} {ζc : ConstrainedMarketDual G L H}

@[simp, grind =] lemma isFreeDualFeasible_iff :
    IsFreeDualFeasible M ζ ↔
      (∀ g t, M.genCost g t - ζ.muLo g t + ζ.muHi g t - ζ.price t = 0) ∧
        (∀ l t, -M.loadUtil l t - ζ.chiLo l t + ζ.chiHi l t + ζ.price t = 0) ∧
        (∀ t, -ζ.rho t + ζ.price t = 0) ∧
        (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 → -ζ.nuLo t + ζ.nuHi t + ζ.rho t - ζ.rho t' = 0) ∧
        (∀ t : Fin H, (t : ℕ) + 1 = H → -ζ.nuLo t + ζ.nuHi t + ζ.rho t = 0) ∧
        (∀ g t, 0 ≤ ζ.muLo g t ∧ 0 ≤ ζ.muHi g t) ∧ (∀ l t, 0 ≤ ζ.chiLo l t ∧ 0 ≤ ζ.chiHi l t) ∧
        (∀ t, 0 ≤ ζ.nuLo t ∧ 0 ≤ ζ.nuHi t) := by rw [isFreeDualFeasible_def]

lemma IsFreeDualFeasible.genStat (h : IsFreeDualFeasible M ζ) (g : G) (t : Fin H) :
    M.genCost g t - ζ.muLo g t + ζ.muHi g t - ζ.price t = 0 := by exact h.1 g t
lemma IsFreeDualFeasible.loadStat (h : IsFreeDualFeasible M ζ) (l : L) (t : Fin H) :
    -M.loadUtil l t - ζ.chiLo l t + ζ.chiHi l t + ζ.price t = 0 := by exact h.2.1 l t
lemma IsFreeDualFeasible.rho_eq_price (h : IsFreeDualFeasible M ζ) (t : Fin H) :
    ζ.rho t = ζ.price t := eq_of_neg_add_eq_zero (by exact h.2.2.1 t)
lemma IsFreeDualFeasible.timelink (h : IsFreeDualFeasible M ζ) {t t' : Fin H}
    (htt' : (t' : ℕ) = (t : ℕ) + 1) : -ζ.nuLo t + ζ.nuHi t + ζ.rho t - ζ.rho t' = 0 := by
  exact h.2.2.2.1 t t' htt'
lemma IsFreeDualFeasible.timelinkLast (h : IsFreeDualFeasible M ζ) {t : Fin H}
    (ht : (t : ℕ) + 1 = H) : -ζ.nuLo t + ζ.nuHi t + ζ.rho t = 0 := by exact h.2.2.2.2.1 t ht
lemma IsFreeDualFeasible.muLo_nonneg (h : IsFreeDualFeasible M ζ) (g : G) (t : Fin H) :
    0 ≤ ζ.muLo g t := by exact (h.2.2.2.2.2.1 g t).1
lemma IsFreeDualFeasible.muHi_nonneg (h : IsFreeDualFeasible M ζ) (g : G) (t : Fin H) :
    0 ≤ ζ.muHi g t := by exact (h.2.2.2.2.2.1 g t).2
lemma IsFreeDualFeasible.chiLo_nonneg (h : IsFreeDualFeasible M ζ) (l : L) (t : Fin H) :
    0 ≤ ζ.chiLo l t := by exact (h.2.2.2.2.2.2.1 l t).1
lemma IsFreeDualFeasible.chiHi_nonneg (h : IsFreeDualFeasible M ζ) (l : L) (t : Fin H) :
    0 ≤ ζ.chiHi l t := by exact (h.2.2.2.2.2.2.1 l t).2
lemma IsFreeDualFeasible.nuLo_nonneg (h : IsFreeDualFeasible M ζ) (t : Fin H) :
    0 ≤ ζ.nuLo t := by exact (h.2.2.2.2.2.2.2 t).1
lemma IsFreeDualFeasible.nuHi_nonneg (h : IsFreeDualFeasible M ζ) (t : Fin H) :
    0 ≤ ζ.nuHi t := by exact (h.2.2.2.2.2.2.2 t).2

@[simp, grind =] lemma isConstrainedDualFeasible_iff :
    IsConstrainedDualFeasible M ζc ↔
      (∀ g t, M.genCost g t - ζc.muLo g t + ζc.muHi g t - ζc.price t = 0) ∧
        (∀ l t, -M.loadUtil l t - ζc.chiLo l t + ζc.chiHi l t + ζc.price t = 0) ∧
        (∀ t, -ζc.rho t + ζc.price t = 0) ∧
        (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 →
          -ζc.nuLo t + ζc.nuHi t + ζc.rho t - ζc.rho t' = 0) ∧
        (∀ t : Fin H, (t : ℕ) + 1 = H → -ζc.nuLo t + ζc.nuHi t + ζc.rho t - ζc.xi = 0) ∧
        (∀ g t, 0 ≤ ζc.muLo g t ∧ 0 ≤ ζc.muHi g t) ∧ (∀ l t, 0 ≤ ζc.chiLo l t ∧ 0 ≤ ζc.chiHi l t) ∧
        (∀ t, 0 ≤ ζc.nuLo t ∧ 0 ≤ ζc.nuHi t) := by rw [isConstrainedDualFeasible_def]

lemma IsConstrainedDualFeasible.genStat (h : IsConstrainedDualFeasible M ζc) (g : G) (t : Fin H) :
    M.genCost g t - ζc.muLo g t + ζc.muHi g t - ζc.price t = 0 := by exact h.1 g t
lemma IsConstrainedDualFeasible.loadStat (h : IsConstrainedDualFeasible M ζc) (l : L) (t : Fin H) :
    -M.loadUtil l t - ζc.chiLo l t + ζc.chiHi l t + ζc.price t = 0 := by exact h.2.1 l t
lemma IsConstrainedDualFeasible.rho_eq_price (h : IsConstrainedDualFeasible M ζc) (t : Fin H) :
    ζc.rho t = ζc.price t := eq_of_neg_add_eq_zero (by exact h.2.2.1 t)
lemma IsConstrainedDualFeasible.timelink (h : IsConstrainedDualFeasible M ζc) {t t' : Fin H}
    (htt' : (t' : ℕ) = (t : ℕ) + 1) : -ζc.nuLo t + ζc.nuHi t + ζc.rho t - ζc.rho t' = 0 := by
  exact h.2.2.2.1 t t' htt'
lemma IsConstrainedDualFeasible.timelinkLast (h : IsConstrainedDualFeasible M ζc) {t : Fin H}
    (ht : (t : ℕ) + 1 = H) : -ζc.nuLo t + ζc.nuHi t + ζc.rho t - ζc.xi = 0 := by
  exact h.2.2.2.2.1 t ht
lemma IsConstrainedDualFeasible.muLo_nonneg (h : IsConstrainedDualFeasible M ζc) (g : G)
    (t : Fin H) : 0 ≤ ζc.muLo g t := by exact (h.2.2.2.2.2.1 g t).1
lemma IsConstrainedDualFeasible.muHi_nonneg (h : IsConstrainedDualFeasible M ζc) (g : G)
    (t : Fin H) : 0 ≤ ζc.muHi g t := by exact (h.2.2.2.2.2.1 g t).2
lemma IsConstrainedDualFeasible.chiLo_nonneg (h : IsConstrainedDualFeasible M ζc) (l : L)
    (t : Fin H) : 0 ≤ ζc.chiLo l t := by exact (h.2.2.2.2.2.2.1 l t).1
lemma IsConstrainedDualFeasible.chiHi_nonneg (h : IsConstrainedDualFeasible M ζc) (l : L)
    (t : Fin H) : 0 ≤ ζc.chiHi l t := by exact (h.2.2.2.2.2.2.1 l t).2
lemma IsConstrainedDualFeasible.nuLo_nonneg (h : IsConstrainedDualFeasible M ζc) (t : Fin H) :
    0 ≤ ζc.nuLo t := by exact (h.2.2.2.2.2.2.2 t).1
lemma IsConstrainedDualFeasible.nuHi_nonneg (h : IsConstrainedDualFeasible M ζc) (t : Fin H) :
    0 ≤ ζc.nuHi t := by exact (h.2.2.2.2.2.2.2 t).2

end

variable [Fintype G] [Fintype L]

/-- Dual objective function for the free market-clearing dual problem `FD(T)`. -/
def freeDualObj (M : EnergyMarket G L H) (ζ : FreeMarketDual G L H) : ℝ :=
  (∑ t : Fin H, ((∑ g : G, M.genCap g t * ζ.muHi g t) +
    (∑ l : L, M.loadCap l t * ζ.chiHi l t) + M.storageCap * ζ.nuHi t)) +
    initTerm M.initEnergy ζ.rho

lemma freeDualObj_def (M : EnergyMarket G L H) (ζ : FreeMarketDual G L H) :
    freeDualObj M ζ = (∑ t : Fin H, ((∑ g : G, M.genCap g t * ζ.muHi g t) +
      (∑ l : L, M.loadCap l t * ζ.chiHi l t) + M.storageCap * ζ.nuHi t)) +
      initTerm M.initEnergy ζ.rho := by rfl

@[simp] lemma freeDualObj_zero (M : EnergyMarket G L 0) (ζ : FreeMarketDual G L 0) :
    freeDualObj M ζ = 0 := by rw [freeDualObj_def]; simp

/-- Dual objective function for the constrained market-clearing dual problem `CD(T)`,
including the `- endEnergy * ζ.xi` terminal penalty term. -/
def constrainedDualObj (M : EnergyMarket G L H) (endEnergy : ℝ)
    (ζ : ConstrainedMarketDual G L H) : ℝ :=
  freeDualObj M ζ.toFreeDual - endEnergy * ζ.xi

lemma constrainedDualObj_def (M : EnergyMarket G L H) (E₁ : ℝ)
    (ζ : ConstrainedMarketDual G L H) :
    constrainedDualObj M E₁ ζ = freeDualObj M ζ.toFreeDual - E₁ * ζ.xi := by rfl

/-- Expanded sum expression for `constrainedDualObj`. -/
theorem constrainedDualObj_eq_sum (M : EnergyMarket G L H) (E₁ : ℝ)
    (ζ : ConstrainedMarketDual G L H) :
    constrainedDualObj M E₁ ζ = (∑ t : Fin H, ((∑ g : G, M.genCap g t * ζ.muHi g t) +
      (∑ l : L, M.loadCap l t * ζ.chiHi l t) + M.storageCap * ζ.nuHi t)) +
      initTerm M.initEnergy ζ.rho - E₁ * ζ.xi := by
  rw [constrainedDualObj_def, freeDualObj_def]
  simp only [ConstrainedMarketDual.toFreeDual_muHi, ConstrainedMarketDual.toFreeDual_chiHi,
    ConstrainedMarketDual.toFreeDual_nuHi, ConstrainedMarketDual.toFreeDual_rho]

/-- Dual optimality of `ζ` for the free market-clearing dual problem `FD(T)`. -/
def IsFreeDualOptimal (M : EnergyMarket G L H) (ζ : FreeMarketDual G L H) : Prop :=
  IsFreeDualFeasible M ζ ∧ ∀ ζ', IsFreeDualFeasible M ζ' → freeDualObj M ζ ≤ freeDualObj M ζ'

lemma isFreeDualOptimal_def (M : EnergyMarket G L H) (ζ : FreeMarketDual G L H) :
    IsFreeDualOptimal M ζ = (IsFreeDualFeasible M ζ ∧
      ∀ ζ', IsFreeDualFeasible M ζ' → freeDualObj M ζ ≤ freeDualObj M ζ') := by rfl

/-- Dual optimality of `ζ` for the constrained market-clearing dual problem `CD(T)`. -/
def IsConstrainedDualOptimal (M : EnergyMarket G L H) (endEnergy : ℝ)
    (ζ : ConstrainedMarketDual G L H) : Prop :=
  IsConstrainedDualFeasible M ζ ∧
    ∀ ζ', IsConstrainedDualFeasible M ζ' →
      constrainedDualObj M endEnergy ζ ≤ constrainedDualObj M endEnergy ζ'

lemma isConstrainedDualOptimal_def (M : EnergyMarket G L H) (E₁ : ℝ)
    (ζ : ConstrainedMarketDual G L H) : IsConstrainedDualOptimal M E₁ ζ =
      (IsConstrainedDualFeasible M ζ ∧
        ∀ ζ', IsConstrainedDualFeasible M ζ' →
          constrainedDualObj M E₁ ζ ≤ constrainedDualObj M E₁ ζ') := by rfl

variable {M : EnergyMarket G L H} {endEnergy : ℝ} {ζ : FreeMarketDual G L H}
  {ζc : ConstrainedMarketDual G L H}

@[simp, grind =] lemma isFreeDualOptimal_iff :
    IsFreeDualOptimal M ζ ↔ IsFreeDualFeasible M ζ ∧
      ∀ ζ', IsFreeDualFeasible M ζ' → freeDualObj M ζ ≤ freeDualObj M ζ' := by
  rw [isFreeDualOptimal_def]

lemma IsFreeDualOptimal.to_isFreeDualFeasible (h : IsFreeDualOptimal M ζ) :
    IsFreeDualFeasible M ζ := by exact h.1
lemma IsFreeDualOptimal.le_freeDualObj (h : IsFreeDualOptimal M ζ)
    {ζ' : FreeMarketDual G L H} (h' : IsFreeDualFeasible M ζ') :
    freeDualObj M ζ ≤ freeDualObj M ζ' := by exact h.2 ζ' h'

@[simp, grind =] lemma isConstrainedDualOptimal_iff :
    IsConstrainedDualOptimal M endEnergy ζc ↔ IsConstrainedDualFeasible M ζc ∧
      ∀ ζ', IsConstrainedDualFeasible M ζ' →
        constrainedDualObj M endEnergy ζc ≤ constrainedDualObj M endEnergy ζ' := by
  rw [isConstrainedDualOptimal_def]

lemma IsConstrainedDualOptimal.to_isConstrainedDualFeasible
    (h : IsConstrainedDualOptimal M endEnergy ζc) : IsConstrainedDualFeasible M ζc := by exact h.1
lemma IsConstrainedDualOptimal.le_constrainedDualObj
    (h : IsConstrainedDualOptimal M endEnergy ζc) {ζ' : ConstrainedMarketDual G L H}
    (h' : IsConstrainedDualFeasible M ζ') :
    constrainedDualObj M endEnergy ζc ≤ constrainedDualObj M endEnergy ζ' := by exact h.2 ζ' h'

end Dual

/-! ### Karush–Kuhn–Tucker conditions -/

section KKT
variable {G L : Type*} {H : ℕ}

/-- Complementary slackness equations for the free market-clearing problem `F(T)`. -/
def IsFreeCompSlack (M : EnergyMarket G L H) (x : MarketDispatch G L H)
    (ζ : FreeMarketDual G L H) : Prop :=
  (∀ g t, x.prod g t * ζ.muLo g t = 0) ∧ (∀ g t, (M.genCap g t - x.prod g t) * ζ.muHi g t = 0) ∧
    (∀ l t, x.demand l t * ζ.chiLo l t = 0) ∧
    (∀ l t, (M.loadCap l t - x.demand l t) * ζ.chiHi l t = 0) ∧
    (∀ t, x.energy t * ζ.nuLo t = 0) ∧ (∀ t, (M.storageCap - x.energy t) * ζ.nuHi t = 0)

lemma isFreeCompSlack_def (M : EnergyMarket G L H) (x : MarketDispatch G L H)
    (ζ : FreeMarketDual G L H) :
    IsFreeCompSlack M x ζ = ((∀ g t, x.prod g t * ζ.muLo g t = 0) ∧
      (∀ g t, (M.genCap g t - x.prod g t) * ζ.muHi g t = 0) ∧
      (∀ l t, x.demand l t * ζ.chiLo l t = 0) ∧
      (∀ l t, (M.loadCap l t - x.demand l t) * ζ.chiHi l t = 0) ∧
      (∀ t, x.energy t * ζ.nuLo t = 0) ∧ (∀ t, (M.storageCap - x.energy t) * ζ.nuHi t = 0)) := by
  rfl

/-- Complementary slackness equations for the constrained market-clearing problem `C(T)`. -/
def IsConstrainedCompSlack (M : EnergyMarket G L H) (x : MarketDispatch G L H)
    (ζ : ConstrainedMarketDual G L H) : Prop :=
  IsFreeCompSlack M x ζ.toFreeDual

lemma isConstrainedCompSlack_def (M : EnergyMarket G L H) (x : MarketDispatch G L H)
    (ζ : ConstrainedMarketDual G L H) :
    IsConstrainedCompSlack M x ζ = IsFreeCompSlack M x ζ.toFreeDual := by rfl

section
variable {M : EnergyMarket G L H} {x : MarketDispatch G L H} {ζ : FreeMarketDual G L H}
  {ζc : ConstrainedMarketDual G L H}

@[simp, grind =] lemma isFreeCompSlack_iff :
    IsFreeCompSlack M x ζ ↔ (∀ g t, x.prod g t * ζ.muLo g t = 0) ∧
      (∀ g t, (M.genCap g t - x.prod g t) * ζ.muHi g t = 0) ∧
      (∀ l t, x.demand l t * ζ.chiLo l t = 0) ∧
      (∀ l t, (M.loadCap l t - x.demand l t) * ζ.chiHi l t = 0) ∧
      (∀ t, x.energy t * ζ.nuLo t = 0) ∧ (∀ t, (M.storageCap - x.energy t) * ζ.nuHi t = 0) := by
  rw [isFreeCompSlack_def]

lemma IsFreeCompSlack.prod_muLo (h : IsFreeCompSlack M x ζ) (g : G) (t : Fin H) :
    x.prod g t * ζ.muLo g t = 0 := by exact h.1 g t
lemma IsFreeCompSlack.genCap_sub_prod_muHi (h : IsFreeCompSlack M x ζ) (g : G) (t : Fin H) :
    (M.genCap g t - x.prod g t) * ζ.muHi g t = 0 := by exact h.2.1 g t
lemma IsFreeCompSlack.demand_chiLo (h : IsFreeCompSlack M x ζ) (l : L) (t : Fin H) :
    x.demand l t * ζ.chiLo l t = 0 := by exact h.2.2.1 l t
lemma IsFreeCompSlack.loadCap_sub_demand_chiHi (h : IsFreeCompSlack M x ζ) (l : L) (t : Fin H) :
    (M.loadCap l t - x.demand l t) * ζ.chiHi l t = 0 := by exact h.2.2.2.1 l t
lemma IsFreeCompSlack.energy_nuLo (h : IsFreeCompSlack M x ζ) (t : Fin H) :
    x.energy t * ζ.nuLo t = 0 := by exact h.2.2.2.2.1 t
lemma IsFreeCompSlack.storageCap_sub_energy_nuHi (h : IsFreeCompSlack M x ζ) (t : Fin H) :
    (M.storageCap - x.energy t) * ζ.nuHi t = 0 := by exact h.2.2.2.2.2 t

@[simp, grind =] lemma isConstrainedCompSlack_iff :
    IsConstrainedCompSlack M x ζc ↔ IsFreeCompSlack M x ζc.toFreeDual := by
  rw [isConstrainedCompSlack_def]

lemma IsConstrainedCompSlack.to_isFreeCompSlack (h : IsConstrainedCompSlack M x ζc) :
    IsFreeCompSlack M x ζc.toFreeDual := by exact h
lemma IsConstrainedCompSlack.prod_muLo (h : IsConstrainedCompSlack M x ζc) (g : G) (t : Fin H) :
    x.prod g t * ζc.muLo g t = 0 := by simpa using h.to_isFreeCompSlack.prod_muLo g t
lemma IsConstrainedCompSlack.genCap_sub_prod_muHi (h : IsConstrainedCompSlack M x ζc)
    (g : G) (t : Fin H) : (M.genCap g t - x.prod g t) * ζc.muHi g t = 0 := by
  simpa using h.to_isFreeCompSlack.genCap_sub_prod_muHi g t
lemma IsConstrainedCompSlack.demand_chiLo (h : IsConstrainedCompSlack M x ζc)
    (l : L) (t : Fin H) : x.demand l t * ζc.chiLo l t = 0 := by
  simpa using h.to_isFreeCompSlack.demand_chiLo l t
lemma IsConstrainedCompSlack.loadCap_sub_demand_chiHi (h : IsConstrainedCompSlack M x ζc)
    (l : L) (t : Fin H) : (M.loadCap l t - x.demand l t) * ζc.chiHi l t = 0 := by
  simpa using h.to_isFreeCompSlack.loadCap_sub_demand_chiHi l t
lemma IsConstrainedCompSlack.energy_nuLo (h : IsConstrainedCompSlack M x ζc) (t : Fin H) :
    x.energy t * ζc.nuLo t = 0 := by simpa using h.to_isFreeCompSlack.energy_nuLo t
lemma IsConstrainedCompSlack.storageCap_sub_energy_nuHi (h : IsConstrainedCompSlack M x ζc)
    (t : Fin H) : (M.storageCap - x.energy t) * ζc.nuHi t = 0 := by
  simpa using h.to_isFreeCompSlack.storageCap_sub_energy_nuHi t

end

variable [Fintype G] [Fintype L]

/-- Karush–Kuhn–Tucker optimality conditions for the free market-clearing problem `F(T)`. -/
def IsFreeKKT (M : EnergyMarket G L H) (x : MarketDispatch G L H)
    (ζ : FreeMarketDual G L H) : Prop :=
  IsFreePrimalFeasible M x ∧ IsFreeDualFeasible M ζ ∧ IsFreeCompSlack M x ζ

lemma isFreeKKT_def (M : EnergyMarket G L H) (x : MarketDispatch G L H)
    (ζ : FreeMarketDual G L H) :
    IsFreeKKT M x ζ =
      (IsFreePrimalFeasible M x ∧ IsFreeDualFeasible M ζ ∧ IsFreeCompSlack M x ζ) := by rfl

/-- Karush–Kuhn–Tucker optimality conditions for the constrained market-clearing problem `C(T)`. -/
def IsConstrainedKKT (M : EnergyMarket G L H) (endEnergy : ℝ) (x : MarketDispatch G L H)
    (ζ : ConstrainedMarketDual G L H) : Prop :=
  IsConstrainedPrimalFeasible M endEnergy x ∧
    IsConstrainedDualFeasible M ζ ∧ IsConstrainedCompSlack M x ζ

lemma isConstrainedKKT_def (M : EnergyMarket G L H) (endEnergy : ℝ) (x : MarketDispatch G L H)
    (ζ : ConstrainedMarketDual G L H) :
    IsConstrainedKKT M endEnergy x ζ = (IsConstrainedPrimalFeasible M endEnergy x ∧
      IsConstrainedDualFeasible M ζ ∧ IsConstrainedCompSlack M x ζ) := by rfl

variable {M : EnergyMarket G L H} {endEnergy : ℝ} {x : MarketDispatch G L H}
  {ζ : FreeMarketDual G L H} {ζc : ConstrainedMarketDual G L H}

@[simp, grind =] lemma isFreeKKT_iff :
    IsFreeKKT M x ζ ↔
      IsFreePrimalFeasible M x ∧ IsFreeDualFeasible M ζ ∧ IsFreeCompSlack M x ζ := by
  rw [isFreeKKT_def]

lemma IsFreeKKT.to_isFreePrimalFeasible (h : IsFreeKKT M x ζ) :
    IsFreePrimalFeasible M x := by exact h.1
lemma IsFreeKKT.to_isFreeDualFeasible (h : IsFreeKKT M x ζ) :
    IsFreeDualFeasible M ζ := by exact h.2.1
lemma IsFreeKKT.to_isFreeCompSlack (h : IsFreeKKT M x ζ) :
    IsFreeCompSlack M x ζ := by exact h.2.2

@[simp, grind =] lemma isConstrainedKKT_iff :
    IsConstrainedKKT M endEnergy x ζc ↔ IsConstrainedPrimalFeasible M endEnergy x ∧
      IsConstrainedDualFeasible M ζc ∧ IsConstrainedCompSlack M x ζc := by
  rw [isConstrainedKKT_def]

lemma IsConstrainedKKT.to_isConstrainedPrimalFeasible (h : IsConstrainedKKT M endEnergy x ζc) :
    IsConstrainedPrimalFeasible M endEnergy x := by exact h.1
lemma IsConstrainedKKT.to_isConstrainedDualFeasible (h : IsConstrainedKKT M endEnergy x ζc) :
    IsConstrainedDualFeasible M ζc := by exact h.2.1
lemma IsConstrainedKKT.to_isConstrainedCompSlack (h : IsConstrainedKKT M endEnergy x ζc) :
    IsConstrainedCompSlack M x ζc := by exact h.2.2

end KKT

/-! ### Storage profit maximization primal, dual, and KKT -/

section StorageProfit
variable {H : ℕ}

/-- Total profit earned by storage dispatch `s` facing market prices `price`. -/
def storageProfit (price : Fin H → ℝ) (s : StorageDispatch H) : ℝ :=
  ∑ t : Fin H, -price t * s.charge t

lemma storageProfit_def (price : Fin H → ℝ) (s : StorageDispatch H) :
    storageProfit price s = ∑ t : Fin H, -price t * s.charge t := by rfl

@[simp] lemma storageProfit_zero (price : Fin 0 → ℝ) (s : StorageDispatch 0) :
    storageProfit price s = 0 := by rw [storageProfit_def]; simp

/-- Optimality of `s` in the free-endpoint storage profit-maximization problem. -/
def IsFreeStorageOptimal (storageCap initEnergy : ℝ) (price : Fin H → ℝ)
    (s : StorageDispatch H) : Prop :=
  IsFreeStorageFeasible storageCap initEnergy s ∧
    ∀ s', IsFreeStorageFeasible storageCap initEnergy s' →
      storageProfit price s' ≤ storageProfit price s

lemma isFreeStorageOptimal_def (S E₀ : ℝ) (price : Fin H → ℝ) (s : StorageDispatch H) :
    IsFreeStorageOptimal S E₀ price s = (IsFreeStorageFeasible S E₀ s ∧
      ∀ s', IsFreeStorageFeasible S E₀ s' → storageProfit price s' ≤ storageProfit price s) := by
  rfl

/-- Optimality of `s` in the constrained-endpoint storage profit-maximization problem. -/
def IsConstrainedStorageOptimal (storageCap initEnergy endEnergy : ℝ) (price : Fin H → ℝ)
    (s : StorageDispatch H) : Prop :=
  IsConstrainedStorageFeasible storageCap initEnergy endEnergy s ∧
    ∀ s', IsConstrainedStorageFeasible storageCap initEnergy endEnergy s' →
      storageProfit price s' ≤ storageProfit price s

lemma isConstrainedStorageOptimal_def (S E₀ E₁ : ℝ) (price : Fin H → ℝ) (s : StorageDispatch H) :
    IsConstrainedStorageOptimal S E₀ E₁ price s = (IsConstrainedStorageFeasible S E₀ E₁ s ∧
      ∀ s', IsConstrainedStorageFeasible S E₀ E₁ s' →
        storageProfit price s' ≤ storageProfit price s) := by rfl

/-- Dual objective function for the free-endpoint storage profit-maximization problem. -/
def freeStorageDualObj (storageCap initEnergy : ℝ) (ψ : StorageDual H) : ℝ :=
  (∑ t : Fin H, storageCap * ψ.nuHi t) + initTerm initEnergy ψ.rho

lemma freeStorageDualObj_def (S E₀ : ℝ) (ψ : StorageDual H) :
    freeStorageDualObj S E₀ ψ = (∑ t : Fin H, S * ψ.nuHi t) + initTerm E₀ ψ.rho := by rfl

@[simp] lemma freeStorageDualObj_zero (S E₀ : ℝ) (ψ : StorageDual 0) :
    freeStorageDualObj S E₀ ψ = 0 := by rw [freeStorageDualObj_def]; simp

/-- Dual objective function for the constrained-endpoint storage profit-maximization problem. -/
def constrainedStorageDualObj (storageCap initEnergy endEnergy : ℝ)
    (ψ : ConstrainedStorageDual H) : ℝ :=
  freeStorageDualObj storageCap initEnergy ψ.toStorageDual - endEnergy * ψ.xi

lemma constrainedStorageDualObj_def (S E₀ E₁ : ℝ) (ψ : ConstrainedStorageDual H) :
    constrainedStorageDualObj S E₀ E₁ ψ = freeStorageDualObj S E₀ ψ.toStorageDual - E₁ * ψ.xi := by
  rfl

/-- Expanded sum expression for `constrainedStorageDualObj`. -/
theorem constrainedStorageDualObj_eq_sum (S E₀ E₁ : ℝ) (ψ : ConstrainedStorageDual H) :
    constrainedStorageDualObj S E₀ E₁ ψ =
      (∑ t : Fin H, S * ψ.nuHi t) + initTerm E₀ ψ.rho - E₁ * ψ.xi := by
  rw [constrainedStorageDualObj_def, freeStorageDualObj_def]
  simp only [ConstrainedStorageDual.toStorageDual_nuHi, ConstrainedStorageDual.toStorageDual_rho]

/-- Dual feasibility for the free-endpoint storage profit-maximization problem. -/
def IsFreeStorageDualFeasible (price : Fin H → ℝ) (ψ : StorageDual H) : Prop :=
  (∀ t, price t - ψ.rho t = 0) ∧
    (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 → -ψ.nuLo t + ψ.nuHi t + ψ.rho t - ψ.rho t' = 0) ∧
    (∀ t : Fin H, (t : ℕ) + 1 = H → -ψ.nuLo t + ψ.nuHi t + ψ.rho t = 0) ∧
    (∀ t, 0 ≤ ψ.nuLo t ∧ 0 ≤ ψ.nuHi t)

lemma isFreeStorageDualFeasible_def (price : Fin H → ℝ) (ψ : StorageDual H) :
    IsFreeStorageDualFeasible price ψ = ((∀ t, price t - ψ.rho t = 0) ∧
      (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 → -ψ.nuLo t + ψ.nuHi t + ψ.rho t - ψ.rho t' = 0) ∧
      (∀ t : Fin H, (t : ℕ) + 1 = H → -ψ.nuLo t + ψ.nuHi t + ψ.rho t = 0) ∧
      (∀ t, 0 ≤ ψ.nuLo t ∧ 0 ≤ ψ.nuHi t)) := by rfl

/-- Dual feasibility for the constrained-endpoint storage profit-maximization problem. -/
def IsConstrainedStorageDualFeasible (price : Fin H → ℝ)
    (ψ : ConstrainedStorageDual H) : Prop :=
  (∀ t, price t - ψ.rho t = 0) ∧
    (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 → -ψ.nuLo t + ψ.nuHi t + ψ.rho t - ψ.rho t' = 0) ∧
    (∀ t : Fin H, (t : ℕ) + 1 = H → -ψ.nuLo t + ψ.nuHi t + ψ.rho t - ψ.xi = 0) ∧
    (∀ t, 0 ≤ ψ.nuLo t ∧ 0 ≤ ψ.nuHi t)

lemma isConstrainedStorageDualFeasible_def (price : Fin H → ℝ) (ψ : ConstrainedStorageDual H) :
    IsConstrainedStorageDualFeasible price ψ = ((∀ t, price t - ψ.rho t = 0) ∧
      (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 → -ψ.nuLo t + ψ.nuHi t + ψ.rho t - ψ.rho t' = 0) ∧
      (∀ t : Fin H, (t : ℕ) + 1 = H → -ψ.nuLo t + ψ.nuHi t + ψ.rho t - ψ.xi = 0) ∧
      (∀ t, 0 ≤ ψ.nuLo t ∧ 0 ≤ ψ.nuHi t)) := by rfl

/-- Dual optimality of `ψ` for the free-endpoint storage profit-maximization problem. -/
def IsFreeStorageDualOptimal (storageCap initEnergy : ℝ) (price : Fin H → ℝ)
    (ψ : StorageDual H) : Prop :=
  IsFreeStorageDualFeasible price ψ ∧
    ∀ ψ', IsFreeStorageDualFeasible price ψ' →
      freeStorageDualObj storageCap initEnergy ψ ≤ freeStorageDualObj storageCap initEnergy ψ'

lemma isFreeStorageDualOptimal_def (S E₀ : ℝ) (price : Fin H → ℝ) (ψ : StorageDual H) :
    IsFreeStorageDualOptimal S E₀ price ψ = (IsFreeStorageDualFeasible price ψ ∧
      ∀ ψ', IsFreeStorageDualFeasible price ψ' →
        freeStorageDualObj S E₀ ψ ≤ freeStorageDualObj S E₀ ψ') := by rfl

/-- Dual optimality of `ψ` for the constrained-endpoint storage profit-maximization problem. -/
def IsConstrainedStorageDualOptimal (storageCap initEnergy endEnergy : ℝ) (price : Fin H → ℝ)
    (ψ : ConstrainedStorageDual H) : Prop :=
  IsConstrainedStorageDualFeasible price ψ ∧
    ∀ ψ', IsConstrainedStorageDualFeasible price ψ' →
      constrainedStorageDualObj storageCap initEnergy endEnergy ψ ≤
        constrainedStorageDualObj storageCap initEnergy endEnergy ψ'

lemma isConstrainedStorageDualOptimal_def (S E₀ E₁ : ℝ) (price : Fin H → ℝ)
    (ψ : ConstrainedStorageDual H) :
    IsConstrainedStorageDualOptimal S E₀ E₁ price ψ = (IsConstrainedStorageDualFeasible price ψ ∧
      ∀ ψ', IsConstrainedStorageDualFeasible price ψ' →
        constrainedStorageDualObj S E₀ E₁ ψ ≤ constrainedStorageDualObj S E₀ E₁ ψ') := by rfl

/-- Complementary slackness equations for the free-endpoint storage problem. -/
def IsFreeStorageCompSlack (storageCap : ℝ) (s : StorageDispatch H) (ψ : StorageDual H) : Prop :=
  (∀ t, s.energy t * ψ.nuLo t = 0) ∧ (∀ t, (storageCap - s.energy t) * ψ.nuHi t = 0)

lemma isFreeStorageCompSlack_def (S : ℝ) (s : StorageDispatch H) (ψ : StorageDual H) :
    IsFreeStorageCompSlack S s ψ =
      ((∀ t, s.energy t * ψ.nuLo t = 0) ∧ (∀ t, (S - s.energy t) * ψ.nuHi t = 0)) := by rfl

/-- KKT conditions for the free-endpoint storage profit-maximization problem. -/
def IsFreeStorageKKT (storageCap initEnergy : ℝ) (price : Fin H → ℝ) (s : StorageDispatch H)
    (ψ : StorageDual H) : Prop :=
  IsFreeStorageFeasible storageCap initEnergy s ∧
    IsFreeStorageDualFeasible price ψ ∧ IsFreeStorageCompSlack storageCap s ψ

lemma isFreeStorageKKT_def (S E₀ : ℝ) (price : Fin H → ℝ) (s : StorageDispatch H)
    (ψ : StorageDual H) :
    IsFreeStorageKKT S E₀ price s ψ = (IsFreeStorageFeasible S E₀ s ∧
      IsFreeStorageDualFeasible price ψ ∧ IsFreeStorageCompSlack S s ψ) := by rfl

/-- Complementary slackness equations for the constrained-endpoint storage problem. -/
def IsConstrainedStorageCompSlack (storageCap : ℝ) (s : StorageDispatch H)
    (ψ : ConstrainedStorageDual H) : Prop :=
  IsFreeStorageCompSlack storageCap s ψ.toStorageDual

lemma isConstrainedStorageCompSlack_def (S : ℝ) (s : StorageDispatch H)
    (ψ : ConstrainedStorageDual H) :
    IsConstrainedStorageCompSlack S s ψ = IsFreeStorageCompSlack S s ψ.toStorageDual := by rfl

/-- KKT conditions for the constrained-endpoint storage profit-maximization problem. -/
def IsConstrainedStorageKKT (storageCap initEnergy endEnergy : ℝ) (price : Fin H → ℝ)
    (s : StorageDispatch H) (ψ : ConstrainedStorageDual H) : Prop :=
  IsConstrainedStorageFeasible storageCap initEnergy endEnergy s ∧
    IsConstrainedStorageDualFeasible price ψ ∧ IsConstrainedStorageCompSlack storageCap s ψ

lemma isConstrainedStorageKKT_def (S E₀ E₁ : ℝ) (price : Fin H → ℝ) (s : StorageDispatch H)
    (ψ : ConstrainedStorageDual H) :
    IsConstrainedStorageKKT S E₀ E₁ price s ψ = (IsConstrainedStorageFeasible S E₀ E₁ s ∧
      IsConstrainedStorageDualFeasible price ψ ∧ IsConstrainedStorageCompSlack S s ψ) := by rfl

variable {S E₀ E₁ : ℝ} {price : Fin H → ℝ} {s : StorageDispatch H} {ψ : StorageDual H}
  {ψc : ConstrainedStorageDual H}

@[simp, grind =] lemma isFreeStorageOptimal_iff :
    IsFreeStorageOptimal S E₀ price s ↔ IsFreeStorageFeasible S E₀ s ∧
      ∀ s', IsFreeStorageFeasible S E₀ s' → storageProfit price s' ≤ storageProfit price s := by
  rw [isFreeStorageOptimal_def]

lemma IsFreeStorageOptimal.to_isFreeStorageFeasible (h : IsFreeStorageOptimal S E₀ price s) :
    IsFreeStorageFeasible S E₀ s := by exact h.1
lemma IsFreeStorageOptimal.le_storageProfit (h : IsFreeStorageOptimal S E₀ price s)
    {s' : StorageDispatch H} (h' : IsFreeStorageFeasible S E₀ s') :
    storageProfit price s' ≤ storageProfit price s := by exact h.2 s' h'

@[simp, grind =] lemma isConstrainedStorageOptimal_iff :
    IsConstrainedStorageOptimal S E₀ E₁ price s ↔
      IsConstrainedStorageFeasible S E₀ E₁ s ∧
        ∀ s', IsConstrainedStorageFeasible S E₀ E₁ s' →
          storageProfit price s' ≤ storageProfit price s := by rw [isConstrainedStorageOptimal_def]

lemma IsConstrainedStorageOptimal.to_isConstrainedStorageFeasible
    (h : IsConstrainedStorageOptimal S E₀ E₁ price s) :
    IsConstrainedStorageFeasible S E₀ E₁ s := by exact h.1
lemma IsConstrainedStorageOptimal.le_storageProfit
    (h : IsConstrainedStorageOptimal S E₀ E₁ price s) {s' : StorageDispatch H}
    (h' : IsConstrainedStorageFeasible S E₀ E₁ s') :
    storageProfit price s' ≤ storageProfit price s := by exact h.2 s' h'

@[simp, grind =] lemma isFreeStorageDualFeasible_iff :
    IsFreeStorageDualFeasible price ψ ↔ (∀ t, price t - ψ.rho t = 0) ∧
      (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 → -ψ.nuLo t + ψ.nuHi t + ψ.rho t - ψ.rho t' = 0) ∧
      (∀ t : Fin H, (t : ℕ) + 1 = H → -ψ.nuLo t + ψ.nuHi t + ψ.rho t = 0) ∧
      (∀ t, 0 ≤ ψ.nuLo t ∧ 0 ≤ ψ.nuHi t) := by rw [isFreeStorageDualFeasible_def]

lemma IsFreeStorageDualFeasible.price_sub_rho (h : IsFreeStorageDualFeasible price ψ)
    (t : Fin H) : price t - ψ.rho t = 0 := by exact h.1 t
lemma IsFreeStorageDualFeasible.rho_eq (h : IsFreeStorageDualFeasible price ψ) (t : Fin H) :
    ψ.rho t = price t := (sub_eq_zero.mp (h.price_sub_rho t)).symm
lemma IsFreeStorageDualFeasible.timelink (h : IsFreeStorageDualFeasible price ψ) {t t' : Fin H}
    (htt' : (t' : ℕ) = (t : ℕ) + 1) : -ψ.nuLo t + ψ.nuHi t + ψ.rho t - ψ.rho t' = 0 := by
  exact h.2.1 t t' htt'
lemma IsFreeStorageDualFeasible.timelinkLast (h : IsFreeStorageDualFeasible price ψ)
    {t : Fin H} (ht : (t : ℕ) + 1 = H) : -ψ.nuLo t + ψ.nuHi t + ψ.rho t = 0 := by
  exact h.2.2.1 t ht
lemma IsFreeStorageDualFeasible.nuLo_nonneg (h : IsFreeStorageDualFeasible price ψ) (t : Fin H) :
    0 ≤ ψ.nuLo t := by exact (h.2.2.2 t).1
lemma IsFreeStorageDualFeasible.nuHi_nonneg (h : IsFreeStorageDualFeasible price ψ) (t : Fin H) :
    0 ≤ ψ.nuHi t := by exact (h.2.2.2 t).2

@[simp, grind =] lemma isConstrainedStorageDualFeasible_iff :
    IsConstrainedStorageDualFeasible price ψc ↔ (∀ t, price t - ψc.rho t = 0) ∧
      (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 →
        -ψc.nuLo t + ψc.nuHi t + ψc.rho t - ψc.rho t' = 0) ∧
      (∀ t : Fin H, (t : ℕ) + 1 = H → -ψc.nuLo t + ψc.nuHi t + ψc.rho t - ψc.xi = 0) ∧
      (∀ t, 0 ≤ ψc.nuLo t ∧ 0 ≤ ψc.nuHi t) := by rw [isConstrainedStorageDualFeasible_def]

lemma IsConstrainedStorageDualFeasible.price_sub_rho
    (h : IsConstrainedStorageDualFeasible price ψc) (t : Fin H) :
    price t - ψc.rho t = 0 := by exact h.1 t
lemma IsConstrainedStorageDualFeasible.rho_eq (h : IsConstrainedStorageDualFeasible price ψc)
    (t : Fin H) : ψc.rho t = price t := (sub_eq_zero.mp (h.price_sub_rho t)).symm
lemma IsConstrainedStorageDualFeasible.timelink (h : IsConstrainedStorageDualFeasible price ψc)
    {t t' : Fin H} (htt' : (t' : ℕ) = (t : ℕ) + 1) :
    -ψc.nuLo t + ψc.nuHi t + ψc.rho t - ψc.rho t' = 0 := by exact h.2.1 t t' htt'
lemma IsConstrainedStorageDualFeasible.timelinkLast
    (h : IsConstrainedStorageDualFeasible price ψc) {t : Fin H} (ht : (t : ℕ) + 1 = H) :
    -ψc.nuLo t + ψc.nuHi t + ψc.rho t - ψc.xi = 0 := by exact h.2.2.1 t ht
lemma IsConstrainedStorageDualFeasible.nuLo_nonneg
    (h : IsConstrainedStorageDualFeasible price ψc) (t : Fin H) : 0 ≤ ψc.nuLo t := by
  exact (h.2.2.2 t).1
lemma IsConstrainedStorageDualFeasible.nuHi_nonneg
    (h : IsConstrainedStorageDualFeasible price ψc) (t : Fin H) : 0 ≤ ψc.nuHi t := by
  exact (h.2.2.2 t).2

@[simp, grind =] lemma isFreeStorageDualOptimal_iff :
    IsFreeStorageDualOptimal S E₀ price ψ ↔ IsFreeStorageDualFeasible price ψ ∧
      ∀ ψ', IsFreeStorageDualFeasible price ψ' →
        freeStorageDualObj S E₀ ψ ≤ freeStorageDualObj S E₀ ψ' := by
  rw [isFreeStorageDualOptimal_def]

lemma IsFreeStorageDualOptimal.to_isFreeStorageDualFeasible
    (h : IsFreeStorageDualOptimal S E₀ price ψ) : IsFreeStorageDualFeasible price ψ := by
  exact h.1
lemma IsFreeStorageDualOptimal.le_freeStorageDualObj
    (h : IsFreeStorageDualOptimal S E₀ price ψ) {ψ' : StorageDual H}
    (h' : IsFreeStorageDualFeasible price ψ') :
    freeStorageDualObj S E₀ ψ ≤ freeStorageDualObj S E₀ ψ' := by exact h.2 ψ' h'

@[simp, grind =] lemma isConstrainedStorageDualOptimal_iff :
    IsConstrainedStorageDualOptimal S E₀ E₁ price ψc ↔ IsConstrainedStorageDualFeasible price ψc ∧
      ∀ ψ', IsConstrainedStorageDualFeasible price ψ' →
        constrainedStorageDualObj S E₀ E₁ ψc ≤ constrainedStorageDualObj S E₀ E₁ ψ' := by
  rw [isConstrainedStorageDualOptimal_def]

lemma IsConstrainedStorageDualOptimal.to_isConstrainedStorageDualFeasible
    (h : IsConstrainedStorageDualOptimal S E₀ E₁ price ψc) :
    IsConstrainedStorageDualFeasible price ψc := by exact h.1
lemma IsConstrainedStorageDualOptimal.le_constrainedStorageDualObj
    (h : IsConstrainedStorageDualOptimal S E₀ E₁ price ψc) {ψ' : ConstrainedStorageDual H}
    (h' : IsConstrainedStorageDualFeasible price ψ') :
    constrainedStorageDualObj S E₀ E₁ ψc ≤ constrainedStorageDualObj S E₀ E₁ ψ' := by
  exact h.2 ψ' h'

@[simp, grind =] lemma isFreeStorageCompSlack_iff :
    IsFreeStorageCompSlack S s ψ ↔
      (∀ t, s.energy t * ψ.nuLo t = 0) ∧ (∀ t, (S - s.energy t) * ψ.nuHi t = 0) := by
  rw [isFreeStorageCompSlack_def]

lemma IsFreeStorageCompSlack.energy_nuLo (h : IsFreeStorageCompSlack S s ψ) (t : Fin H) :
    s.energy t * ψ.nuLo t = 0 := by exact h.1 t
lemma IsFreeStorageCompSlack.storageCap_sub_energy_nuHi (h : IsFreeStorageCompSlack S s ψ)
    (t : Fin H) : (S - s.energy t) * ψ.nuHi t = 0 := by exact h.2 t

@[simp, grind =] lemma isFreeStorageKKT_iff :
    IsFreeStorageKKT S E₀ price s ψ ↔ IsFreeStorageFeasible S E₀ s ∧
      IsFreeStorageDualFeasible price ψ ∧ IsFreeStorageCompSlack S s ψ := by
  rw [isFreeStorageKKT_def]

lemma IsFreeStorageKKT.to_isFreeStorageFeasible (h : IsFreeStorageKKT S E₀ price s ψ) :
    IsFreeStorageFeasible S E₀ s := by exact h.1
lemma IsFreeStorageKKT.to_isFreeStorageDualFeasible (h : IsFreeStorageKKT S E₀ price s ψ) :
    IsFreeStorageDualFeasible price ψ := by exact h.2.1
lemma IsFreeStorageKKT.to_isFreeStorageCompSlack (h : IsFreeStorageKKT S E₀ price s ψ) :
    IsFreeStorageCompSlack S s ψ := by exact h.2.2

@[simp, grind =] lemma isConstrainedStorageCompSlack_iff :
    IsConstrainedStorageCompSlack S s ψc ↔ IsFreeStorageCompSlack S s ψc.toStorageDual := by
  rw [isConstrainedStorageCompSlack_def]

lemma IsConstrainedStorageCompSlack.to_isFreeStorageCompSlack
    (h : IsConstrainedStorageCompSlack S s ψc) :
    IsFreeStorageCompSlack S s ψc.toStorageDual := by exact h
lemma IsConstrainedStorageCompSlack.energy_nuLo (h : IsConstrainedStorageCompSlack S s ψc)
    (t : Fin H) : s.energy t * ψc.nuLo t = 0 := by
  simpa using h.to_isFreeStorageCompSlack.energy_nuLo t
lemma IsConstrainedStorageCompSlack.storageCap_sub_energy_nuHi
    (h : IsConstrainedStorageCompSlack S s ψc) (t : Fin H) :
    (S - s.energy t) * ψc.nuHi t = 0 := by
  simpa using h.to_isFreeStorageCompSlack.storageCap_sub_energy_nuHi t

@[simp, grind =] lemma isConstrainedStorageKKT_iff :
    IsConstrainedStorageKKT S E₀ E₁ price s ψc ↔ IsConstrainedStorageFeasible S E₀ E₁ s ∧
      IsConstrainedStorageDualFeasible price ψc ∧ IsConstrainedStorageCompSlack S s ψc := by
  rw [isConstrainedStorageKKT_def]

lemma IsConstrainedStorageKKT.to_isConstrainedStorageFeasible
    (h : IsConstrainedStorageKKT S E₀ E₁ price s ψc) :
    IsConstrainedStorageFeasible S E₀ E₁ s := by exact h.1
lemma IsConstrainedStorageKKT.to_isConstrainedStorageDualFeasible
    (h : IsConstrainedStorageKKT S E₀ E₁ price s ψc) :
    IsConstrainedStorageDualFeasible price ψc := by exact h.2.1
lemma IsConstrainedStorageKKT.to_isConstrainedStorageCompSlack
    (h : IsConstrainedStorageKKT S E₀ E₁ price s ψc) :
    IsConstrainedStorageCompSlack S s ψc := by exact h.2.2

section MarketToStorageBridges
variable {G L : Type*}

/-- Every free market dual feasible solution projects to a free storage dual feasible solution. -/
theorem IsFreeDualFeasible.toStorageDual {M : EnergyMarket G L H} {ζ : FreeMarketDual G L H}
    (hζ : IsFreeDualFeasible M ζ) : IsFreeStorageDualFeasible ζ.price ζ.toStorageDual :=
  ⟨fun t ↦ by rw [FreeMarketDual.toStorageDual_rho, hζ.rho_eq_price t, sub_self],
    fun _ _ htt' ↦ by simpa using hζ.timelink htt',
    fun _ ht ↦ by simpa using hζ.timelinkLast ht,
    fun t ↦ ⟨by simpa using hζ.nuLo_nonneg t, by simpa using hζ.nuHi_nonneg t⟩⟩

/-- Every constrained market dual feasible solution projects to a constrained storage dual. -/
theorem IsConstrainedDualFeasible.toConstrainedStorageDual {M : EnergyMarket G L H}
    {ζ : ConstrainedMarketDual G L H} (hζ : IsConstrainedDualFeasible M ζ) :
    IsConstrainedStorageDualFeasible ζ.price ζ.toConstrainedStorageDual :=
  ⟨fun t ↦ by rw [ConstrainedMarketDual.toConstrainedStorageDual_rho, hζ.rho_eq_price t, sub_self],
    fun _ _ htt' ↦ by simpa using hζ.timelink htt',
    fun _ ht ↦ by simpa using hζ.timelinkLast ht,
    fun t ↦ ⟨by simpa using hζ.nuLo_nonneg t, by simpa using hζ.nuHi_nonneg t⟩⟩

/-- Free market complementary slackness projects to free storage complementary slackness. -/
theorem IsFreeCompSlack.toStorageCompSlack {M : EnergyMarket G L H} {x : MarketDispatch G L H}
    {ζ : FreeMarketDual G L H} (hcs : IsFreeCompSlack M x ζ) :
    IsFreeStorageCompSlack M.storageCap x.toStorageDispatch ζ.toStorageDual :=
  ⟨fun t ↦ by simpa using hcs.energy_nuLo t,
    fun t ↦ by simpa using hcs.storageCap_sub_energy_nuHi t⟩

/-- Constrained market complementary slackness projects to constrained storage slackness. -/
theorem IsConstrainedCompSlack.toConstrainedStorageCompSlack {M : EnergyMarket G L H}
    {x : MarketDispatch G L H} {ζ : ConstrainedMarketDual G L H}
    (hcs : IsConstrainedCompSlack M x ζ) :
    IsConstrainedStorageCompSlack M.storageCap x.toStorageDispatch ζ.toConstrainedStorageDual :=
  ⟨fun t ↦ by simpa using hcs.energy_nuLo t,
    fun t ↦ by simpa using hcs.storageCap_sub_energy_nuHi t⟩

/-- A free market KKT pair projects to a free storage KKT pair at price `ζ.price`. -/
theorem IsFreeKKT.toFreeStorageKKT [Fintype G] [Fintype L] {M : EnergyMarket G L H}
    {x : MarketDispatch G L H} {ζ : FreeMarketDual G L H} (hkkt : IsFreeKKT M x ζ) :
    IsFreeStorageKKT M.storageCap M.initEnergy ζ.price x.toStorageDispatch ζ.toStorageDual :=
  ⟨hkkt.to_isFreePrimalFeasible.to_isFreeStorageFeasible,
    hkkt.to_isFreeDualFeasible.toStorageDual, hkkt.to_isFreeCompSlack.toStorageCompSlack⟩

/-- A constrained market KKT pair projects to a constrained storage KKT pair. -/
theorem IsConstrainedKKT.toConstrainedStorageKKT [Fintype G] [Fintype L]
    {M : EnergyMarket G L H} {endEnergy : ℝ} {x : MarketDispatch G L H}
    {ζ : ConstrainedMarketDual G L H} (hkkt : IsConstrainedKKT M endEnergy x ζ) :
    IsConstrainedStorageKKT M.storageCap M.initEnergy endEnergy ζ.price
      x.toStorageDispatch ζ.toConstrainedStorageDual :=
  ⟨hkkt.to_isConstrainedPrimalFeasible.to_isConstrainedStorageFeasible,
    hkkt.to_isConstrainedDualFeasible.toConstrainedStorageDual,
    hkkt.to_isConstrainedCompSlack.toConstrainedStorageCompSlack⟩

end MarketToStorageBridges

end StorageProfit

end Papers.arxiv_2210_05305
