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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost Recovery, Dispatch Support, and Market Efficiency in `F(T)` and `C(T)`

Analysis of participant cost recovery, dispatch support, market efficiency, and revenue adequacy
under free-endpoint (`F(T)`) and constrained-endpoint (`C(T)`) market clearing from
`arXiv:2210.05305` (*On the Efficiency of Energy Markets with Non-Merchant Storage* by Linde
Frölke, Eléa Prat, Pierre Pinson, Richard M. Lusby, and Jalal Kazempour), verified in Lean with
standard axioms.

## Main declarations

- **Generator & load dispatch support and cost recovery**:
  `IsFreeKKT.isGenDispatchSupporting`, `IsFreeKKT.isLoadDispatchSupporting`,
  `IsFreeKKT.genProfit_nonneg`, `IsFreeKKT.loadSurplus_nonneg`,
  `IsConstrainedKKT.isGenDispatchSupporting`, `IsConstrainedKKT.isLoadDispatchSupporting`,
  `IsConstrainedKKT.genProfit_nonneg`, `IsConstrainedKKT.loadSurplus_nonneg`.
- **Storage cost recovery in `C(T)` under `E^{init} = E^{end}`**:
  `IsConstrainedStorageKKT.endEnergy_mul_xi_eq`,
  `IsConstrainedStorageKKT.storageProfit_eq_expanded`,
  `IsConstrainedStorageKKT.storageProfit_nonneg_of_eq`,
  `IsConstrainedKKT.hasCostRecovery_of_eq`, `exists_constrained_storageProfit_neg`.
- **Storage cost recovery in `F(T)`**:
  `IsFreeStorageKKT.sum_nuHi_eq`, `IsFreeStorageKKT.storageProfit_nonneg`,
  `IsFreeKKT.hasCostRecovery`.
- **Full-horizon market efficiency & revenue adequacy**:
  `IsFreeKKT.isStorageDispatchSupporting`, `IsFreeKKT.isDispatchSupporting`,
  `IsFreeKKT.isMarketEfficient`, `IsFreeKKT.isRevenueAdequate`.
- **Longer-horizon suboptimality & welfare loss under `E^{end} = E^{init}`**:
  `not_isFreeStorageOptimal_of_not_attainable_end`,
  `exists_equal_end_inefficient_and_welfare_loss`.

## Source correspondence

Corresponds to `sections/02_formulation.tex` and
`03_special_case.tex`:
- `\label{sec:3}`, `\label{sec:sec3a}`: `exists_constrained_storageProfit_neg`.
- `\label{prob:prof}`, `\label{eq:profit}`–`\label{eq:e_fix_muliply}`:
  `IsConstrainedStorageKKT.endEnergy_mul_xi_eq`,
  `IsConstrainedStorageKKT.storageProfit_eq_expanded`,
  `IsConstrainedStorageKKT.storageProfit_nonneg_of_eq`,
  `IsConstrainedKKT.hasCostRecovery_of_eq`.
- `\label{eq:dual_short}`–`\label{eq:ineq_level2}`:
  `IsFreeStorageKKT.sum_nuHi_eq`, `IsFreeStorageKKT.storageProfit_nonneg`,
  `IsFreeKKT.hasCostRecovery`.
- `\label{sec:markprop}`: `IsFreeKKT.isStorageDispatchSupporting`,
  `IsFreeKKT.isDispatchSupporting`, `IsFreeKKT.isMarketEfficient`,
  `IsFreeKKT.isRevenueAdequate`.
- `\label{prob:profit_T}`: `not_isFreeStorageOptimal_of_not_attainable_end`,
  `exists_equal_end_inefficient_and_welfare_loss`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05305

/-! ### Generator and load dispatch support and cost recovery -/

section GenLoadCostRecovery

private lemma genProfit_le_of_kkt {G L : Type*} {H : ℕ} {M : EnergyMarket G L H}
    {price p_opt p : Fin H → ℝ} {muLo muHi : Fin H → ℝ} {g : G}
    (hstat : ∀ t, M.genCost g t - muLo t + muHi t - price t = 0)
    (hmuLo : ∀ t, 0 ≤ muLo t) (hmuHi : ∀ t, 0 ≤ muHi t)
    (hcsLo : ∀ t, p_opt t * muLo t = 0)
    (hcsHi : ∀ t, (M.genCap g t - p_opt t) * muHi t = 0)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ M.genCap g t) :
    genProfit M price p g ≤ genProfit M price p_opt g := by
  rw [genProfit_def, genProfit_def, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  have h1 := hstat t
  have h2 := hcsLo t
  have h3 := hcsHi t
  have h4 : 0 ≤ (M.genCap g t - p t) * muHi t := mul_nonneg (sub_nonneg.mpr (hp t).2) (hmuHi t)
  have h5 : 0 ≤ p t * muLo t := mul_nonneg (hp t).1 (hmuLo t)
  have hid : (price t - M.genCost g t) * p_opt t - (price t - M.genCost g t) * p t =
      -(M.genCost g t - muLo t + muHi t - price t) * (p_opt t - p t) -
        p_opt t * muLo t + p t * muLo t -
        (M.genCap g t - p_opt t) * muHi t + (M.genCap g t - p t) * muHi t := by ring
  rw [hid, h1, h2, h3]
  simp only [neg_zero, zero_mul, sub_zero, zero_add]
  linarith

private lemma loadSurplus_le_of_kkt {G L : Type*} {H : ℕ} {M : EnergyMarket G L H}
    {price d_opt d : Fin H → ℝ} {chiLo chiHi : Fin H → ℝ} {l : L}
    (hstat : ∀ t, -M.loadUtil l t - chiLo t + chiHi t + price t = 0)
    (hchiLo : ∀ t, 0 ≤ chiLo t) (hchiHi : ∀ t, 0 ≤ chiHi t)
    (hcsLo : ∀ t, d_opt t * chiLo t = 0)
    (hcsHi : ∀ t, (M.loadCap l t - d_opt t) * chiHi t = 0)
    (hd : ∀ t, 0 ≤ d t ∧ d t ≤ M.loadCap l t) :
    loadSurplus M price d l ≤ loadSurplus M price d_opt l := by
  rw [loadSurplus_def, loadSurplus_def, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  have h1 := hstat t
  have h2 := hcsLo t
  have h3 := hcsHi t
  have h4 : 0 ≤ (M.loadCap l t - d t) * chiHi t := mul_nonneg (sub_nonneg.mpr (hd t).2) (hchiHi t)
  have h5 : 0 ≤ d t * chiLo t := mul_nonneg (hd t).1 (hchiLo t)
  have hid : (M.loadUtil l t - price t) * d_opt t - (M.loadUtil l t - price t) * d t =
      -(-M.loadUtil l t - chiLo t + chiHi t + price t) * (d_opt t - d t) -
        d_opt t * chiLo t + d t * chiLo t -
        (M.loadCap l t - d_opt t) * chiHi t + (M.loadCap l t - d t) * chiHi t := by ring
  rw [hid, h1, h2, h3]
  simp only [neg_zero, zero_mul, sub_zero, zero_add]
  linarith

variable {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
  {M : EnergyMarket G L H} {endEnergy : ℝ} {x : MarketDispatch G L H}
  {ζ : FreeMarketDual G L H} {ζc : ConstrainedMarketDual G L H}

/-- Under free market KKT conditions, market-clearing prices support generator dispatch. -/
theorem IsFreeKKT.isGenDispatchSupporting (hkkt : IsFreeKKT M x ζ) :
    IsGenDispatchSupporting M ζ.price x :=
  isGenDispatchSupporting_iff.mpr fun g ↦
    ⟨fun t ↦ ⟨hkkt.to_isFreePrimalFeasible.to_isUnitBounded.prod_nonneg g t,
        hkkt.to_isFreePrimalFeasible.to_isUnitBounded.prod_le g t⟩,
     fun _ hp ↦ genProfit_le_of_kkt (hkkt.to_isFreeDualFeasible.genStat g)
       (hkkt.to_isFreeDualFeasible.muLo_nonneg g) (hkkt.to_isFreeDualFeasible.muHi_nonneg g)
       (hkkt.to_isFreeCompSlack.prod_muLo g) (hkkt.to_isFreeCompSlack.genCap_sub_prod_muHi g) hp⟩

/-- Under free market KKT conditions, market-clearing prices support load dispatch. -/
theorem IsFreeKKT.isLoadDispatchSupporting (hkkt : IsFreeKKT M x ζ) :
    IsLoadDispatchSupporting M ζ.price x :=
  isLoadDispatchSupporting_iff.mpr fun l ↦
    ⟨fun t ↦ ⟨hkkt.to_isFreePrimalFeasible.to_isUnitBounded.demand_nonneg l t,
        hkkt.to_isFreePrimalFeasible.to_isUnitBounded.demand_le l t⟩,
     fun _ hd ↦ loadSurplus_le_of_kkt (hkkt.to_isFreeDualFeasible.loadStat l)
       (hkkt.to_isFreeDualFeasible.chiLo_nonneg l) (hkkt.to_isFreeDualFeasible.chiHi_nonneg l)
       (hkkt.to_isFreeCompSlack.demand_chiLo l)
       (hkkt.to_isFreeCompSlack.loadCap_sub_demand_chiHi l) hd⟩

/-- Every generator achieves nonnegative profit under free market KKT conditions. -/
theorem IsFreeKKT.genProfit_nonneg (hkkt : IsFreeKKT M x ζ) (g : G) :
    0 ≤ genProfit M ζ.price (x.prod g) g := by
  have h0 : genProfit M ζ.price (fun _ ↦ 0) g = 0 := by rw [genProfit_def]; simp
  rw [← h0]
  exact hkkt.isGenDispatchSupporting.le_genProfit fun t ↦
    ⟨le_rfl, (hkkt.isGenDispatchSupporting.prod_bounds g t).1.trans
      (hkkt.isGenDispatchSupporting.prod_bounds g t).2⟩

/-- Every load achieves nonnegative surplus under free market KKT conditions. -/
theorem IsFreeKKT.loadSurplus_nonneg (hkkt : IsFreeKKT M x ζ) (l : L) :
    0 ≤ loadSurplus M ζ.price (x.demand l) l := by
  have h0 : loadSurplus M ζ.price (fun _ ↦ 0) l = 0 := by rw [loadSurplus_def]; simp
  rw [← h0]
  exact hkkt.isLoadDispatchSupporting.le_loadSurplus fun t ↦
    ⟨le_rfl, (hkkt.isLoadDispatchSupporting.demand_bounds l t).1.trans
      (hkkt.isLoadDispatchSupporting.demand_bounds l t).2⟩

/-- Under constrained market KKT conditions, market-clearing prices support generator dispatch. -/
theorem IsConstrainedKKT.isGenDispatchSupporting (hkkt : IsConstrainedKKT M endEnergy x ζc) :
    IsGenDispatchSupporting M ζc.price x :=
  isGenDispatchSupporting_iff.mpr fun g ↦
    ⟨fun t ↦ ⟨hkkt.to_isConstrainedPrimalFeasible.to_isUnitBounded.prod_nonneg g t,
        hkkt.to_isConstrainedPrimalFeasible.to_isUnitBounded.prod_le g t⟩,
     fun _ hp ↦ genProfit_le_of_kkt (hkkt.to_isConstrainedDualFeasible.genStat g)
       (hkkt.to_isConstrainedDualFeasible.muLo_nonneg g)
       (hkkt.to_isConstrainedDualFeasible.muHi_nonneg g)
       (hkkt.to_isConstrainedCompSlack.prod_muLo g)
       (hkkt.to_isConstrainedCompSlack.genCap_sub_prod_muHi g) hp⟩

/-- Under constrained market KKT conditions, market-clearing prices support load dispatch. -/
theorem IsConstrainedKKT.isLoadDispatchSupporting (hkkt : IsConstrainedKKT M endEnergy x ζc) :
    IsLoadDispatchSupporting M ζc.price x :=
  isLoadDispatchSupporting_iff.mpr fun l ↦
    ⟨fun t ↦ ⟨hkkt.to_isConstrainedPrimalFeasible.to_isUnitBounded.demand_nonneg l t,
        hkkt.to_isConstrainedPrimalFeasible.to_isUnitBounded.demand_le l t⟩,
     fun _ hd ↦ loadSurplus_le_of_kkt (hkkt.to_isConstrainedDualFeasible.loadStat l)
       (hkkt.to_isConstrainedDualFeasible.chiLo_nonneg l)
       (hkkt.to_isConstrainedDualFeasible.chiHi_nonneg l)
       (hkkt.to_isConstrainedCompSlack.demand_chiLo l)
       (hkkt.to_isConstrainedCompSlack.loadCap_sub_demand_chiHi l) hd⟩

/-- Every generator achieves nonnegative profit under constrained market KKT conditions. -/
theorem IsConstrainedKKT.genProfit_nonneg (hkkt : IsConstrainedKKT M endEnergy x ζc) (g : G) :
    0 ≤ genProfit M ζc.price (x.prod g) g := by
  have h0 : genProfit M ζc.price (fun _ ↦ 0) g = 0 := by rw [genProfit_def]; simp
  rw [← h0]
  exact hkkt.isGenDispatchSupporting.le_genProfit fun t ↦
    ⟨le_rfl, (hkkt.isGenDispatchSupporting.prod_bounds g t).1.trans
      (hkkt.isGenDispatchSupporting.prod_bounds g t).2⟩

/-- Every load achieves nonnegative surplus under constrained market KKT conditions. -/
theorem IsConstrainedKKT.loadSurplus_nonneg (hkkt : IsConstrainedKKT M endEnergy x ζc) (l : L) :
    0 ≤ loadSurplus M ζc.price (x.demand l) l := by
  have h0 : loadSurplus M ζc.price (fun _ ↦ 0) l = 0 := by rw [loadSurplus_def]; simp
  rw [← h0]
  exact hkkt.isLoadDispatchSupporting.le_loadSurplus fun t ↦
    ⟨le_rfl, (hkkt.isLoadDispatchSupporting.demand_bounds l t).1.trans
      (hkkt.isLoadDispatchSupporting.demand_bounds l t).2⟩

end GenLoadCostRecovery

/-! ### Storage cost recovery in `C(T)` and `F(T)` -/

section StorageCostRecovery

private lemma sum_rho_telescoping {n : ℕ} (rho : Fin (n + 1) → ℝ) (xiOpt : ℝ)
    (nuLo nuHi : Fin (n + 1) → ℝ)
    (htl : ∀ t t' : Fin (n + 1), (t' : ℕ) = (t : ℕ) + 1 →
      -nuLo t + nuHi t + rho t - rho t' = 0)
    (hlast : ∀ t : Fin (n + 1), (t : ℕ) + 1 = n + 1 → -nuLo t + nuHi t + rho t - xiOpt = 0) :
    -(∑ t : Fin (n + 1), nuLo t) + (∑ t : Fin (n + 1), nuHi t) + rho 0 - xiOpt = 0 := by
  induction n generalizing xiOpt with
  | zero =>
    simpa [Fin.sum_univ_one] using hlast 0 rfl
  | succ m ih =>
    let rho' : Fin (m + 1) → ℝ := fun i ↦ rho i.castSucc
    let nuLo' : Fin (m + 1) → ℝ := fun i ↦ nuLo i.castSucc
    let nuHi' : Fin (m + 1) → ℝ := fun i ↦ nuHi i.castSucc
    have hlast' : ∀ t : Fin (m + 1), (t : ℕ) + 1 = m + 1 →
        -nuLo' t + nuHi' t + rho' t - rho (Fin.last (m + 1)) = 0 := by
      intro t ht
      have htt' : ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) = (t.castSucc : ℕ) + 1 := by
        simp; omega
      exact htl t.castSucc (Fin.last (m + 1)) htt'
    have hrec := ih rho' (rho (Fin.last (m + 1))) nuLo' nuHi'
      (fun (t t' : Fin (m + 1)) (htt' : (t' : ℕ) = (t : ℕ) + 1) ↦
        htl t.castSucc t'.castSucc (by simpa using htt')) hlast'
    have hfl : -nuLo (Fin.last (m + 1)) + nuHi (Fin.last (m + 1)) +
        rho (Fin.last (m + 1)) - xiOpt = 0 := hlast (Fin.last (m + 1)) (by simp)
    rw [Fin.sum_univ_castSucc (f := nuLo), Fin.sum_univ_castSucc (f := nuHi)]
    change -(∑ i : Fin (m + 1), nuLo' i + nuLo (Fin.last (m + 1))) +
      (∑ i : Fin (m + 1), nuHi' i + nuHi (Fin.last (m + 1))) + rho' 0 - xiOpt = 0
    linarith

/-- Equation (5): multiplying the summed dual time-linking equations
in `C(T)` by `E₁` expresses `E₁ * ψc.xi` in terms of `nuLo`, `nuHi`, and `initTerm E₁ ψc.rho`. -/
theorem IsConstrainedStorageKKT.endEnergy_mul_xi_eq {H : ℕ} {S E₀ E₁ : ℝ} {price : Fin H → ℝ}
    {s : StorageDispatch H} {ψc : ConstrainedStorageDual H} (hH : 0 < H)
    (hkkt : IsConstrainedStorageKKT S E₀ E₁ price s ψc) :
    E₁ * ψc.xi = -(∑ t : Fin H, E₁ * ψc.nuLo t) + (∑ t : Fin H, E₁ * ψc.nuHi t) +
      initTerm E₁ ψc.rho := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
  have htel := sum_rho_telescoping ψc.rho ψc.xi ψc.nuLo ψc.nuHi
    (fun _ _ htt' ↦ hkkt.to_isConstrainedStorageDualFeasible.timelink htt')
    (fun _ ht ↦ hkkt.to_isConstrainedStorageDualFeasible.timelinkLast ht)
  rw [initTerm_of_pos E₁ ψc.rho hH, ← Finset.mul_sum, ← Finset.mul_sum]
  change E₁ * ψc.xi = -(E₁ * ∑ t : Fin (n + 1), ψc.nuLo t) +
    (E₁ * ∑ t : Fin (n + 1), ψc.nuHi t) + E₁ * ψc.rho 0
  have hmul : E₁ * (-(∑ t : Fin (n + 1), ψc.nuLo t) + (∑ t : Fin (n + 1), ψc.nuHi t) +
      ψc.rho 0 - ψc.xi) = 0 := by rw [htel, mul_zero]
  linarith

/-- Equation (6): expanded storage profit decomposition in `C(T)` separating capacity-rent terms
from the initial-minus-final energy boundary term `initTerm (E₀ - E₁) ψc.rho`. -/
theorem IsConstrainedStorageKKT.storageProfit_eq_expanded {H : ℕ} {S E₀ E₁ : ℝ}
    {price : Fin H → ℝ} {s : StorageDispatch H} {ψc : ConstrainedStorageDual H} (hH : 0 < H)
    (hkkt : IsConstrainedStorageKKT S E₀ E₁ price s ψc) :
    storageProfit price s =
      (∑ t : Fin H, (S - E₁) * ψc.nuHi t) + (∑ t : Fin H, E₁ * ψc.nuLo t) +
        initTerm (E₀ - E₁) ψc.rho := by
  rw [hkkt.storageProfit_eq_constrainedStorageDualObj hH, constrainedStorageDualObj_eq_sum,
    hkkt.endEnergy_mul_xi_eq hH, initTerm_of_pos E₀ ψc.rho hH, initTerm_of_pos E₁ ψc.rho hH,
    initTerm_of_pos (E₀ - E₁) ψc.rho hH]
  have hsub : (∑ t : Fin H, S * ψc.nuHi t) - ∑ t : Fin H, E₁ * ψc.nuHi t =
      ∑ t : Fin H, (S - E₁) * ψc.nuHi t := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  linarith [sub_mul E₀ E₁ (ψc.rho ⟨0, hH⟩)]

/-- Equation (7): under `E₀ = E₁`, every KKT storage dispatch in `C(T)` achieves nonnegative
profit. -/
theorem IsConstrainedStorageKKT.storageProfit_nonneg_of_eq {H : ℕ} {S E₀ E₁ : ℝ}
    {price : Fin H → ℝ} {s : StorageDispatch H} {ψc : ConstrainedStorageDual H} (hH : 0 < H)
    (hkkt : IsConstrainedStorageKKT S E₀ E₁ price s ψc) (heq : E₀ = E₁) :
    0 ≤ storageProfit price s := by
  let tLast : Fin H := ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩
  have hE₁_eq : s.energy tLast = E₁ :=
    hkkt.to_isConstrainedStorageFeasible.energy_last (t := tLast) (Nat.sub_add_cancel hH)
  have hE₁_lo : 0 ≤ E₁ :=
    hE₁_eq ▸ hkkt.to_isConstrainedStorageFeasible.to_isFreeStorageFeasible.energy_nonneg tLast
  have hE₁_hi : E₁ ≤ S :=
    hE₁_eq ▸ hkkt.to_isConstrainedStorageFeasible.to_isFreeStorageFeasible.energy_le tLast
  rw [hkkt.storageProfit_eq_expanded hH, heq, sub_self, initTerm_of_pos 0 ψc.rho hH, zero_mul,
    add_zero]
  exact add_nonneg
    (Finset.sum_nonneg fun t _ ↦
      mul_nonneg (sub_nonneg.mpr hE₁_hi) (hkkt.to_isConstrainedStorageDualFeasible.nuHi_nonneg t))
    (Finset.sum_nonneg fun t _ ↦
      mul_nonneg hE₁_lo (hkkt.to_isConstrainedStorageDualFeasible.nuLo_nonneg t))

/-- Strong-duality cost recovery (`\label{eq:profit}`–`\label{eq:e_fix_muliply}`): any optimal
storage dispatch in the constrained-endpoint problem `prob:prof` with `E₀ = E₁` has nonnegative
profit. -/
theorem IsConstrainedStorageOptimal.storageProfit_nonneg_of_eq {H : ℕ} {S E₀ E₁ : ℝ}
    {price : Fin H → ℝ} {s : StorageDispatch H} (hH : 0 < H)
    (hs : IsConstrainedStorageOptimal S E₀ E₁ price s) (heq : E₀ = E₁) :
    0 ≤ storageProfit price s := by
  obtain ⟨_, hkkt⟩ := exists_isConstrainedStorageKKT_of_isConstrainedStorageOptimal hH hs
  exact hkkt.storageProfit_nonneg_of_eq hH heq

/-- Cost recovery holds for all participants in `C(T)` when `M.initEnergy = endEnergy`. -/
theorem IsConstrainedKKT.hasCostRecovery_of_eq {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    (hH : 0 < H) {M : EnergyMarket G L H} {endEnergy : ℝ} {x : MarketDispatch G L H}
    {ζc : ConstrainedMarketDual G L H}
    (hkkt : IsConstrainedKKT M endEnergy x ζc) (heq : M.initEnergy = endEnergy) :
    HasCostRecovery M ζc.price x :=
  hasCostRecovery_iff.mpr ⟨hkkt.genProfit_nonneg, hkkt.loadSurplus_nonneg,
    hkkt.toConstrainedStorageKKT.storageProfit_nonneg_of_eq hH heq⟩

/-- Strong-duality cost recovery for any optimal primal–dual pair `(x, ζc)` of `C(T)` when
`M.initEnergy = endEnergy`. -/
theorem IsConstrainedPrimalOptimal.hasCostRecovery_of_eq {G L : Type*} [Fintype G] [Fintype L]
    {H : ℕ} (hH : 0 < H) {M : EnergyMarket G L H} {endEnergy : ℝ} {x : MarketDispatch G L H}
    {ζc : ConstrainedMarketDual G L H} (hx : IsConstrainedPrimalOptimal M endEnergy x)
    (hζ : IsConstrainedDualOptimal M endEnergy ζc) (heq : M.initEnergy = endEnergy) :
    HasCostRecovery M ζc.price x :=
  ((isConstrainedKKT_iff_optimal hH).mpr ⟨hx, hζ⟩).hasCostRecovery_of_eq hH heq

/-- Concrete two-period counterexample (`S = 2`, `E₀ = 0`, `E₁ = 2`, prices `[10, 5]`) showing
that `C(T)` with `E₀ ≠ E₁` can yield strictly negative storage profit (`¬ HasCostRecovery`). -/
theorem exists_constrained_storageProfit_neg :
    ∃ (M : EnergyMarket Unit Unit 2) (endEnergy : ℝ) (x : MarketDispatch Unit Unit 2)
      (ζc : ConstrainedMarketDual Unit Unit 2),
      IsNonnegBounds M ∧ IsConstrainedKKT M endEnergy x ζc ∧
        storageProfit ζc.price x.toStorageDispatch < 0 ∧ ¬ HasCostRecovery M ζc.price x := by
  let M : EnergyMarket Unit Unit 2 := {
    storageCap := 2
    initEnergy := 0
    genCap := fun _ _ ↦ 2
    loadCap := fun _ _ ↦ 0
    genCost := fun _ t ↦ if (t : ℕ) = 0 then 10 else 5
    loadUtil := fun _ _ ↦ 0
  }
  let x : MarketDispatch Unit Unit 2 := {
    prod := fun _ t ↦ if (t : ℕ) = 0 then 0 else 2
    demand := fun _ _ ↦ 0
    charge := fun t ↦ if (t : ℕ) = 0 then 0 else 2
    energy := fun t ↦ if (t : ℕ) = 0 then 0 else 2
  }
  let ζc : ConstrainedMarketDual Unit Unit 2 := {
    price := fun t ↦ if (t : ℕ) = 0 then 10 else 5
    muLo := fun _ _ ↦ 0
    muHi := fun _ _ ↦ 0
    chiLo := fun _ t ↦ if (t : ℕ) = 0 then 10 else 5
    chiHi := fun _ _ ↦ 0
    rho := fun t ↦ if (t : ℕ) = 0 then 10 else 5
    nuLo := fun t ↦ if (t : ℕ) = 0 then 5 else 0
    nuHi := fun _ ↦ 0
    xi := 5
  }
  have hprim : IsConstrainedPrimalFeasible M 2 x := by
    rw [isConstrainedPrimalFeasible_iff, isEnergyBalanced_iff, isUnitBounded_iff,
      isConstrainedStorageFeasible_iff, isFreeStorageFeasible_iff]
    refine ⟨fun t ↦ ?_, ⟨fun _ t ↦ ?_, fun _ t ↦ ?_⟩,
        ⟨⟨fun t ↦ ?_, fun t ht0 ↦ ?_, fun t t' htt' ↦ ?_⟩, fun t ht ↦ ?_⟩⟩
    · fin_cases t <;> simp [x]
    · fin_cases t <;> simp [M, x]
    · fin_cases t <;> simp [M, x]
    · fin_cases t <;> simp [M, x]
    · fin_cases t <;> simp [M, x] at ht0 ⊢
    · fin_cases t <;> fin_cases t' <;> simp [x] at htt' ⊢
    · fin_cases t <;> simp [x] at ht ⊢
  have hdual : IsConstrainedDualFeasible M ζc := by
    rw [isConstrainedDualFeasible_iff]
    refine ⟨fun _ t ↦ ?_, fun _ t ↦ ?_, fun t ↦ ?_, fun t t' htt' ↦ ?_, fun t ht ↦ ?_,
        fun _ t ↦ ?_, fun _ t ↦ ?_, fun t ↦ ?_⟩
    · fin_cases t <;> simp [M, ζc]
    · fin_cases t <;> simp [M, ζc]
    · fin_cases t <;> simp [ζc]
    · fin_cases t <;> fin_cases t' <;> simp [ζc] at htt' ⊢; norm_num
    · fin_cases t <;> simp [ζc] at ht ⊢
    · fin_cases t <;> simp [ζc]
    · fin_cases t <;> simp [ζc]
    · fin_cases t <;> simp [ζc]
  have hcs : IsConstrainedCompSlack M x ζc := by
    rw [isConstrainedCompSlack_iff, isFreeCompSlack_iff]
    refine ⟨fun _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩ <;>
      fin_cases t <;> simp [M, x, ζc]
  have hkkt : IsConstrainedKKT M 2 x ζc :=
    isConstrainedKKT_iff.mpr ⟨hprim, hdual, hcs⟩
  have hprof : storageProfit ζc.price x.toStorageDispatch = -10 := by
    rw [storageProfit_def, Fin.sum_univ_two]
    simp [x, ζc]
    norm_num
  refine ⟨M, 2, x, ζc, ?_, hkkt, by linarith, fun hcr ↦ ?_⟩
  · rw [isNonnegBounds_iff]; simp [M]
  · linarith [hcr.storageProfit_nonneg]

/-- Equation (10): summing the free storage dual time-linking equations
yields `(∑ t, ψ.nuHi t) = (∑ t, ψ.nuLo t) - initTerm 1 ψ.rho`. -/
theorem IsFreeStorageKKT.sum_nuHi_eq {H : ℕ} {S E₀ : ℝ} {price : Fin H → ℝ}
    {s : StorageDispatch H} {ψ : StorageDual H}
    (hkkt : IsFreeStorageKKT S E₀ price s ψ) :
    (∑ t : Fin H, ψ.nuHi t) = (∑ t : Fin H, ψ.nuLo t) - initTerm 1 ψ.rho := by
  cases H with
  | zero => simp
  | succ n =>
    have htel := sum_rho_telescoping ψ.rho 0 ψ.nuLo ψ.nuHi
      (fun _ _ htt' ↦ hkkt.to_isFreeStorageDualFeasible.timelink htt')
      (fun t ht ↦ by
        rw [sub_zero]
        exact hkkt.to_isFreeStorageDualFeasible.timelinkLast ht)
    rw [initTerm_of_pos 1 ψ.rho (Nat.succ_pos n), one_mul]
    simp only [Fin.zero_eta]
    linarith

/-- Equations (11)–(14) (`\label{eq:ineq_nu}`–`\label{eq:ineq_level2}`): every KKT storage
dispatch in the free-endpoint problem `F(T)` achieves nonnegative profit when `0 ≤ E₀ ≤ S`. -/
theorem IsFreeStorageKKT.storageProfit_nonneg {H : ℕ} {S E₀ : ℝ} {price : Fin H → ℝ}
    {s : StorageDispatch H} {ψ : StorageDual H}
    (hE₀ : 0 ≤ E₀) (hE₀S : E₀ ≤ S) (hkkt : IsFreeStorageKKT S E₀ price s ψ) :
    0 ≤ storageProfit price s := by
  rw [hkkt.storageProfit_eq_freeStorageDualObj, freeStorageDualObj_def, ← Finset.mul_sum]
  have hnuLo_nonneg : 0 ≤ ∑ t : Fin H, ψ.nuLo t :=
    Finset.sum_nonneg fun t _ ↦ hkkt.to_isFreeStorageDualFeasible.nuLo_nonneg t
  have hnuHi_nonneg : 0 ≤ ∑ t : Fin H, ψ.nuHi t :=
    Finset.sum_nonneg fun t _ ↦ hkkt.to_isFreeStorageDualFeasible.nuHi_nonneg t
  have h1 : -initTerm 1 ψ.rho ≤ ∑ t : Fin H, ψ.nuHi t := by
    linarith [hkkt.sum_nuHi_eq]
  have h2 : E₀ * (-initTerm 1 ψ.rho) ≤ E₀ * ∑ t : Fin H, ψ.nuHi t :=
    mul_le_mul_of_nonneg_left h1 hE₀
  have h3 : E₀ * ∑ t : Fin H, ψ.nuHi t ≤ S * ∑ t : Fin H, ψ.nuHi t :=
    mul_le_mul_of_nonneg_right hE₀S hnuHi_nonneg
  have hinit : E₀ * (-initTerm 1 ψ.rho) = -initTerm E₀ ψ.rho := by
    cases H with
    | zero => simp
    | succ n =>
      rw [initTerm_of_pos 1 ψ.rho (Nat.succ_pos n), initTerm_of_pos E₀ ψ.rho (Nat.succ_pos n)]
      ring
  rw [hinit] at h2
  linarith

/-- Strong-duality cost recovery: any optimal storage dispatch in the
free-endpoint storage problem `prob:prof` has nonnegative profit when `0 ≤ E₀ ≤ S`. -/
theorem IsFreeStorageOptimal.storageProfit_nonneg {H : ℕ} {S E₀ : ℝ} {price : Fin H → ℝ}
    {s : StorageDispatch H} (hE₀ : 0 ≤ E₀) (hE₀S : E₀ ≤ S)
    (hs : IsFreeStorageOptimal S E₀ price s) :
    0 ≤ storageProfit price s := by
  obtain ⟨_, hkkt⟩ := exists_isFreeStorageKKT_of_isFreeStorageOptimal hs
  exact hkkt.storageProfit_nonneg hE₀ hE₀S

/-- Unconditional cost recovery for all market participants in the free-endpoint market `F(T)`
under physical parameter bounds `IsNonnegBounds M`. -/
theorem IsFreeKKT.hasCostRecovery {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    {M : EnergyMarket G L H} {x : MarketDispatch G L H} {ζ : FreeMarketDual G L H}
    (hb : IsNonnegBounds M) (hkkt : IsFreeKKT M x ζ) :
    HasCostRecovery M ζ.price x :=
  hasCostRecovery_iff.mpr ⟨hkkt.genProfit_nonneg, hkkt.loadSurplus_nonneg,
    hkkt.toFreeStorageKKT.storageProfit_nonneg hb.initEnergy_nonneg
      hb.initEnergy_le_storageCap⟩

end StorageCostRecovery

/-! ### Full-horizon market efficiency and revenue adequacy -/

section MarketEfficiency

variable {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
  {M : EnergyMarket G L H} {x : MarketDispatch G L H} {ζ : FreeMarketDual G L H}

/-- Under free market KKT conditions, market-clearing prices support the storage dispatch. -/
theorem IsFreeKKT.isStorageDispatchSupporting (hkkt : IsFreeKKT M x ζ) :
    IsStorageDispatchSupporting M ζ.price x :=
  isStorageDispatchSupporting_iff.mpr hkkt.toFreeStorageKKT.to_isFreeStorageOptimal

/-- Under free market KKT conditions, market-clearing prices are dispatch supporting for all
participants (generators, loads, and storage). -/
theorem IsFreeKKT.isDispatchSupporting (hkkt : IsFreeKKT M x ζ) :
    IsDispatchSupporting M ζ.price x :=
  isDispatchSupporting_iff.mpr ⟨hkkt.isGenDispatchSupporting, hkkt.isLoadDispatchSupporting,
    hkkt.isStorageDispatchSupporting⟩

/-- Every KKT pair `(x, ζ)` of the full-horizon free-endpoint market `F(T)` is market
efficient. -/
theorem IsFreeKKT.isMarketEfficient (hkkt : IsFreeKKT M x ζ) :
    IsMarketEfficient M ζ.price x :=
  isMarketEfficient_iff.mpr ⟨hkkt.to_isFreePrimalOptimal, hkkt.isDispatchSupporting⟩

/-- Every KKT pair `(x, ζ)` of the free-endpoint market `F(T)` is revenue adequate. -/
theorem IsFreeKKT.isRevenueAdequate (hkkt : IsFreeKKT M x ζ) :
    IsRevenueAdequate ζ.price x :=
  hkkt.to_isFreePrimalFeasible.to_isEnergyBalanced.isRevenueAdequate ζ.price

/-- By strong LP duality, every free primal optimal dispatch `x` of `F(T)` under `IsNonnegBounds M`
admits a dual multiplier `ζ` achieving market efficiency, participant cost recovery, and revenue
adequacy. -/
theorem IsFreePrimalOptimal.exists_isMarketEfficient_and_hasCostRecovery
    (hb : IsNonnegBounds M) (hx : IsFreePrimalOptimal M x) :
    ∃ ζ : FreeMarketDual G L H,
      IsFreeDualOptimal M ζ ∧ IsMarketEfficient M ζ.price x ∧
        HasCostRecovery M ζ.price x ∧ IsRevenueAdequate ζ.price x := by
  obtain ⟨ζ, hkkt⟩ := exists_isFreeKKT_of_isFreePrimalOptimal hx
  exact ⟨ζ, hkkt.to_isFreeDualOptimal, hkkt.isMarketEfficient, hkkt.hasCostRecovery hb,
    hkkt.isRevenueAdequate⟩

end MarketEfficiency

/-! ### Longer-horizon storage suboptimality and welfare loss under `E^{end} = E^{init}` -/

section HorizonSuboptimality

private lemma forall_fin1 {P : Fin 1 → Prop} (h : P 0) : ∀ t : Fin 1, P t := fun t ↦ by
  fin_cases t
  exact h

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ t : Fin 2, P t := fun t ↦ by
  fin_cases t <;> assumption

/-- If `s_long` is the unique optimal storage dispatch on a longer horizon `H_long ≥ H > 0` and
its period-`H - 1` state of energy differs from `s.energy ⟨H - 1, _⟩`, then no longer-horizon
dispatch `s'` matching `s.energy ⟨H - 1, _⟩` at period `H - 1` is storage-optimal. -/
theorem not_isFreeStorageOptimal_of_not_attainable_end {H H_long : ℕ} (hH : 0 < H)
    (hHH : H ≤ H_long) {S E₀ : ℝ} {price_long : Fin H_long → ℝ}
    {s : StorageDispatch H} {s_long s' : StorageDispatch H_long}
    (hs_long : IsFreeStorageFeasible S E₀ s_long)
    (huniq : ∀ s'', IsFreeStorageFeasible S E₀ s'' → s'' ≠ s_long →
      storageProfit price_long s'' < storageProfit price_long s_long)
    (hne : s.energy ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ ≠
      s_long.energy ⟨H - 1, lt_of_lt_of_le (Nat.sub_lt hH Nat.one_pos) hHH⟩)
    (hs'_end : s'.energy ⟨H - 1, lt_of_lt_of_le (Nat.sub_lt hH Nat.one_pos) hHH⟩ =
      s.energy ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩) :
    ¬ IsFreeStorageOptimal S E₀ price_long s' := by
  intro hopt
  have hs'_ne : s' ≠ s_long := fun heq ↦
    hne (hs'_end.symm.trans
      (congrArg (fun d ↦ d.energy ⟨H - 1, lt_of_lt_of_le (Nat.sub_lt hH Nat.one_pos) hHH⟩) heq))
  have hlt := huniq s' hopt.to_isFreeStorageFeasible hs'_ne
  have hle := hopt.le_storageProfit hs_long
  linarith

/-- Concrete two-period witness (`S = 2`, `E₀ = 0`, generator cap `2` with costs `[4, 10]`, load
caps `[0, 1]` with utilities `[12, 12]`) showing:
1. Clearing each single-period horizon with `E^{end} = E^{init} = 0` yields `socialWelfare = 2`
   and prices `[4, 10]` that fail `IsStorageDispatchSupporting` (hence `¬ IsMarketEfficient`).
2. Clearing the full two-period horizon `F(2)` charges `1` in hour `0` and discharges `1` in
   hour `1`, achieving `socialWelfare = 8 > 2` and `IsMarketEfficient`. -/
theorem exists_equal_end_inefficient_and_welfare_loss :
    ∃ (M : EnergyMarket Unit Unit 2) (M₀ M₁ : EnergyMarket Unit Unit 1)
      (x₀ : MarketDispatch Unit Unit 1) (ζ₀ : ConstrainedMarketDual Unit Unit 1)
      (x₁ : MarketDispatch Unit Unit 1) (ζ₁ : ConstrainedMarketDual Unit Unit 1)
      (x_seq x_full : MarketDispatch Unit Unit 2) (price_seq : Fin 2 → ℝ)
      (ζ_full : FreeMarketDual Unit Unit 2),
      IsNonnegBounds M ∧
      IsConstrainedKKT M₀ M₀.initEnergy x₀ ζ₀ ∧
      IsConstrainedKKT M₁ M₁.initEnergy x₁ ζ₁ ∧
      (∀ t : Fin 2, price_seq t = if (t : ℕ) = 0 then ζ₀.price 0 else ζ₁.price 0) ∧
      x_seq.energy 0 = M₀.initEnergy ∧ x_seq.energy 1 = M₁.initEnergy ∧
      socialWelfare M x_seq = 2 ∧
      ¬ IsStorageDispatchSupporting M price_seq x_seq ∧
      ¬ IsMarketEfficient M price_seq x_seq ∧
      IsFreeKKT M x_full ζ_full ∧
      x_full.charge 0 = 1 ∧ x_full.charge 1 = -1 ∧
      socialWelfare M x_full = 8 ∧
      socialWelfare M x_seq < socialWelfare M x_full ∧
      IsMarketEfficient M ζ_full.price x_full := by
  let M : EnergyMarket Unit Unit 2 := {
    storageCap := 2
    initEnergy := 0
    genCap := fun _ _ ↦ 2
    loadCap := fun _ t ↦ if (t : ℕ) = 0 then 0 else 1
    genCost := fun _ t ↦ if (t : ℕ) = 0 then 4 else 10
    loadUtil := fun _ _ ↦ 12
  }
  let M₀ : EnergyMarket Unit Unit 1 := {
    storageCap := 2, initEnergy := 0, genCap := fun _ _ ↦ 2, loadCap := fun _ _ ↦ 0,
    genCost := fun _ _ ↦ 4, loadUtil := fun _ _ ↦ 12
  }
  let M₁ : EnergyMarket Unit Unit 1 := {
    storageCap := 2, initEnergy := 0, genCap := fun _ _ ↦ 2, loadCap := fun _ _ ↦ 1,
    genCost := fun _ _ ↦ 10, loadUtil := fun _ _ ↦ 12
  }
  let x₀ : MarketDispatch Unit Unit 1 := {
    prod := fun _ _ ↦ 0, demand := fun _ _ ↦ 0, charge := fun _ ↦ 0, energy := fun _ ↦ 0
  }
  let ζ₀ : ConstrainedMarketDual Unit Unit 1 := {
    price := fun _ ↦ 4, muLo := fun _ _ ↦ 0, muHi := fun _ _ ↦ 0,
    chiLo := fun _ _ ↦ 0, chiHi := fun _ _ ↦ 8, rho := fun _ ↦ 4,
    nuLo := fun _ ↦ 0, nuHi := fun _ ↦ 0, xi := 4
  }
  let x₁ : MarketDispatch Unit Unit 1 := {
    prod := fun _ _ ↦ 1, demand := fun _ _ ↦ 1, charge := fun _ ↦ 0, energy := fun _ ↦ 0
  }
  let ζ₁ : ConstrainedMarketDual Unit Unit 1 := {
    price := fun _ ↦ 10, muLo := fun _ _ ↦ 0, muHi := fun _ _ ↦ 0,
    chiLo := fun _ _ ↦ 0, chiHi := fun _ _ ↦ 2, rho := fun _ ↦ 10,
    nuLo := fun _ ↦ 0, nuHi := fun _ ↦ 0, xi := 10
  }
  let x_seq : MarketDispatch Unit Unit 2 := {
    prod := fun _ t ↦ if (t : ℕ) = 0 then 0 else 1
    demand := fun _ t ↦ if (t : ℕ) = 0 then 0 else 1
    charge := fun _ ↦ 0
    energy := fun _ ↦ 0
  }
  let price_seq : Fin 2 → ℝ := fun t ↦ if (t : ℕ) = 0 then 4 else 10
  let x_full : MarketDispatch Unit Unit 2 := {
    prod := fun _ t ↦ if (t : ℕ) = 0 then 1 else 0
    demand := fun _ t ↦ if (t : ℕ) = 0 then 0 else 1
    charge := fun t ↦ if (t : ℕ) = 0 then 1 else -1
    energy := fun t ↦ if (t : ℕ) = 0 then 1 else 0
  }
  let ζ_full : FreeMarketDual Unit Unit 2 := {
    price := fun _ ↦ 4
    muLo := fun _ t ↦ if (t : ℕ) = 0 then 0 else 6
    muHi := fun _ _ ↦ 0
    chiLo := fun _ _ ↦ 0
    chiHi := fun _ _ ↦ 8
    rho := fun _ ↦ 4
    nuLo := fun t ↦ if (t : ℕ) = 0 then 0 else 4
    nuHi := fun _ ↦ 0
  }
  have hkkt₀ : IsConstrainedKKT M₀ M₀.initEnergy x₀ ζ₀ := by
    rw [isConstrainedKKT_iff, isConstrainedPrimalFeasible_iff, isEnergyBalanced_iff,
      isUnitBounded_iff, isConstrainedStorageFeasible_iff, isFreeStorageFeasible_iff,
      isConstrainedDualFeasible_iff, isConstrainedCompSlack_iff, isFreeCompSlack_iff]
    refine ⟨⟨forall_fin1 ?_, ⟨fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_⟩,
        ⟨⟨forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩, forall_fin1 ?_⟩⟩,
      ⟨fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_,
        forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_⟩,
      ⟨fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_,
        fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩⟩
    all_goals try exact forall_fin1 (by simp [x₀, ζ₀])
    all_goals simp [M₀, x₀, ζ₀]
    · norm_num
  have hkkt₁ : IsConstrainedKKT M₁ M₁.initEnergy x₁ ζ₁ := by
    rw [isConstrainedKKT_iff, isConstrainedPrimalFeasible_iff, isEnergyBalanced_iff,
      isUnitBounded_iff, isConstrainedStorageFeasible_iff, isFreeStorageFeasible_iff,
      isConstrainedDualFeasible_iff, isConstrainedCompSlack_iff, isFreeCompSlack_iff]
    refine ⟨⟨forall_fin1 ?_, ⟨fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_⟩,
        ⟨⟨forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩, forall_fin1 ?_⟩⟩,
      ⟨fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_,
        forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_⟩,
      ⟨fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_,
        fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩⟩
    all_goals try exact forall_fin1 (by simp [x₁, ζ₁])
    all_goals simp [M₁, x₁, ζ₁]
    · norm_num
  have hkkt_full : IsFreeKKT M x_full ζ_full := by
    rw [isFreeKKT_iff, isFreePrimalFeasible_iff, isEnergyBalanced_iff,
      isUnitBounded_iff, isFreeStorageFeasible_iff,
      isFreeDualFeasible_iff, isFreeCompSlack_iff]
    refine ⟨⟨forall_fin2 ?_ ?_, ⟨fun _ ↦ forall_fin2 ?_ ?_, fun _ ↦ forall_fin2 ?_ ?_⟩,
        ⟨forall_fin2 ?_ ?_, forall_fin2 ?_ ?_,
          forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_)⟩⟩,
      ⟨fun _ ↦ forall_fin2 ?_ ?_, fun _ ↦ forall_fin2 ?_ ?_, forall_fin2 ?_ ?_,
        forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_), forall_fin2 ?_ ?_,
        fun _ ↦ forall_fin2 ?_ ?_, fun _ ↦ forall_fin2 ?_ ?_, forall_fin2 ?_ ?_⟩,
      ⟨fun _ ↦ forall_fin2 ?_ ?_, fun _ ↦ forall_fin2 ?_ ?_, fun _ ↦ forall_fin2 ?_ ?_,
        fun _ ↦ forall_fin2 ?_ ?_, forall_fin2 ?_ ?_, forall_fin2 ?_ ?_⟩⟩
    all_goals simp [M, x_full, ζ_full]
    all_goals norm_num
  have hw_seq : socialWelfare M x_seq = 2 := by
    rw [socialWelfare_def, Fin.sum_univ_two]; dsimp [M, x_seq]; norm_num
  have hw_full : socialWelfare M x_full = 8 := by
    rw [socialWelfare_def, Fin.sum_univ_two]; dsimp [M, x_full]; norm_num
  have hnot_supp : ¬ IsStorageDispatchSupporting M price_seq x_seq := by
    rw [isStorageDispatchSupporting_iff, isFreeStorageOptimal_iff]
    rintro ⟨_, hopt⟩
    have hfeas : IsFreeStorageFeasible M.storageCap M.initEnergy x_full.toStorageDispatch :=
      hkkt_full.to_isFreePrimalFeasible.to_isFreeStorageFeasible
    have hle := hopt x_full.toStorageDispatch hfeas
    rw [storageProfit_def, storageProfit_def, Fin.sum_univ_two, Fin.sum_univ_two] at hle
    dsimp [x_seq, x_full, price_seq] at hle
    norm_num at hle
  refine ⟨M, M₀, M₁, x₀, ζ₀, x₁, ζ₁, x_seq, x_full, price_seq, ζ_full,
    by rw [isNonnegBounds_iff]; simp [M], hkkt₀, hkkt₁,
    fun t ↦ by fin_cases t <;> simp [price_seq, ζ₀, ζ₁], rfl, rfl, hw_seq, hnot_supp,
    fun heff ↦ hnot_supp heff.to_isDispatchSupporting.to_isStorageDispatchSupporting,
    hkkt_full, by simp [x_full], by simp [x_full], hw_full, by linarith,
    hkkt_full.isMarketEfficient⟩

end HorizonSuboptimality

end Papers.arxiv_2210_05305
