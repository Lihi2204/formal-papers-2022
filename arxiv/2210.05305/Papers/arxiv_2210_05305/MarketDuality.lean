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

public import Papers.arxiv_2210_05305.DualKKT

import PaperLib.Optimization.LinearProgramming.StandardForm
import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.Linarith

/-!
# Linear Programming Duality and KKT Equivalence for Market Clearing

Weak duality, exact duality gap and complementary slackness characterizations, KKT sufficiency,
and unconditional strong linear programming duality (KKT equivalence and primal/dual attainment) for
the free-endpoint (`F(T)`) and constrained-endpoint (`C(T)`) energy market-clearing problems from
`arXiv:2210.05305` (*On the Efficiency of Energy Markets with Non-Merchant Storage* by Linde
Frölke, Eléa Prat, Pierre Pinson, Richard M. Lusby, and Jalal Kazempour), verified in Lean with
standard axioms.

## Main declarations

- **Weak duality & exact duality gap**: `free_weak_duality`, `constrained_weak_duality`,
  `isFreeCompSlack_iff_welfare_eq`, `isConstrainedCompSlack_iff_welfare_eq`.
- **KKT sufficiency**: `IsFreeKKT.socialWelfare_eq_freeDualObj`,
  `IsFreeKKT.to_isFreePrimalOptimal`, `IsFreeKKT.to_isFreeDualOptimal`,
  `IsConstrainedKKT.socialWelfare_eq_constrainedDualObj`,
  `IsConstrainedKKT.to_isConstrainedPrimalOptimal`,
  `IsConstrainedKKT.to_isConstrainedDualOptimal`.
- **Strong LP duality & KKT equivalence**: `exists_isFreeKKT_of_isFreePrimalOptimal`,
  `exists_isFreeDualOptimal_of_isFreePrimalOptimal`, `exists_isFreeKKT_of_isFreeDualOptimal`,
  `exists_isFreeKKT_of_feasible`, `isFreeKKT_iff_optimal`,
  `exists_isConstrainedKKT_of_isConstrainedPrimalOptimal`,
  `exists_isConstrainedDualOptimal_of_isConstrainedPrimalOptimal`,
  `exists_isConstrainedKKT_of_isConstrainedDualOptimal`,
  `exists_isConstrainedKKT_of_feasible`, `isConstrainedKKT_iff_optimal`.

## Source correspondence

Corresponds to `sections/02_formulation.tex` and
`09_appendix.tex`:
- `\label{sec:dual}`, `\label{prob:simplified_dispatch_dual}`: weak duality, exact duality gap,
  and strong LP duality between `F(T)`/`FD(T)` and `C(T)`/`CD(T)`.
- `\label{ap:KKT}`,
  `\label{prob:simplified_dispatch_KKTs_D1}`: necessary and sufficient KKT conditions for `F(T)`
  and `C(T)` via standard-form linear programming duality.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05305

/-! ### Storage telescoping and unified market duality gap -/

section WeakDualityAndKKT

private def nextRho {H : ℕ} (rho : Fin H → ℝ) (xiOpt : ℝ) (t : Fin H) : ℝ :=
  if h : (t : ℕ) + 1 < H then rho ⟨t.1 + 1, h⟩ else xiOpt

private lemma sum_rho_mul_charge {H : ℕ} (E₀ xiOpt : ℝ) (rho b e : Fin H → ℝ)
    (he0 : ∀ t : Fin H, (t : ℕ) = 0 → e t = E₀ + b t)
    (hesucc : ∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 → e t' = e t + b t') :
    (∑ t : Fin H, rho t * b t) =
      (∑ t : Fin H, (rho t - nextRho rho xiOpt t) * e t) +
        (if h : 0 < H then xiOpt * e ⟨H - 1, Nat.sub_lt h Nat.one_pos⟩ else 0) -
        initTerm E₀ rho := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp [initTerm_zero]
  · simp only [hH, ↓reduceDIte, initTerm_of_pos E₀ rho hH]
    obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
    have hsplit : (∑ t : Fin (K + 1), nextRho rho xiOpt t * e t) =
        (∑ i : Fin K, rho i.succ * e i.castSucc) + xiOpt * e (Fin.last K) := by
      rw [Fin.sum_univ_castSucc]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by
        have hi : (i.castSucc : ℕ) + 1 < K + 1 := Nat.succ_lt_succ i.2
        simp only [nextRho, hi, ↓reduceDIte]; rfl)
        (by simp [nextRho])
    have hshift : (∑ t : Fin (K + 1), rho t * e t) =
        rho 0 * e 0 + ∑ i : Fin K, rho i.succ * e i.castSucc +
          ∑ i : Fin K, rho i.succ * b i.succ := by
      rw [Fin.sum_univ_succ]
      simp_rw [fun i : Fin K ↦ show rho i.succ * e i.succ =
          rho i.succ * e i.castSucc + rho i.succ * b i.succ by
        rw [hesucc i.castSucc i.succ rfl]; ring, Finset.sum_add_distrib]
      ring
    have hlast : (⟨K + 1 - 1, Nat.sub_lt (Nat.succ_pos K) Nat.one_pos⟩ : Fin (K + 1)) =
        Fin.last K := by ext; simp
    rw [Fin.sum_univ_succ]; simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, hshift, he0 0 rfl, hlast]
    have hzero : (0 : Fin (K + 1)) = ⟨0, Nat.succ_pos K⟩ := rfl
    rw [← hzero]; ring

private lemma market_duality_gap_identity {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    (M : EnergyMarket G L H) (x : MarketDispatch G L H) (ζ : FreeMarketDual G L H)
    (xiOpt : ℝ) (hbal : IsEnergyBalanced x)
    (he0 : ∀ t : Fin H, (t : ℕ) = 0 → x.energy t = M.initEnergy + x.charge t)
    (hesucc : ∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 → x.energy t' = x.energy t + x.charge t')
    (hgen : ∀ g t, M.genCost g t - ζ.muLo g t + ζ.muHi g t - ζ.price t = 0)
    (hload : ∀ l t, -M.loadUtil l t - ζ.chiLo l t + ζ.chiHi l t + ζ.price t = 0)
    (hrho : ∀ t, -ζ.rho t + ζ.price t = 0)
    (htime : ∀ t : Fin H, -ζ.nuLo t + ζ.nuHi t + ζ.rho t - nextRho ζ.rho xiOpt t = 0) :
    (freeDualObj M ζ -
        if h : 0 < H then xiOpt * x.energy ⟨H - 1, Nat.sub_lt h Nat.one_pos⟩ else 0) -
      socialWelfare M x =
      ∑ t : Fin H,
        ((∑ g : G, (x.prod g t * ζ.muLo g t + (M.genCap g t - x.prod g t) * ζ.muHi g t)) +
         (∑ l : L, (x.demand l t * ζ.chiLo l t + (M.loadCap l t - x.demand l t) * ζ.chiHi l t)) +
         (x.energy t * ζ.nuLo t + (M.storageCap - x.energy t) * ζ.nuHi t)) := by
  have hcharge : (∑ t : Fin H, ζ.price t * x.charge t) =
      (∑ t : Fin H, (-ζ.nuHi t + ζ.nuLo t) * x.energy t) +
        (if h : 0 < H then xiOpt * x.energy ⟨H - 1, Nat.sub_lt h Nat.one_pos⟩ else 0) -
        initTerm M.initEnergy ζ.rho := by
    simp_rw [fun t ↦ show ζ.price t * x.charge t = ζ.rho t * x.charge t by
      have := hrho t; linear_combination x.charge t * this]
    rw [sum_rho_mul_charge M.initEnergy xiOpt ζ.rho x.charge x.energy he0 hesucc]
    congr 2; exact Finset.sum_congr rfl fun t _ ↦ by
      have := htime t; linear_combination x.energy t * this
  have hzero : (∑ t : Fin H, ∑ l : L, ζ.price t * x.demand l t) +
      (∑ t : Fin H, ζ.price t * x.charge t) -
      (∑ t : Fin H, ∑ g : G, ζ.price t * x.prod g t) = 0 := by
    have hz : ∑ t : Fin H,
        ζ.price t * ((∑ l : L, x.demand l t) + x.charge t - ∑ g : G, x.prod g t) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by rw [hbal.eq t, mul_zero]
    simpa only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      using hz
  have hg_sum : (∑ t : Fin H, ((∑ g : G, M.genCap g t * ζ.muHi g t) +
      (∑ g : G, M.genCost g t * x.prod g t) - (∑ g : G, ζ.price t * x.prod g t))) =
      ∑ t : Fin H, ∑ g : G, (x.prod g t * ζ.muLo g t + (M.genCap g t - x.prod g t) * ζ.muHi g t) :=
    Finset.sum_congr rfl fun t _ ↦ by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun g _ ↦ by
        have := hgen g t; linear_combination x.prod g t * this
  have hl_sum : (∑ t : Fin H, ((∑ l : L, M.loadCap l t * ζ.chiHi l t) -
      (∑ l : L, M.loadUtil l t * x.demand l t) + (∑ l : L, ζ.price t * x.demand l t))) =
      ∑ t : Fin H, ∑ l : L,
        (x.demand l t * ζ.chiLo l t + (M.loadCap l t - x.demand l t) * ζ.chiHi l t) :=
    Finset.sum_congr rfl fun t _ ↦ by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by
        have := hload l t; linear_combination x.demand l t * this
  have he_sum : (∑ t : Fin H, (M.storageCap * ζ.nuHi t + (-ζ.nuHi t + ζ.nuLo t) * x.energy t)) =
      ∑ t : Fin H, (x.energy t * ζ.nuLo t + (M.storageCap - x.energy t) * ζ.nuHi t) :=
    Finset.sum_congr rfl fun t _ ↦ by ring
  rw [freeDualObj_def, socialWelfare_def]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hg_sum hl_sum he_sum ⊢
  linarith [hcharge, hzero, hg_sum, hl_sum, he_sum]

private lemma free_duality_gap_eq {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    {M : EnergyMarket G L H} {x : MarketDispatch G L H} {ζ : FreeMarketDual G L H}
    (hx : IsFreePrimalFeasible M x) (hζ : IsFreeDualFeasible M ζ) :
    freeDualObj M ζ - socialWelfare M x =
      ∑ t : Fin H,
        ((∑ g : G, (x.prod g t * ζ.muLo g t + (M.genCap g t - x.prod g t) * ζ.muHi g t)) +
         (∑ l : L, (x.demand l t * ζ.chiLo l t + (M.loadCap l t - x.demand l t) * ζ.chiHi l t)) +
         (x.energy t * ζ.nuLo t + (M.storageCap - x.energy t) * ζ.nuHi t)) := by
  have h := market_duality_gap_identity M x ζ 0 hx.to_isEnergyBalanced
    (fun t ht ↦ by simpa using hx.to_isFreeStorageFeasible.energy_zero ht)
    (fun t t' htt' ↦ by simpa using hx.to_isFreeStorageFeasible.energy_succ htt')
    hζ.genStat hζ.loadStat (fun t ↦ (isFreeDualFeasible_iff.mp hζ).2.2.1 t) fun t ↦ by
      dsimp only [nextRho]; split_ifs with hlt
      · exact hζ.timelink (t' := ⟨t.1 + 1, hlt⟩) rfl
      · rw [sub_zero]; exact hζ.timelinkLast (by omega)
  simpa using h

private lemma constrained_duality_gap_eq {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    (hH : 0 < H) {M : EnergyMarket G L H} {endEnergy : ℝ} {x : MarketDispatch G L H}
    {ζ : ConstrainedMarketDual G L H}
    (hx : IsConstrainedPrimalFeasible M endEnergy x) (hζ : IsConstrainedDualFeasible M ζ) :
    constrainedDualObj M endEnergy ζ - socialWelfare M x =
      ∑ t : Fin H,
        ((∑ g : G, (x.prod g t * ζ.toFreeDual.muLo g t +
            (M.genCap g t - x.prod g t) * ζ.toFreeDual.muHi g t)) +
         (∑ l : L, (x.demand l t * ζ.toFreeDual.chiLo l t +
            (M.loadCap l t - x.demand l t) * ζ.toFreeDual.chiHi l t)) +
         (x.energy t * ζ.toFreeDual.nuLo t +
            (M.storageCap - x.energy t) * ζ.toFreeDual.nuHi t)) := by
  have h := market_duality_gap_identity M x ζ.toFreeDual ζ.xi hx.to_isEnergyBalanced
    (fun t ht ↦ by
      simpa using hx.to_isConstrainedStorageFeasible.to_isFreeStorageFeasible.energy_zero ht)
    (fun t t' htt' ↦ by
      simpa using hx.to_isConstrainedStorageFeasible.to_isFreeStorageFeasible.energy_succ htt')
    (fun g t ↦ by simpa using hζ.genStat g t) (fun l t ↦ by simpa using hζ.loadStat l t)
    (fun t ↦ by simpa using (isConstrainedDualFeasible_iff.mp hζ).2.2.1 t) fun t ↦ by
      rw [ConstrainedMarketDual.toFreeDual_nuLo, ConstrainedMarketDual.toFreeDual_nuHi,
        ConstrainedMarketDual.toFreeDual_rho]
      dsimp only [nextRho]; split_ifs with hlt
      · exact hζ.timelink (t' := ⟨t.1 + 1, hlt⟩) rfl
      · exact hζ.timelinkLast (by omega)
  have hend : x.energy ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ = endEnergy :=
    hx.energy_last (Nat.sub_add_cancel hH)
  rw [constrainedDualObj_def]; simp only [hH, ↓reduceDIte, hend] at h ⊢; linarith

private lemma freeDual_bounds {G L : Type*} {H : ℕ} {M : EnergyMarket G L H}
    {ζ : FreeMarketDual G L H} (hζ : IsFreeDualFeasible M ζ) :
    (∀ g t, 0 ≤ ζ.muLo g t ∧ 0 ≤ ζ.muHi g t) ∧
      (∀ l t, 0 ≤ ζ.chiLo l t ∧ 0 ≤ ζ.chiHi l t) ∧ (∀ t, 0 ≤ ζ.nuLo t ∧ 0 ≤ ζ.nuHi t) :=
  ⟨fun g t ↦ ⟨hζ.muLo_nonneg g t, hζ.muHi_nonneg g t⟩,
   fun l t ↦ ⟨hζ.chiLo_nonneg l t, hζ.chiHi_nonneg l t⟩,
   fun t ↦ ⟨hζ.nuLo_nonneg t, hζ.nuHi_nonneg t⟩⟩

private lemma constrainedDual_bounds {G L : Type*} {H : ℕ} {M : EnergyMarket G L H}
    {ζ : ConstrainedMarketDual G L H} (hζ : IsConstrainedDualFeasible M ζ) :
    (∀ g t, 0 ≤ ζ.toFreeDual.muLo g t ∧ 0 ≤ ζ.toFreeDual.muHi g t) ∧
      (∀ l t, 0 ≤ ζ.toFreeDual.chiLo l t ∧ 0 ≤ ζ.toFreeDual.chiHi l t) ∧
      (∀ t, 0 ≤ ζ.toFreeDual.nuLo t ∧ 0 ≤ ζ.toFreeDual.nuHi t) :=
  ⟨fun g t ↦ ⟨by simpa using hζ.muLo_nonneg g t, by simpa using hζ.muHi_nonneg g t⟩,
   fun l t ↦ ⟨by simpa using hζ.chiLo_nonneg l t, by simpa using hζ.chiHi_nonneg l t⟩,
   fun t ↦ ⟨by simpa using hζ.nuLo_nonneg t, by simpa using hζ.nuHi_nonneg t⟩⟩

private lemma compSlack_terms_nonneg {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    {M : EnergyMarket G L H} {x : MarketDispatch G L H} {ζ : FreeMarketDual G L H}
    (hx : IsFreePrimalFeasible M x)
    (hb : (∀ g t, 0 ≤ ζ.muLo g t ∧ 0 ≤ ζ.muHi g t) ∧
      (∀ l t, 0 ≤ ζ.chiLo l t ∧ 0 ≤ ζ.chiHi l t) ∧ (∀ t, 0 ≤ ζ.nuLo t ∧ 0 ≤ ζ.nuHi t))
    (t : Fin H) :
    0 ≤ (∑ g : G, (x.prod g t * ζ.muLo g t + (M.genCap g t - x.prod g t) * ζ.muHi g t)) +
      (∑ l : L, (x.demand l t * ζ.chiLo l t + (M.loadCap l t - x.demand l t) * ζ.chiHi l t)) +
      (x.energy t * ζ.nuLo t + (M.storageCap - x.energy t) * ζ.nuHi t) := by
  have he0 : 0 ≤ x.energy t := by simpa using hx.to_isFreeStorageFeasible.energy_nonneg t
  have he1 : x.energy t ≤ M.storageCap := by simpa using hx.to_isFreeStorageFeasible.energy_le t
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun g _ ↦ add_nonneg
      (mul_nonneg (hx.to_isUnitBounded.prod_nonneg g t) (hb.1 g t).1)
      (mul_nonneg (sub_nonneg.mpr (hx.to_isUnitBounded.prod_le g t)) (hb.1 g t).2)
  · exact Finset.sum_nonneg fun l _ ↦ add_nonneg
      (mul_nonneg (hx.to_isUnitBounded.demand_nonneg l t) (hb.2.1 l t).1)
      (mul_nonneg (sub_nonneg.mpr (hx.to_isUnitBounded.demand_le l t)) (hb.2.1 l t).2)
  · exact add_nonneg (mul_nonneg he0 (hb.2.2 t).1) (mul_nonneg (sub_nonneg.mpr he1) (hb.2.2 t).2)

private lemma compSlack_sum_eq_zero_iff {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    {M : EnergyMarket G L H} {x : MarketDispatch G L H} {ζ : FreeMarketDual G L H}
    (hx : IsFreePrimalFeasible M x)
    (hb : (∀ g t, 0 ≤ ζ.muLo g t ∧ 0 ≤ ζ.muHi g t) ∧
      (∀ l t, 0 ≤ ζ.chiLo l t ∧ 0 ≤ ζ.chiHi l t) ∧ (∀ t, 0 ≤ ζ.nuLo t ∧ 0 ≤ ζ.nuHi t)) :
    (∑ t : Fin H,
      ((∑ g : G, (x.prod g t * ζ.muLo g t + (M.genCap g t - x.prod g t) * ζ.muHi g t)) +
       (∑ l : L, (x.demand l t * ζ.chiLo l t + (M.loadCap l t - x.demand l t) * ζ.chiHi l t)) +
       (x.energy t * ζ.nuLo t + (M.storageCap - x.energy t) * ζ.nuHi t))) = 0 ↔
      IsFreeCompSlack M x ζ := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ compSlack_terms_nonneg hx hb t,
    isFreeCompSlack_iff]
  refine ⟨fun hall ↦ ?_, fun ⟨h1, h2, h3, h4, h5, h6⟩ t _ ↦ ?_⟩
  · have ht : ∀ t : Fin H,
        (∀ g, x.prod g t * ζ.muLo g t = 0 ∧ (M.genCap g t - x.prod g t) * ζ.muHi g t = 0) ∧
        (∀ l, x.demand l t * ζ.chiLo l t = 0 ∧ (M.loadCap l t - x.demand l t) * ζ.chiHi l t = 0) ∧
        (x.energy t * ζ.nuLo t = 0 ∧ (M.storageCap - x.energy t) * ζ.nuHi t = 0) := by
      intro t
      have he0 : 0 ≤ x.energy t := by simpa using hx.to_isFreeStorageFeasible.energy_nonneg t
      have he1 : x.energy t ≤ M.storageCap := by simpa using hx.to_isFreeStorageFeasible.energy_le t
      have hp : ∀ g, 0 ≤ x.prod g t * ζ.muLo g t ∧
          0 ≤ (M.genCap g t - x.prod g t) * ζ.muHi g t := fun g ↦
        ⟨mul_nonneg (hx.to_isUnitBounded.prod_nonneg g t) (hb.1 g t).1,
         mul_nonneg (sub_nonneg.mpr (hx.to_isUnitBounded.prod_le g t)) (hb.1 g t).2⟩
      have hd : ∀ l, 0 ≤ x.demand l t * ζ.chiLo l t ∧
          0 ≤ (M.loadCap l t - x.demand l t) * ζ.chiHi l t := fun l ↦
        ⟨mul_nonneg (hx.to_isUnitBounded.demand_nonneg l t) (hb.2.1 l t).1,
         mul_nonneg (sub_nonneg.mpr (hx.to_isUnitBounded.demand_le l t)) (hb.2.1 l t).2⟩
      have he : 0 ≤ x.energy t * ζ.nuLo t ∧ 0 ≤ (M.storageCap - x.energy t) * ζ.nuHi t :=
        ⟨mul_nonneg he0 (hb.2.2 t).1, mul_nonneg (sub_nonneg.mpr he1) (hb.2.2 t).2⟩
      have h0 := hall t (Finset.mem_univ t)
      have hs1 : 0 ≤ ∑ g : G,
          (x.prod g t * ζ.muLo g t + (M.genCap g t - x.prod g t) * ζ.muHi g t) :=
        Finset.sum_nonneg fun g _ ↦ add_nonneg (hp g).1 (hp g).2
      have hs2 : 0 ≤ ∑ l : L,
          (x.demand l t * ζ.chiLo l t + (M.loadCap l t - x.demand l t) * ζ.chiHi l t) :=
        Finset.sum_nonneg fun l _ ↦ add_nonneg (hd l).1 (hd l).2
      rw [add_eq_zero_iff_of_nonneg (add_nonneg hs1 hs2) (add_nonneg he.1 he.2),
        add_eq_zero_iff_of_nonneg hs1 hs2] at h0
      rcases h0 with ⟨⟨hg0, hl0⟩, he0'⟩
      rw [Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ add_nonneg (hp g).1 (hp g).2] at hg0
      rw [Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ add_nonneg (hd l).1 (hd l).2] at hl0
      exact ⟨fun g ↦ (add_eq_zero_iff_of_nonneg (hp g).1 (hp g).2).mp (hg0 g (Finset.mem_univ g)),
        fun l ↦ (add_eq_zero_iff_of_nonneg (hd l).1 (hd l).2).mp (hl0 l (Finset.mem_univ l)),
        (add_eq_zero_iff_of_nonneg he.1 he.2).mp he0'⟩
    exact ⟨fun g t ↦ (ht t).1 g |>.1, fun g t ↦ (ht t).1 g |>.2,
      fun l t ↦ (ht t).2.1 l |>.1, fun l t ↦ (ht t).2.1 l |>.2,
      fun t ↦ (ht t).2.2.1, fun t ↦ (ht t).2.2.2⟩
  · simp [h1 _ t, h2 _ t, h3 _ t, h4 _ t, h5 t, h6 t]

section PublicWeakAndKKT
variable {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
  {M : EnergyMarket G L H} {endEnergy : ℝ} {x : MarketDispatch G L H}
  {ζ : FreeMarketDual G L H} {ζc : ConstrainedMarketDual G L H}

/-- **Weak LP duality for the free-endpoint market `F(T)`**: any free primal feasible dispatch
achieves social welfare at most the dual objective of any free dual feasible solution. -/
theorem free_weak_duality (hx : IsFreePrimalFeasible M x) (hζ : IsFreeDualFeasible M ζ) :
    socialWelfare M x ≤ freeDualObj M ζ := by
  have hnonneg : 0 ≤ freeDualObj M ζ - socialWelfare M x := by
    rw [free_duality_gap_eq hx hζ]
    exact Finset.sum_nonneg fun t _ ↦ compSlack_terms_nonneg hx (freeDual_bounds hζ) t
  linarith

/-- **Weak LP duality for the constrained-endpoint market `C(T)`** (`0 < H`): any constrained
primal feasible dispatch achieves social welfare at most the constrained dual objective. -/
theorem constrained_weak_duality (hH : 0 < H)
    (hx : IsConstrainedPrimalFeasible M endEnergy x) (hζ : IsConstrainedDualFeasible M ζc) :
    socialWelfare M x ≤ constrainedDualObj M endEnergy ζc := by
  have hnonneg : 0 ≤ constrainedDualObj M endEnergy ζc - socialWelfare M x := by
    rw [constrained_duality_gap_eq hH hx hζ]
    exact Finset.sum_nonneg fun t _ ↦ compSlack_terms_nonneg (ζ := ζc.toFreeDual)
      hx.to_isFreePrimalFeasible (constrainedDual_bounds hζ) t
  linarith

/-- **Complementary slackness characterizes zero duality gap for `F(T)`**. -/
theorem isFreeCompSlack_iff_welfare_eq
    (hx : IsFreePrimalFeasible M x) (hζ : IsFreeDualFeasible M ζ) :
    IsFreeCompSlack M x ζ ↔ socialWelfare M x = freeDualObj M ζ := by
  rw [eq_comm, ← sub_eq_zero, free_duality_gap_eq hx hζ]
  exact (compSlack_sum_eq_zero_iff hx (freeDual_bounds hζ)).symm

/-- **Complementary slackness characterizes zero duality gap for `C(T)`** (`0 < H`). -/
theorem isConstrainedCompSlack_iff_welfare_eq (hH : 0 < H)
    (hx : IsConstrainedPrimalFeasible M endEnergy x) (hζ : IsConstrainedDualFeasible M ζc) :
    IsConstrainedCompSlack M x ζc ↔ socialWelfare M x = constrainedDualObj M endEnergy ζc := by
  rw [isConstrainedCompSlack_iff, eq_comm, ← sub_eq_zero, constrained_duality_gap_eq hH hx hζ]
  exact (compSlack_sum_eq_zero_iff (ζ := ζc.toFreeDual)
    hx.to_isFreePrimalFeasible (constrainedDual_bounds hζ)).symm

/-- **KKT zero duality gap for `F(T)`**. -/
theorem IsFreeKKT.socialWelfare_eq_freeDualObj (hkkt : IsFreeKKT M x ζ) :
    socialWelfare M x = freeDualObj M ζ :=
  (isFreeCompSlack_iff_welfare_eq hkkt.to_isFreePrimalFeasible hkkt.to_isFreeDualFeasible).mp
    hkkt.to_isFreeCompSlack

/-- **KKT sufficiency for primal optimality in `F(T)`**. -/
theorem IsFreeKKT.to_isFreePrimalOptimal (hkkt : IsFreeKKT M x ζ) :
    IsFreePrimalOptimal M x :=
  isFreePrimalOptimal_iff.mpr ⟨hkkt.to_isFreePrimalFeasible, fun _ hx' ↦
    (free_weak_duality hx' hkkt.to_isFreeDualFeasible).trans_eq
      hkkt.socialWelfare_eq_freeDualObj.symm⟩

/-- **KKT sufficiency for dual optimality in `F(T)`**. -/
theorem IsFreeKKT.to_isFreeDualOptimal (hkkt : IsFreeKKT M x ζ) :
    IsFreeDualOptimal M ζ :=
  isFreeDualOptimal_iff.mpr ⟨hkkt.to_isFreeDualFeasible, fun _ hζ' ↦
    hkkt.socialWelfare_eq_freeDualObj.symm.trans_le
      (free_weak_duality hkkt.to_isFreePrimalFeasible hζ')⟩

/-- **KKT zero duality gap for `C(T)`** (`0 < H`). -/
theorem IsConstrainedKKT.socialWelfare_eq_constrainedDualObj (hH : 0 < H)
    (hkkt : IsConstrainedKKT M endEnergy x ζc) :
    socialWelfare M x = constrainedDualObj M endEnergy ζc :=
  (isConstrainedCompSlack_iff_welfare_eq hH hkkt.to_isConstrainedPrimalFeasible
    hkkt.to_isConstrainedDualFeasible).mp hkkt.to_isConstrainedCompSlack

/-- **KKT sufficiency for primal optimality in `C(T)`** (`0 < H`). -/
theorem IsConstrainedKKT.to_isConstrainedPrimalOptimal (hH : 0 < H)
    (hkkt : IsConstrainedKKT M endEnergy x ζc) :
    IsConstrainedPrimalOptimal M endEnergy x :=
  isConstrainedPrimalOptimal_iff.mpr ⟨hkkt.to_isConstrainedPrimalFeasible, fun _ hx' ↦
    (constrained_weak_duality hH hx' hkkt.to_isConstrainedDualFeasible).trans_eq
      (hkkt.socialWelfare_eq_constrainedDualObj hH).symm⟩

/-- **KKT sufficiency for dual optimality in `C(T)`** (`0 < H`). -/
theorem IsConstrainedKKT.to_isConstrainedDualOptimal (hH : 0 < H)
    (hkkt : IsConstrainedKKT M endEnergy x ζc) :
    IsConstrainedDualOptimal M endEnergy ζc :=
  isConstrainedDualOptimal_iff.mpr ⟨hkkt.to_isConstrainedDualFeasible, fun _ hζ' ↦
    (hkkt.socialWelfare_eq_constrainedDualObj hH).symm.trans_le
      (constrained_weak_duality hH hkkt.to_isConstrainedPrimalFeasible hζ')⟩

end PublicWeakAndKKT

end WeakDualityAndKKT

/-! ### Standard-form LP encoding and strong duality -/

section LPStrongDuality

open scoped Matrix

private abbrev MktCol (G L : Type*) (H : ℕ) :=
  ((G × Fin H) ⊕ (G × Fin H)) ⊕ ((L × Fin H) ⊕ (L × Fin H)) ⊕
    (Fin H ⊕ Fin H) ⊕ (Fin H ⊕ Fin H)

private abbrev MktRow (G L : Type*) (H : ℕ) (E : Type) :=
  (Fin H ⊕ (G × Fin H)) ⊕ ((L × Fin H) ⊕ Fin H) ⊕ (Fin H ⊕ E)

private abbrev colP {G L : Type*} {H : ℕ} (gt : G × Fin H) : MktCol G L H := .inl (.inl gt)
private abbrev colSP {G L : Type*} {H : ℕ} (gt : G × Fin H) : MktCol G L H := .inl (.inr gt)
private abbrev colD {G L : Type*} {H : ℕ} (lt : L × Fin H) : MktCol G L H := .inr (.inl (.inl lt))
private abbrev colSD {G L : Type*} {H : ℕ} (lt : L × Fin H) : MktCol G L H := .inr (.inl (.inr lt))
private abbrev colE {G L : Type*} {H : ℕ} (t : Fin H) : MktCol G L H := .inr (.inr (.inl (.inl t)))
private abbrev colSE {G L : Type*} {H : ℕ} (t : Fin H) : MktCol G L H := .inr (.inr (.inl (.inr t)))
private abbrev colBP {G L : Type*} {H : ℕ} (t : Fin H) : MktCol G L H := .inr (.inr (.inr (.inl t)))
private abbrev colBM {G L : Type*} {H : ℕ} (t : Fin H) : MktCol G L H := .inr (.inr (.inr (.inr t)))

private abbrev rowBal {G L : Type*} {H : ℕ} {E : Type} (t : Fin H) : MktRow G L H E := .inl (.inl t)
private abbrev rowUbP {G L : Type*} {H : ℕ} {E : Type} (gt : G × Fin H) : MktRow G L H E :=
  .inl (.inr gt)
private abbrev rowUbD {G L : Type*} {H : ℕ} {E : Type} (lt : L × Fin H) : MktRow G L H E :=
  .inr (.inl (.inl lt))
private abbrev rowUbE {G L : Type*} {H : ℕ} {E : Type} (t : Fin H) : MktRow G L H E :=
  .inr (.inl (.inr t))
private abbrev rowStor {G L : Type*} {H : ℕ} {E : Type} (t : Fin H) : MktRow G L H E :=
  .inr (.inr (.inl t))
private abbrev rowEnd {G L : Type*} {H : ℕ} {E : Type} (u : E) : MktRow G L H E :=
  .inr (.inr (.inr u))

private lemma sum_ite_succ_eq_zero {H : ℕ} (f : Fin H → ℝ) {t : Fin H} (ht : (t : ℕ) = 0) :
    (∑ t' : Fin H, if (t : ℕ) = (t' : ℕ) + 1 then f t' else 0) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ by omega

private lemma sum_ite_succ_eq {H : ℕ} (f : Fin H → ℝ) {t t' : Fin H}
    (htt' : (t' : ℕ) = (t : ℕ) + 1) :
    (∑ s : Fin H, if (t' : ℕ) = (s : ℕ) + 1 then f s else 0) = f t := by
  rw [Finset.sum_eq_single t]
  · simp [htt']
  · intro s _ hne; have : (s : ℕ) ≠ (t : ℕ) := fun hs ↦ hne (Fin.ext hs)
    exact ite_eq_right fun hs ↦ by omega
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma sum_ite_pred_eq {H : ℕ} (f : Fin H → ℝ) {t : Fin H} (hlt : (t : ℕ) + 1 < H) :
    (∑ s : Fin H, if (s : ℕ) = (t : ℕ) + 1 then f s else 0) = f ⟨t.1 + 1, hlt⟩ := by
  rw [Finset.sum_eq_single ⟨t.1 + 1, hlt⟩]
  · simp
  · intro s _ hne; have : (s : ℕ) ≠ (t : ℕ) + 1 := fun hs ↦ hne (Fin.ext hs)
    exact ite_eq_right fun hs ↦ by omega
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma sum_ite_pred_eq_zero {H : ℕ} (f : Fin H → ℝ) {t : Fin H} (hlast : (t : ℕ) + 1 = H) :
    (∑ s : Fin H, if (s : ℕ) = (t : ℕ) + 1 then f s else 0) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ by omega

private noncomputable def marketA {G L : Type*} [DecidableEq G] [DecidableEq L] {H : ℕ} {E : Type}
    (target : E → Fin H) : Matrix (MktRow G L H E) (MktCol G L H) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | .inl (.inl t), .inl (.inl (_, t')) => if t = t' then -1 else 0
    | .inl (.inl t), .inr (.inl (.inl (_, t'))) => if t = t' then 1 else 0
    | .inl (.inl t), .inr (.inr (.inr (.inl t'))) => if t = t' then 1 else 0
    | .inl (.inl t), .inr (.inr (.inr (.inr t'))) => if t = t' then -1 else 0
    | .inl (.inr (g, t)), .inl (.inl (g', t')) => if g = g' ∧ t = t' then 1 else 0
    | .inl (.inr (g, t)), .inl (.inr (g', t')) => if g = g' ∧ t = t' then 1 else 0
    | .inr (.inl (.inl (l, t))), .inr (.inl (.inl (l', t'))) => if l = l' ∧ t = t' then 1 else 0
    | .inr (.inl (.inl (l, t))), .inr (.inl (.inr (l', t'))) => if l = l' ∧ t = t' then 1 else 0
    | .inr (.inl (.inr t)), .inr (.inr (.inl (.inl t'))) => if t = t' then 1 else 0
    | .inr (.inl (.inr t)), .inr (.inr (.inl (.inr t'))) => if t = t' then 1 else 0
    | .inr (.inr (.inl t)), .inr (.inr (.inl (.inl t'))) =>
        (if t = t' then 1 else 0) + (if (t : ℕ) = (t' : ℕ) + 1 then -1 else 0)
    | .inr (.inr (.inl t)), .inr (.inr (.inr (.inl t'))) => if t = t' then -1 else 0
    | .inr (.inr (.inl t)), .inr (.inr (.inr (.inr t'))) => if t = t' then 1 else 0
    | .inr (.inr (.inr u)), .inr (.inr (.inl (.inl t'))) => if target u = t' then 1 else 0
    | _, _ => 0

private def marketRhs {G L : Type*} {H : ℕ} {E : Type}
    (M : EnergyMarket G L H) (rhsEnd : E → ℝ) : MktRow G L H E → ℝ
  | .inl (.inl _) => 0
  | .inl (.inr (g, t)) => M.genCap g t
  | .inr (.inl (.inl (l, t))) => M.loadCap l t
  | .inr (.inl (.inr _)) => M.storageCap
  | .inr (.inr (.inl t)) => if (t : ℕ) = 0 then M.initEnergy else 0
  | .inr (.inr (.inr u)) => rhsEnd u

private def marketCost {G L : Type*} {H : ℕ} (M : EnergyMarket G L H) : MktCol G L H → ℝ
  | .inl (.inl (g, t)) => M.genCost g t
  | .inr (.inl (.inl (l, t))) => -M.loadUtil l t
  | _ => 0

private lemma marketA_mulVec_bal {G L : Type*} [Fintype G] [Fintype L] [DecidableEq G]
    [DecidableEq L] {H : ℕ} {E : Type} (target : E → Fin H)
    (z : MktCol G L H → ℝ) (t : Fin H) :
    (marketA target *ᵥ z) (rowBal t) =
      (∑ l : L, z (colD (l, t))) + (z (colBP t) - z (colBM t)) - ∑ g : G, z (colP (g, t)) := by
  simp only [marketA, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, Finset.sum_neg_distrib, add_zero, zero_add]
  ring

private lemma marketA_mulVec_stor {G L : Type*} [Fintype G] [Fintype L] [DecidableEq G]
    [DecidableEq L] {H : ℕ} {E : Type} (target : E → Fin H)
    (z : MktCol G L H → ℝ) (t : Fin H) :
    (marketA target *ᵥ z) (rowStor t) =
      z (colE t) - (∑ t' : Fin H, if (t : ℕ) = (t' : ℕ) + 1 then z (colE t') else 0) -
        (z (colBP t) - z (colBM t)) := by
  simp only [marketA, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, add_mul,
    ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add]
  have hneg : (∑ x : Fin H, if (t : ℕ) = (x : ℕ) + 1 then -z (colE x) else 0) =
      -∑ x : Fin H, if (t : ℕ) = (x : ℕ) + 1 then z (colE x) else 0 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  rw [hneg]; ring

private lemma marketA_transpose_mulVec_colE {G L : Type*} [Fintype G] [Fintype L] [DecidableEq G]
    [DecidableEq L] {H : ℕ} {E : Type} [Fintype E] (target : E → Fin H)
    (y : MktRow G L H E → ℝ) (t : Fin H) :
    ((marketA target)ᵀ *ᵥ y) (colE t) =
      y (rowUbE t) + y (rowStor t) -
        (∑ t' : Fin H, if (t' : ℕ) = (t : ℕ) + 1 then y (rowStor t') else 0) +
        ∑ u : E, if target u = t then y (rowEnd u) else 0 := by
  simp only [marketA, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_sum_type, add_mul, ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add]
  have hneg : (∑ x : Fin H, if (x : ℕ) = (t : ℕ) + 1 then -y (rowStor x) else 0) =
      -∑ x : Fin H, if (x : ℕ) = (t : ℕ) + 1 then y (rowStor x) else 0 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  rw [hneg]; ring

private def toLPPrimal {G L : Type*} {H : ℕ} (M : EnergyMarket G L H)
    (x : MarketDispatch G L H) : MktCol G L H → ℝ
  | .inl (.inl (g, t)) => x.prod g t
  | .inl (.inr (g, t)) => M.genCap g t - x.prod g t
  | .inr (.inl (.inl (l, t))) => x.demand l t
  | .inr (.inl (.inr (l, t))) => M.loadCap l t - x.demand l t
  | .inr (.inr (.inl (.inl t))) => x.energy t
  | .inr (.inr (.inl (.inr t))) => M.storageCap - x.energy t
  | .inr (.inr (.inr (.inl t))) => max (x.charge t) 0
  | .inr (.inr (.inr (.inr t))) => max (-x.charge t) 0

private def ofLPPrimal {G L : Type*} {H : ℕ} (z : MktCol G L H → ℝ) : MarketDispatch G L H where
  prod g t := z (colP (g, t))
  demand l t := z (colD (l, t))
  charge t := z (colBP t) - z (colBM t)
  energy t := z (colE t)

private lemma ofLPPrimal_toLPPrimal {G L : Type*} {H : ℕ} (M : EnergyMarket G L H)
    (x : MarketDispatch G L H) : ofLPPrimal (toLPPrimal M x) = x := by
  ext g t <;> simp [ofLPPrimal, toLPPrimal]

private lemma marketCost_dotProduct_ofLPPrimal {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    (M : EnergyMarket G L H) (z : MktCol G L H → ℝ) :
    marketCost M ⬝ᵥ z = -socialWelfare M (ofLPPrimal z) := by
  simp only [marketCost, socialWelfare_def, ofLPPrimal, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, neg_mul, zero_mul, Finset.sum_const_zero, add_zero,
    Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun l t ↦ M.loadUtil l t * z (colD (l, t))),
    Finset.sum_comm (f := fun g t ↦ M.genCost g t * z (colP (g, t)))]
  ring

private lemma isPrimalFeasible_toLPPrimal {G L : Type*} [Fintype G] [Fintype L] [DecidableEq G]
    [DecidableEq L] {H : ℕ} {E : Type} (M : EnergyMarket G L H)
    (target : E → Fin H) (rhsEnd : E → ℝ) {x : MarketDispatch G L H}
    (hx : IsFreePrimalFeasible M x) (hend : ∀ u : E, x.energy (target u) = rhsEnd u) :
    LinearProgramming.IsPrimalFeasible (marketA target) (marketRhs M rhsEnd) (toLPPrimal M x) := by
  refine ⟨funext fun r ↦ ?_, fun c ↦ ?_⟩
  · have hmax : ∀ t, max (x.charge t) 0 - max (-x.charge t) 0 = x.charge t := fun t ↦ by
      rcases le_total 0 (x.charge t) with hb | hb <;> simp [hb]
    rcases r with (t | ⟨g, t⟩) | (⟨l, t⟩ | t) | (t | u)
    · rw [marketA_mulVec_bal]
      simpa [toLPPrimal, marketRhs, hmax] using hx.to_isEnergyBalanced.eq t
    · simp [marketA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        ite_and, toLPPrimal, marketRhs]
    · simp [marketA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        ite_and, toLPPrimal, marketRhs]
    · simp [marketA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, toLPPrimal, marketRhs]
    · rw [marketA_mulVec_stor]; simp only [marketRhs, toLPPrimal, hmax]
      split_ifs with ht0
      · have h0 := hx.to_isFreeStorageFeasible.energy_zero ht0
        rw [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge] at h0
        rw [sum_ite_succ_eq_zero _ ht0, sub_zero, h0]; ring
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ht0
        have hklt : k < H := by omega
        have hsucc := hx.to_isFreeStorageFeasible.energy_succ (t := ⟨k, hklt⟩) (t' := t) hk
        rw [MarketDispatch.toStorageDispatch_energy,
          MarketDispatch.toStorageDispatch_charge] at hsucc
        rw [sum_ite_succ_eq x.energy (t := ⟨k, hklt⟩) hk, hsucc]; ring
    · simpa [marketA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, toLPPrimal, marketRhs]
        using hend u
  · rcases c with (⟨g, t⟩ | ⟨g, t⟩) | (⟨l, t⟩ | ⟨l, t⟩) | ((t | t) | (t | t))
    · exact hx.to_isUnitBounded.prod_nonneg g t
    · exact sub_nonneg.mpr (hx.to_isUnitBounded.prod_le g t)
    · exact hx.to_isUnitBounded.demand_nonneg l t
    · exact sub_nonneg.mpr (hx.to_isUnitBounded.demand_le l t)
    · simpa [toLPPrimal] using hx.to_isFreeStorageFeasible.energy_nonneg t
    · have he1 : x.energy t ≤ M.storageCap := by
        simpa using hx.to_isFreeStorageFeasible.energy_le t
      exact sub_nonneg.mpr he1
    · exact le_max_right _ _
    · exact le_max_right _ _

private lemma isFreePrimalFeasible_ofLPPrimal {G L : Type*} [Fintype G] [Fintype L] [DecidableEq G]
    [DecidableEq L] {H : ℕ} {E : Type} {M : EnergyMarket G L H}
    {target : E → Fin H} {rhsEnd : E → ℝ} {z : MktCol G L H → ℝ}
    (hz : LinearProgramming.IsPrimalFeasible (marketA target) (marketRhs M rhsEnd) z) :
    IsFreePrimalFeasible M (ofLPPrimal z) := by
  rw [isFreePrimalFeasible_iff, isEnergyBalanced_iff, isUnitBounded_iff, isFreeStorageFeasible_iff]
  refine ⟨fun t ↦ ?_, ⟨fun g t ↦ ?_, fun l t ↦ ?_⟩,
    ⟨fun t ↦ ?_, fun t ht0 ↦ ?_, fun t t' htt' ↦ ?_⟩⟩
  · have h := congrFun hz.mulVec_eq (rowBal t); rw [marketA_mulVec_bal] at h; exact h
  · have h := congrFun hz.mulVec_eq (rowUbP (g, t))
    simp [marketA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and, marketRhs] at h
    dsimp only [ofLPPrimal]; exact ⟨hz.nonneg _, by linarith [hz.nonneg (colSP (g, t))]⟩
  · have h := congrFun hz.mulVec_eq (rowUbD (l, t))
    simp [marketA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and, marketRhs] at h
    dsimp only [ofLPPrimal]; exact ⟨hz.nonneg _, by linarith [hz.nonneg (colSD (l, t))]⟩
  · have h := congrFun hz.mulVec_eq (rowUbE t)
    simp [marketA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, marketRhs] at h
    rw [MarketDispatch.toStorageDispatch_energy]; dsimp only [ofLPPrimal]
    exact ⟨hz.nonneg _, by linarith [hz.nonneg (colSE t)]⟩
  · have h := congrFun hz.mulVec_eq (rowStor t); rw [marketA_mulVec_stor] at h
    rw [sum_ite_succ_eq_zero _ ht0] at h
    dsimp only [marketRhs] at h; simp only [ht0, ↓reduceIte] at h
    rw [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
    dsimp only [ofLPPrimal]; linarith
  · have h := congrFun hz.mulVec_eq (rowStor t'); rw [marketA_mulVec_stor] at h
    rw [sum_ite_succ_eq _ htt'] at h
    dsimp only [marketRhs] at h; simp only [show ¬((t' : ℕ) = 0) by omega, ↓reduceIte] at h
    rw [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
    dsimp only [ofLPPrimal]; linarith

private lemma isConstrainedPrimalFeasible_ofLPPrimal {G L : Type*} [Fintype G] [Fintype L]
    [DecidableEq G] [DecidableEq L] {H : ℕ} (hH : 0 < H) {M : EnergyMarket G L H}
    {endEnergy : ℝ} {z : MktCol G L H → ℝ}
    (hz : LinearProgramming.IsPrimalFeasible
      (marketA (fun _ : Unit ↦ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩))
      (marketRhs M (fun _ : Unit ↦ endEnergy)) z) :
    IsConstrainedPrimalFeasible M endEnergy (ofLPPrimal z) := by
  refine isConstrainedPrimalFeasible_iff_free_and_end.mpr
    ⟨isFreePrimalFeasible_ofLPPrimal hz, fun t ht ↦ ?_⟩
  have heq : t = ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ := Fin.ext (by simp; omega)
  have hrow := congrFun hz.mulVec_eq (rowEnd ())
  simpa [marketA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ofLPPrimal,
    marketRhs, heq] using hrow

private def toLPDual {G L : Type*} {H : ℕ} {E : Type} (price : Fin H → ℝ)
    (muHi : G → Fin H → ℝ) (chiHi : L → Fin H → ℝ) (rho nuHi : Fin H → ℝ) (yEnd : E → ℝ) :
    MktRow G L H E → ℝ
  | .inl (.inl t) => -price t
  | .inl (.inr (g, t)) => -muHi g t
  | .inr (.inl (.inl (l, t))) => -chiHi l t
  | .inr (.inl (.inr t)) => -nuHi t
  | .inr (.inr (.inl t)) => -rho t
  | .inr (.inr (.inr u)) => yEnd u

private lemma toLPDual_of_y {G L : Type*} {H : ℕ} {E : Type} (y : MktRow G L H E → ℝ) :
    toLPDual (fun t ↦ -y (rowBal t)) (fun g t ↦ -y (rowUbP (g, t)))
      (fun l t ↦ -y (rowUbD (l, t))) (fun t ↦ -y (rowStor t))
      (fun t ↦ -y (rowUbE t)) (fun u ↦ y (rowEnd u)) = y := by
  ext r; rcases r with (t | ⟨g, t⟩) | (⟨l, t⟩ | t) | (t | u) <;> simp [toLPDual]

private lemma marketRhs_dotProduct_toLPDual {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    {E : Type} [Fintype E] (M : EnergyMarket G L H) (rhsEnd : E → ℝ) (price : Fin H → ℝ)
    (muHi : G → Fin H → ℝ) (chiHi : L → Fin H → ℝ) (rho nuHi : Fin H → ℝ) (yEnd : E → ℝ) :
    marketRhs M rhsEnd ⬝ᵥ toLPDual price muHi chiHi rho nuHi yEnd =
      -((∑ t : Fin H, ((∑ g : G, M.genCap g t * muHi g t) +
          (∑ l : L, M.loadCap l t * chiHi l t) + M.storageCap * nuHi t)) +
        initTerm M.initEnergy rho - ∑ u : E, rhsEnd u * yEnd u) := by
  simp only [marketRhs, toLPDual, initTerm_def, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, zero_mul, mul_neg, Finset.sum_const_zero,
    Finset.sum_neg_distrib, ite_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun g t ↦ M.genCap g t * muHi g t),
    Finset.sum_comm (f := fun l t ↦ M.loadCap l t * chiHi l t)]
  ring

private lemma isDualFeasible_toLPDual {G L : Type*} [Fintype G] [Fintype L] [DecidableEq G]
    [DecidableEq L] {H : ℕ} {E : Type} [Fintype E] (M : EnergyMarket G L H)
    (target : E → Fin H) {price : Fin H → ℝ} {muLo muHi : G → Fin H → ℝ}
    {chiLo chiHi : L → Fin H → ℝ} {rho nuLo nuHi : Fin H → ℝ} {yEnd : E → ℝ}
    (hgen : ∀ g t, M.genCost g t - muLo g t + muHi g t - price t = 0)
    (hload : ∀ l t, -M.loadUtil l t - chiLo l t + chiHi l t + price t = 0)
    (hrho : ∀ t, -rho t + price t = 0)
    (htime : ∀ t : Fin H, -nuLo t + nuHi t + rho t -
      (∑ t' : Fin H, if (t' : ℕ) = (t : ℕ) + 1 then rho t' else 0) -
      (∑ u : E, if target u = t then yEnd u else 0) = 0)
    (hnonneg : (∀ g t, 0 ≤ muLo g t ∧ 0 ≤ muHi g t) ∧
      (∀ l t, 0 ≤ chiLo l t ∧ 0 ≤ chiHi l t) ∧ (∀ t, 0 ≤ nuLo t ∧ 0 ≤ nuHi t)) :
    LinearProgramming.IsDualFeasible (marketA target) (marketCost M)
      (toLPDual price muHi chiHi rho nuHi yEnd) := by
  intro c
  rcases c with (⟨g, t⟩ | ⟨g, t⟩) | (⟨l, t⟩ | ⟨l, t⟩) | ((t | t) | (t | t))
  · simp [marketA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and, toLPDual, marketCost]
    linarith [hgen g t, (hnonneg.1 g t).1]
  · simp [marketA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and, toLPDual, marketCost]
    linarith [(hnonneg.1 g t).2]
  · simp [marketA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and, toLPDual, marketCost]
    linarith [hload l t, (hnonneg.2.1 l t).1]
  · simp [marketA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      ite_and, toLPDual, marketCost]
    linarith [(hnonneg.2.1 l t).2]
  · rw [marketA_transpose_mulVec_colE]; dsimp only [toLPDual, marketCost]
    have hneg : (∑ t' : Fin H, if (t' : ℕ) = (t : ℕ) + 1 then -rho t' else 0) =
        -∑ t' : Fin H, if (t' : ℕ) = (t : ℕ) + 1 then rho t' else 0 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    linarith [htime t, (hnonneg.2.2 t).1]
  · simp [marketA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, toLPDual, marketCost]
    linarith [(hnonneg.2.2 t).2]
  · simp [marketA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, toLPDual, marketCost]
    linarith [hrho t]
  · simp [marketA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, toLPDual, marketCost]
    linarith [hrho t]

private lemma isDualFeasible_toLPDualFree {G L : Type*} [Fintype G] [Fintype L] [DecidableEq G]
    [DecidableEq L] {H : ℕ} (M : EnergyMarket G L H) {ζ : FreeMarketDual G L H}
    (hζ : IsFreeDualFeasible M ζ) :
    LinearProgramming.IsDualFeasible (marketA (E := Empty) Empty.elim) (marketCost M)
      (toLPDual ζ.price ζ.muHi ζ.chiHi ζ.rho ζ.nuHi Empty.elim) :=
  isDualFeasible_toLPDual M Empty.elim hζ.genStat hζ.loadStat
    (fun t ↦ (isFreeDualFeasible_iff.mp hζ).2.2.1 t)
    (fun t ↦ by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      by_cases hlt : (t : ℕ) + 1 < H
      · rw [sum_ite_pred_eq _ hlt]; exact hζ.timelink (t' := ⟨t.1 + 1, hlt⟩) rfl
      · have hlast : (t : ℕ) + 1 = H := by omega
        rw [sum_ite_pred_eq_zero _ hlast, sub_zero]; exact hζ.timelinkLast hlast)
    (freeDual_bounds hζ)

private lemma isDualFeasible_toLPDualConstrained {G L : Type*} [Fintype G] [Fintype L]
    [DecidableEq G] [DecidableEq L] {H : ℕ} (hH : 0 < H) (M : EnergyMarket G L H)
    {ζ : ConstrainedMarketDual G L H} (hζ : IsConstrainedDualFeasible M ζ) :
    LinearProgramming.IsDualFeasible
      (marketA (fun _ : Unit ↦ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩)) (marketCost M)
      (toLPDual ζ.price ζ.muHi ζ.chiHi ζ.rho ζ.nuHi (fun _ : Unit ↦ ζ.xi)) :=
  isDualFeasible_toLPDual M (fun _ : Unit ↦ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩)
    hζ.genStat hζ.loadStat (fun t ↦ (isConstrainedDualFeasible_iff.mp hζ).2.2.1 t)
    (fun t ↦ by
      rw [Fintype.sum_unique (ι := Unit)]
      by_cases hlt : (t : ℕ) + 1 < H
      · have hne : (⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ : Fin H) ≠ t := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [sum_ite_pred_eq _ hlt, ite_eq_right hne, sub_zero]
        exact hζ.timelink (t' := ⟨t.1 + 1, hlt⟩) rfl
      · have hlast : (t : ℕ) + 1 = H := by omega
        have hteq : (⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ : Fin H) = t := Fin.ext (by dsimp; omega)
        rw [sum_ite_pred_eq_zero _ hlast, sub_zero,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hteq)]
        exact hζ.timelinkLast hlast)
    ⟨fun g t ↦ ⟨hζ.muLo_nonneg g t, hζ.muHi_nonneg g t⟩,
     fun l t ↦ ⟨hζ.chiLo_nonneg l t, hζ.chiHi_nonneg l t⟩,
     fun t ↦ ⟨hζ.nuLo_nonneg t, hζ.nuHi_nonneg t⟩⟩

private def ofLPDualBase {G L : Type*} {H : ℕ} {E : Type} [Fintype E] (M : EnergyMarket G L H)
    (target : E → Fin H) (y : MktRow G L H E → ℝ) : FreeMarketDual G L H where
  price t := -y (rowBal t)
  muLo g t := M.genCost g t - y (rowUbP (g, t)) + y (rowBal t)
  muHi g t := -y (rowUbP (g, t))
  chiLo l t := -M.loadUtil l t - y (rowUbD (l, t)) - y (rowBal t)
  chiHi l t := -y (rowUbD (l, t))
  rho t := -y (rowStor t)
  nuLo t := -y (rowUbE t) - y (rowStor t) +
    (∑ t' : Fin H, if (t' : ℕ) = (t : ℕ) + 1 then y (rowStor t') else 0) -
    ∑ u : E, if target u = t then y (rowEnd u) else 0
  nuHi t := -y (rowUbE t)

private def ofLPDualFree {G L : Type*} {H : ℕ} (M : EnergyMarket G L H)
    (y : MktRow G L H Empty → ℝ) : FreeMarketDual G L H :=
  ofLPDualBase M Empty.elim y

private def ofLPDualConstrained {G L : Type*} {H : ℕ} (hH : 0 < H) (M : EnergyMarket G L H)
    (y : MktRow G L H Unit → ℝ) : ConstrainedMarketDual G L H :=
  let ζ := ofLPDualBase M (fun _ : Unit ↦ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩) y
  { price := ζ.price, muLo := ζ.muLo, muHi := ζ.muHi, chiLo := ζ.chiLo,
    chiHi := ζ.chiHi, rho := ζ.rho, nuLo := ζ.nuLo, nuHi := ζ.nuHi, xi := y (rowEnd ()) }

private lemma marketRhs_dotProduct_of_yFree {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    (M : EnergyMarket G L H) (y : MktRow G L H Empty → ℝ) :
    marketRhs M Empty.elim ⬝ᵥ y = -freeDualObj M (ofLPDualFree M y) := by
  have hy : y = toLPDual (fun t ↦ -y (rowBal t)) (fun g t ↦ -y (rowUbP (g, t)))
      (fun l t ↦ -y (rowUbD (l, t))) (fun t ↦ -y (rowStor t))
      (fun t ↦ -y (rowUbE t)) Empty.elim := by
    calc y = toLPDual (fun t ↦ -y (rowBal t)) (fun g t ↦ -y (rowUbP (g, t)))
            (fun l t ↦ -y (rowUbD (l, t))) (fun t ↦ -y (rowStor t))
            (fun t ↦ -y (rowUbE t)) (fun u ↦ y (rowEnd u)) := (toLPDual_of_y y).symm
      _ = _ := by congr 1; funext u; exact Empty.elim u
  conv_lhs => rw [hy]
  rw [marketRhs_dotProduct_toLPDual, freeDualObj_def]; simp [ofLPDualFree, ofLPDualBase]

private lemma marketRhs_dotProduct_of_yConstrained {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    (hH : 0 < H) (M : EnergyMarket G L H) (endEnergy : ℝ) (y : MktRow G L H Unit → ℝ) :
    marketRhs M (fun _ ↦ endEnergy) ⬝ᵥ y =
      -constrainedDualObj M endEnergy (ofLPDualConstrained hH M y) := by
  conv_lhs => rw [← toLPDual_of_y y]
  rw [marketRhs_dotProduct_toLPDual, constrainedDualObj_eq_sum]
  simp [ofLPDualConstrained, ofLPDualBase]

private lemma ofLPDualBase_spec {G L : Type*} [Fintype G] [Fintype L] [DecidableEq G]
    [DecidableEq L] {H : ℕ} {E : Type} [Fintype E] (M : EnergyMarket G L H)
    (target : E → Fin H) (y : MktRow G L H E → ℝ)
    (hy : LinearProgramming.IsDualFeasible (marketA target) (marketCost M) y) :
    let ζ := ofLPDualBase M target y
    (∀ g t, M.genCost g t - ζ.muLo g t + ζ.muHi g t - ζ.price t = 0) ∧
    (∀ l t, -M.loadUtil l t - ζ.chiLo l t + ζ.chiHi l t + ζ.price t = 0) ∧
    (∀ t, -ζ.rho t + ζ.price t = 0) ∧
    (∀ t t' : Fin H, (t' : ℕ) = (t : ℕ) + 1 →
      -ζ.nuLo t + ζ.nuHi t + ζ.rho t - ζ.rho t' -
        (∑ u : E, if target u = t then y (rowEnd u) else 0) = 0) ∧
    (∀ t : Fin H, (t : ℕ) + 1 = H →
      -ζ.nuLo t + ζ.nuHi t + ζ.rho t -
        (∑ u : E, if target u = t then y (rowEnd u) else 0) = 0) ∧
    (∀ g t, 0 ≤ ζ.muLo g t ∧ 0 ≤ ζ.muHi g t) ∧
    (∀ l t, 0 ≤ ζ.chiLo l t ∧ 0 ≤ ζ.chiHi l t) ∧
    (∀ t, 0 ≤ ζ.nuLo t ∧ 0 ≤ ζ.nuHi t) := by
  dsimp only [ofLPDualBase]
  refine ⟨fun g t ↦ by ring, fun l t ↦ by ring, fun t ↦ ?_, fun t t' htt' ↦ ?_,
    fun t hlast ↦ ?_, fun g t ↦ ⟨?_, ?_⟩, fun l t ↦ ⟨?_, ?_⟩, fun t ↦ ⟨?_, ?_⟩⟩
  · have hbp := hy (colBP t); have hbm := hy (colBM t)
    simp [marketA, Matrix.mulVec, dotProduct, marketCost, Fintype.sum_sum_type] at hbp hbm
    linarith
  · have hsum : (∑ s : Fin H, if (s : ℕ) = (t : ℕ) + 1 then y (rowStor s) else 0) =
        y (rowStor t') := by
      rw [Finset.sum_eq_single t']
      · simp [htt']
      · intro s _ hne; exact ite_eq_right fun hs ↦ hne (Fin.ext (by omega))
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    linarith
  · rw [sum_ite_pred_eq_zero _ hlast]; ring
  · have h := hy (colP (g, t))
    simp [marketA, Matrix.mulVec, dotProduct, marketCost, Fintype.sum_sum_type,
      Fintype.sum_prod_type, ite_and] at h
    linarith
  · have h := hy (colSP (g, t))
    simp [marketA, Matrix.mulVec, dotProduct, marketCost, Fintype.sum_sum_type,
      Fintype.sum_prod_type, ite_and] at h
    linarith
  · have h := hy (colD (l, t))
    simp [marketA, Matrix.mulVec, dotProduct, marketCost, Fintype.sum_sum_type,
      Fintype.sum_prod_type, ite_and] at h
    linarith
  · have h := hy (colSD (l, t))
    simp [marketA, Matrix.mulVec, dotProduct, marketCost, Fintype.sum_sum_type,
      Fintype.sum_prod_type, ite_and] at h
    linarith
  · have h := hy (colE t); rw [marketA_transpose_mulVec_colE] at h
    dsimp only [marketCost] at h; linarith
  · have h := hy (colSE t)
    simp [marketA, Matrix.mulVec, dotProduct, marketCost, Fintype.sum_sum_type] at h
    linarith

private lemma isFreeDualFeasible_ofLPDualFree {G L : Type*} [Fintype G] [Fintype L] [DecidableEq G]
    [DecidableEq L] {H : ℕ} (M : EnergyMarket G L H) (y : MktRow G L H Empty → ℝ)
    (hy : LinearProgramming.IsDualFeasible (marketA Empty.elim) (marketCost M) y) :
    IsFreeDualFeasible M (ofLPDualFree M y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ofLPDualBase_spec M Empty.elim y hy
  simp only [Fintype.sum_empty, sub_zero] at h4 h5
  exact isFreeDualFeasible_iff.mpr ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private lemma isConstrainedDualFeasible_ofLPDualConstrained {G L : Type*} [Fintype G] [Fintype L]
    [DecidableEq G] [DecidableEq L] {H : ℕ} (hH : 0 < H) (M : EnergyMarket G L H)
    (y : MktRow G L H Unit → ℝ)
    (hy : LinearProgramming.IsDualFeasible
      (marketA (fun _ : Unit ↦ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩)) (marketCost M) y) :
    IsConstrainedDualFeasible M (ofLPDualConstrained hH M y) := by
  let target : Unit → Fin H := fun _ ↦ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ofLPDualBase_spec M target y hy
  refine isConstrainedDualFeasible_iff.mpr ⟨h1, h2, h3, fun t t' htt' ↦ ?_, fun t hlast ↦ ?_,
    h6, h7, h8⟩
  · have hne : target () ≠ t := fun h ↦ by
      have := congrArg Fin.val h; dsimp [target] at this; omega
    have h4t := h4 t t' htt'
    rw [Fintype.sum_unique (ι := Unit), ite_eq_right hne, sub_zero] at h4t; exact h4t
  · have hteq : target () = t := Fin.ext (by dsimp [target]; omega)
    have h5t := h5 t hlast
    rw [Fintype.sum_unique (ι := Unit), ite_eq_left_iff.mpr fun h ↦ False.elim (h hteq)] at h5t
    exact h5t

section PublicStrongDuality
variable {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
  {M : EnergyMarket G L H} {endEnergy : ℝ} {x : MarketDispatch G L H}
  {ζ : FreeMarketDual G L H} {ζc : ConstrainedMarketDual G L H}

/-- **KKT necessity for primal optimality in `F(T)`**: every free primal optimal dispatch
admits a free dual multiplier `ζ` satisfying the KKT conditions. -/
theorem exists_isFreeKKT_of_isFreePrimalOptimal (hx : IsFreePrimalOptimal M x) :
    ∃ ζ, IsFreeKKT M x ζ := by
  classical
  have hlp : LinearProgramming.IsPrimalOptimal (marketA (E := Empty) Empty.elim)
      (marketRhs M Empty.elim) (marketCost M) (toLPPrimal M x) :=
    LinearProgramming.isPrimalOptimal_iff.mpr
      ⟨isPrimalFeasible_toLPPrimal M Empty.elim Empty.elim hx.to_isFreePrimalFeasible
        fun u ↦ Empty.elim u, fun z hz ↦ by
          rw [marketCost_dotProduct_ofLPPrimal, marketCost_dotProduct_ofLPPrimal,
            ofLPPrimal_toLPPrimal]
          exact neg_le_neg (hx.le_socialWelfare (isFreePrimalFeasible_ofLPPrimal hz))⟩
  obtain ⟨y, hy, hEq⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hlp
  refine ⟨ofLPDualFree M y, isFreeKKT_iff.mpr ⟨hx.to_isFreePrimalFeasible,
    isFreeDualFeasible_ofLPDualFree M y hy,
    (isFreeCompSlack_iff_welfare_eq hx.to_isFreePrimalFeasible
      (isFreeDualFeasible_ofLPDualFree M y hy)).mpr ?_⟩⟩
  rw [marketRhs_dotProduct_of_yFree, marketCost_dotProduct_ofLPPrimal,
    ofLPPrimal_toLPPrimal] at hEq
  linarith

/-- **Strong LP duality for `F(T)` from primal optimality**: every free primal optimal dispatch
admits a free dual optimal multiplier attaining equal objective value. -/
theorem exists_isFreeDualOptimal_of_isFreePrimalOptimal (hx : IsFreePrimalOptimal M x) :
    ∃ ζ, IsFreeDualOptimal M ζ ∧ socialWelfare M x = freeDualObj M ζ := by
  obtain ⟨ζ, hkkt⟩ := exists_isFreeKKT_of_isFreePrimalOptimal hx
  exact ⟨ζ, hkkt.to_isFreeDualOptimal, hkkt.socialWelfare_eq_freeDualObj⟩

/-- **KKT necessity for dual optimality in `F(T)`**: every free dual optimal solution admits a
free primal dispatch `x` satisfying the KKT conditions. -/
theorem exists_isFreeKKT_of_isFreeDualOptimal (hζ : IsFreeDualOptimal M ζ) :
    ∃ x, IsFreeKKT M x ζ := by
  classical
  let y₀ := toLPDual ζ.price ζ.muHi ζ.chiHi ζ.rho ζ.nuHi (Empty.elim : Empty → ℝ)
  have hy0_obj : marketRhs M Empty.elim ⬝ᵥ y₀ = -freeDualObj M ζ := by
    simpa [y₀, freeDualObj_def] using
      marketRhs_dotProduct_toLPDual M Empty.elim ζ.price ζ.muHi ζ.chiHi ζ.rho ζ.nuHi Empty.elim
  have hlp : LinearProgramming.IsDualOptimal (marketA (E := Empty) Empty.elim)
      (marketRhs M Empty.elim) (marketCost M) y₀ :=
    LinearProgramming.isDualOptimal_iff.mpr
      ⟨isDualFeasible_toLPDualFree M hζ.to_isFreeDualFeasible, fun y' hy' ↦ by
        rw [hy0_obj, marketRhs_dotProduct_of_yFree]
        exact neg_le_neg (hζ.le_freeDualObj (isFreeDualFeasible_ofLPDualFree M y' hy'))⟩
  obtain ⟨z, hz, hEq⟩ := LinearProgramming.exists_isPrimalFeasible_of_isDualOptimal hlp
  refine ⟨ofLPPrimal z, isFreeKKT_iff.mpr ⟨isFreePrimalFeasible_ofLPPrimal hz,
    hζ.to_isFreeDualFeasible,
    (isFreeCompSlack_iff_welfare_eq (isFreePrimalFeasible_ofLPPrimal hz)
      hζ.to_isFreeDualFeasible).mpr ?_⟩⟩
  rw [marketCost_dotProduct_ofLPPrimal, hy0_obj] at hEq; linarith

/-- **Unconditional existence of a KKT pair for `F(T)`** from joint primal and dual feasibility. -/
theorem exists_isFreeKKT_of_feasible
    (hP : ∃ x, IsFreePrimalFeasible M x) (hD : ∃ ζ, IsFreeDualFeasible M ζ) :
    ∃ x ζ, IsFreeKKT M x ζ := by
  classical
  obtain ⟨x₀, hx₀⟩ := hP; obtain ⟨ζ₀, hζ₀⟩ := hD
  obtain ⟨z, _, hzOpt, _, _⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible
      ⟨toLPPrimal M x₀, isPrimalFeasible_toLPPrimal M Empty.elim Empty.elim hx₀
        fun u ↦ Empty.elim u⟩
      ⟨toLPDual ζ₀.price ζ₀.muHi ζ₀.chiHi ζ₀.rho ζ₀.nuHi Empty.elim,
        isDualFeasible_toLPDualFree M hζ₀⟩
  obtain ⟨ζ, hkkt⟩ := exists_isFreeKKT_of_isFreePrimalOptimal
    (isFreePrimalOptimal_iff.mpr ⟨isFreePrimalFeasible_ofLPPrimal hzOpt.isPrimalFeasible,
      fun x' hx' ↦ by
        have hle := hzOpt.le_dotProduct
          (isPrimalFeasible_toLPPrimal M Empty.elim Empty.elim hx' fun u ↦ Empty.elim u)
        rw [marketCost_dotProduct_ofLPPrimal, marketCost_dotProduct_ofLPPrimal,
          ofLPPrimal_toLPPrimal] at hle
        linarith⟩)
  exact ⟨ofLPPrimal z, ζ, hkkt⟩

/-- **KKT equivalence for `F(T)`**: `(x, ζ)` satisfies the KKT conditions if and only if `x` is
free primal optimal and `ζ` is free dual optimal. -/
theorem isFreeKKT_iff_optimal :
    IsFreeKKT M x ζ ↔ IsFreePrimalOptimal M x ∧ IsFreeDualOptimal M ζ := by
  refine ⟨fun hkkt ↦ ⟨hkkt.to_isFreePrimalOptimal, hkkt.to_isFreeDualOptimal⟩, fun ⟨hx, hζ⟩ ↦ ?_⟩
  obtain ⟨ζ', hkkt'⟩ := exists_isFreeKKT_of_isFreePrimalOptimal hx
  have hobj : socialWelfare M x = freeDualObj M ζ :=
    hkkt'.socialWelfare_eq_freeDualObj.trans
      (le_antisymm (hkkt'.to_isFreeDualOptimal.le_freeDualObj hζ.to_isFreeDualFeasible)
        (hζ.le_freeDualObj hkkt'.to_isFreeDualFeasible))
  exact isFreeKKT_iff.mpr ⟨hx.to_isFreePrimalFeasible, hζ.to_isFreeDualFeasible,
    (isFreeCompSlack_iff_welfare_eq hx.to_isFreePrimalFeasible hζ.to_isFreeDualFeasible).mpr hobj⟩

/-- **KKT necessity for primal optimality in `C(T)`** (`0 < H`): every constrained primal optimal
dispatch admits a constrained dual multiplier `ζ` satisfying the KKT conditions. -/
theorem exists_isConstrainedKKT_of_isConstrainedPrimalOptimal (hH : 0 < H)
    (hx : IsConstrainedPrimalOptimal M endEnergy x) :
    ∃ ζ, IsConstrainedKKT M endEnergy x ζ := by
  classical
  let target : Unit → Fin H := fun _ ↦ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩
  let rhsEnd : Unit → ℝ := fun _ ↦ endEnergy
  have hlp : LinearProgramming.IsPrimalOptimal (marketA target) (marketRhs M rhsEnd)
      (marketCost M) (toLPPrimal M x) :=
    LinearProgramming.isPrimalOptimal_iff.mpr
      ⟨isPrimalFeasible_toLPPrimal M target rhsEnd
        hx.to_isConstrainedPrimalFeasible.to_isFreePrimalFeasible
        fun _ ↦ hx.to_isConstrainedPrimalFeasible.energy_last (Nat.sub_add_cancel hH),
       fun z hz ↦ by
        rw [marketCost_dotProduct_ofLPPrimal, marketCost_dotProduct_ofLPPrimal,
          ofLPPrimal_toLPPrimal]
        exact neg_le_neg (hx.le_socialWelfare (isConstrainedPrimalFeasible_ofLPPrimal hH hz))⟩
  obtain ⟨y, hy, hEq⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hlp
  refine ⟨ofLPDualConstrained hH M y, isConstrainedKKT_iff.mpr ⟨hx.to_isConstrainedPrimalFeasible,
    isConstrainedDualFeasible_ofLPDualConstrained hH M y hy,
    (isConstrainedCompSlack_iff_welfare_eq hH hx.to_isConstrainedPrimalFeasible
      (isConstrainedDualFeasible_ofLPDualConstrained hH M y hy)).mpr ?_⟩⟩
  rw [marketRhs_dotProduct_of_yConstrained hH, marketCost_dotProduct_ofLPPrimal,
    ofLPPrimal_toLPPrimal] at hEq
  linarith

/-- **Strong LP duality for `C(T)` from primal optimality** (`0 < H`): every constrained primal
optimal dispatch admits a constrained dual optimal multiplier attaining equal objective value. -/
theorem exists_isConstrainedDualOptimal_of_isConstrainedPrimalOptimal (hH : 0 < H)
    (hx : IsConstrainedPrimalOptimal M endEnergy x) :
    ∃ ζ, IsConstrainedDualOptimal M endEnergy ζ ∧
      socialWelfare M x = constrainedDualObj M endEnergy ζ := by
  obtain ⟨ζ, hkkt⟩ := exists_isConstrainedKKT_of_isConstrainedPrimalOptimal hH hx
  exact ⟨ζ, hkkt.to_isConstrainedDualOptimal hH, hkkt.socialWelfare_eq_constrainedDualObj hH⟩

/-- **KKT necessity for dual optimality in `C(T)`** (`0 < H`): every constrained dual optimal
solution admits a constrained primal dispatch `x` satisfying the KKT conditions. -/
theorem exists_isConstrainedKKT_of_isConstrainedDualOptimal (hH : 0 < H)
    (hζ : IsConstrainedDualOptimal M endEnergy ζc) :
    ∃ x, IsConstrainedKKT M endEnergy x ζc := by
  classical
  let target : Unit → Fin H := fun _ ↦ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩
  let rhsEnd : Unit → ℝ := fun _ ↦ endEnergy
  let y₀ := toLPDual ζc.price ζc.muHi ζc.chiHi ζc.rho ζc.nuHi (fun _ : Unit ↦ ζc.xi)
  have hy0_obj : marketRhs M rhsEnd ⬝ᵥ y₀ = -constrainedDualObj M endEnergy ζc := by
    rw [constrainedDualObj_eq_sum]
    simpa [y₀, rhsEnd] using
      marketRhs_dotProduct_toLPDual M rhsEnd ζc.price ζc.muHi ζc.chiHi ζc.rho ζc.nuHi
        (fun _ : Unit ↦ ζc.xi)
  have hlp : LinearProgramming.IsDualOptimal (marketA target) (marketRhs M rhsEnd)
      (marketCost M) y₀ :=
    LinearProgramming.isDualOptimal_iff.mpr
      ⟨isDualFeasible_toLPDualConstrained hH M hζ.to_isConstrainedDualFeasible, fun y' hy' ↦ by
        rw [hy0_obj, marketRhs_dotProduct_of_yConstrained hH]
        exact neg_le_neg
          (hζ.le_constrainedDualObj (isConstrainedDualFeasible_ofLPDualConstrained hH M y' hy'))⟩
  obtain ⟨z, hz, hEq⟩ := LinearProgramming.exists_isPrimalFeasible_of_isDualOptimal hlp
  have hxz : IsConstrainedPrimalFeasible M endEnergy (ofLPPrimal z) :=
    isConstrainedPrimalFeasible_ofLPPrimal hH hz
  refine ⟨ofLPPrimal z, isConstrainedKKT_iff.mpr ⟨hxz, hζ.to_isConstrainedDualFeasible,
    (isConstrainedCompSlack_iff_welfare_eq hH hxz hζ.to_isConstrainedDualFeasible).mpr ?_⟩⟩
  rw [marketCost_dotProduct_ofLPPrimal, hy0_obj] at hEq; linarith

/-- **Unconditional existence of a KKT pair for `C(T)`** (`0 < H`) from joint primal and dual
feasibility. -/
theorem exists_isConstrainedKKT_of_feasible (hH : 0 < H)
    (hP : ∃ x, IsConstrainedPrimalFeasible M endEnergy x)
    (hD : ∃ ζ, IsConstrainedDualFeasible M ζ) :
    ∃ x ζ, IsConstrainedKKT M endEnergy x ζ := by
  classical
  let target : Unit → Fin H := fun _ ↦ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩
  let rhsEnd : Unit → ℝ := fun _ ↦ endEnergy
  obtain ⟨x₀, hx₀⟩ := hP; obtain ⟨ζ₀, hζ₀⟩ := hD
  obtain ⟨z, _, hzOpt, _, _⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible
      ⟨toLPPrimal M x₀, isPrimalFeasible_toLPPrimal M target rhsEnd
        hx₀.to_isFreePrimalFeasible
        fun _ ↦ hx₀.energy_last (Nat.sub_add_cancel hH)⟩
      ⟨toLPDual ζ₀.price ζ₀.muHi ζ₀.chiHi ζ₀.rho ζ₀.nuHi (fun _ : Unit ↦ ζ₀.xi),
        isDualFeasible_toLPDualConstrained hH M hζ₀⟩
  obtain ⟨ζ, hkkt⟩ := exists_isConstrainedKKT_of_isConstrainedPrimalOptimal hH
    (isConstrainedPrimalOptimal_iff.mpr
      ⟨isConstrainedPrimalFeasible_ofLPPrimal hH hzOpt.isPrimalFeasible,
       fun x' hx' ↦ by
         have hle := hzOpt.le_dotProduct (isPrimalFeasible_toLPPrimal M target rhsEnd
           hx'.to_isFreePrimalFeasible fun _ ↦ hx'.energy_last (Nat.sub_add_cancel hH))
         rw [marketCost_dotProduct_ofLPPrimal, marketCost_dotProduct_ofLPPrimal,
           ofLPPrimal_toLPPrimal] at hle
         linarith⟩)
  exact ⟨ofLPPrimal z, ζ, hkkt⟩

/-- **KKT equivalence for `C(T)`** (`0 < H`): `(x, ζc)` satisfies the constrained KKT conditions if
and only if `x` is constrained primal optimal and `ζc` is constrained dual optimal. -/
theorem isConstrainedKKT_iff_optimal (hH : 0 < H) :
    IsConstrainedKKT M endEnergy x ζc ↔
      IsConstrainedPrimalOptimal M endEnergy x ∧ IsConstrainedDualOptimal M endEnergy ζc := by
  refine ⟨fun hkkt ↦ ⟨hkkt.to_isConstrainedPrimalOptimal hH, hkkt.to_isConstrainedDualOptimal hH⟩,
    fun ⟨hx, hζ⟩ ↦ ?_⟩
  obtain ⟨ζ', hkkt'⟩ := exists_isConstrainedKKT_of_isConstrainedPrimalOptimal hH hx
  have hobj : socialWelfare M x = constrainedDualObj M endEnergy ζc :=
    (hkkt'.socialWelfare_eq_constrainedDualObj hH).trans
      (le_antisymm ((hkkt'.to_isConstrainedDualOptimal hH).le_constrainedDualObj
          hζ.to_isConstrainedDualFeasible)
        (hζ.le_constrainedDualObj hkkt'.to_isConstrainedDualFeasible))
  exact isConstrainedKKT_iff.mpr ⟨hx.to_isConstrainedPrimalFeasible,
    hζ.to_isConstrainedDualFeasible,
    (isConstrainedCompSlack_iff_welfare_eq hH hx.to_isConstrainedPrimalFeasible
      hζ.to_isConstrainedDualFeasible).mpr hobj⟩

end PublicStrongDuality

end LPStrongDuality

end Papers.arxiv_2210_05305
