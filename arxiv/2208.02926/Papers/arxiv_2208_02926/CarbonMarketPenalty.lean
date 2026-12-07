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

public import Papers.arxiv_2208_02926.CarbonRegulation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Carbon Market Prices, Brokerage Dichotomy, and Penalty Comparison

Formalization under standard Lean axioms of Sections 4.4–4.5 of Mirzaee, Samarghandi, and
Willoughby (`arXiv:2208.02926`), extending `Papers/arxiv_2208_02926/CarbonRegulation.lean`:

1. **Section 4.4 (Market prices & brokerage)**: brokerage perturbation `addBrokerageVolume` and
   `addBrokerageVolumeAnchored`, unbounded cost reduction under `BP > SP`, complementary slackness
   `alpha * beta = 0` under `BP < SP`, and buyer-bid (`BP`) monotonicity (`withBP`,
   `withDetectedTau`, `withDetectedTauAnchored`).
2. **Section 4.5 (Cap-and-trade vs. penalty)**: penalty-regime feasibility
   (`IsPenaltyCoreFeasible`, `IsPenaltyAnchoredFeasible`, `IsPenaltyLiteralFeasible`, and
   explicit-rate `IsGovtPenaltyCoreFeasible`, `IsGovtPenaltyAnchoredFeasible`), manufacturer
   cost dominance, strict surplus advantage (instantiated on `table2Params` and
   `table23FullAnchoredState`), tight-cap vanishing gap (under `pen = minSellerPrice P` vs. strict
   gap when `minSellerPrice P t < pen t`), and multi-firm closed-market vs. penalty-regime
   aggregate emission bounds.

## Main declarations

`addBrokerageVolume`, `addBrokerageVolumeAnchored`, `exists_brokerage_unbounded_at`,
`exists_brokerage_unbounded`, `exists_brokerage_unbounded_core`,
`exists_brokerage_unbounded_literal`, `noArbitrage_alpha_or_beta_eq_zero_of_isMinOn_core`,
`noArbitrage_alpha_or_beta_eq_zero_of_isMinOn`,
`noArbitrage_alpha_or_beta_eq_zero_of_isMinOn_literal`,
`noArbitrage_alpha_mul_beta_eq_zero_of_isMinOn`, `withBP`, `withDetectedTau`,
`withDetectedTauAnchored`, `robustCostObj_withBP_le`, `robustCostObj_withBP_le_core`,
`robustCostObj_withBP_le_literal`, `IsPenaltyCoreFeasible`, `IsPenaltyAnchoredFeasible`,
`IsPenaltyLiteralFeasible`, `govtPenaltyCostScenario`, `govtPenaltyRobustCostObj`,
`IsGovtPenaltyCoreFeasible`, `IsGovtPenaltyAnchoredFeasible`, `robustCostObj_opt_le_penalty`,
`evalLiteralTotalObj_opt_le_penalty`, `evalAbsNormTotalObj_opt_le_penalty`,
`robustCostObj_opt_le_govtPenalty`, `exists_strict_surplus_advantage`,
`isPenaltyAnchoredFeasible_table23FullAnchoredState`,
`maxPeriodEmission_table23FullAnchoredState_three_lt`, `table23_capAndTrade_strict_advantage`,
`penaltyFeasible_of_isMinOn_tightCap`, `closedMarket_sum_periodEmission_le_sum_cap`,
`exists_penalty_aggregate_emission_gt_sum_cap`.

## Source correspondence

- Section 4.4 (`main.tex:797-825`, Table 5): sensitivity analysis on cap-and-trade market prices.
- Section 4.5 (`main.tex:828-843`, Figure 5): cap-and-trade versus paying penalty to the
  government.

## Formalization Notes

Recorded separately in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_02926

/-! ### 1. Carbon market prices and brokerage dichotomy (Section 4.4) -/

section MarketPrices

/-- Simultaneous brokerage perturbation adding `vol` to both `u.alpha t₀` and `u.beta t₀`. -/
def addBrokerageVolume {I J T K S : ℕ} (t₀ : Fin T) (vol : ℝ)
    (u : DecisionState I J T K S) : DecisionState I J T K S :=
  withCarbonTrade u (fun t ↦ if t = t₀ then u.alpha t + vol else u.alpha t)
    (fun t ↦ if t = t₀ then u.beta t + vol else u.beta t) u.tau u.phi
lemma addBrokerageVolume_def {I J T K S : ℕ} (t₀ : Fin T) (vol : ℝ)
    (u : DecisionState I J T K S) :
    addBrokerageVolume t₀ vol u = withCarbonTrade u
      (fun t ↦ if t = t₀ then u.alpha t + vol else u.alpha t)
      (fun t ↦ if t = t₀ then u.beta t + vol else u.beta t) u.tau u.phi := by rfl
@[simp, grind =] lemma addBrokerageVolume_alpha {I J T K S : ℕ} (t₀ : Fin T) (vol : ℝ)
    (u : DecisionState I J T K S) (t : Fin T) :
    (addBrokerageVolume t₀ vol u).alpha t = if t = t₀ then u.alpha t + vol else u.alpha t := by
  simp [addBrokerageVolume_def]
@[simp, grind =] lemma addBrokerageVolume_beta {I J T K S : ℕ} (t₀ : Fin T) (vol : ℝ)
    (u : DecisionState I J T K S) (t : Fin T) :
    (addBrokerageVolume t₀ vol u).beta t = if t = t₀ then u.beta t + vol else u.beta t := by
  simp [addBrokerageVolume_def]

/-- Anchored lift of `addBrokerageVolume`. -/
def addBrokerageVolumeAnchored {I J T K S : ℕ} (t₀ : Fin T) (vol : ℝ)
    (st : AnchoredDecisionState I J T K S) : AnchoredDecisionState I J T K S :=
  { st with base := addBrokerageVolume t₀ vol st.base }
lemma addBrokerageVolumeAnchored_def {I J T K S : ℕ} (t₀ : Fin T) (vol : ℝ)
    (st : AnchoredDecisionState I J T K S) :
    addBrokerageVolumeAnchored t₀ vol st =
      { st with base := addBrokerageVolume t₀ vol st.base } := by rfl
@[simp, grind =] lemma addBrokerageVolumeAnchored_base {I J T K S : ℕ} (t₀ : Fin T) (vol : ℝ)
    (st : AnchoredDecisionState I J T K S) :
    (addBrokerageVolumeAnchored t₀ vol st).base = addBrokerageVolume t₀ vol st.base := by rfl
@[simp, grind =] lemma addBrokerageVolumeAnchored_Wanchor {I J T K S : ℕ} (t₀ : Fin T) (vol : ℝ)
    (st : AnchoredDecisionState I J T K S) :
    (addBrokerageVolumeAnchored t₀ vol st).Wanchor = st.Wanchor := by rfl
/-- `addBrokerageVolume` preserves `robustEmissionObj`. -/
@[simp, grind =] theorem robustEmissionObj_addBrokerageVolume {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (lam2 omega : ℝ) (t₀ : Fin T) (vol : ℝ)
    (u : DecisionState I J T K S) :
    robustEmissionObj P lam2 omega (addBrokerageVolume t₀ vol u) =
      robustEmissionObj P lam2 omega u := by simp [addBrokerageVolume_def]
/-- `addBrokerageVolume` preserves `qualitativeGreenObj`. -/
@[simp, grind =] theorem qualitativeGreenObj_addBrokerageVolume {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (t₀ : Fin T) (vol : ℝ) (u : DecisionState I J T K S) :
    qualitativeGreenObj P (addBrokerageVolume t₀ vol u) = qualitativeGreenObj P u := by
  simp [addBrokerageVolume_def]

/-- `addBrokerageVolume` preserves `IsCapFeasible` for every `vol : ℝ`. -/
theorem isCapFeasible_addBrokerageVolume_iff {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (t₀ : Fin T) (vol : ℝ) (u : DecisionState I J T K S) :
    IsCapFeasible P (addBrokerageVolume t₀ vol u) ↔ IsCapFeasible P u := by
  simp only [isCapFeasible_iff, addBrokerageVolume_def, periodEmission_withCarbonTrade,
    withCarbonTrade_alpha, withCarbonTrade_beta]
  refine forall₂_congr fun t s ↦ ?_
  split_ifs <;> exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Under probability weights and detected prices, `addBrokerageVolume t₀ vol` translates
`robustCostObj` by `-vol * (maxBuyerPrice P t₀ - minSellerPrice P t₀)`. -/
theorem robustCostObj_addBrokerageVolume {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    (lam1 omega : ℝ) (t₀ : Fin T) (vol : ℝ) {u : DecisionState I J T K S}
    (hPrice : IsPriceDetected P u) :
    robustCostObj P lam1 omega (addBrokerageVolume t₀ vol u) =
      robustCostObj P lam1 omega u - vol * (maxBuyerPrice P t₀ - minSellerPrice P t₀) := by
  rw [addBrokerageVolume_def, robustCostObj_withCarbonTrade hPr]
  have hP := (isPriceDetected_iff P u).mp hPrice
  have hSum : ∀ (f g : Fin T → ℝ),
      ∑ t, (if t = t₀ then f t + vol else f t) * g t = ∑ t, f t * g t + vol * g t₀ := by
    intro f g
    have hT : ∀ t, (if t = t₀ then f t + vol else f t) * g t =
        f t * g t + if t = t₀ then vol * g t₀ else 0 := fun t ↦ by
      split_ifs with ht <;> [subst ht; skip] <;> ring
    simp only [hT, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hSum u.alpha u.tau, hSum u.beta u.phi, hP.1 t₀, hP.2 t₀]; ring

/-- Under probability weights, `addBrokerageVolume t₀ vol` preserves `IsCoreConstraintFeasible`
whenever `-u.alpha t₀ ≤ vol` and `-u.beta t₀ ≤ vol`. -/
theorem isCoreConstraintFeasible_addBrokerageVolume_of_le {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    {t₀ : Fin T} {vol : ℝ} {u : DecisionState I J T K S} (hCore : IsCoreConstraintFeasible P u)
    (ha : -u.alpha t₀ ≤ vol) (hb : -u.beta t₀ ≤ vol) :
    IsCoreConstraintFeasible P (addBrokerageVolume t₀ vol u) := by
  have hCap : IsCapFeasible P (withCarbonTrade u
      (fun t ↦ if t = t₀ then u.alpha t + vol else u.alpha t)
      (fun t ↦ if t = t₀ then u.beta t + vol else u.beta t) u.tau u.phi) :=
    addBrokerageVolume_def t₀ vol u ▸ (isCapFeasible_addBrokerageVolume_iff P t₀ vol u).mpr
      hCore.capFeasible
  have hPrice : IsPriceDetected P (withCarbonTrade u
      (fun t ↦ if t = t₀ then u.alpha t + vol else u.alpha t)
      (fun t ↦ if t = t₀ then u.beta t + vol else u.beta t) u.tau u.phi) := by
    rw [isPriceDetected_iff, withCarbonTrade_tau, withCarbonTrade_phi]
    exact (isPriceDetected_iff P u).mp hCore.priceDetected
  rw [addBrokerageVolume_def]
  refine isCoreConstraintFeasible_withCarbonTrade hPr hCore (fun t ↦ ?_) (fun t ↦ ?_) hCap hPrice
  · split_ifs with ht
    · subst ht; linarith
    · exact hCore.isDecisionNonneg.alpha_nonneg t
  · split_ifs with ht
    · subst ht; linarith
    · exact hCore.isDecisionNonneg.beta_nonneg t

/-- Under probability weights, `addBrokerageVolumeAnchored t₀ vol` preserves
`IsAnchoredSupplyChainFeasible` whenever `-st.base.alpha t₀ ≤ vol` and `-st.base.beta t₀ ≤ vol`.
-/
theorem isAnchoredSupplyChainFeasible_addBrokerageVolumeAnchored_of_le {I J T m S M : ℕ}
    [NeZero M] {P : SupplyChainParams I J T (m + 1) S M}
    (hPr : Optimization.IsProbWeights P.Pr) {t₀ : Fin T} {vol : ℝ}
    {st : AnchoredDecisionState I J T (m + 1) S} (hFeas : IsAnchoredSupplyChainFeasible P st)
    (ha : -st.base.alpha t₀ ≤ vol) (hb : -st.base.beta t₀ ≤ vol) :
    IsAnchoredSupplyChainFeasible P (addBrokerageVolumeAnchored t₀ vol st) := by
  rw [isAnchoredSupplyChainFeasible_iff]
  refine ⟨isCoreConstraintFeasible_addBrokerageVolume_of_le hPr hFeas.core ha hb, ?_⟩
  rw [addBrokerageVolumeAnchored_def, addBrokerageVolume_def, ← withCarbonTradeAnchored_def]
  exact (isAnchoredTruckFeasible_withCarbonTradeAnchored_iff P st _ _ _ _).mpr hFeas.truck

/-- Under probability weights, `addBrokerageVolume t₀ vol` preserves
`IsLiteralSupplyChainFeasible` whenever `-u.alpha t₀ ≤ vol` and `-u.beta t₀ ≤ vol`. -/
theorem isLiteralSupplyChainFeasible_addBrokerageVolume_of_le {I J T m S M : ℕ}
    [NeZero M] {P : SupplyChainParams I J T (m + 2) S M}
    (hPr : Optimization.IsProbWeights P.Pr) {t₀ : Fin T} {vol : ℝ}
    {u : DecisionState I J T (m + 2) S} (hFeas : IsLiteralSupplyChainFeasible P u)
    (ha : -u.alpha t₀ ≤ vol) (hb : -u.beta t₀ ≤ vol) :
    IsLiteralSupplyChainFeasible P (addBrokerageVolume t₀ vol u) := by
  rw [isLiteralSupplyChainFeasible_iff]
  refine ⟨isCoreConstraintFeasible_addBrokerageVolume_of_le hPr hFeas.core ha hb, ?_⟩
  rw [addBrokerageVolume_def]
  exact (isLiteralTruckFeasible_withCarbonTrade_iff P u _ _ _ _).mpr hFeas.truck

/-- Under `minSellerPrice P t₀ < maxBuyerPrice P t₀` (`BP > SP`), brokerage arbitrage drives
`robustCostObj` below every real threshold `B` with simultaneous `0 < alpha t₀`, `0 < beta t₀`. -/
theorem exists_brokerage_unbounded_at {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} (hPr : Optimization.IsProbWeights P.Pr)
    {t₀ : Fin T} (hArb : minSellerPrice P t₀ < maxBuyerPrice P t₀)
    (hFeas : ∃ st₀, IsAnchoredSupplyChainFeasible P st₀) (lam1 omega B : ℝ) :
    ∃ st, IsAnchoredSupplyChainFeasible P st ∧ 0 < st.base.alpha t₀ ∧ 0 < st.base.beta t₀ ∧
      robustCostObj P lam1 omega st.base < B := by
  obtain ⟨st₀, hst₀⟩ := hFeas
  let gap := maxBuyerPrice P t₀ - minSellerPrice P t₀
  have hGap : 0 < gap := sub_pos.mpr hArb
  let vol := max 1 ((robustCostObj P lam1 omega st₀.base - B + 1) / gap)
  have hVol1 : 1 ≤ vol := le_max_left 1 _
  have ha0 := hst₀.core.isDecisionNonneg.alpha_nonneg t₀
  have hb0 := hst₀.core.isDecisionNonneg.beta_nonneg t₀
  refine ⟨addBrokerageVolumeAnchored t₀ vol st₀,
    isAnchoredSupplyChainFeasible_addBrokerageVolumeAnchored_of_le hPr hst₀
      (by linarith) (by linarith), ?_, ?_, ?_⟩
  · simp only [addBrokerageVolumeAnchored_base, addBrokerageVolume_alpha, ↓reduceIte]; linarith
  · simp only [addBrokerageVolumeAnchored_base, addBrokerageVolume_beta, ↓reduceIte]; linarith
  · rw [addBrokerageVolumeAnchored_base,
      robustCostObj_addBrokerageVolume hPr lam1 omega t₀ vol hst₀.core.priceDetected]
    have hMul : robustCostObj P lam1 omega st₀.base - B + 1 ≤ vol * gap :=
      (div_le_iff₀ hGap).mp (le_max_right 1 _)
    change robustCostObj P lam1 omega st₀.base - vol * gap < B; linarith

/-- Under `BP > SP`, brokerage arbitrage drives `robustCostObj` below every `B` over core
feasible states. -/
theorem exists_brokerage_unbounded_at_core {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    {t₀ : Fin T} (hArb : minSellerPrice P t₀ < maxBuyerPrice P t₀)
    (hFeas : ∃ u₀, IsCoreConstraintFeasible P u₀) (lam1 omega B : ℝ) :
    ∃ u, IsCoreConstraintFeasible P u ∧ 0 < u.alpha t₀ ∧ 0 < u.beta t₀ ∧
      robustCostObj P lam1 omega u < B := by
  obtain ⟨u₀, hu₀⟩ := hFeas
  let gap := maxBuyerPrice P t₀ - minSellerPrice P t₀
  have hGap : 0 < gap := sub_pos.mpr hArb
  let vol := max 1 ((robustCostObj P lam1 omega u₀ - B + 1) / gap)
  have hVol1 : 1 ≤ vol := le_max_left 1 _
  have ha0 := hu₀.isDecisionNonneg.alpha_nonneg t₀
  have hb0 := hu₀.isDecisionNonneg.beta_nonneg t₀
  refine ⟨addBrokerageVolume t₀ vol u₀,
    isCoreConstraintFeasible_addBrokerageVolume_of_le hPr hu₀ (by linarith) (by linarith),
    ?_, ?_, ?_⟩
  · simp only [addBrokerageVolume_alpha, ↓reduceIte]; linarith
  · simp only [addBrokerageVolume_beta, ↓reduceIte]; linarith
  · rw [robustCostObj_addBrokerageVolume hPr lam1 omega t₀ vol hu₀.priceDetected]
    have hMul : robustCostObj P lam1 omega u₀ - B + 1 ≤ vol * gap :=
      (div_le_iff₀ hGap).mp (le_max_right 1 _)
    linarith

/-- Under `BP > SP`, brokerage arbitrage drives `robustCostObj` below every `B` over literal
supply-chain feasible states. -/
theorem exists_brokerage_unbounded_at_literal {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} (hPr : Optimization.IsProbWeights P.Pr)
    {t₀ : Fin T} (hArb : minSellerPrice P t₀ < maxBuyerPrice P t₀)
    (hFeas : ∃ u₀, IsLiteralSupplyChainFeasible P u₀) (lam1 omega B : ℝ) :
    ∃ u, IsLiteralSupplyChainFeasible P u ∧ 0 < u.alpha t₀ ∧ 0 < u.beta t₀ ∧
      robustCostObj P lam1 omega u < B := by
  obtain ⟨u₀, hu₀⟩ := hFeas
  let gap := maxBuyerPrice P t₀ - minSellerPrice P t₀
  have hGap : 0 < gap := sub_pos.mpr hArb
  let vol := max 1 ((robustCostObj P lam1 omega u₀ - B + 1) / gap)
  have hVol1 : 1 ≤ vol := le_max_left 1 _
  have ha0 := hu₀.core.isDecisionNonneg.alpha_nonneg t₀
  have hb0 := hu₀.core.isDecisionNonneg.beta_nonneg t₀
  refine ⟨addBrokerageVolume t₀ vol u₀,
    isLiteralSupplyChainFeasible_addBrokerageVolume_of_le hPr hu₀ (by linarith) (by linarith),
    ?_, ?_, ?_⟩
  · simp only [addBrokerageVolume_alpha, ↓reduceIte]; linarith
  · simp only [addBrokerageVolume_beta, ↓reduceIte]; linarith
  · rw [robustCostObj_addBrokerageVolume hPr lam1 omega t₀ vol hu₀.core.priceDetected]
    have hMul : robustCostObj P lam1 omega u₀ - B + 1 ≤ vol * gap :=
      (div_le_iff₀ hGap).mp (le_max_right 1 _)
    linarith

/-- If some period `t₀` exhibits `minSellerPrice P t₀ < maxBuyerPrice P t₀` (`BP > SP`) and the
anchored model is feasible, then `robustCostObj` is unbounded below with `0 < alpha t₀, beta t₀`. -/
theorem exists_brokerage_unbounded {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} (hPr : Optimization.IsProbWeights P.Pr)
    (hArb : ∃ t₀, minSellerPrice P t₀ < maxBuyerPrice P t₀)
    (hFeas : ∃ st₀, IsAnchoredSupplyChainFeasible P st₀) (lam1 omega : ℝ) :
    ∃ t₀, ∀ B : ℝ, ∃ st, IsAnchoredSupplyChainFeasible P st ∧
      0 < st.base.alpha t₀ ∧ 0 < st.base.beta t₀ ∧ robustCostObj P lam1 omega st.base < B :=
  let ⟨t₀, ht₀⟩ := hArb; ⟨t₀, fun B ↦ exists_brokerage_unbounded_at hPr ht₀ hFeas lam1 omega B⟩

/-- Unbounded brokerage reduction under `BP > SP` over core feasible states. -/
theorem exists_brokerage_unbounded_core {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    (hArb : ∃ t₀, minSellerPrice P t₀ < maxBuyerPrice P t₀)
    (hFeas : ∃ u₀, IsCoreConstraintFeasible P u₀) (lam1 omega : ℝ) :
    ∃ t₀, ∀ B : ℝ, ∃ u, IsCoreConstraintFeasible P u ∧
      0 < u.alpha t₀ ∧ 0 < u.beta t₀ ∧ robustCostObj P lam1 omega u < B :=
  let ⟨t₀, ht₀⟩ := hArb
  ⟨t₀, fun B ↦ exists_brokerage_unbounded_at_core hPr ht₀ hFeas lam1 omega B⟩

/-- Unbounded brokerage reduction under `BP > SP` over literal supply-chain feasible states. -/
theorem exists_brokerage_unbounded_literal {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} (hPr : Optimization.IsProbWeights P.Pr)
    (hArb : ∃ t₀, minSellerPrice P t₀ < maxBuyerPrice P t₀)
    (hFeas : ∃ u₀, IsLiteralSupplyChainFeasible P u₀) (lam1 omega : ℝ) :
    ∃ t₀, ∀ B : ℝ, ∃ u, IsLiteralSupplyChainFeasible P u ∧
      0 < u.alpha t₀ ∧ 0 < u.beta t₀ ∧ robustCostObj P lam1 omega u < B :=
  let ⟨t₀, ht₀⟩ := hArb
  ⟨t₀, fun B ↦ exists_brokerage_unbounded_at_literal hPr ht₀ hFeas lam1 omega B⟩

private lemma noArbitrage_addBrokerage_lt {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    {t₀ : Fin T} (hNoArb : maxBuyerPrice P t₀ < minSellerPrice P t₀) {lam1 omega : ℝ}
    {u : DecisionState I J T K S} (hu : IsCoreConstraintFeasible P u)
    (haPos : 0 < u.alpha t₀) (hbPos : 0 < u.beta t₀) :
    let mVol := min (u.alpha t₀) (u.beta t₀)
    IsCoreConstraintFeasible P (addBrokerageVolume t₀ (-mVol) u) ∧
      robustCostObj P lam1 omega (addBrokerageVolume t₀ (-mVol) u) <
        robustCostObj P lam1 omega u := by
  intro mVol
  have hmPos := lt_min haPos hbPos
  refine ⟨isCoreConstraintFeasible_addBrokerageVolume_of_le hPr hu
    (neg_le_neg (min_le_left _ _)) (neg_le_neg (min_le_right _ _)), ?_⟩
  rw [robustCostObj_addBrokerageVolume hPr lam1 omega t₀ (-mVol) hu.priceDetected]
  have hPos := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hmPos) (sub_neg.mpr hNoArb); linarith

/-- No-arbitrage complementary slackness on `IsCoreConstraintFeasible`: under
`maxBuyerPrice P t₀ < minSellerPrice P t₀`, any `robustCostObj`-minimizer satisfies
`u.alpha t₀ = 0 ∨ u.beta t₀ = 0`. -/
theorem noArbitrage_alpha_or_beta_eq_zero_of_isMinOn_core {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    {t₀ : Fin T} (hNoArb : maxBuyerPrice P t₀ < minSellerPrice P t₀) {lam1 omega : ℝ}
    {u : DecisionState I J T K S} (hu : IsCoreConstraintFeasible P u)
    (hMin : IsMinOn (robustCostObj P lam1 omega) {u' | IsCoreConstraintFeasible P u'} u) :
    u.alpha t₀ = 0 ∨ u.beta t₀ = 0 := by
  by_contra hBoth; rw [not_or] at hBoth
  obtain ⟨hu', hLt⟩ := noArbitrage_addBrokerage_lt hPr hNoArb (lam1 := lam1) (omega := omega)
    hu (lt_of_le_of_ne (hu.isDecisionNonneg.alpha_nonneg t₀) (Ne.symm hBoth.1))
    (lt_of_le_of_ne (hu.isDecisionNonneg.beta_nonneg t₀) (Ne.symm hBoth.2))
  exact not_lt_of_ge (isMinOn_iff.mp hMin _ hu') hLt

/-- No-arbitrage complementary slackness on `IsAnchoredSupplyChainFeasible`: under
`maxBuyerPrice P t₀ < minSellerPrice P t₀`, any `robustCostObj`-minimizer satisfies
`st.base.alpha t₀ = 0 ∨ st.base.beta t₀ = 0`. -/
theorem noArbitrage_alpha_or_beta_eq_zero_of_isMinOn {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} (hPr : Optimization.IsProbWeights P.Pr)
    {t₀ : Fin T} (hNoArb : maxBuyerPrice P t₀ < minSellerPrice P t₀) {lam1 omega : ℝ}
    {st : AnchoredDecisionState I J T (m + 1) S} (hst : IsAnchoredSupplyChainFeasible P st)
    (hMin : IsMinOn (fun st' ↦ robustCostObj P lam1 omega st'.base)
      {st' | IsAnchoredSupplyChainFeasible P st'} st) :
    st.base.alpha t₀ = 0 ∨ st.base.beta t₀ = 0 := by
  by_contra hBoth; rw [not_or] at hBoth
  obtain ⟨hu', hLt⟩ := noArbitrage_addBrokerage_lt hPr hNoArb (lam1 := lam1) (omega := omega)
    hst.core (lt_of_le_of_ne (hst.core.isDecisionNonneg.alpha_nonneg t₀) (Ne.symm hBoth.1))
    (lt_of_le_of_ne (hst.core.isDecisionNonneg.beta_nonneg t₀) (Ne.symm hBoth.2))
  have hFeas' : IsAnchoredSupplyChainFeasible P
      (addBrokerageVolumeAnchored t₀ (-min (st.base.alpha t₀) (st.base.beta t₀)) st) := by
    rw [isAnchoredSupplyChainFeasible_iff]
    refine ⟨hu', ?_⟩
    rw [addBrokerageVolumeAnchored_def, addBrokerageVolume_def, ← withCarbonTradeAnchored_def]
    exact (isAnchoredTruckFeasible_withCarbonTradeAnchored_iff P st _ _ _ _).mpr hst.truck
  exact not_lt_of_ge (isMinOn_iff.mp hMin _ hFeas') hLt

/-- No-arbitrage complementary slackness on `IsLiteralSupplyChainFeasible`: under
`maxBuyerPrice P t₀ < minSellerPrice P t₀`, any `robustCostObj`-minimizer satisfies
`u.alpha t₀ = 0 ∨ u.beta t₀ = 0`. -/
theorem noArbitrage_alpha_or_beta_eq_zero_of_isMinOn_literal {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} (hPr : Optimization.IsProbWeights P.Pr)
    {t₀ : Fin T} (hNoArb : maxBuyerPrice P t₀ < minSellerPrice P t₀) {lam1 omega : ℝ}
    {u : DecisionState I J T (m + 2) S} (hu : IsLiteralSupplyChainFeasible P u)
    (hMin : IsMinOn (robustCostObj P lam1 omega) {u' | IsLiteralSupplyChainFeasible P u'} u) :
    u.alpha t₀ = 0 ∨ u.beta t₀ = 0 := by
  by_contra hBoth; rw [not_or] at hBoth
  obtain ⟨hu', hLt⟩ := noArbitrage_addBrokerage_lt hPr hNoArb (lam1 := lam1) (omega := omega)
    hu.core (lt_of_le_of_ne (hu.core.isDecisionNonneg.alpha_nonneg t₀) (Ne.symm hBoth.1))
    (lt_of_le_of_ne (hu.core.isDecisionNonneg.beta_nonneg t₀) (Ne.symm hBoth.2))
  have hFeas' : IsLiteralSupplyChainFeasible P
      (addBrokerageVolume t₀ (-min (u.alpha t₀) (u.beta t₀)) u) := by
    rw [isLiteralSupplyChainFeasible_iff]
    refine ⟨hu', ?_⟩
    rw [addBrokerageVolume_def]
    exact (isLiteralTruckFeasible_withCarbonTrade_iff P u _ _ _ _).mpr hu.truck
  exact not_lt_of_ge (isMinOn_iff.mp hMin _ hFeas') hLt

/-- Multiplicative form of no-arbitrage complementary slackness under `BP < SP`. -/
theorem noArbitrage_alpha_mul_beta_eq_zero_of_isMinOn {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} (hPr : Optimization.IsProbWeights P.Pr)
    {t₀ : Fin T} (hNoArb : maxBuyerPrice P t₀ < minSellerPrice P t₀) {lam1 omega : ℝ}
    {st : AnchoredDecisionState I J T (m + 1) S} (hst : IsAnchoredSupplyChainFeasible P st)
    (hMin : IsMinOn (fun st' ↦ robustCostObj P lam1 omega st'.base)
      {st' | IsAnchoredSupplyChainFeasible P st'} st) :
    st.base.alpha t₀ * st.base.beta t₀ = 0 := by
  rcases noArbitrage_alpha_or_beta_eq_zero_of_isMinOn hPr hNoArb hst hMin with h | h <;> simp [h]

/-- Multiplicative no-arbitrage complementary slackness on `IsLiteralSupplyChainFeasible`. -/
theorem noArbitrage_alpha_mul_beta_eq_zero_of_isMinOn_literal {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} (hPr : Optimization.IsProbWeights P.Pr)
    {t₀ : Fin T} (hNoArb : maxBuyerPrice P t₀ < minSellerPrice P t₀) {lam1 omega : ℝ}
    {u : DecisionState I J T (m + 2) S} (hu : IsLiteralSupplyChainFeasible P u)
    (hMin : IsMinOn (robustCostObj P lam1 omega) {u' | IsLiteralSupplyChainFeasible P u'} u) :
    u.alpha t₀ * u.beta t₀ = 0 := by
  rcases noArbitrage_alpha_or_beta_eq_zero_of_isMinOn_literal hPr hNoArb hu hMin with h | h <;>
    simp [h]

/-- Parameter set obtained by replacing `P.BP` with `bp'`. -/
def withBP {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M) (bp' : Fin T → Fin M → ℝ) :
    SupplyChainParams I J T K S M := { P with BP := bp' }
lemma withBP_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M) (bp' : Fin T → Fin M → ℝ) :
    withBP P bp' = { P with BP := bp' } := by rfl
@[simp, grind =] lemma withBP_Pr {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (bp' : Fin T → Fin M → ℝ) : (withBP P bp').Pr = P.Pr := by rfl
@[simp, grind =] lemma withBP_BP {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (bp' : Fin T → Fin M → ℝ) : (withBP P bp').BP = bp' := by rfl
/-- `withBP` preserves `minSellerPrice`. -/
@[simp, grind =] theorem minSellerPrice_withBP {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (bp' : Fin T → Fin M → ℝ) (t : Fin T) :
    minSellerPrice (withBP P bp') t = minSellerPrice P t := by
  simp [minSellerPrice_def, withBP]
/-- `withBP` preserves `costScenario`. -/
@[simp, grind =] theorem costScenario_withBP {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (bp' : Fin T → Fin M → ℝ) (u : DecisionState I J T K S)
    (s : Fin S) : costScenario (withBP P bp') u s = costScenario P u s := by
  simp [costScenario_def, withBP]
/-- `withBP` preserves `emissionScenario`. -/
@[simp, grind =] theorem emissionScenario_withBP {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (bp' : Fin T → Fin M → ℝ) (u : DecisionState I J T K S)
    (s : Fin S) : emissionScenario (withBP P bp') u s = emissionScenario P u s := by
  simp [emissionScenario_def, withBP]
/-- `withBP` preserves `robustCostObj`. -/
@[simp, grind =] theorem robustCostObj_withBP {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (bp' : Fin T → Fin M → ℝ) (lam1 omega : ℝ)
    (u : DecisionState I J T K S) :
    robustCostObj (withBP P bp') lam1 omega u = robustCostObj P lam1 omega u := by
  have hexi : expectedInfeasibility (withBP P bp') u = expectedInfeasibility P u := by
    simp [expectedInfeasibility_def, totalInfeasibility_def, withBP]
  rw [robustCostObj_def, robustCostObj_def, withBP_Pr, funext (costScenario_withBP P bp' u), hexi]
/-- `withBP` preserves `robustEmissionObj`. -/
@[simp, grind =] theorem robustEmissionObj_withBP {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (bp' : Fin T → Fin M → ℝ) (lam2 omega : ℝ)
    (u : DecisionState I J T K S) :
    robustEmissionObj (withBP P bp') lam2 omega u = robustEmissionObj P lam2 omega u := by
  have hexi : expectedInfeasibility (withBP P bp') u = expectedInfeasibility P u := by
    simp [expectedInfeasibility_def, totalInfeasibility_def, withBP]
  rw [robustEmissionObj_def, robustEmissionObj_def, withBP_Pr,
    funext (emissionScenario_withBP P bp' u), hexi]
/-- `withBP` preserves `qualitativeGreenObj`. -/
@[simp, grind =] theorem qualitativeGreenObj_withBP {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (bp' : Fin T → Fin M → ℝ) (u : DecisionState I J T K S) :
    qualitativeGreenObj (withBP P bp') u = qualitativeGreenObj P u := by
  simp [qualitativeGreenObj_def, withBP]

/-- Increasing buyer bids `P.BP t m ≤ bp' t m` cannot decrease `maxBuyerPrice`. -/
theorem maxBuyerPrice_mono_withBP {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {bp' : Fin T → Fin M → ℝ}
    (hBP : ∀ t m, P.BP t m ≤ bp' t m) (t : Fin T) :
    maxBuyerPrice P t ≤ maxBuyerPrice (withBP P bp') t := by
  rw [maxBuyerPrice_le_iff]; intro m
  exact (hBP t m).trans (by simpa only [withBP_BP] using le_maxBuyerPrice (withBP P bp') t m)

/-- Update `tau` to `maxBuyerPrice P` while keeping all other fields unchanged. -/
def withDetectedTau {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : DecisionState I J T K S :=
  withCarbonTrade u u.alpha u.beta (maxBuyerPrice P) u.phi

lemma withDetectedTau_def {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    withDetectedTau P u = withCarbonTrade u u.alpha u.beta (maxBuyerPrice P) u.phi := by rfl

@[simp, grind =] lemma withDetectedTau_x {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).x = u.x := by simp [withDetectedTau_def, withCarbonTrade_def]
@[simp, grind =] lemma withDetectedTau_r {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).r = u.r := by simp [withDetectedTau_def, withCarbonTrade_def]
@[simp, grind =] lemma withDetectedTau_b {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).b = u.b := by simp [withDetectedTau_def, withCarbonTrade_def]
@[simp, grind =] lemma withDetectedTau_alpha {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).alpha = u.alpha := by simp [withDetectedTau_def]
@[simp, grind =] lemma withDetectedTau_beta {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).beta = u.beta := by simp [withDetectedTau_def]
@[simp, grind =] lemma withDetectedTau_tau {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).tau = maxBuyerPrice P := by simp [withDetectedTau_def]
@[simp, grind =] lemma withDetectedTau_phi {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).phi = u.phi := by simp [withDetectedTau_def]
@[simp, grind =] lemma withDetectedTau_q {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).q = u.q := by simp [withDetectedTau_def, withCarbonTrade_def]
@[simp, grind =] lemma withDetectedTau_W {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).W = u.W := by simp [withDetectedTau_def, withCarbonTrade_def]
@[simp, grind =] lemma withDetectedTau_deltaPos {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).deltaPos = u.deltaPos := by
  simp [withDetectedTau_def, withCarbonTrade_def]
@[simp, grind =] lemma withDetectedTau_deltaNeg {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).deltaNeg = u.deltaNeg := by
  simp [withDetectedTau_def, withCarbonTrade_def]
@[simp, grind =] lemma withDetectedTau_theta1 {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).theta1 = u.theta1 := by simp [withDetectedTau_def]
@[simp, grind =] lemma withDetectedTau_theta2 {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).theta2 = u.theta2 := by simp [withDetectedTau_def]

/-- Anchored lift of `withDetectedTau`. -/
def withDetectedTauAnchored {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (st : AnchoredDecisionState I J T K S) : AnchoredDecisionState I J T K S :=
  withCarbonTradeAnchored st st.base.alpha st.base.beta (maxBuyerPrice P) st.base.phi

lemma withDetectedTauAnchored_def {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (st : AnchoredDecisionState I J T K S) :
    withDetectedTauAnchored P st = { st with base := withDetectedTau P st.base } := by
  simp [withDetectedTauAnchored, withCarbonTradeAnchored_def, withDetectedTau_def]
@[simp, grind =] lemma withDetectedTauAnchored_base {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (st : AnchoredDecisionState I J T K S) :
    (withDetectedTauAnchored P st).base = withDetectedTau P st.base := by
  simp [withDetectedTauAnchored_def]
@[simp, grind =] lemma withDetectedTauAnchored_Wanchor {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (st : AnchoredDecisionState I J T K S) :
    (withDetectedTauAnchored P st).Wanchor = st.Wanchor := by
  simp [withDetectedTauAnchored_def]
/-- `withDetectedTau` preserves `robustEmissionObj`. -/
@[simp, grind =] theorem robustEmissionObj_withDetectedTau {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (lam2 omega : ℝ) (u : DecisionState I J T K S) :
    robustEmissionObj P lam2 omega (withDetectedTau P u) = robustEmissionObj P lam2 omega u := by
  simp [withDetectedTau_def]
/-- `withDetectedTau` preserves `qualitativeGreenObj`. -/
@[simp, grind =] theorem qualitativeGreenObj_withDetectedTau {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    qualitativeGreenObj P (withDetectedTau P u) = qualitativeGreenObj P u := by
  simp [withDetectedTau_def]

/-- Selling-price (`BP`) monotonicity: increasing buyer bids `P.BP ≤ bp'` maps every anchored
feasible state `st` for `P` to `st' := withDetectedTauAnchored (withBP P bp') st` for
`P' := withBP P bp'` with identical emissions and green score, `robustCostObj P' ≤ robustCostObj P`,
and strict cost reduction whenever `0 < st.base.alpha t` and
`maxBuyerPrice P t < maxBuyerPrice P' t` for some `t`. -/
theorem robustCostObj_withBP_le {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} (hPr : Optimization.IsProbWeights P.Pr)
    {bp' : Fin T → Fin M → ℝ} (hBP : ∀ t k, P.BP t k ≤ bp' t k)
    (lam1 lam2 omega : ℝ) {st : AnchoredDecisionState I J T (m + 1) S}
    (hFeas : IsAnchoredSupplyChainFeasible P st) :
    let P' := withBP P bp'
    let st' := withDetectedTauAnchored P' st
    IsAnchoredSupplyChainFeasible P' st' ∧
      robustEmissionObj P' lam2 omega st'.base = robustEmissionObj P lam2 omega st.base ∧
      qualitativeGreenObj P' st'.base = qualitativeGreenObj P st.base ∧
      robustCostObj P' lam1 omega st'.base ≤ robustCostObj P lam1 omega st.base ∧
      ((∃ t, 0 < st.base.alpha t ∧ maxBuyerPrice P t < maxBuyerPrice P' t) →
        robustCostObj P' lam1 omega st'.base < robustCostObj P lam1 omega st.base) := by
  intro P' st'
  have hPr' : Optimization.IsProbWeights P'.Pr := withBP_Pr P bp' ▸ hPr
  have hCs : costScenario P' st.base = costScenario P st.base :=
    funext (costScenario_withBP P bp' st.base)
  have hEm : emissionScenario P' st'.base = emissionScenario P st.base := by
    ext s; simp [st', withDetectedTau_def, emissionScenario_withCarbonTrade, P']
  have hTh2 : st'.base.theta2 = st.base.theta2 := by simp [st']
  have hnn' : IsDecisionNonneg st'.base := by
    rw [isDecisionNonneg_iff]; simp only [st', withDetectedTauAnchored_base, withDetectedTau_x,
      withDetectedTau_r, withDetectedTau_b, withDetectedTau_alpha, withDetectedTau_beta,
      withDetectedTau_deltaPos, withDetectedTau_deltaNeg, withDetectedTau_q]
    exact ⟨hFeas.core.isDecisionNonneg.x_nonneg, hFeas.core.isDecisionNonneg.r_nonneg,
      hFeas.core.isDecisionNonneg.b_nonneg, hFeas.core.isDecisionNonneg.alpha_nonneg,
      hFeas.core.isDecisionNonneg.beta_nonneg, hFeas.core.isDecisionNonneg.deltaPos_nonneg,
      hFeas.core.isDecisionNonneg.deltaNeg_nonneg, hFeas.core.isDecisionNonneg.q_isBinary⟩
  have hFeas' : IsAnchoredSupplyChainFeasible P' st' := by
    rw [isAnchoredSupplyChainFeasible_iff, isCoreConstraintFeasible_iff]
    refine ⟨⟨hnn', ?_, by rw [hEm, hTh2]; exact hFeas.core.yuLiAux_emission, ?_,
        (isPriceDetected_iff _ _).mpr ⟨fun _ ↦ by simp [st'], fun t ↦ by
          simp [st', P', ((isPriceDetected_iff _ _).mp hFeas.core.priceDetected).2 t]⟩,
        (isInventoryBalanced_iff _ _).mpr (by
          simpa [st', P', withBP] using
            (isInventoryBalanced_iff _ _).mp hFeas.core.inventoryBalanced)⟩,
      (isAnchoredTruckFeasible_iff _ _).mpr (by
        simpa [st', P', withBP] using (isAnchoredTruckFeasible_iff _ _).mp hFeas.truck)⟩
    · rw [withDetectedTauAnchored_base, withDetectedTau_def,
        isYuLiAux_cost_withCarbonTrade_iff hPr' st.base, hCs]
      exact hFeas.core.yuLiAux_cost
    · rw [isCapFeasible_iff]; intro t s
      simpa [st', P', withBP, periodEmission_def] using
        (isCapFeasible_iff _ _).mp hFeas.core.capFeasible t s
  have hCostEq : robustCostObj P' lam1 omega st'.base =
      robustCostObj P lam1 omega st.base -
        ∑ t, st.base.alpha t * (maxBuyerPrice P' t - maxBuyerPrice P t) := by
    rw [withDetectedTauAnchored_base, robustCostObj_withBP, withDetectedTau_def,
      robustCostObj_withCarbonTrade hPr]
    have hTau := ((isPriceDetected_iff _ _).mp hFeas.core.priceDetected).1
    have hSum : ∑ t, st.base.alpha t * maxBuyerPrice P' t - ∑ t, st.base.alpha t * st.base.tau t =
        ∑ t, st.base.alpha t * (maxBuyerPrice P' t - maxBuyerPrice P t) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by rw [hTau t]; ring
    linarith
  have hTermNN : ∀ t, 0 ≤ st.base.alpha t * (maxBuyerPrice P' t - maxBuyerPrice P t) := fun t ↦
    mul_nonneg (hFeas.core.isDecisionNonneg.alpha_nonneg t)
      (sub_nonneg.mpr (maxBuyerPrice_mono_withBP hBP t))
  have hSumNN := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) ↦ hTermNN t
  refine ⟨hFeas', by simp [st', P'], by simp [st', P'], by linarith, fun ⟨t₀, ha₀, hlt⟩ ↦ ?_⟩
  have hSingle := Finset.single_le_sum (fun t _ ↦ hTermNN t) (Finset.mem_univ t₀)
  have hPos := mul_pos ha₀ (sub_pos.mpr hlt); linarith

/-- Selling-price (`BP`) monotonicity over core feasible states (`IsCoreConstraintFeasible`). -/
theorem robustCostObj_withBP_le_core {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    {bp' : Fin T → Fin M → ℝ} (hBP : ∀ t k, P.BP t k ≤ bp' t k)
    (lam1 lam2 omega : ℝ) {u : DecisionState I J T K S}
    (hCore : IsCoreConstraintFeasible P u) :
    let P' := withBP P bp'
    let u' := withDetectedTau P' u
    IsCoreConstraintFeasible P' u' ∧
      robustEmissionObj P' lam2 omega u' = robustEmissionObj P lam2 omega u ∧
      qualitativeGreenObj P' u' = qualitativeGreenObj P u ∧
      robustCostObj P' lam1 omega u' ≤ robustCostObj P lam1 omega u ∧
      ((∃ t, 0 < u.alpha t ∧ maxBuyerPrice P t < maxBuyerPrice P' t) →
        robustCostObj P' lam1 omega u' < robustCostObj P lam1 omega u) := by
  intro P' u'
  have hPr' : Optimization.IsProbWeights P'.Pr := withBP_Pr P bp' ▸ hPr
  have hCs : costScenario P' u = costScenario P u := funext (costScenario_withBP P bp' u)
  have hEm : emissionScenario P' u' = emissionScenario P u := by
    ext s; simp [u', withDetectedTau_def, emissionScenario_withCarbonTrade, P']
  have hTh2 : u'.theta2 = u.theta2 := by simp [u']
  have hnn' : IsDecisionNonneg u' := by
    rw [isDecisionNonneg_iff]; simp only [u', withDetectedTau_x, withDetectedTau_r,
      withDetectedTau_b, withDetectedTau_alpha, withDetectedTau_beta, withDetectedTau_deltaPos,
      withDetectedTau_deltaNeg, withDetectedTau_q]
    exact ⟨hCore.isDecisionNonneg.x_nonneg, hCore.isDecisionNonneg.r_nonneg,
      hCore.isDecisionNonneg.b_nonneg, hCore.isDecisionNonneg.alpha_nonneg,
      hCore.isDecisionNonneg.beta_nonneg, hCore.isDecisionNonneg.deltaPos_nonneg,
      hCore.isDecisionNonneg.deltaNeg_nonneg, hCore.isDecisionNonneg.q_isBinary⟩
  have hCore' : IsCoreConstraintFeasible P' u' := by
    rw [isCoreConstraintFeasible_iff]
    refine ⟨hnn', ?_, by rw [hEm, hTh2]; exact hCore.yuLiAux_emission, ?_,
      (isPriceDetected_iff _ _).mpr ⟨fun _ ↦ by simp [u'], fun t ↦ by
        simp [u', P', ((isPriceDetected_iff _ _).mp hCore.priceDetected).2 t]⟩,
      (isInventoryBalanced_iff _ _).mpr (by
        simpa [u', P', withBP] using (isInventoryBalanced_iff _ _).mp hCore.inventoryBalanced)⟩
    · dsimp only [u']; rw [withDetectedTau_def, isYuLiAux_cost_withCarbonTrade_iff hPr' u, hCs]
      exact hCore.yuLiAux_cost
    · rw [isCapFeasible_iff]; intro t s
      simpa [u', P', withBP, periodEmission_def] using
        (isCapFeasible_iff _ _).mp hCore.capFeasible t s
  have hCostEq : robustCostObj P' lam1 omega u' =
      robustCostObj P lam1 omega u -
        ∑ t, u.alpha t * (maxBuyerPrice P' t - maxBuyerPrice P t) := by
    dsimp only [u']
    rw [robustCostObj_withBP, withDetectedTau_def, robustCostObj_withCarbonTrade hPr]
    have hTau := ((isPriceDetected_iff _ _).mp hCore.priceDetected).1
    have hSum : ∑ t, u.alpha t * maxBuyerPrice P' t - ∑ t, u.alpha t * u.tau t =
        ∑ t, u.alpha t * (maxBuyerPrice P' t - maxBuyerPrice P t) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by rw [hTau t]; ring
    linarith
  have hTermNN : ∀ t, 0 ≤ u.alpha t * (maxBuyerPrice P' t - maxBuyerPrice P t) := fun t ↦
    mul_nonneg (hCore.isDecisionNonneg.alpha_nonneg t)
      (sub_nonneg.mpr (maxBuyerPrice_mono_withBP hBP t))
  have hSumNN := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) ↦ hTermNN t
  refine ⟨hCore', by simp [u', P'], by simp [u', P'], by linarith, fun ⟨t₀, ha₀, hlt⟩ ↦ ?_⟩
  have hSingle := Finset.single_le_sum (fun t _ ↦ hTermNN t) (Finset.mem_univ t₀)
  have hPos := mul_pos ha₀ (sub_pos.mpr hlt); linarith

/-- Selling-price (`BP`) monotonicity over literal supply-chain feasible states
(`IsLiteralSupplyChainFeasible`). -/
theorem robustCostObj_withBP_le_literal {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} (hPr : Optimization.IsProbWeights P.Pr)
    {bp' : Fin T → Fin M → ℝ} (hBP : ∀ t k, P.BP t k ≤ bp' t k)
    (lam1 lam2 omega : ℝ) {u : DecisionState I J T (m + 2) S}
    (hFeas : IsLiteralSupplyChainFeasible P u) :
    let P' := withBP P bp'
    let u' := withDetectedTau P' u
    IsLiteralSupplyChainFeasible P' u' ∧
      robustEmissionObj P' lam2 omega u' = robustEmissionObj P lam2 omega u ∧
      qualitativeGreenObj P' u' = qualitativeGreenObj P u ∧
      robustCostObj P' lam1 omega u' ≤ robustCostObj P lam1 omega u ∧
      ((∃ t, 0 < u.alpha t ∧ maxBuyerPrice P t < maxBuyerPrice P' t) →
        robustCostObj P' lam1 omega u' < robustCostObj P lam1 omega u) := by
  obtain ⟨hCore', hEm, hGr, hLe, hLt⟩ :=
    robustCostObj_withBP_le_core hPr hBP lam1 lam2 omega hFeas.core
  exact ⟨(isLiteralSupplyChainFeasible_iff _ _).mpr ⟨hCore', (isLiteralTruckFeasible_iff _ _).mpr
    (by simpa [withBP] using (isLiteralTruckFeasible_iff _ _).mp hFeas.truck)⟩,
    hEm, hGr, hLe, hLt⟩

end MarketPrices

/-! ### 2. Cap-and-trade versus government penalty system (Section 4.5) -/

section PenaltyComparison

/-- Core feasibility restricted to the government carbon-penalty regime (`alpha = 0`). -/
def IsPenaltyCoreFeasible {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : Prop := IsCoreConstraintFeasible P u ∧ ∀ t, u.alpha t = 0
lemma isPenaltyCoreFeasible_def {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    IsPenaltyCoreFeasible P u = (IsCoreConstraintFeasible P u ∧ ∀ t, u.alpha t = 0) := by rfl
@[grind =] lemma isPenaltyCoreFeasible_iff {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    IsPenaltyCoreFeasible P u ↔ IsCoreConstraintFeasible P u ∧ ∀ t, u.alpha t = 0 := Iff.rfl
/-- Core constraint feasibility extracted from `IsPenaltyCoreFeasible`. -/
theorem IsPenaltyCoreFeasible.core {I J T K S M : ℕ} [NeZero M] {P : SupplyChainParams I J T K S M}
    {u : DecisionState I J T K S} (h : IsPenaltyCoreFeasible P u) :
    IsCoreConstraintFeasible P u := h.1
/-- Zero-sales condition `u.alpha t = 0` extracted from `IsPenaltyCoreFeasible`. -/
theorem IsPenaltyCoreFeasible.alpha_eq_zero {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {u : DecisionState I J T K S}
    (h : IsPenaltyCoreFeasible P u) (t : Fin T) : u.alpha t = 0 := h.2 t

/-- Anchored supply-chain feasibility restricted to the government penalty regime (`alpha = 0`). -/
def IsPenaltyAnchoredFeasible {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 1) S M) (st : AnchoredDecisionState I J T (m + 1) S) :
    Prop := IsAnchoredSupplyChainFeasible P st ∧ ∀ t, st.base.alpha t = 0
lemma isPenaltyAnchoredFeasible_def {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 1) S M) (st : AnchoredDecisionState I J T (m + 1) S) :
    IsPenaltyAnchoredFeasible P st =
      (IsAnchoredSupplyChainFeasible P st ∧ ∀ t, st.base.alpha t = 0) := by rfl
@[grind =] lemma isPenaltyAnchoredFeasible_iff {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 1) S M) (st : AnchoredDecisionState I J T (m + 1) S) :
    IsPenaltyAnchoredFeasible P st ↔
      IsAnchoredSupplyChainFeasible P st ∧ ∀ t, st.base.alpha t = 0 := Iff.rfl
/-- Anchored feasibility extracted from `IsPenaltyAnchoredFeasible`. -/
theorem IsPenaltyAnchoredFeasible.anchored {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} {st : AnchoredDecisionState I J T (m + 1) S}
    (h : IsPenaltyAnchoredFeasible P st) : IsAnchoredSupplyChainFeasible P st := h.1
/-- Zero-sales condition `st.base.alpha t = 0` extracted from `IsPenaltyAnchoredFeasible`. -/
theorem IsPenaltyAnchoredFeasible.alpha_eq_zero {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} {st : AnchoredDecisionState I J T (m + 1) S}
    (h : IsPenaltyAnchoredFeasible P st) (t : Fin T) : st.base.alpha t = 0 := h.2 t

/-- Literal supply-chain feasibility restricted to the penalty regime (`alpha = 0`). -/
def IsPenaltyLiteralFeasible {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 2) S M) (u : DecisionState I J T (m + 2) S) : Prop :=
  IsLiteralSupplyChainFeasible P u ∧ ∀ t, u.alpha t = 0
lemma isPenaltyLiteralFeasible_def {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 2) S M) (u : DecisionState I J T (m + 2) S) :
    IsPenaltyLiteralFeasible P u = (IsLiteralSupplyChainFeasible P u ∧ ∀ t, u.alpha t = 0) := by rfl
@[grind =] lemma isPenaltyLiteralFeasible_iff {I J T m S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T (m + 2) S M) (u : DecisionState I J T (m + 2) S) :
    IsPenaltyLiteralFeasible P u ↔ IsLiteralSupplyChainFeasible P u ∧ ∀ t, u.alpha t = 0 :=
  Iff.rfl
/-- Literal supply-chain feasibility extracted from `IsPenaltyLiteralFeasible`. -/
theorem IsPenaltyLiteralFeasible.literal {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} {u : DecisionState I J T (m + 2) S}
    (h : IsPenaltyLiteralFeasible P u) : IsLiteralSupplyChainFeasible P u := h.1
/-- Zero-sales condition `u.alpha t = 0` extracted from `IsPenaltyLiteralFeasible`. -/
theorem IsPenaltyLiteralFeasible.alpha_eq_zero {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} {u : DecisionState I J T (m + 2) S}
    (h : IsPenaltyLiteralFeasible P u) (t : Fin T) : u.alpha t = 0 := h.2 t

/-- Cap-and-trade optimal `robustCostObj` dominates every penalty-feasible state. -/
theorem robustCostObj_opt_le_penalty {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} {lam1 omega : ℝ}
    {stStar stPen : AnchoredDecisionState I J T (m + 1) S}
    (hMin : IsMinOn (fun st ↦ robustCostObj P lam1 omega st.base)
      {st | IsAnchoredSupplyChainFeasible P st} stStar)
    (hPen : IsPenaltyAnchoredFeasible P stPen) :
    robustCostObj P lam1 omega stStar.base ≤ robustCostObj P lam1 omega stPen.base :=
  isMinOn_iff.mp hMin stPen hPen.anchored

/-- Cap-and-trade optimal `robustCostObj` dominates every core penalty-feasible state. -/
theorem robustCostObj_opt_le_penalty_core {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {lam1 omega : ℝ}
    {uStar uPen : DecisionState I J T K S}
    (hMin : IsMinOn (robustCostObj P lam1 omega) {u | IsCoreConstraintFeasible P u} uStar)
    (hPen : IsPenaltyCoreFeasible P uPen) :
    robustCostObj P lam1 omega uStar ≤ robustCostObj P lam1 omega uPen :=
  isMinOn_iff.mp hMin uPen hPen.core

/-- Cap-and-trade optimal `robustCostObj` dominates every literal penalty-feasible state. -/
theorem robustCostObj_opt_le_penalty_literal {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} {lam1 omega : ℝ}
    {uStar uPen : DecisionState I J T (m + 2) S}
    (hMin : IsMinOn (robustCostObj P lam1 omega) {u | IsLiteralSupplyChainFeasible P u} uStar)
    (hPen : IsPenaltyLiteralFeasible P uPen) :
    robustCostObj P lam1 omega uStar ≤ robustCostObj P lam1 omega uPen :=
  isMinOn_iff.mp hMin uPen hPen.literal

/-- Cap-and-trade optimal `evalLiteralTotalObj` dominates every penalty-feasible state
(with fixed Step-1 ideals `(z1, z2, z3)`). -/
theorem evalLiteralTotalObj_opt_le_penalty {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} {lam1 lam2 omega z1 z2 z3 : ℝ}
    {stStar stPen : AnchoredDecisionState I J T (m + 1) S}
    (hMin : IsMinOn (fun st ↦ evalLiteralTotalObj P lam1 lam2 omega z1 z2 z3 st.base)
      {st | IsAnchoredSupplyChainFeasible P st} stStar)
    (hPen : IsPenaltyAnchoredFeasible P stPen) :
    evalLiteralTotalObj P lam1 lam2 omega z1 z2 z3 stStar.base ≤
      evalLiteralTotalObj P lam1 lam2 omega z1 z2 z3 stPen.base :=
  isMinOn_iff.mp hMin stPen hPen.anchored

/-- Cap-and-trade optimal `evalLiteralTotalObj` dominates every core penalty-feasible state. -/
theorem evalLiteralTotalObj_opt_le_penalty_core {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {lam1 lam2 omega z1 z2 z3 : ℝ}
    {uStar uPen : DecisionState I J T K S}
    (hMin : IsMinOn (evalLiteralTotalObj P lam1 lam2 omega z1 z2 z3)
      {u | IsCoreConstraintFeasible P u} uStar)
    (hPen : IsPenaltyCoreFeasible P uPen) :
    evalLiteralTotalObj P lam1 lam2 omega z1 z2 z3 uStar ≤
      evalLiteralTotalObj P lam1 lam2 omega z1 z2 z3 uPen :=
  isMinOn_iff.mp hMin uPen hPen.core

/-- Cap-and-trade optimal `evalLiteralTotalObj` dominates every literal penalty-feasible state. -/
theorem evalLiteralTotalObj_opt_le_penalty_literal {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} {lam1 lam2 omega z1 z2 z3 : ℝ}
    {uStar uPen : DecisionState I J T (m + 2) S}
    (hMin : IsMinOn (evalLiteralTotalObj P lam1 lam2 omega z1 z2 z3)
      {u | IsLiteralSupplyChainFeasible P u} uStar)
    (hPen : IsPenaltyLiteralFeasible P uPen) :
    evalLiteralTotalObj P lam1 lam2 omega z1 z2 z3 uStar ≤
      evalLiteralTotalObj P lam1 lam2 omega z1 z2 z3 uPen :=
  isMinOn_iff.mp hMin uPen hPen.literal

/-- Sign-safe Step-2 normalized objective `evalAbsNormTotalObj` dominates every penalty-feasible
state (with fixed Step-1 ideals `(z1, z2, z3)`). -/
theorem evalAbsNormTotalObj_opt_le_penalty {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} {lam1 lam2 omega z1 z2 z3 : ℝ}
    {stStar stPen : AnchoredDecisionState I J T (m + 1) S}
    (hMin : IsMinOn (fun st ↦ evalAbsNormTotalObj P lam1 lam2 omega z1 z2 z3 st.base)
      {st | IsAnchoredSupplyChainFeasible P st} stStar)
    (hPen : IsPenaltyAnchoredFeasible P stPen) :
    evalAbsNormTotalObj P lam1 lam2 omega z1 z2 z3 stStar.base ≤
      evalAbsNormTotalObj P lam1 lam2 omega z1 z2 z3 stPen.base :=
  isMinOn_iff.mp hMin stPen hPen.anchored

/-- Sign-safe `evalAbsNormTotalObj` dominates every core penalty-feasible state. -/
theorem evalAbsNormTotalObj_opt_le_penalty_core {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} {lam1 lam2 omega z1 z2 z3 : ℝ}
    {uStar uPen : DecisionState I J T K S}
    (hMin : IsMinOn (evalAbsNormTotalObj P lam1 lam2 omega z1 z2 z3)
      {u | IsCoreConstraintFeasible P u} uStar)
    (hPen : IsPenaltyCoreFeasible P uPen) :
    evalAbsNormTotalObj P lam1 lam2 omega z1 z2 z3 uStar ≤
      evalAbsNormTotalObj P lam1 lam2 omega z1 z2 z3 uPen :=
  isMinOn_iff.mp hMin uPen hPen.core

/-- Sign-safe `evalAbsNormTotalObj` dominates every literal penalty-feasible state. -/
theorem evalAbsNormTotalObj_opt_le_penalty_literal {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} {lam1 lam2 omega z1 z2 z3 : ℝ}
    {uStar uPen : DecisionState I J T (m + 2) S}
    (hMin : IsMinOn (evalAbsNormTotalObj P lam1 lam2 omega z1 z2 z3)
      {u | IsLiteralSupplyChainFeasible P u} uStar)
    (hPen : IsPenaltyLiteralFeasible P uPen) :
    evalAbsNormTotalObj P lam1 lam2 omega z1 z2 z3 uStar ≤
      evalAbsNormTotalObj P lam1 lam2 omega z1 z2 z3 uPen :=
  isMinOn_iff.mp hMin uPen hPen.literal

/-- Strict surplus advantage: whenever a penalty-feasible state `st` has strict emission slack
`maxPeriodEmission P st.base t₀ < P.CAP t₀` and positive buyer price `0 < maxBuyerPrice P t₀`,
selling the unused allowance gives strictly lower `robustCostObj` with identical emissions and green
score. -/
theorem exists_strict_surplus_advantage {I J T m S M : ℕ} [NeZero S] [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} (hPr : Optimization.IsProbWeights P.Pr)
    (lam1 lam2 omega : ℝ) {st : AnchoredDecisionState I J T (m + 1) S}
    (hPen : IsPenaltyAnchoredFeasible P st) {t₀ : Fin T}
    (hSur : maxPeriodEmission P st.base t₀ < P.CAP t₀) (hBid : 0 < maxBuyerPrice P t₀) :
    ∃ st', IsAnchoredSupplyChainFeasible P st' ∧
      robustEmissionObj P lam2 omega st'.base = robustEmissionObj P lam2 omega st.base ∧
      qualitativeGreenObj P st'.base = qualitativeGreenObj P st.base ∧
      robustCostObj P lam1 omega st'.base < robustCostObj P lam1 omega st.base := by
  let a' : Fin T → ℝ := fun t ↦ if t = t₀ then P.CAP t₀ - maxPeriodEmission P st.base t₀ else 0
  let st' := withCarbonTradeAnchored st a' st.base.beta st.base.tau st.base.phi
  have ha' : ∀ t, 0 ≤ a' t := fun t ↦ by dsimp [a']; split_ifs <;> linarith
  have hCap' :
      IsCapFeasible P (withCarbonTrade st.base a' st.base.beta st.base.tau st.base.phi) := by
    rw [isCapFeasible_iff_maxPeriodEmission]; intro t
    have hpe : maxPeriodEmission P
        (withCarbonTrade st.base a' st.base.beta st.base.tau st.base.phi) t =
        maxPeriodEmission P st.base t := by
      simp [maxPeriodEmission_def, periodEmission_withCarbonTrade]
    rw [hpe, withCarbonTrade_alpha, withCarbonTrade_beta]
    dsimp [a']; split_ifs with ht
    · subst ht; linarith [hPen.anchored.core.isDecisionNonneg.beta_nonneg t]
    · have hOld := (isCapFeasible_iff_maxPeriodEmission P st.base).mp
        hPen.anchored.core.capFeasible t
      rw [hPen.alpha_eq_zero t] at hOld; exact hOld
  have hFeas' := isAnchoredSupplyChainFeasible_withCarbonTradeAnchored hPr hPen.anchored ha'
    hPen.anchored.core.isDecisionNonneg.beta_nonneg hCap'
    ((isPriceDetected_iff _ _).mpr (by simpa [withCarbonTrade_tau, withCarbonTrade_phi] using
      (isPriceDetected_iff P st.base).mp hPen.anchored.core.priceDetected))
  have hCost : robustCostObj P lam1 omega st'.base = robustCostObj P lam1 omega st.base -
      (P.CAP t₀ - maxPeriodEmission P st.base t₀) * maxBuyerPrice P t₀ := by
    rw [withCarbonTradeAnchored_base, robustCostObj_withCarbonTrade hPr]
    have hA0 : ∑ t, st.base.alpha t * st.base.tau t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by rw [hPen.alpha_eq_zero t, zero_mul]
    have hA' : ∑ t, a' t * st.base.tau t =
        (P.CAP t₀ - maxPeriodEmission P st.base t₀) * maxBuyerPrice P t₀ := by
      have hT : ∀ t, a' t * st.base.tau t =
          if t = t₀ then (P.CAP t₀ - maxPeriodEmission P st.base t₀) * maxBuyerPrice P t₀
          else 0 := fun t ↦ by
        dsimp [a']; split_ifs with ht
        · subst ht; rw [((isPriceDetected_iff _ _).mp hPen.anchored.core.priceDetected).1 t]
        · rw [zero_mul]
      simp only [hT, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hPos := mul_pos (sub_pos.mpr hSur) hBid
  exact ⟨st', hFeas', by simp [st'], by simp [st'], by linarith⟩

/-- Strict surplus advantage over core penalty-feasible states (`IsPenaltyCoreFeasible`). -/
theorem exists_strict_surplus_advantage_core {I J T K S M : ℕ} [NeZero S] [NeZero M]
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    (lam1 lam2 omega : ℝ) {u : DecisionState I J T K S}
    (hPen : IsPenaltyCoreFeasible P u) {t₀ : Fin T}
    (hSur : maxPeriodEmission P u t₀ < P.CAP t₀) (hBid : 0 < maxBuyerPrice P t₀) :
    ∃ u', IsCoreConstraintFeasible P u' ∧
      robustEmissionObj P lam2 omega u' = robustEmissionObj P lam2 omega u ∧
      qualitativeGreenObj P u' = qualitativeGreenObj P u ∧
      robustCostObj P lam1 omega u' < robustCostObj P lam1 omega u := by
  let a' : Fin T → ℝ := fun t ↦ if t = t₀ then P.CAP t₀ - maxPeriodEmission P u t₀ else 0
  let u' := withCarbonTrade u a' u.beta u.tau u.phi
  have ha' : ∀ t, 0 ≤ a' t := fun t ↦ by dsimp [a']; split_ifs <;> linarith
  have hCap' : IsCapFeasible P (withCarbonTrade u a' u.beta u.tau u.phi) := by
    rw [isCapFeasible_iff_maxPeriodEmission]; intro t
    have hpe : maxPeriodEmission P (withCarbonTrade u a' u.beta u.tau u.phi) t =
        maxPeriodEmission P u t := by
      simp [maxPeriodEmission_def, periodEmission_withCarbonTrade]
    rw [hpe, withCarbonTrade_alpha, withCarbonTrade_beta]
    dsimp [a']; split_ifs with ht
    · subst ht; linarith [hPen.core.isDecisionNonneg.beta_nonneg t]
    · have hOld := (isCapFeasible_iff_maxPeriodEmission P u).mp hPen.core.capFeasible t
      rw [hPen.alpha_eq_zero t] at hOld; exact hOld
  have hPrice' : IsPriceDetected P (withCarbonTrade u a' u.beta u.tau u.phi) := by
    rw [isPriceDetected_iff, withCarbonTrade_tau, withCarbonTrade_phi]
    exact (isPriceDetected_iff P u).mp hPen.core.priceDetected
  have hFeas' : IsCoreConstraintFeasible P u' :=
    isCoreConstraintFeasible_withCarbonTrade hPr hPen.core ha'
      hPen.core.isDecisionNonneg.beta_nonneg hCap' hPrice'
  have hCost : robustCostObj P lam1 omega u' = robustCostObj P lam1 omega u -
      (P.CAP t₀ - maxPeriodEmission P u t₀) * maxBuyerPrice P t₀ := by
    rw [robustCostObj_withCarbonTrade hPr]
    have hA0 : ∑ t, u.alpha t * u.tau t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by rw [hPen.alpha_eq_zero t, zero_mul]
    have hA' : ∑ t, a' t * u.tau t =
        (P.CAP t₀ - maxPeriodEmission P u t₀) * maxBuyerPrice P t₀ := by
      have hT : ∀ t, a' t * u.tau t =
          if t = t₀ then (P.CAP t₀ - maxPeriodEmission P u t₀) * maxBuyerPrice P t₀ else 0 :=
        fun t ↦ by
          dsimp [a']; split_ifs with ht
          · subst ht; rw [((isPriceDetected_iff _ _).mp hPen.core.priceDetected).1 t]
          · rw [zero_mul]
      simp only [hT, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hPos := mul_pos (sub_pos.mpr hSur) hBid
  exact ⟨u', hFeas', by simp [u'], by simp [u'], by linarith⟩

/-- Strict surplus advantage over literal penalty-feasible states (`IsPenaltyLiteralFeasible`). -/
theorem exists_strict_surplus_advantage_literal {I J T m S M : ℕ} [NeZero S] [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} (hPr : Optimization.IsProbWeights P.Pr)
    (lam1 lam2 omega : ℝ) {u : DecisionState I J T (m + 2) S}
    (hPen : IsPenaltyLiteralFeasible P u) {t₀ : Fin T}
    (hSur : maxPeriodEmission P u t₀ < P.CAP t₀) (hBid : 0 < maxBuyerPrice P t₀) :
    ∃ u', IsLiteralSupplyChainFeasible P u' ∧
      robustEmissionObj P lam2 omega u' = robustEmissionObj P lam2 omega u ∧
      qualitativeGreenObj P u' = qualitativeGreenObj P u ∧
      robustCostObj P lam1 omega u' < robustCostObj P lam1 omega u := by
  let a' : Fin T → ℝ := fun t ↦ if t = t₀ then P.CAP t₀ - maxPeriodEmission P u t₀ else 0
  let u' := withCarbonTrade u a' u.beta u.tau u.phi
  have ha' : ∀ t, 0 ≤ a' t := fun t ↦ by dsimp [a']; split_ifs <;> linarith
  have hCap' : IsCapFeasible P (withCarbonTrade u a' u.beta u.tau u.phi) := by
    rw [isCapFeasible_iff_maxPeriodEmission]; intro t
    have hpe : maxPeriodEmission P (withCarbonTrade u a' u.beta u.tau u.phi) t =
        maxPeriodEmission P u t := by
      simp [maxPeriodEmission_def, periodEmission_withCarbonTrade]
    rw [hpe, withCarbonTrade_alpha, withCarbonTrade_beta]
    dsimp [a']; split_ifs with ht
    · subst ht; linarith [hPen.literal.core.isDecisionNonneg.beta_nonneg t]
    · have hOld := (isCapFeasible_iff_maxPeriodEmission P u).mp hPen.literal.core.capFeasible t
      rw [hPen.alpha_eq_zero t] at hOld; exact hOld
  have hPrice' : IsPriceDetected P (withCarbonTrade u a' u.beta u.tau u.phi) := by
    rw [isPriceDetected_iff, withCarbonTrade_tau, withCarbonTrade_phi]
    exact (isPriceDetected_iff P u).mp hPen.literal.core.priceDetected
  have hFeas' : IsLiteralSupplyChainFeasible P u' :=
    isLiteralSupplyChainFeasible_withCarbonTrade hPr hPen.literal ha'
      hPen.literal.core.isDecisionNonneg.beta_nonneg hCap' hPrice'
  have hCost : robustCostObj P lam1 omega u' = robustCostObj P lam1 omega u -
      (P.CAP t₀ - maxPeriodEmission P u t₀) * maxBuyerPrice P t₀ := by
    rw [robustCostObj_withCarbonTrade hPr]
    have hA0 : ∑ t, u.alpha t * u.tau t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by rw [hPen.alpha_eq_zero t, zero_mul]
    have hA' : ∑ t, a' t * u.tau t =
        (P.CAP t₀ - maxPeriodEmission P u t₀) * maxBuyerPrice P t₀ := by
      have hT : ∀ t, a' t * u.tau t =
          if t = t₀ then (P.CAP t₀ - maxPeriodEmission P u t₀) * maxBuyerPrice P t₀ else 0 :=
        fun t ↦ by
          dsimp [a']; split_ifs with ht
          · subst ht; rw [((isPriceDetected_iff _ _).mp hPen.literal.core.priceDetected).1 t]
          · rw [zero_mul]
      simp only [hT, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hPos := mul_pos (sub_pos.mpr hSur) hBid
  exact ⟨u', hFeas', by simp [u'], by simp [u'], by linarith⟩


private lemma table23_x_three (i : Fin 4) (j : Fin 5) :
    table23FullAnchoredState.base.x i j 3 =
      if i = 1 ∧ j = 0 then 3121 else if i = 3 ∧ j = 0 then 2690 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [table23FullAnchoredState_base_x, table3Orders_def]

private lemma table23_q_one (j : Fin 5) (t : Fin 4) (k : Fin 3) :
    table23FullAnchoredState.base.q j t k 1 = 0 := by
  rw [table23FullAnchoredState_base_q, table3Slot_snd_one]

private lemma table23_periodEmission_three (s : Fin 3) :
    periodEmission table2Params table23FullAnchoredState.base 3 s =
      52299 / 1000 +
        (![(1 : ℝ) / 20, 7 / 100, 9 / 100] s * ![(7 : ℝ) / 10, 3 / 4, 4 / 5] s +
          ![(1 : ℝ) / 25, 1 / 20, 3 / 50] s * ![(7 : ℝ) / 10, 4 / 5, 17 / 20] s) *
          (52299 / 1000) := by
  rw [periodEmission_def]
  simp only [table23_q_one, mul_zero, Finset.sum_const_zero, zero_add, table2Params_CEP,
    table2Params_CER, table2Params_e, table2Params_u, table2Params_p, table2Params_v,
    table23_x_three, Fin.sum_univ_four, Fin.sum_univ_five]
  norm_num; ring

/-- The benchmark state `table23FullAnchoredState` satisfies `IsPenaltyAnchoredFeasible`. -/
theorem isPenaltyAnchoredFeasible_table23FullAnchoredState :
    IsPenaltyAnchoredFeasible table2Params table23FullAnchoredState :=
  ⟨table23_full_model_nonvacuous.2.2.2.2, fun _ ↦ by simp⟩

/-- Period `3` of `table23FullAnchoredState` exhibits strict emission slack below `CAP = 185`. -/
theorem maxPeriodEmission_table23FullAnchoredState_three_lt :
    maxPeriodEmission table2Params table23FullAnchoredState.base 3 < table2Params.CAP 3 := by
  rw [maxPeriodEmission_def, Finset.sup'_lt_iff]; intro s _
  rw [table23_periodEmission_three, table2Params_CAP]; fin_cases s <;> norm_num

/-- Concrete strict cap-and-trade advantage over the penalty regime on the `4 × 5 × 4 × 3 × 3 × 3`
numerical benchmark (`table2Params`, `table23FullAnchoredState`). -/
theorem table23_capAndTrade_strict_advantage (lam1 lam2 omega : ℝ) :
    ∃ st', IsAnchoredSupplyChainFeasible table2Params st' ∧
      robustEmissionObj table2Params lam2 omega st'.base =
        robustEmissionObj table2Params lam2 omega table23FullAnchoredState.base ∧
      qualitativeGreenObj table2Params st'.base =
        qualitativeGreenObj table2Params table23FullAnchoredState.base ∧
      robustCostObj table2Params lam1 omega st'.base <
        robustCostObj table2Params lam1 omega table23FullAnchoredState.base :=
  exists_strict_surplus_advantage isProbWeights_table2Params_Pr lam1 lam2 omega
    isPenaltyAnchoredFeasible_table23FullAnchoredState
    maxPeriodEmission_table23FullAnchoredState_three_lt
    (lt_of_lt_of_le (by rw [table2Params_BP]; norm_num) (le_maxBuyerPrice table2Params 3 0))

/-- Tight-cap vanishing gap: under `BP < SP` and probability weights, any `robustCostObj`-minimizer
whose worst-case emissions reach or exceed `CAP` in every period has `alpha = 0` and hence is
optimal in the government penalty regime as well. -/
theorem penaltyFeasible_of_isMinOn_tightCap {I J T m S M : ℕ} [NeZero S] [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} (hPr : Optimization.IsProbWeights P.Pr)
    (hNoArb : ∀ t, maxBuyerPrice P t < minSellerPrice P t) {lam1 omega : ℝ}
    {st : AnchoredDecisionState I J T (m + 1) S} (hst : IsAnchoredSupplyChainFeasible P st)
    (hMin : IsMinOn (fun st' ↦ robustCostObj P lam1 omega st'.base)
      {st' | IsAnchoredSupplyChainFeasible P st'} st)
    (hTight : ∀ t, P.CAP t ≤ maxPeriodEmission P st.base t) :
    IsPenaltyAnchoredFeasible P st ∧
      IsMinOn (fun st' ↦ robustCostObj P lam1 omega st'.base)
        {st' | IsPenaltyAnchoredFeasible P st'} st := by
  have hAlpha : ∀ t, st.base.alpha t = 0 := fun t ↦ by
    rcases noArbitrage_alpha_or_beta_eq_zero_of_isMinOn hPr (hNoArb t) hst hMin with ha | hb
    · exact ha
    · obtain ⟨s, hs⟩ := exists_eq_maxPeriodEmission P st.base t
      have hCap := (isCapFeasible_iff _ _).mp hst.core.capFeasible t s; have hge := hTight t
      rw [hs] at hge; rw [hb] at hCap; linarith [hst.core.isDecisionNonneg.alpha_nonneg t]
  exact ⟨⟨hst, hAlpha⟩, isMinOn_iff.mpr fun x hx ↦ isMinOn_iff.mp hMin x hx.anchored⟩

/-- Tight-cap vanishing gap over core feasible states (`IsCoreConstraintFeasible`). -/
theorem penaltyFeasible_of_isMinOn_tightCap_core {I J T K S M : ℕ} [NeZero S] [NeZero M]
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    (hNoArb : ∀ t, maxBuyerPrice P t < minSellerPrice P t) {lam1 omega : ℝ}
    {u : DecisionState I J T K S} (hu : IsCoreConstraintFeasible P u)
    (hMin : IsMinOn (robustCostObj P lam1 omega) {u' | IsCoreConstraintFeasible P u'} u)
    (hTight : ∀ t, P.CAP t ≤ maxPeriodEmission P u t) :
    IsPenaltyCoreFeasible P u ∧
      IsMinOn (robustCostObj P lam1 omega) {u' | IsPenaltyCoreFeasible P u'} u := by
  have hAlpha : ∀ t, u.alpha t = 0 := fun t ↦ by
    rcases noArbitrage_alpha_or_beta_eq_zero_of_isMinOn_core hPr (hNoArb t) hu hMin with ha | hb
    · exact ha
    · obtain ⟨s, hs⟩ := exists_eq_maxPeriodEmission P u t
      have hCap := (isCapFeasible_iff _ _).mp hu.capFeasible t s; have hge := hTight t
      rw [hs] at hge; rw [hb] at hCap; linarith [hu.isDecisionNonneg.alpha_nonneg t]
  exact ⟨⟨hu, hAlpha⟩, isMinOn_iff.mpr fun x hx ↦ isMinOn_iff.mp hMin x hx.core⟩

/-- Tight-cap vanishing gap over literal supply-chain feasible states
(`IsLiteralSupplyChainFeasible`). -/
theorem penaltyFeasible_of_isMinOn_tightCap_literal {I J T m S M : ℕ} [NeZero S] [NeZero M]
    {P : SupplyChainParams I J T (m + 2) S M} (hPr : Optimization.IsProbWeights P.Pr)
    (hNoArb : ∀ t, maxBuyerPrice P t < minSellerPrice P t) {lam1 omega : ℝ}
    {u : DecisionState I J T (m + 2) S} (hu : IsLiteralSupplyChainFeasible P u)
    (hMin : IsMinOn (robustCostObj P lam1 omega) {u' | IsLiteralSupplyChainFeasible P u'} u)
    (hTight : ∀ t, P.CAP t ≤ maxPeriodEmission P u t) :
    IsPenaltyLiteralFeasible P u ∧
      IsMinOn (robustCostObj P lam1 omega) {u' | IsPenaltyLiteralFeasible P u'} u := by
  have hAlpha : ∀ t, u.alpha t = 0 := fun t ↦ by
    rcases noArbitrage_alpha_or_beta_eq_zero_of_isMinOn_literal hPr (hNoArb t) hu hMin with
      ha | hb
    · exact ha
    · obtain ⟨s, hs⟩ := exists_eq_maxPeriodEmission P u t
      have hCap := (isCapFeasible_iff _ _).mp hu.core.capFeasible t s; have hge := hTight t
      rw [hs] at hge; rw [hb] at hCap; linarith [hu.core.isDecisionNonneg.alpha_nonneg t]
  exact ⟨⟨hu, hAlpha⟩, isMinOn_iff.mpr fun x hx ↦ isMinOn_iff.mp hMin x hx.literal⟩

/-- Scenario cost under an explicit government excess-emission penalty rate `pen : Fin T → ℝ`
(no allowance selling; excess emission `beta t` penalized at rate `pen t`). -/
def govtPenaltyCostScenario {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (pen : Fin T → ℝ) (u : DecisionState I J T K S) (s : Fin S) : ℝ :=
  operationalCost P u s + ∑ t, u.beta t * pen t

lemma govtPenaltyCostScenario_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (pen : Fin T → ℝ) (u : DecisionState I J T K S) (s : Fin S) :
    govtPenaltyCostScenario P pen u s = operationalCost P u s + ∑ t, u.beta t * pen t := by rfl

/-- Robust cost objective under an explicit government excess-emission penalty rate `pen`. -/
def govtPenaltyRobustCostObj {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (pen : Fin T → ℝ) (lam1 omega : ℝ) (u : DecisionState I J T K S) : ℝ :=
  linSolRobust P.Pr lam1 (govtPenaltyCostScenario P pen u) u.theta1 +
    omega * expectedInfeasibility P u

lemma govtPenaltyRobustCostObj_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (pen : Fin T → ℝ) (lam1 omega : ℝ) (u : DecisionState I J T K S) :
    govtPenaltyRobustCostObj P pen lam1 omega u =
      linSolRobust P.Pr lam1 (govtPenaltyCostScenario P pen u) u.theta1 +
        omega * expectedInfeasibility P u := by rfl

/-- Core feasibility under the explicit government penalty regime with unit penalty rate `pen`
(no carbon-market trading `alpha = 0` and no market price detection required). -/
def IsGovtPenaltyCoreFeasible {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (pen : Fin T → ℝ) (u : DecisionState I J T K S) : Prop :=
  IsDecisionNonneg u ∧ (∀ t, u.alpha t = 0) ∧
    IsYuLiAux P.Pr (govtPenaltyCostScenario P pen u) u.theta1 ∧
    IsYuLiAux P.Pr (emissionScenario P u) u.theta2 ∧
    IsCapFeasible P u ∧ IsInventoryBalanced P u

lemma isGovtPenaltyCoreFeasible_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (pen : Fin T → ℝ) (u : DecisionState I J T K S) :
    IsGovtPenaltyCoreFeasible P pen u =
      (IsDecisionNonneg u ∧ (∀ t, u.alpha t = 0) ∧
        IsYuLiAux P.Pr (govtPenaltyCostScenario P pen u) u.theta1 ∧
        IsYuLiAux P.Pr (emissionScenario P u) u.theta2 ∧
        IsCapFeasible P u ∧ IsInventoryBalanced P u) := by rfl

/-- Anchored supply-chain feasibility under the explicit government penalty regime with unit
excess-emission penalty rate `pen`. -/
def IsGovtPenaltyAnchoredFeasible {I J T m S M : ℕ}
    (P : SupplyChainParams I J T (m + 1) S M) (pen : Fin T → ℝ)
    (st : AnchoredDecisionState I J T (m + 1) S) : Prop :=
  IsGovtPenaltyCoreFeasible P pen st.base ∧ IsAnchoredTruckFeasible P st

lemma isGovtPenaltyAnchoredFeasible_def {I J T m S M : ℕ}
    (P : SupplyChainParams I J T (m + 1) S M) (pen : Fin T → ℝ)
    (st : AnchoredDecisionState I J T (m + 1) S) :
    IsGovtPenaltyAnchoredFeasible P pen st =
      (IsGovtPenaltyCoreFeasible P pen st.base ∧ IsAnchoredTruckFeasible P st) := by rfl

/-- When `u.alpha = 0`, `u.phi = minSellerPrice P`, and `pen = minSellerPrice P`,
`govtPenaltyCostScenario` coincides identically with `costScenario`. -/
theorem govtPenaltyCostScenario_minSellerPrice_eq_costScenario {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) {u : DecisionState I J T K S}
    (ha : ∀ t, u.alpha t = 0) (hphi : ∀ t, u.phi t = minSellerPrice P t) (s : Fin S) :
    govtPenaltyCostScenario P (minSellerPrice P) u s = costScenario P u s := by
  rw [govtPenaltyCostScenario_def, costScenario_eq_operationalCost_add_trading]
  have hA : ∑ t, u.alpha t * u.tau t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by rw [ha t, zero_mul]
  have hB : ∑ t, u.beta t * u.phi t = ∑ t, u.beta t * minSellerPrice P t :=
    Finset.sum_congr rfl fun t _ ↦ by rw [hphi t]
  linarith

/-- When `u.alpha = 0`, `u.phi = minSellerPrice P`, and `pen = minSellerPrice P`,
`govtPenaltyRobustCostObj` coincides identically with `robustCostObj`. -/
theorem govtPenaltyRobustCostObj_minSellerPrice_eq_robustCostObj {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (lam1 omega : ℝ) {u : DecisionState I J T K S}
    (ha : ∀ t, u.alpha t = 0) (hphi : ∀ t, u.phi t = minSellerPrice P t) :
    govtPenaltyRobustCostObj P (minSellerPrice P) lam1 omega u = robustCostObj P lam1 omega u := by
  rw [govtPenaltyRobustCostObj_def, robustCostObj_eq_linSolRobust]
  have hCost : govtPenaltyCostScenario P (minSellerPrice P) u = costScenario P u :=
    funext fun s ↦ govtPenaltyCostScenario_minSellerPrice_eq_costScenario P ha hphi s
  rw [hCost]

/-- On market-price-detected states, `IsPenaltyAnchoredFeasible P st` coincides with
`IsGovtPenaltyAnchoredFeasible P (minSellerPrice P) st`. -/
theorem isPenaltyAnchoredFeasible_iff_isGovtPenaltyAnchoredFeasible_minSellerPrice
    {I J T m S M : ℕ} [NeZero M] (P : SupplyChainParams I J T (m + 1) S M)
    {st : AnchoredDecisionState I J T (m + 1) S} (hPrice : IsPriceDetected P st.base) :
    IsPenaltyAnchoredFeasible P st ↔
      IsGovtPenaltyAnchoredFeasible P (minSellerPrice P) st := by
  have hP := (isPriceDetected_iff P st.base).mp hPrice
  constructor
  · intro hPen
    have hCost : govtPenaltyCostScenario P (minSellerPrice P) st.base = costScenario P st.base :=
      funext fun s ↦ govtPenaltyCostScenario_minSellerPrice_eq_costScenario P hPen.alpha_eq_zero
        hP.2 s
    exact ⟨⟨hPen.anchored.core.isDecisionNonneg, hPen.alpha_eq_zero,
      hCost ▸ hPen.anchored.core.yuLiAux_cost, hPen.anchored.core.yuLiAux_emission,
      hPen.anchored.core.capFeasible, hPen.anchored.core.inventoryBalanced⟩, hPen.anchored.truck⟩
  · rintro ⟨⟨hnn, ha, hy1, hy2, hcap, hbal⟩, hTruck⟩
    have hCost : costScenario P st.base = govtPenaltyCostScenario P (minSellerPrice P) st.base :=
      funext fun s ↦ (govtPenaltyCostScenario_minSellerPrice_eq_costScenario P ha hP.2 s).symm
    rw [isPenaltyAnchoredFeasible_iff, isAnchoredSupplyChainFeasible_iff,
      isCoreConstraintFeasible_iff]
    exact ⟨⟨⟨hnn, hCost ▸ hy1, hy2, hcap, hPrice, hbal⟩, hTruck⟩, ha⟩

private lemma isYuLiAux_add_const_iff {S : ℕ} {Pr f g θ : Fin S → ℝ} {c : ℝ}
    (hPr : Optimization.IsProbWeights Pr) (h : ∀ s, f s = g s + c) :
    IsYuLiAux Pr f θ ↔ IsYuLiAux Pr g θ := by
  have hDiff : ∀ s, f s - ∑ s', Pr s' * f s' = g s - ∑ s', Pr s' * g s' := fun s ↦ by
    have hMean : (∑ s', Pr s' * f s') = (∑ s', Pr s' * g s') + c := by
      simp only [h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hPr.sum_eq_one, one_mul]
    rw [h s, hMean]; ring
  simp only [isYuLiAux_iff, hDiff]

private lemma linSolRobust_add_const {S : ℕ} {Pr f g θ : Fin S → ℝ} {c : ℝ}
    (hPr : Optimization.IsProbWeights Pr) (h : ∀ s, f s = g s + c) (lam : ℝ) :
    linSolRobust Pr lam f θ = linSolRobust Pr lam g θ + c := by
  have hDiff : ∀ s, f s - ∑ s', Pr s' * f s' = g s - ∑ s', Pr s' * g s' := fun s ↦ by
    have hMean : (∑ s', Pr s' * f s') = (∑ s', Pr s' * g s') + c := by
      simp only [h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hPr.sum_eq_one, one_mul]
    rw [h s, hMean]; ring
  have hMean : (∑ s, Pr s * f s) = (∑ s, Pr s * g s) + c := by
    simp only [h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hPr.sum_eq_one, one_mul]
  rw [linSolRobust_def, linSolRobust_def, linDeviation_def, linDeviation_def]
  simp_rw [hDiff]; rw [hMean]; ring

private lemma govtPenalty_det_witness {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} (hPr : Optimization.IsProbWeights P.Pr)
    {pen : Fin T → ℝ} (lam1 omega : ℝ) {stPen : AnchoredDecisionState I J T (m + 1) S}
    (hPen : IsGovtPenaltyAnchoredFeasible P pen stPen) :
    let stDet := withCarbonTradeAnchored stPen 0 stPen.base.beta (maxBuyerPrice P)
      (minSellerPrice P)
    IsAnchoredSupplyChainFeasible P stDet ∧ (∀ t, stDet.base.alpha t = 0) ∧
      govtPenaltyRobustCostObj P pen lam1 omega stPen.base =
        robustCostObj P lam1 omega stDet.base +
          ∑ t, stPen.base.beta t * (pen t - minSellerPrice P t) := by
  rcases hPen with ⟨⟨hnn, ha, hy1, hy2, hcap, hbal⟩, htruck⟩
  dsimp only
  set stDet := withCarbonTradeAnchored stPen 0 stPen.base.beta (maxBuyerPrice P)
    (minSellerPrice P)
  have hShift : ∀ s, govtPenaltyCostScenario P pen stPen.base s =
      costScenario P stDet.base s + ∑ t, stPen.base.beta t * (pen t - minSellerPrice P t) := by
    intro s
    rw [govtPenaltyCostScenario_def, costScenario_eq_operationalCost_add_trading]
    have hop : operationalCost P stDet.base s = operationalCost P stPen.base s := by
      simp [stDet]
    have haDet : ∑ t, stDet.base.alpha t * stDet.base.tau t = 0 := by simp [stDet]
    have hbDet : ∑ t, stDet.base.beta t * stDet.base.phi t =
        ∑ t, stPen.base.beta t * minSellerPrice P t := by simp [stDet]
    have hDiff : ∑ t, stPen.base.beta t * pen t - ∑ t, stPen.base.beta t * minSellerPrice P t =
        ∑ t, stPen.base.beta t * (pen t - minSellerPrice P t) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    linarith
  have hFeas : IsAnchoredSupplyChainFeasible P stDet := by
    rw [isAnchoredSupplyChainFeasible_iff, isCoreConstraintFeasible_iff]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
        (isAnchoredTruckFeasible_withCarbonTradeAnchored_iff P stPen _ _ _ _).mpr htruck⟩
    · rw [isDecisionNonneg_iff]
      simp only [stDet, withCarbonTradeAnchored_def, withCarbonTrade_def]
      exact ⟨hnn.x_nonneg, hnn.r_nonneg, hnn.b_nonneg, fun _ ↦ le_rfl, hnn.beta_nonneg,
        hnn.deltaPos_nonneg, hnn.deltaNeg_nonneg, hnn.q_isBinary⟩
    · have hTh1 : stDet.base.theta1 = stPen.base.theta1 := by simp [stDet]
      rw [hTh1]; exact (isYuLiAux_add_const_iff hPr hShift).mp hy1
    · have hem : emissionScenario P stDet.base = emissionScenario P stPen.base := by
        ext s; simp [stDet]
      have hth2 : stDet.base.theta2 = stPen.base.theta2 := by simp [stDet]
      rw [hem, hth2]; exact hy2
    · rw [isCapFeasible_iff]; intro t s
      have hpe : periodEmission P stDet.base t s = periodEmission P stPen.base t s := by
        simp [stDet]
      have hOld := (isCapFeasible_iff _ _).mp hcap t s
      rw [ha t, sub_zero] at hOld
      simpa [stDet, hpe] using hOld
    · rw [isPriceDetected_iff]; exact ⟨fun _ ↦ by simp [stDet], fun _ ↦ by simp [stDet]⟩
    · dsimp only [stDet]
      rw [withCarbonTradeAnchored_base]
      exact (isInventoryBalanced_withCarbonTrade_iff P stPen.base _ _ _ _).mpr hbal
  refine ⟨hFeas, fun _ ↦ by simp [stDet], ?_⟩
  rw [govtPenaltyRobustCostObj_def, robustCostObj_eq_linSolRobust]
  have hTh1 : stDet.base.theta1 = stPen.base.theta1 := by simp [stDet]
  have hInf : expectedInfeasibility P stDet.base = expectedInfeasibility P stPen.base := by
    simp [stDet]
  rw [hTh1, hInf, linSolRobust_add_const hPr hShift lam1]; ring

/-- General government-penalty dominance: for ANY government excess-emission penalty rate `pen`
satisfying `minSellerPrice P t ≤ pen t` in every period, every cap-and-trade `robustCostObj`-
minimizer achieves cost at most `govtPenaltyRobustCostObj P pen lam1 omega stPen.base` for any
`IsGovtPenaltyAnchoredFeasible P pen stPen`. -/
theorem robustCostObj_opt_le_govtPenalty {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} (hPr : Optimization.IsProbWeights P.Pr)
    {pen : Fin T → ℝ} (hPenRate : ∀ t, minSellerPrice P t ≤ pen t) {lam1 omega : ℝ}
    {stStar stPen : AnchoredDecisionState I J T (m + 1) S}
    (hMin : IsMinOn (fun st ↦ robustCostObj P lam1 omega st.base)
      {st | IsAnchoredSupplyChainFeasible P st} stStar)
    (hPen : IsGovtPenaltyAnchoredFeasible P pen stPen) :
    robustCostObj P lam1 omega stStar.base ≤
      govtPenaltyRobustCostObj P pen lam1 omega stPen.base := by
  have hnn := hPen.1.1
  obtain ⟨hDetFeas, _, hCostEq⟩ := govtPenalty_det_witness hPr lam1 omega hPen
  have hMinLe := isMinOn_iff.mp hMin _ hDetFeas
  have hGapNN : 0 ≤ ∑ t, stPen.base.beta t * (pen t - minSellerPrice P t) :=
    Finset.sum_nonneg fun t _ ↦
      mul_nonneg (hnn.beta_nonneg t) (sub_nonneg.mpr (hPenRate t))
  linarith

/-- If a government penalty rate strictly exceeds `minSellerPrice P t₀` in a period with positive
excess emissions `0 < stPen.base.beta t₀`, then cap-and-trade strictly beats government penalty
even when `alpha = 0` (showing that the Section 4.5 tight-cap vanishing-gap claim requires
`pen = minSellerPrice P`). -/
theorem exists_strict_govtPenalty_gap_of_excess_gt {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} (hPr : Optimization.IsProbWeights P.Pr)
    {pen : Fin T → ℝ} (hPenRate : ∀ t, minSellerPrice P t ≤ pen t) (lam1 omega : ℝ)
    {stPen : AnchoredDecisionState I J T (m + 1) S}
    (hPen : IsGovtPenaltyAnchoredFeasible P pen stPen) {t₀ : Fin T}
    (hBetaPos : 0 < stPen.base.beta t₀) (hStrictPen : minSellerPrice P t₀ < pen t₀) :
    ∃ st', IsAnchoredSupplyChainFeasible P st' ∧ (∀ t, st'.base.alpha t = 0) ∧
      robustCostObj P lam1 omega st'.base <
        govtPenaltyRobustCostObj P pen lam1 omega stPen.base := by
  have hnn := hPen.1.1
  obtain ⟨hDetFeas, hAlpha, hCostEq⟩ := govtPenalty_det_witness hPr lam1 omega hPen
  have hTermNN : ∀ t, 0 ≤ stPen.base.beta t * (pen t - minSellerPrice P t) := fun t ↦
    mul_nonneg (hnn.beta_nonneg t) (sub_nonneg.mpr (hPenRate t))
  have hSingle := Finset.single_le_sum (fun t _ ↦ hTermNN t) (Finset.mem_univ t₀)
  have hPos := mul_pos hBetaPos (sub_pos.mpr hStrictPen)
  exact ⟨_, hDetFeas, hAlpha, by linarith⟩

/-- Closed-market aggregate emission cap: if aggregate allowances purchased do not exceed aggregate
allowances sold (`∑ f, beta_f ≤ ∑ f, alpha_f`), then aggregate period emissions never exceed
`∑ f, (P f).CAP t`. -/
theorem closedMarket_sum_periodEmission_le_sum_cap {F I J T K S M : ℕ}
    (P : Fin F → SupplyChainParams I J T K S M) (u : Fin F → DecisionState I J T K S)
    (hCap : ∀ f, IsCapFeasible (P f) (u f))
    (hClear : ∀ t, ∑ f, (u f).beta t ≤ ∑ f, (u f).alpha t) (t : Fin T) (s : Fin S) :
    ∑ f, periodEmission (P f) (u f) t s ≤ ∑ f, (P f).CAP t := by
  have h1 := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) ↦
    (isCapFeasible_iff _ _).mp (hCap f) t s
  have h2 : ∑ f, ((P f).CAP t - (u f).alpha t + (u f).beta t) =
      ∑ f, (P f).CAP t - ∑ f, (u f).alpha t + ∑ f, (u f).beta t := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [hClear t]

/-- Explicit two-firm penalty-regime witness whose aggregate emissions strictly exceed the sum of
the two firms' individual caps (`2 * 40 = 80`). -/
theorem exists_penalty_aggregate_emission_gt_sum_cap :
    let P : Fin 2 → SupplyChainParams 4 5 4 3 3 3 := fun _ ↦ withCap table2Params (fun _ ↦ 40)
    ∃ st : Fin 2 → AnchoredDecisionState 4 5 4 3 3,
      (∀ f, IsPenaltyAnchoredFeasible (P f) (st f)) ∧
        ∑ f, (P f).CAP 3 < ∑ f, periodEmission (P f) (st f).base 3 0 := by
  intro P
  let P₀ := withCap table2Params (fun _ ↦ 40)
  let st₁ := withCarbonTradeAnchored table23FullAnchoredState 0
    (optCarbonBeta P₀ table23FullAnchoredState.base)
    table23FullAnchoredState.base.tau table23FullAnchoredState.base.phi
  have hPr₀ : Optimization.IsProbWeights P₀.Pr :=
    withCap_Pr table2Params (fun _ ↦ 40) ▸ isProbWeights_table2Params_Pr
  have hCore := table23_full_model_nonvacuous.2.2.2.2.core
  have hn := hCore.isDecisionNonneg
  have hCap₁ : IsCapFeasible P₀ st₁.base := by
    rw [isCapFeasible_iff_maxPeriodEmission]; intro t
    simp [st₁, P₀, optCarbonBeta_def]
    linarith [le_max_right 0 (maxPeriodEmission table2Params table23FullAnchoredState.base t - 40)]
  have hEm₁ : emissionScenario P₀ st₁.base =
      emissionScenario table2Params table23FullAnchoredState.base := by
    ext s; simp [st₁, P₀]
  have hTh2 : st₁.base.theta2 = table23FullAnchoredState.base.theta2 := by simp [st₁]
  have hFeas₁ : IsAnchoredSupplyChainFeasible P₀ st₁ := by
    rw [isAnchoredSupplyChainFeasible_iff, isCoreConstraintFeasible_iff]
    refine ⟨⟨?_, ?_, by dsimp only [P₀]; rw [withCap_Pr, hEm₁, hTh2]; exact hCore.yuLiAux_emission,
        hCap₁,
        (isPriceDetected_withCap_iff table2Params _ _).mpr (by
          rw [isPriceDetected_iff]; simp only [st₁, withCarbonTradeAnchored_base,
            withCarbonTrade_tau, withCarbonTrade_phi]
          exact (isPriceDetected_iff table2Params _).mp hCore.priceDetected), ?_⟩,
      (isAnchoredTruckFeasible_withCarbonTradeAnchored_iff P₀ table23FullAnchoredState
        _ _ _ _).mpr ((isAnchoredTruckFeasible_withCap_iff table2Params _ _).mpr
          table23_full_model_nonvacuous.2.2.2.2.truck)⟩
    · rw [isDecisionNonneg_iff]
      simp only [st₁, withCarbonTradeAnchored_def, withCarbonTrade_def]
      exact ⟨hn.x_nonneg, hn.r_nonneg, hn.b_nonneg, fun _ ↦ le_rfl, optCarbonBeta_nonneg P₀ _,
        hn.deltaPos_nonneg, hn.deltaNeg_nonneg, hn.q_isBinary⟩
    · rw [withCarbonTradeAnchored_base, isYuLiAux_cost_withCarbonTrade_iff hPr₀]
      have hcs : costScenario P₀ table23FullAnchoredState.base =
          costScenario table2Params table23FullAnchoredState.base :=
        funext fun s ↦ costScenario_withCap table2Params (fun _ ↦ 40) _ s
      dsimp only [P₀]; rw [withCap_Pr, hcs]; exact hCore.yuLiAux_cost
    · dsimp only [st₁]; rw [withCarbonTradeAnchored_base]
      exact (isInventoryBalanced_withCarbonTrade_iff P₀ _ _ _ _ _).mpr
        ((isInventoryBalanced_withCap_iff table2Params _ _).mpr hCore.inventoryBalanced)
  refine ⟨fun _ ↦ st₁, fun _ ↦ ⟨hFeas₁, fun _ ↦ by simp [st₁]⟩, ?_⟩
  have hCapSum : ∑ f : Fin 2, (P f).CAP 3 = 80 := by
    simp only [P, withCap_CAP, Fin.sum_univ_two]; norm_num
  have hEmSum : ∑ f : Fin 2, periodEmission (P f) st₁.base 3 0 = 55593837 / 500000 := by
    have hEq : ∀ f : Fin 2, periodEmission (P f) st₁.base 3 0 =
        periodEmission table2Params table23FullAnchoredState.base 3 0 := fun _ ↦ by
      simp [P, st₁]
    simp only [hEq, table23_periodEmission_three, Fin.sum_univ_two]; norm_num
  rw [hCapSum, hEmSum]; norm_num

end PenaltyComparison

end Papers.arxiv_2208_02926
