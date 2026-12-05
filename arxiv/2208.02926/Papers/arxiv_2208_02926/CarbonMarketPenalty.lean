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
   (`IsPenaltyCoreFeasible`, `IsPenaltyAnchoredFeasible`), manufacturer cost dominance, strict
   surplus advantage (instantiated on `table2Params` and `table23FullAnchoredState`), tight-cap
   vanishing gap, and multi-firm closed-market vs. penalty-regime aggregate emission bounds.

## Main declarations

`addBrokerageVolume`, `addBrokerageVolumeAnchored`, `exists_brokerage_unbounded_at`,
`exists_brokerage_unbounded`, `noArbitrage_alpha_or_beta_eq_zero_of_isMinOn_core`,
`noArbitrage_alpha_or_beta_eq_zero_of_isMinOn`, `noArbitrage_alpha_mul_beta_eq_zero_of_isMinOn`,
`withBP`, `withDetectedTau`, `withDetectedTauAnchored`, `robustCostObj_withBP_le`,
`IsPenaltyCoreFeasible`, `IsPenaltyAnchoredFeasible`, `robustCostObj_opt_le_penalty`,
`evalLiteralTotalObj_opt_le_penalty`, `exists_strict_surplus_advantage`,
`isPenaltyAnchoredFeasible_table23FullAnchoredState`,
`maxPeriodEmission_table23FullAnchoredState_three_lt`, `table23_capAndTrade_strict_advantage`,
`penaltyFeasible_of_isMinOn_tightCap`, `closedMarket_sum_periodEmission_le_sum_cap`,
`exists_penalty_aggregate_emission_gt_sum_cap`.

## Source correspondence

- Section 4.4: ,
  .
- Section 4.5: ,
  .

## Formalization Notes

Recorded separately in `README.md#formalization-notes`.
-/

@[expose] public section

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
      (fun t ↦ if t = t₀ then u.beta t + vol else u.beta t) u.tau u.phi := rfl
@[simp, grind =] lemma addBrokerageVolume_alpha {I J T K S : ℕ} (t₀ : Fin T) (vol : ℝ)
    (u : DecisionState I J T K S) (t : Fin T) :
    (addBrokerageVolume t₀ vol u).alpha t = if t = t₀ then u.alpha t + vol else u.alpha t := rfl
@[simp, grind =] lemma addBrokerageVolume_beta {I J T K S : ℕ} (t₀ : Fin T) (vol : ℝ)
    (u : DecisionState I J T K S) (t : Fin T) :
    (addBrokerageVolume t₀ vol u).beta t = if t = t₀ then u.beta t + vol else u.beta t := rfl

/-- Anchored lift of `addBrokerageVolume`. -/
def addBrokerageVolumeAnchored {I J T K S : ℕ} (t₀ : Fin T) (vol : ℝ)
    (st : AnchoredDecisionState I J T K S) : AnchoredDecisionState I J T K S :=
  { st with base := addBrokerageVolume t₀ vol st.base }
lemma addBrokerageVolumeAnchored_def {I J T K S : ℕ} (t₀ : Fin T) (vol : ℝ)
    (st : AnchoredDecisionState I J T K S) :
    addBrokerageVolumeAnchored t₀ vol st =
      { st with base := addBrokerageVolume t₀ vol st.base } := rfl
@[simp, grind =] lemma addBrokerageVolumeAnchored_base {I J T K S : ℕ} (t₀ : Fin T) (vol : ℝ)
    (st : AnchoredDecisionState I J T K S) :
    (addBrokerageVolumeAnchored t₀ vol st).base = addBrokerageVolume t₀ vol st.base := rfl
@[simp, grind =] lemma addBrokerageVolumeAnchored_Wanchor {I J T K S : ℕ} (t₀ : Fin T) (vol : ℝ)
    (st : AnchoredDecisionState I J T K S) :
    (addBrokerageVolumeAnchored t₀ vol st).Wanchor = st.Wanchor := rfl
/-- `addBrokerageVolume` preserves `robustEmissionObj`. -/
@[simp, grind =] theorem robustEmissionObj_addBrokerageVolume {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (lam2 omega : ℝ) (t₀ : Fin T) (vol : ℝ)
    (u : DecisionState I J T K S) :
    robustEmissionObj P lam2 omega (addBrokerageVolume t₀ vol u) =
      robustEmissionObj P lam2 omega u := rfl
/-- `addBrokerageVolume` preserves `qualitativeGreenObj`. -/
@[simp, grind =] theorem qualitativeGreenObj_addBrokerageVolume {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (t₀ : Fin T) (vol : ℝ) (u : DecisionState I J T K S) :
    qualitativeGreenObj P (addBrokerageVolume t₀ vol u) = qualitativeGreenObj P u := rfl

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
  have hSum : ∀ (f g : Fin T → ℝ),
      ∑ t, (if t = t₀ then f t + vol else f t) * g t = ∑ t, f t * g t + vol * g t₀ := by
    intro f g
    have hT : ∀ t, (if t = t₀ then f t + vol else f t) * g t =
        f t * g t + if t = t₀ then vol * g t₀ else 0 := fun t ↦ by
      split_ifs with ht <;> [subst ht; skip] <;> ring
    simp only [hT, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hSum u.alpha u.tau, hSum u.beta u.phi, hPrice.1 t₀, hPrice.2 t₀]; ring

/-- Under probability weights, `addBrokerageVolume t₀ vol` preserves `IsCoreConstraintFeasible`
whenever `-u.alpha t₀ ≤ vol` and `-u.beta t₀ ≤ vol`. -/
theorem isCoreConstraintFeasible_addBrokerageVolume_of_le {I J T K S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T K S M} (hPr : Optimization.IsProbWeights P.Pr)
    {t₀ : Fin T} {vol : ℝ} {u : DecisionState I J T K S} (hCore : IsCoreConstraintFeasible P u)
    (ha : -u.alpha t₀ ≤ vol) (hb : -u.beta t₀ ≤ vol) :
    IsCoreConstraintFeasible P (addBrokerageVolume t₀ vol u) := by
  refine isCoreConstraintFeasible_withCarbonTrade hPr hCore (fun t ↦ ?_) (fun t ↦ ?_)
    ((isCapFeasible_addBrokerageVolume_iff P t₀ vol u).mpr hCore.capFeasible)
    ((isPriceDetected_iff _ _).mpr hCore.priceDetected)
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
    IsAnchoredSupplyChainFeasible P (addBrokerageVolumeAnchored t₀ vol st) :=
  ⟨isCoreConstraintFeasible_addBrokerageVolume_of_le hPr hFeas.core ha hb,
    (isAnchoredTruckFeasible_withCarbonTradeAnchored_iff P st _ _ _ _).mpr hFeas.truck⟩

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

/-- If some period `t₀` exhibits `minSellerPrice P t₀ < maxBuyerPrice P t₀` (`BP > SP`) and the
anchored model is feasible, then `robustCostObj` is unbounded below with `0 < alpha t₀, beta t₀`. -/
theorem exists_brokerage_unbounded {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} (hPr : Optimization.IsProbWeights P.Pr)
    (hArb : ∃ t₀, minSellerPrice P t₀ < maxBuyerPrice P t₀)
    (hFeas : ∃ st₀, IsAnchoredSupplyChainFeasible P st₀) (lam1 omega : ℝ) :
    ∃ t₀, ∀ B : ℝ, ∃ st, IsAnchoredSupplyChainFeasible P st ∧
      0 < st.base.alpha t₀ ∧ 0 < st.base.beta t₀ ∧ robustCostObj P lam1 omega st.base < B :=
  let ⟨t₀, ht₀⟩ := hArb; ⟨t₀, fun B ↦ exists_brokerage_unbounded_at hPr ht₀ hFeas lam1 omega B⟩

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
  exact not_lt_of_ge (isMinOn_iff.mp hMin _
    ⟨hu', (isAnchoredTruckFeasible_withCarbonTradeAnchored_iff P st _ _ _ _).mpr hst.truck⟩) hLt

/-- Multiplicative form of no-arbitrage complementary slackness under `BP < SP`. -/
theorem noArbitrage_alpha_mul_beta_eq_zero_of_isMinOn {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} (hPr : Optimization.IsProbWeights P.Pr)
    {t₀ : Fin T} (hNoArb : maxBuyerPrice P t₀ < minSellerPrice P t₀) {lam1 omega : ℝ}
    {st : AnchoredDecisionState I J T (m + 1) S} (hst : IsAnchoredSupplyChainFeasible P st)
    (hMin : IsMinOn (fun st' ↦ robustCostObj P lam1 omega st'.base)
      {st' | IsAnchoredSupplyChainFeasible P st'} st) :
    st.base.alpha t₀ * st.base.beta t₀ = 0 := by
  rcases noArbitrage_alpha_or_beta_eq_zero_of_isMinOn hPr hNoArb hst hMin with h | h <;> simp [h]

/-- Parameter set obtained by replacing `P.BP` with `bp'`. -/
def withBP {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M) (bp' : Fin T → Fin M → ℝ) :
    SupplyChainParams I J T K S M := { P with BP := bp' }
lemma withBP_def {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M) (bp' : Fin T → Fin M → ℝ) :
    withBP P bp' = { P with BP := bp' } := rfl
@[simp, grind =] lemma withBP_Pr {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (bp' : Fin T → Fin M → ℝ) : (withBP P bp').Pr = P.Pr := rfl
@[simp, grind =] lemma withBP_BP {I J T K S M : ℕ} (P : SupplyChainParams I J T K S M)
    (bp' : Fin T → Fin M → ℝ) : (withBP P bp').BP = bp' := rfl
/-- `withBP` preserves `minSellerPrice`. -/
@[simp, grind =] theorem minSellerPrice_withBP {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (bp' : Fin T → Fin M → ℝ) (t : Fin T) :
    minSellerPrice (withBP P bp') t = minSellerPrice P t := rfl
/-- `withBP` preserves `robustCostObj`. -/
@[simp, grind =] theorem robustCostObj_withBP {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (bp' : Fin T → Fin M → ℝ) (lam1 omega : ℝ)
    (u : DecisionState I J T K S) :
    robustCostObj (withBP P bp') lam1 omega u = robustCostObj P lam1 omega u := rfl
/-- `withBP` preserves `robustEmissionObj`. -/
@[simp, grind =] theorem robustEmissionObj_withBP {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (bp' : Fin T → Fin M → ℝ) (lam2 omega : ℝ)
    (u : DecisionState I J T K S) :
    robustEmissionObj (withBP P bp') lam2 omega u = robustEmissionObj P lam2 omega u := rfl
/-- `withBP` preserves `qualitativeGreenObj`. -/
@[simp, grind =] theorem qualitativeGreenObj_withBP {I J T K S M : ℕ}
    (P : SupplyChainParams I J T K S M) (bp' : Fin T → Fin M → ℝ) (u : DecisionState I J T K S) :
    qualitativeGreenObj (withBP P bp') u = qualitativeGreenObj P u := rfl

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
    withDetectedTau P u = withCarbonTrade u u.alpha u.beta (maxBuyerPrice P) u.phi := rfl

@[simp, grind =] lemma withDetectedTau_x {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).x = u.x := rfl
@[simp, grind =] lemma withDetectedTau_r {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).r = u.r := rfl
@[simp, grind =] lemma withDetectedTau_b {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).b = u.b := rfl
@[simp, grind =] lemma withDetectedTau_alpha {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).alpha = u.alpha := rfl
@[simp, grind =] lemma withDetectedTau_beta {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).beta = u.beta := rfl
@[simp, grind =] lemma withDetectedTau_tau {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).tau = maxBuyerPrice P := rfl
@[simp, grind =] lemma withDetectedTau_phi {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).phi = u.phi := rfl
@[simp, grind =] lemma withDetectedTau_q {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).q = u.q := rfl
@[simp, grind =] lemma withDetectedTau_W {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).W = u.W := rfl
@[simp, grind =] lemma withDetectedTau_deltaPos {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).deltaPos = u.deltaPos := rfl
@[simp, grind =] lemma withDetectedTau_deltaNeg {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).deltaNeg = u.deltaNeg := rfl
@[simp, grind =] lemma withDetectedTau_theta1 {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).theta1 = u.theta1 := rfl
@[simp, grind =] lemma withDetectedTau_theta2 {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    (withDetectedTau P u).theta2 = u.theta2 := rfl

/-- Anchored lift of `withDetectedTau`. -/
def withDetectedTauAnchored {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (st : AnchoredDecisionState I J T K S) : AnchoredDecisionState I J T K S :=
  withCarbonTradeAnchored st st.base.alpha st.base.beta (maxBuyerPrice P) st.base.phi

lemma withDetectedTauAnchored_def {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (st : AnchoredDecisionState I J T K S) :
    withDetectedTauAnchored P st = { st with base := withDetectedTau P st.base } := rfl
@[simp, grind =] lemma withDetectedTauAnchored_base {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (st : AnchoredDecisionState I J T K S) :
    (withDetectedTauAnchored P st).base = withDetectedTau P st.base := rfl
@[simp, grind =] lemma withDetectedTauAnchored_Wanchor {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (st : AnchoredDecisionState I J T K S) :
    (withDetectedTauAnchored P st).Wanchor = st.Wanchor := rfl
/-- `withDetectedTau` preserves `robustEmissionObj`. -/
@[simp, grind =] theorem robustEmissionObj_withDetectedTau {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (lam2 omega : ℝ) (u : DecisionState I J T K S) :
    robustEmissionObj P lam2 omega (withDetectedTau P u) = robustEmissionObj P lam2 omega u :=
  rfl
/-- `withDetectedTau` preserves `qualitativeGreenObj`. -/
@[simp, grind =] theorem qualitativeGreenObj_withDetectedTau {I J T K S M : ℕ} [NeZero M]
    (P : SupplyChainParams I J T K S M) (u : DecisionState I J T K S) :
    qualitativeGreenObj P (withDetectedTau P u) = qualitativeGreenObj P u := rfl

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
  have hFeas' : IsAnchoredSupplyChainFeasible P' st' :=
    ⟨⟨hFeas.core.isDecisionNonneg,
        (isYuLiAux_cost_withCarbonTrade_iff hPr' st.base _ _ _ _).mpr hFeas.core.yuLiAux_cost,
        hFeas.core.yuLiAux_emission,
        (isCapFeasible_iff _ _).mpr ((isCapFeasible_iff _ _).mp hFeas.core.capFeasible),
        (isPriceDetected_iff _ _).mpr ⟨fun _ ↦ by simp [st'], fun t ↦ by
          simp [st', P', hFeas.core.priceDetected.2 t]⟩,
        (isInventoryBalanced_iff _ _).mpr
          ((isInventoryBalanced_iff _ _).mp hFeas.core.inventoryBalanced)⟩,
      (isAnchoredTruckFeasible_iff _ _).mpr ((isAnchoredTruckFeasible_iff _ _).mp hFeas.truck)⟩
  have hCostEq : robustCostObj P' lam1 omega st'.base =
      robustCostObj P lam1 omega st.base -
        ∑ t, st.base.alpha t * (maxBuyerPrice P' t - maxBuyerPrice P t) := by
    rw [withDetectedTauAnchored_base, robustCostObj_withBP, withDetectedTau_def,
      robustCostObj_withCarbonTrade hPr]
    have hTau := hFeas.core.priceDetected.1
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

end MarketPrices

/-! ### 2. Cap-and-trade versus government penalty system (Section 4.5) -/

section PenaltyComparison

/-- Core feasibility restricted to the government carbon-penalty regime (`alpha = 0`). -/
def IsPenaltyCoreFeasible {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) : Prop := IsCoreConstraintFeasible P u ∧ ∀ t, u.alpha t = 0
lemma isPenaltyCoreFeasible_def {I J T K S M : ℕ} [NeZero M] (P : SupplyChainParams I J T K S M)
    (u : DecisionState I J T K S) :
    IsPenaltyCoreFeasible P u = (IsCoreConstraintFeasible P u ∧ ∀ t, u.alpha t = 0) := rfl
@[simp, grind =] lemma isPenaltyCoreFeasible_iff {I J T K S M : ℕ} [NeZero M]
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
      (IsAnchoredSupplyChainFeasible P st ∧ ∀ t, st.base.alpha t = 0) := rfl
@[simp, grind =] lemma isPenaltyAnchoredFeasible_iff {I J T m S M : ℕ} [NeZero M]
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

/-- Cap-and-trade optimal `robustCostObj` dominates every penalty-feasible state. -/
theorem robustCostObj_opt_le_penalty {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} {lam1 omega : ℝ}
    {stStar stPen : AnchoredDecisionState I J T (m + 1) S}
    (hMin : IsMinOn (fun st ↦ robustCostObj P lam1 omega st.base)
      {st | IsAnchoredSupplyChainFeasible P st} stStar)
    (hPen : IsPenaltyAnchoredFeasible P stPen) :
    robustCostObj P lam1 omega stStar.base ≤ robustCostObj P lam1 omega stPen.base :=
  isMinOn_iff.mp hMin stPen hPen.anchored

/-- Cap-and-trade optimal `evalLiteralTotalObj` dominates every penalty-feasible state. -/
theorem evalLiteralTotalObj_opt_le_penalty {I J T m S M : ℕ} [NeZero M]
    {P : SupplyChainParams I J T (m + 1) S M} {lam1 lam2 omega z1 z2 z3 : ℝ}
    {stStar stPen : AnchoredDecisionState I J T (m + 1) S}
    (hMin : IsMinOn (fun st ↦ evalLiteralTotalObj P lam1 lam2 omega z1 z2 z3 st.base)
      {st | IsAnchoredSupplyChainFeasible P st} stStar)
    (hPen : IsPenaltyAnchoredFeasible P stPen) :
    evalLiteralTotalObj P lam1 lam2 omega z1 z2 z3 stStar.base ≤
      evalLiteralTotalObj P lam1 lam2 omega z1 z2 z3 stPen.base :=
  isMinOn_iff.mp hMin stPen hPen.anchored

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
  have hCap' : IsCapFeasible P st'.base := by
    rw [isCapFeasible_iff_maxPeriodEmission]; intro t
    change maxPeriodEmission P st.base t ≤ P.CAP t - a' t + st.base.beta t
    dsimp [a']; split_ifs with ht
    · subst ht; linarith [hPen.anchored.core.isDecisionNonneg.beta_nonneg t]
    · have hOld := (isCapFeasible_iff_maxPeriodEmission P st.base).mp
        hPen.anchored.core.capFeasible t
      rw [hPen.alpha_eq_zero t] at hOld; exact hOld
  have hFeas' := isAnchoredSupplyChainFeasible_withCarbonTradeAnchored hPr hPen.anchored ha'
    hPen.anchored.core.isDecisionNonneg.beta_nonneg hCap'
    ((isPriceDetected_iff _ _).mpr hPen.anchored.core.priceDetected)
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
        · subst ht; rw [hPen.anchored.core.priceDetected.1 t]
        · rw [zero_mul]
      simp only [hT, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hPos := mul_pos (sub_pos.mpr hSur) hBid
  exact ⟨st', hFeas', by simp [st'], by simp [st'], by linarith⟩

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
      have hCap := hst.core.capFeasible t s; have hge := hTight t
      rw [hs] at hge; rw [hb] at hCap; linarith [hst.core.isDecisionNonneg.alpha_nonneg t]
  exact ⟨⟨hst, hAlpha⟩, isMinOn_iff.mpr fun x hx ↦ isMinOn_iff.mp hMin x hx.anchored⟩

/-- Closed-market aggregate emission cap: if aggregate allowances purchased do not exceed aggregate
allowances sold (`∑ f, beta_f ≤ ∑ f, alpha_f`), then aggregate period emissions never exceed
`∑ f, (P f).CAP t`. -/
theorem closedMarket_sum_periodEmission_le_sum_cap {F I J T K S M : ℕ}
    (P : Fin F → SupplyChainParams I J T K S M) (u : Fin F → DecisionState I J T K S)
    (hCap : ∀ f, IsCapFeasible (P f) (u f))
    (hClear : ∀ t, ∑ f, (u f).beta t ≤ ∑ f, (u f).alpha t) (t : Fin T) (s : Fin S) :
    ∑ f, periodEmission (P f) (u f) t s ≤ ∑ f, (P f).CAP t := by
  have h1 := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) ↦ hCap f t s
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
  have hPr₀ := withCap_Pr table2Params _ ▸ isProbWeights_table2Params_Pr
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
  have hFeas₁ : IsAnchoredSupplyChainFeasible P₀ st₁ :=
    ⟨⟨by rw [isDecisionNonneg_iff]; exact ⟨hn.x_nonneg, hn.r_nonneg, hn.b_nonneg,
          fun _ ↦ le_rfl, optCarbonBeta_nonneg P₀ _,
          hn.deltaPos_nonneg, hn.deltaNeg_nonneg, hn.q_isBinary⟩,
        (isYuLiAux_cost_withCarbonTrade_iff hPr₀ table23FullAnchoredState.base _ _ _ _).mpr
          hCore.yuLiAux_cost, by rw [hEm₁, hTh2]; exact hCore.yuLiAux_emission, hCap₁,
        (isPriceDetected_withCap_iff table2Params _ _).mpr hCore.priceDetected,
        (isInventoryBalanced_withCarbonTrade_iff P₀ _ _ _ _ _).mpr
          ((isInventoryBalanced_withCap_iff table2Params _ _).mpr hCore.inventoryBalanced)⟩,
      (isAnchoredTruckFeasible_withCarbonTradeAnchored_iff P₀ table23FullAnchoredState
        _ _ _ _).mpr ((isAnchoredTruckFeasible_withCap_iff table2Params _ _).mpr
          table23_full_model_nonvacuous.2.2.2.2.truck)⟩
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
