module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Ao Qu, Hongmou Zhang, Peyman
   Noursalehi, Jinhua Zhao, "Dissolving the Segmentation of a Shared Mobility Market: A
   Framework and Four Market Structure Designs", arXiv:2204.03616 (arXiv:2204.03616v2),
   https://arxiv.org/abs/2204.03616v2, DOI: https://doi.org/10.1016/j.trc.2023.104397. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VickreyAuction
public import Papers.arxiv_2204_03616.MarketplacePool

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sequential $\gamma$-Scaled Marketplace Auctions, Revenue Protection, and Truthfulness Conditions

This module formalizes the sequential $\gamma$-scaled second-price single-item request auction for
the shared mobility marketplace, platform revenue protection, single-request global VMT
minimization, a concrete capacity-4 NYC-priced RTV counterexample at $\gamma = 1 / 10$, and the
sharp $\gamma = 1$ truthfulness and rescaled-equilibrium characterizations under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2204_03616.defaultInfoRate`, `Papers.arxiv_2204_03616.marketplaceInfoFee`,
  `Papers.arxiv_2204_03616.sequentialMarketplaceStep`,
  `Papers.arxiv_2204_03616.sequentialMarketplaceStep_rollover_iff`,
  `Papers.arxiv_2204_03616.sequentialMarketplacePools`,
  `Papers.arxiv_2204_03616.disjoint_sequentialMarketplacePools`.
* `Papers.arxiv_2204_03616.marketplace_winner_retains_share`,
  `Papers.arxiv_2204_03616.marketplace_winner_retains_nine_tenths`,
  `Papers.arxiv_2204_03616.marketplace_truthful_utility_nonneg`,
  `Papers.arxiv_2204_03616.marketplace_marginalPoolValuation_truthful_utility_nonneg`,
  `Papers.arxiv_2204_03616.marketplaceWinner_minimizes_singleRequest_vmt`,
  `Papers.arxiv_2204_03616.marketplaceWinner_rescaled_minimizes_singleRequest_vmt`.
* `Papers.arxiv_2204_03616.marketplace_defaultInfoRate_not_truthful_rtv_counterexample`,
  `Papers.arxiv_2204_03616.marketplace_utility_le_max`,
  `Papers.arxiv_2204_03616.marketplace_rescaled_utility_eq_max`,
  `Papers.arxiv_2204_03616.marketplace_rescaled_dominant_equilibrium`,
  `Papers.arxiv_2204_03616.marketplace_not_truthful_of_gamma_ne_one`,
  `Papers.arxiv_2204_03616.marketplace_truthful_iff_gamma_eq_one`,
  `Papers.arxiv_2204_03616.marketplace_truthful_unrestricted_iff_gamma_eq_one`,
  `Papers.arxiv_2204_03616.marketplace_vickrey_clarke_bridge`.

## Source correspondence

`main.tex` (Guo, Qu, Zhang, Noursalehi, and Zhao,
`arXiv:2204.03616v2`): Section 3.8 (`\label{fig:shared_mobility_marketplace}`, lines 408--438),
Section 4.2.1 (`\label{prop:single_item}`, lines 548--559), and Section 5.1.3
(`\label{tab:parameter_definition}`, lines 599--635).

## Formalization Notes

In `arXiv:2204.03616v2`, Section 4.2.1 (`\label{prop:single_item}`, `main.tex` lines 551--556)
introduces a sequential single-item marketplace auction in which the winning platform with the
highest bid pays an information fee equal to $\gamma$ times the second-highest bid (with
$\gamma = 0.1$ in `\label{tab:parameter_definition}`, line 616), and states on line 556 that under
this mechanism each platform bids truthfully while its revenue is protected. The revenue-protection
property holds for all $0 \le \gamma \le 1$ (`marketplace_winner_retains_share` and
`marketplace_truthful_utility_nonneg`). However, truthful bidding $b_i = v_i$ is dominant-strategy
incentive compatible on $[0, \infty)$ if and only if $\gamma = 1$
(`marketplace_truthful_iff_gamma_eq_one` and `marketplace_not_truthful_of_gamma_ne_one`): whenever
$0 \le \gamma < 1$, a platform with valuation $\gamma b^{(-i)} < v_i < b^{(-i)}$ earns zero utility
when bidding $v_i$ truthfully, whereas overbidding above $b^{(-i)}$ wins the request at fee
$\gamma b^{(-i)} < v_i$ and yields strictly positive net profit $v_i - \gamma b^{(-i)}$. This
discrepancy is verified on a 2-platform, capacity-4 RTV market under `nycSimulationPricing` at
`defaultInfoRate` ($\gamma = 1 / 10$) in
`marketplace_defaultInfoRate_not_truthful_rtv_counterexample`, while
`marketplace_rescaled_dominant_equilibrium` establishes that for every $\gamma > 0$, rescaled
bidding $b_i = v_i / \gamma$ is weakly dominant on $[0, \infty)$ and on $\mathbb{R}$, selects the
same highest-valuation winner, and induces the classical Vickrey payment.
-/

public section

namespace Papers.arxiv_2204_03616

open MechanismDesign

/-! ### 1. $\gamma$-scaled information fee and sequential request-pool auction with rollover -/

/-- Default simulation rate $\gamma = 1 / 10$ for the price of demand information charged by the
central broker. -/
noncomputable def defaultInfoRate : ℝ := 1 / 10

theorem defaultInfoRate_def : defaultInfoRate = 1 / 10 := by unfold defaultInfoRate; rfl
/-- `defaultInfoRate` is strictly positive. -/
theorem defaultInfoRate_pos : 0 < defaultInfoRate := by rw [defaultInfoRate_def]; norm_num
/-- `defaultInfoRate` is bounded above by `1`. -/
theorem defaultInfoRate_le_one : defaultInfoRate ≤ 1 := by rw [defaultInfoRate_def]; norm_num
/-- `defaultInfoRate` is distinct from `1`. -/
theorem defaultInfoRate_ne_one : defaultInfoRate ≠ 1 := by rw [defaultInfoRate_def]; norm_num

section ScaledMarketplaceMechanism

variable {Plat : Type*} [Fintype Plat] [Nonempty Plat] [LinearOrder Plat]

/-- Information fee rule in the $\gamma$-scaled second-price marketplace auction: the winning
platform `marketplaceWinner b` pays `γ * maxOtherBid b i` and every losing platform pays zero. -/
noncomputable def marketplaceInfoFee (γ : ℝ) (b : Plat → ℝ) (i : Plat) : ℝ :=
  if marketplaceWinner b = i then γ * maxOtherBid b i else 0

theorem marketplaceInfoFee_def (γ : ℝ) (b : Plat → ℝ) (i : Plat) :
    marketplaceInfoFee γ b i = if marketplaceWinner b = i then γ * maxOtherBid b i else 0 := by
  unfold marketplaceInfoFee; rfl
@[grind =] theorem marketplaceInfoFee_apply (γ : ℝ) (b : Plat → ℝ) (i : Plat) :
    marketplaceInfoFee γ b i = if marketplaceWinner b = i then γ * maxOtherBid b i else 0 := by
  unfold marketplaceInfoFee; rfl
@[simp] theorem marketplaceInfoFee_zero :
    marketplaceInfoFee (Plat := Plat) 0 = freeMarketplacePay := by
  ext b i; simp only [marketplaceInfoFee_apply, zero_mul, ite_self, freeMarketplacePay_apply]
/-- At unit information fee rate $\gamma = 1$, `marketplaceInfoFee 1` coincides with the classical
Vickrey second-price payment rule `vickreyPay`. -/
theorem marketplaceInfoFee_one : marketplaceInfoFee (Plat := Plat) 1 = vickreyPay := by
  ext b i; simp only [marketplaceInfoFee_apply, marketplaceWinner_apply, one_mul, vickreyPay_apply]
/-- Information fee paid by the winning platform `marketplaceWinner b = i`. -/
theorem marketplaceInfoFee_of_eq (γ : ℝ) {b : Plat → ℝ} {i : Plat} (h : marketplaceWinner b = i) :
    marketplaceInfoFee γ b i = γ * maxOtherBid b i := by
  simp only [marketplaceInfoFee_apply, h, ↓reduceIte]
/-- Losing platforms pay zero information fee under `marketplaceInfoFee γ`. -/
theorem marketplaceInfoFee_of_ne (γ : ℝ) {b : Plat → ℝ} {i : Plat} (h : marketplaceWinner b ≠ i) :
    marketplaceInfoFee γ b i = 0 := by
  simp only [marketplaceInfoFee_apply, h, ↓reduceIte]
/-- When `1 < Fintype.card Plat`, `0 ≤ γ`, and all rival bids are nonnegative, the broker's
information fee `marketplaceInfoFee γ b i` is nonnegative. -/
theorem marketplaceInfoFee_nonneg_of_nonneg (hcard : 1 < Fintype.card Plat) {γ : ℝ} (hγ : 0 ≤ γ)
    {b : Plat → ℝ} {i : Plat} (hb : ∀ j ≠ i, 0 ≤ b j) : 0 ≤ marketplaceInfoFee γ b i := by
  by_cases hwin : marketplaceWinner b = i
  · rw [marketplaceInfoFee_of_eq γ hwin]
    obtain ⟨j, hj, heq⟩ := exists_ne_bid_eq_maxOtherBid hcard b i
    exact mul_nonneg hγ (heq ▸ hb j hj)
  · rw [marketplaceInfoFee_of_ne γ hwin]

/-- Single-step transition of the sequential marketplace request auction for request `r` at bid
profile `bid`: if at least one platform submits a strictly positive bid, `marketplaceWinner bid`
inserts `r` into its request pool and platforms incur `marketplaceInfoFee γ bid`; if all bids are
nonpositive, `pool` is unchanged, `some r` rolls over to the next interval, and fees are zero. -/
noncomputable def sequentialMarketplaceStep {Req : Type*} (γ : ℝ) (pool : Plat → Set Req)
    (r : Req) (bid : Plat → ℝ) : (Plat → Set Req) × Option Req × (Plat → ℝ) := by
  classical
  exact if ∃ p : Plat, 0 < bid p then
    (Function.update pool (marketplaceWinner bid) (insert r (pool (marketplaceWinner bid))),
      none, marketplaceInfoFee γ bid)
  else (pool, some r, 0)

theorem sequentialMarketplaceStep_def {Req : Type*} (γ : ℝ) (pool : Plat → Set Req)
    (r : Req) (bid : Plat → ℝ) :
    sequentialMarketplaceStep γ pool r bid = by
      classical
      exact if ∃ p : Plat, 0 < bid p then
        (Function.update pool (marketplaceWinner bid) (insert r (pool (marketplaceWinner bid))),
          none, marketplaceInfoFee γ bid)
      else (pool, some r, 0) := by
  unfold sequentialMarketplaceStep; rfl
/-- When some platform submits a strictly positive bid, `sequentialMarketplaceStep` allocates `r`
to `marketplaceWinner bid`, leaves no deferred request, and charges `marketplaceInfoFee γ bid`. -/
theorem sequentialMarketplaceStep_of_exists_pos {Req : Type*} (γ : ℝ) (pool : Plat → Set Req)
    (r : Req) {bid : Plat → ℝ} (hpos : ∃ p : Plat, 0 < bid p) :
    sequentialMarketplaceStep γ pool r bid =
      (Function.update pool (marketplaceWinner bid) (insert r (pool (marketplaceWinner bid))),
        none, marketplaceInfoFee γ bid) := by
  classical simp only [sequentialMarketplaceStep_def, hpos, ↓reduceIte]
/-- When all platform bids are nonpositive, `sequentialMarketplaceStep` leaves all platform pools
unchanged, returns `some r` for rollover to the next decision interval, and charges zero fees. -/
theorem sequentialMarketplaceStep_of_forall_nonpos {Req : Type*} (γ : ℝ) (pool : Plat → Set Req)
    (r : Req) {bid : Plat → ℝ} (hnonpos : ∀ p : Plat, bid p ≤ 0) :
    sequentialMarketplaceStep γ pool r bid = (pool, some r, 0) := by
  have hnot : ¬ ∃ p : Plat, 0 < bid p := fun ⟨p, hp⟩ ↦ not_lt_of_ge (hnonpos p) hp
  classical simp only [sequentialMarketplaceStep_def, hnot, ↓reduceIte]
/-- Exact rollover characterization: `sequentialMarketplaceStep` defers customer request `r` to the
next decision interval (`some r`) if and only if every platform submits a nonpositive bid. -/
theorem sequentialMarketplaceStep_rollover_iff {Req : Type*} (γ : ℝ) (pool : Plat → Set Req)
    (r : Req) (bid : Plat → ℝ) :
    (sequentialMarketplaceStep γ pool r bid).2.1 = some r ↔ ∀ p : Plat, bid p ≤ 0 := by
  by_cases hpos : ∃ p : Plat, 0 < bid p
  · rw [sequentialMarketplaceStep_of_exists_pos γ pool r hpos]
    exact ⟨fun h ↦ (nomatch h), fun hall ↦ let ⟨p, hp⟩ := hpos; (not_lt_of_ge (hall p) hp).elim⟩
  · have hall : ∀ p : Plat, bid p ≤ 0 := fun p ↦ le_of_not_gt fun hp ↦ hpos ⟨p, hp⟩
    rw [sequentialMarketplaceStep_of_forall_nonpos γ pool r hall]
    exact ⟨fun _ ↦ hall, fun _ ↦ rfl⟩
/-- Exact immediate-allocation characterization: `sequentialMarketplaceStep` produces no deferred
request (`none`) if and only if at least one platform submits a strictly positive bid. -/
theorem sequentialMarketplaceStep_allocated_iff {Req : Type*} (γ : ℝ) (pool : Plat → Set Req)
    (r : Req) (bid : Plat → ℝ) :
    (sequentialMarketplaceStep γ pool r bid).2.1 = none ↔ ∃ p : Plat, 0 < bid p := by
  by_cases hpos : ∃ p : Plat, 0 < bid p
  · rw [sequentialMarketplaceStep_of_exists_pos γ pool r hpos]
    exact ⟨fun _ ↦ hpos, fun _ ↦ rfl⟩
  · have hall : ∀ p : Plat, bid p ≤ 0 := fun p ↦ le_of_not_gt fun hp ↦ hpos ⟨p, hp⟩
    rw [sequentialMarketplaceStep_of_forall_nonpos γ pool r hall]
    exact ⟨fun h ↦ (nomatch h), fun hex ↦ (hpos hex).elim⟩
/-- The updated pool component of `sequentialMarketplaceStep γ` is independent of the fee rate
`γ`. -/
theorem sequentialMarketplaceStep_fst_eq {Req : Type*} (γ : ℝ) (pool : Plat → Set Req)
    (r : Req) (bid : Plat → ℝ) :
    (sequentialMarketplaceStep γ pool r bid).1 = (sequentialMarketplaceStep 0 pool r bid).1 := by
  by_cases hpos : ∃ p : Plat, 0 < bid p
  · rw [sequentialMarketplaceStep_of_exists_pos γ pool r hpos,
      sequentialMarketplaceStep_of_exists_pos 0 pool r hpos]
  · push Not at hpos
    rw [sequentialMarketplaceStep_of_forall_nonpos γ pool r hpos,
      sequentialMarketplaceStep_of_forall_nonpos 0 pool r hpos]

/-- Sequential request-pool evolution when selling a sequence `reqs : List Req` of customer
requests under state-dependent bidding schedule `bidOf : (Plat → Set Req) → Req → Plat → ℝ`. -/
noncomputable def sequentialMarketplacePools {Req : Type*}
    (bidOf : (Plat → Set Req) → Req → Plat → ℝ) (initPool : Plat → Set Req)
    (reqs : List Req) : Plat → Set Req :=
  reqs.foldl (fun pool r ↦ (sequentialMarketplaceStep 0 pool r (bidOf pool r)).1) initPool

@[simp] theorem sequentialMarketplacePools_nil {Req : Type*}
    (bidOf : (Plat → Set Req) → Req → Plat → ℝ) (initPool : Plat → Set Req) :
    sequentialMarketplacePools bidOf initPool [] = initPool := by
  unfold sequentialMarketplacePools; rfl
@[simp] theorem sequentialMarketplacePools_cons {Req : Type*}
    (bidOf : (Plat → Set Req) → Req → Plat → ℝ) (initPool : Plat → Set Req)
    (r : Req) (reqs : List Req) :
    sequentialMarketplacePools bidOf initPool (r :: reqs) =
      sequentialMarketplacePools bidOf
        (sequentialMarketplaceStep 0 initPool r (bidOf initPool r)).1 reqs := by
  unfold sequentialMarketplacePools; rfl
/-- Platform request pools grow monotonically across any sequential marketplace auction round. -/
theorem subset_sequentialMarketplacePools {Req : Type*}
    (bidOf : (Plat → Set Req) → Req → Plat → ℝ) (initPool : Plat → Set Req)
    (reqs : List Req) (p : Plat) :
    initPool p ⊆ sequentialMarketplacePools bidOf initPool reqs p := by
  induction reqs generalizing initPool with
  | nil => exact Set.Subset.rfl
  | cons r rs ih =>
    rw [sequentialMarketplacePools_cons]
    refine Set.Subset.trans ?_ (ih _)
    by_cases hpos : ∃ q : Plat, 0 < bidOf initPool r q
    · rw [sequentialMarketplaceStep_of_exists_pos 0 initPool r hpos]
      rcases eq_or_ne p (marketplaceWinner (bidOf initPool r)) with rfl | hne
      · simpa only [Function.update_self] using Set.subset_insert r _
      · simp only [Function.update_of_ne hne, Set.Subset.rfl]
    · push Not at hpos
      rw [sequentialMarketplaceStep_of_forall_nonpos 0 initPool r hpos]
/-- Each platform's optimal RTV pool profit is nondecreasing across sequential request auctions. -/
theorem platformPoolProfit_le_sequentialMarketplacePools {Req Veh : Type*}
    [Fintype Req] [Fintype Veh] (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop)
    (vehPlat : Veh → Plat) (tripProfit : Finset Req → Veh → ℝ)
    (bidOf : (Plat → Set Req) → Req → Plat → ℝ) (initPool : Plat → Set Req)
    (reqs : List Req) (p : Plat) :
    platformPoolProfit TSet feasTV vehPlat tripProfit p (initPool p) ≤
      platformPoolProfit TSet feasTV vehPlat tripProfit p
        (sequentialMarketplacePools bidOf initPool reqs p) :=
  platformPoolProfit_mono TSet feasTV vehPlat tripProfit p
    (subset_sequentialMarketplacePools bidOf initPool reqs p)
/-- Sequential request auctions preserve single-homing pool disjointness: if `initPool` is pairwise
disjoint across platforms and `reqs` is duplicate-free and disjoint from `initPool`, then
`sequentialMarketplacePools` remains pairwise disjoint across platforms. -/
theorem disjoint_sequentialMarketplacePools {Req : Type*}
    (bidOf : (Plat → Set Req) → Req → Plat → ℝ) {initPool : Plat → Set Req}
    (hdisj : ∀ p₁ p₂ : Plat, p₁ ≠ p₂ → Disjoint (initPool p₁) (initPool p₂))
    {reqs : List Req} (hnodup : reqs.Nodup)
    (hfresh : ∀ r ∈ reqs, ∀ p : Plat, r ∉ initPool p) :
    ∀ p₁ p₂ : Plat, p₁ ≠ p₂ →
      Disjoint (sequentialMarketplacePools bidOf initPool reqs p₁)
        (sequentialMarketplacePools bidOf initPool reqs p₂) := by
  induction reqs generalizing initPool with
  | nil => exact hdisj
  | cons r rs ih =>
    obtain ⟨hr_not_rs, hrs_nodup⟩ := List.nodup_cons.mp hnodup
    rw [sequentialMarketplacePools_cons]
    refine ih ?_ hrs_nodup fun r' hr' p ↦ ?_
    · intro p₁ p₂ hne
      by_cases hpos : ∃ q : Plat, 0 < bidOf initPool r q
      · rw [sequentialMarketplaceStep_of_exists_pos 0 initPool r hpos]
        let w := marketplaceWinner (bidOf initPool r)
        refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        rcases eq_or_ne p₁ w with rfl | hne₁ <;> rcases eq_or_ne p₂ w with rfl | hne₂
        · exact hne rfl
        · simp only [w, Function.update_self, Function.update_of_ne hne₂,
            Set.mem_insert_iff] at hx₁ hx₂
          exact hx₁.elim (fun hxr ↦ hfresh r List.mem_cons_self p₂ (hxr ▸ hx₂))
            (fun hx₁' ↦ Set.disjoint_left.mp (hdisj _ p₂ hne) hx₁' hx₂)
        · simp only [w, Function.update_of_ne hne₁, Function.update_self,
            Set.mem_insert_iff] at hx₁ hx₂
          exact hx₂.elim (fun hxr ↦ hfresh r List.mem_cons_self p₁ (hxr ▸ hx₁))
            (fun hx₂' ↦ Set.disjoint_left.mp (hdisj p₁ _ hne) hx₁ hx₂')
        · simp only [w, Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hx₁ hx₂
          exact Set.disjoint_left.mp (hdisj p₁ p₂ hne) hx₁ hx₂
      · push Not at hpos
        rw [sequentialMarketplaceStep_of_forall_nonpos 0 initPool r hpos]; exact hdisj p₁ p₂ hne
    · have hr'_mem : r' ∈ r :: rs := List.mem_cons_of_mem r hr'
      have hr'_ne : r' ≠ r := fun heq ↦ hr_not_rs (heq ▸ hr')
      by_cases hpos : ∃ q : Plat, 0 < bidOf initPool r q
      · rw [sequentialMarketplaceStep_of_exists_pos 0 initPool r hpos]
        rcases eq_or_ne p (marketplaceWinner (bidOf initPool r)) with rfl | hne
        · simp only [Function.update_self, Set.mem_insert_iff, hr'_ne, false_or]
          exact hfresh r' hr'_mem _
        · simp only [Function.update_of_ne hne]; exact hfresh r' hr'_mem p
      · push Not at hpos
        rw [sequentialMarketplaceStep_of_forall_nonpos 0 initPool r hpos]; exact hfresh r' hr'_mem p

/-! ### 2. Platform revenue protection and single-request global VMT minimization -/

/-- Platform revenue protection when winning truthfully: when `1 < Fintype.card Plat` and `0 ≤ γ`,
whenever platform `i` wins under truthful bidding `(v_i, b_{-i})`, its information fee is bounded
above by `γ * v_i` and its net quasilinear utility is at least `(1 - γ) * v_i`. -/
theorem marketplace_winner_retains_share (hcard : 1 < Fintype.card Plat)
    {γ v_i : ℝ} (hγ : 0 ≤ γ) {b : Plat → ℝ} {i : Plat}
    (hwin : marketplaceWinner (Function.update b i v_i) = i) :
    marketplaceInfoFee γ (Function.update b i v_i) i ≤ γ * v_i ∧
      (1 - γ) * v_i ≤
        singleItemUtility marketplaceWinner (marketplaceInfoFee γ) v_i
          (Function.update b i v_i) i := by
  have hle : maxOtherBid b i ≤ v_i := by
    simpa only [maxOtherBid_update_self, Function.update_self] using
      maxOtherBid_le_of_marketplaceWinner hcard hwin
  have hmul : γ * maxOtherBid b i ≤ γ * v_i := mul_le_mul_of_nonneg_left hle hγ
  rw [singleItemUtility_of_eq hwin, marketplaceInfoFee_of_eq γ hwin, maxOtherBid_update_self]
  exact ⟨hmul, by linarith⟩

/-- At `defaultInfoRate` ($\gamma = 1 / 10$), a platform winning truthfully pays at most
`(1 / 10) * v_i` and retains at least `(9 / 10) * v_i` of its valuation. -/
theorem marketplace_winner_retains_nine_tenths (hcard : 1 < Fintype.card Plat)
    {v_i : ℝ} {b : Plat → ℝ} {i : Plat}
    (hwin : marketplaceWinner (Function.update b i v_i) = i) :
    marketplaceInfoFee defaultInfoRate (Function.update b i v_i) i ≤ (1 / 10) * v_i ∧
      (9 / 10) * v_i ≤
        singleItemUtility marketplaceWinner (marketplaceInfoFee defaultInfoRate)
          v_i (Function.update b i v_i) i := by
  obtain ⟨hfee, hret⟩ := marketplace_winner_retains_share hcard defaultInfoRate_pos.le hwin
  have h1 : defaultInfoRate * v_i = (1 / 10) * v_i := by rw [defaultInfoRate_def]
  have h9 : (1 - defaultInfoRate) * v_i = (9 / 10) * v_i := by rw [defaultInfoRate_def]; ring
  exact ⟨h1 ▸ hfee, h9 ▸ hret⟩

/-- Ex-post individual rationality under truthful marketplace bidding: when `1 < Fintype.card Plat`,
`0 ≤ γ ≤ 1`, and `0 ≤ v_i`, bidding truthfully guarantees platform `i` nonnegative net utility
against any rival bid profile `b`. -/
theorem marketplace_truthful_utility_nonneg (hcard : 1 < Fintype.card Plat)
    {γ v_i : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hv : 0 ≤ v_i) (b : Plat → ℝ) (i : Plat) :
    0 ≤ singleItemUtility marketplaceWinner (marketplaceInfoFee γ) v_i
      (Function.update b i v_i) i := by
  by_cases hwin : marketplaceWinner (Function.update b i v_i) = i
  · have hret := (marketplace_winner_retains_share hcard hγ₀ hwin).2
    have hnonneg : 0 ≤ (1 - γ) * v_i := mul_nonneg (sub_nonneg.mpr hγ₁) hv
    linarith
  · rw [singleItemUtility_of_ne hwin, marketplaceInfoFee_of_ne γ hwin, neg_zero]

/-- Specialization of `marketplace_truthful_utility_nonneg` to `marginalPoolValuation`: for every
request `r` and `0 ≤ γ ≤ 1`, truthful marginal-pool bidding guarantees nonnegative net utility
without any external valuation-sign assumption. -/
theorem marketplace_marginalPoolValuation_truthful_utility_nonneg {Req Veh : Type*}
    [Fintype Req] [Fintype Veh] (hcard : 1 < Fintype.card Plat) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop)
    (vehPlat : Veh → Plat) (tripProfit : Finset Req → Veh → ℝ) (pool : Plat → Set Req)
    (r : Req) (b : Plat → ℝ) (i : Plat) :
    0 ≤ singleItemUtility marketplaceWinner (marketplaceInfoFee γ)
      (marginalPoolValuation TSet feasTV vehPlat tripProfit pool r i)
      (Function.update b i (marginalPoolValuation TSet feasTV vehPlat tripProfit pool r i)) i :=
  marketplace_truthful_utility_nonneg hcard hγ₀ hγ₁
    (marginalPoolValuation_nonneg TSet feasTV vehPlat tripProfit pool r i) b i

/-- When a single customer request `r` is auctioned to initially empty platform pools under
constant speed `0 < vBar` and common pricing `P` with positive effective driver cost rate, if at
least one platform has strictly positive marginal valuation for serving `r`, `marketplaceWinner`
under truthful `marginalPoolValuation` bidding selects a platform maximizing marginal net profit
whose optimal vehicle minimizes total pickup-plus-trip VMT across all compatible vehicles in the
entire multi-platform market. -/
theorem marketplaceWinner_minimizes_singleRequest_vmt {Req Veh : Type*}
    [Fintype Req] [Fintype Veh] {TSet : Set (Finset Req)} (hTSet : ∀ T ∈ TSet, T.Nonempty)
    (feasTV : Finset Req → Veh → Prop) (vehPlat : Veh → Plat)
    (P : PlatformPricing) (reqDist : Req → ℝ) (vmt : Finset Req → Veh → ℝ) {vBar : ℝ}
    (hvBar : 0 < vBar) (hRate : 0 < P.driverDistRate + P.driverTimeRate / vBar) (r : Req)
    (hpos : 0 < maxBid
      (marginalPoolValuation TSet feasTV vehPlat (P.tripNetProfit reqDist vmt vBar)
        (fun _ ↦ ∅) r)) :
    let val := marginalPoolValuation TSet feasTV vehPlat (P.tripNetProfit reqDist vmt vBar)
      (fun _ ↦ ∅) r
    let w := marketplaceWinner val
    (∀ q : Plat, val q ≤ val w) ∧
      ∃ v_w : Veh, vehPlat v_w = w ∧ {r} ∈ TSet ∧ feasTV {r} v_w ∧
        P.tripNetProfit reqDist vmt vBar {r} v_w = val w ∧
        ∀ v : Veh, feasTV {r} v → vmt {r} v_w ≤ vmt {r} v := by
  intro val w
  have hw_max : ∀ q : Plat, val q ≤ val w := le_bid_marketplaceWinner val
  have hval_w_pos : 0 < val w := by
    change 0 < val (marketplaceWinner val); rwa [bid_marketplaceWinner_eq_maxBid val]
  have hval_eq : ∀ q : Plat,
      val q = platformPoolProfit TSet feasTV vehPlat (P.tripNetProfit reqDist vmt vBar) q {r} :=
    fun q ↦ marginalPoolValuation_eq_singleton_of_pool_empty TSet feasTV vehPlat
      (P.tripNetProfit reqDist vmt vBar) hTSet rfl r
  obtain ⟨m_w, hm_w, hprof_w, _⟩ := exists_optimal_profitAssignment
    (platformPoolSubgraph TSet feasTV vehPlat w {r}) (P.tripNetProfit reqDist vmt vBar)
  rw [← platformPoolProfit_def, ← hval_eq w] at hprof_w
  rcases (isFeasibleAssignment_platformPoolSubgraph_singleton_iff hTSet).mp hm_w with
    rfl | ⟨v_w, hvw_plat, hrT, hvw_feas, rfl⟩
  · rw [assignmentProfit_empty] at hprof_w; linarith
  · rw [assignmentProfit_singleton] at hprof_w
    refine ⟨hw_max, v_w, hvw_plat, hrT, hvw_feas, hprof_w, fun v hv_feas ↦ ?_⟩
    have hm_v : IsFeasibleAssignment
        (platformPoolSubgraph TSet feasTV vehPlat (vehPlat v) {r}) {({r}, v)} :=
      (isFeasibleAssignment_platformPoolSubgraph_singleton_iff hTSet).mpr
        (Or.inr ⟨v, rfl, hrT, hv_feas, rfl⟩)
    have hprof_le : P.tripNetProfit reqDist vmt vBar {r} v ≤
        P.tripNetProfit reqDist vmt vBar {r} v_w := by
      have hle₁ := le_maxAssignmentProfit_of_isFeasibleAssignment hm_v
        (P.tripNetProfit reqDist vmt vBar)
      rw [assignmentProfit_singleton, ← platformPoolProfit_def, ← hval_eq (vehPlat v)] at hle₁
      exact hle₁.trans ((hw_max (vehPlat v)).trans hprof_w.symm.le)
    have hrev : assignmentCustomerRevenue P reqDist vBar {({r}, v)} =
        assignmentCustomerRevenue P reqDist vBar {({r}, v_w)} := by
      rw [assignmentCustomerRevenue_def, Finset.sum_singleton,
        assignmentCustomerRevenue_def, Finset.sum_singleton]
    have hnet : assignmentNetProfit P reqDist vmt vBar {({r}, v)} ≤
        assignmentNetProfit P reqDist vmt vBar {({r}, v_w)} := by
      rwa [assignmentNetProfit_def, assignmentProfit_singleton,
        assignmentNetProfit_def, assignmentProfit_singleton]
    simpa only [assignmentVMT_singleton] using
      (assignmentNetProfit_le_iff_vmt_ge P reqDist vmt hvBar hRate hrev).mp hnet

/-- Under rescaled dominant-strategy bids `b p = val p / γ` (`0 < γ`) for a single request `r`
auctioned to initially empty pools, `marketplaceWinner` selects the exact same VMT-minimizing
platform and vehicle as under truthful bidding. -/
theorem marketplaceWinner_rescaled_minimizes_singleRequest_vmt {Req Veh : Type*}
    [Fintype Req] [Fintype Veh] {TSet : Set (Finset Req)} (hTSet : ∀ T ∈ TSet, T.Nonempty)
    (feasTV : Finset Req → Veh → Prop) (vehPlat : Veh → Plat)
    (P : PlatformPricing) (reqDist : Req → ℝ) (vmt : Finset Req → Veh → ℝ) {vBar γ : ℝ}
    (hvBar : 0 < vBar) (hRate : 0 < P.driverDistRate + P.driverTimeRate / vBar)
    (hγ : 0 < γ) (r : Req)
    (hpos : 0 < maxBid
      (marginalPoolValuation TSet feasTV vehPlat (P.tripNetProfit reqDist vmt vBar)
        (fun _ ↦ ∅) r)) :
    let val := marginalPoolValuation TSet feasTV vehPlat (P.tripNetProfit reqDist vmt vBar)
      (fun _ ↦ ∅) r
    let w := marketplaceWinner (fun p ↦ val p / γ)
    w = marketplaceWinner val ∧
      (∀ q : Plat, val q ≤ val w) ∧
      ∃ v_w : Veh, vehPlat v_w = w ∧ {r} ∈ TSet ∧ feasTV {r} v_w ∧
        P.tripNetProfit reqDist vmt vBar {r} v_w = val w ∧
        ∀ v : Veh, feasTV {r} v → vmt {r} v_w ≤ vmt {r} v := by
  intro val w
  have hw_eq : w = marketplaceWinner val := marketplaceWinner_div_gamma hγ val
  rw [hw_eq]
  exact ⟨rfl, marketplaceWinner_minimizes_singleRequest_vmt hTSet feasTV vehPlat P reqDist vmt
    hvBar hRate r hpos⟩

end ScaledMarketplaceMechanism

/-! ### 3. Capacity-4 NYC-priced 2-platform RTV counterexample at $\gamma = 1 / 10$ -/

/-- Complete capacity-4 candidate trip set on a single auctioned customer request `Fin 1`. -/
def counterexampleTripSet : Set (Finset (Fin 1)) :=
  {T | IsCapacityFeasibleTrip defaultVehicleCapacity T}
theorem counterexampleTripSet_def :
    counterexampleTripSet = {T | IsCapacityFeasibleTrip defaultVehicleCapacity T} := by
  unfold counterexampleTripSet; rfl
@[simp] theorem mem_counterexampleTripSet_iff {T : Finset (Fin 1)} :
    T ∈ counterexampleTripSet ↔ T = {0} := by
  rw [counterexampleTripSet_def, Set.mem_ofPred_eq, isCapacityFeasibleTrip_iff,
    defaultVehicleCapacity_def]
  refine ⟨fun ⟨⟨r, hr⟩, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨Finset.singleton_nonempty 0, by decide⟩⟩
  ext x; simp only [Finset.mem_singleton]
  exact ⟨fun _ ↦ Fin.eq_zero x, fun hx ↦ by rw [hx, ← Fin.eq_zero r]; exact hr⟩

/-- Compatibility relation on `Fin 1` and `Fin 2` in which both capacity-4 vehicles can serve the
single-rider trip `{0}`. -/
def counterexampleFeasTV (T : Finset (Fin 1)) (_ : Fin 2) : Prop := T ∈ counterexampleTripSet
theorem counterexampleFeasTV_def (T : Finset (Fin 1)) (v : Fin 2) :
    counterexampleFeasTV T v = (T ∈ counterexampleTripSet) := by unfold counterexampleFeasTV; rfl
@[simp] theorem counterexampleFeasTV_iff {T : Finset (Fin 1)} {v : Fin 2} :
    counterexampleFeasTV T v ↔ T = {0} := by
  rw [counterexampleFeasTV_def, mem_counterexampleTripSet_iff]
/-- Direct origin-destination travel distance of `1` mile for the auctioned request `0 : Fin 1`. -/
def counterexampleReqDist : Fin 1 → ℝ := fun _ ↦ 1
/-- Vehicle miles traveled in the 2-platform witness: vehicle `0` (on platform `0`) travels `2`
miles including pickup, while vehicle `1` (on platform `1`) travels `1` mile. -/
noncomputable def counterexampleVMT (T : Finset (Fin 1)) (v : Fin 2) : ℝ :=
  if T.Nonempty then (if v = 0 then 2 else 1) else 0
/-- True marginal request-pool valuation of each platform `p : Fin 2` for request `0 : Fin 1`
starting from empty pools under `nycSimulationPricing` at unit speed `vBar = 1`. -/
noncomputable def counterexampleValuation : Fin 2 → ℝ :=
  marginalPoolValuation counterexampleTripSet counterexampleFeasTV id
    (nycSimulationPricing.tripNetProfit counterexampleReqDist counterexampleVMT 1) (fun _ ↦ ∅) 0

private lemma counterexample_tripNetProfit_eval (v : Fin 2) :
    nycSimulationPricing.tripNetProfit counterexampleReqDist counterexampleVMT 1 {0} v =
      if v = 0 then 4138 / 1000 else 6069 / 1000 := by
  rw [PlatformPricing.tripNetProfit_def, PlatformPricing.tripCustomerRevenue_singleton,
    PlatformPricing.dedicatedFare_def, driverPayout_constSpeed, constSpeedTime_def]
  simp only [nycSimulationPricing_dedicatedMinFare, nycSimulationPricing_dedicatedBase,
    nycSimulationPricing_dedicatedDistRate, nycSimulationPricing_dedicatedTimeRate,
    nycSimulationPricing_driverDistRate, nycSimulationPricing_driverTimeRate,
    counterexampleReqDist, counterexampleVMT, Finset.singleton_nonempty, ↓reduceIte]
  fin_cases v <;> norm_num

private lemma counterexampleValuation_eval (p : Fin 2) :
    counterexampleValuation p = if p = 0 then 4138 / 1000 else 6069 / 1000 := by
  have hTSet : ∀ T ∈ counterexampleTripSet, T.Nonempty := fun T hT ↦
    mem_counterexampleTripSet_iff.mp hT ▸ Finset.singleton_nonempty 0
  rw [counterexampleValuation,
    marginalPoolValuation_eq_singleton_of_pool_empty _ _ _ _ hTSet
      (pool := fun _ : Fin 2 ↦ (∅ : Set (Fin 1))) (p := p) rfl 0,
    platformPoolProfit_def]
  apply le_antisymm
  · rw [maxAssignmentProfit_le_iff]; intro m hm
    rcases (isFeasibleAssignment_platformPoolSubgraph_singleton_iff hTSet).mp hm with
      rfl | ⟨v, hvp, _, _, rfl⟩
    · rw [assignmentProfit_empty]; fin_cases p <;> norm_num
    · have hveq : v = p := hvp; subst hveq
      simp only [assignmentProfit_singleton, counterexample_tripNetProfit_eval, le_rfl]
  · have hm : IsFeasibleAssignment
        (platformPoolSubgraph counterexampleTripSet counterexampleFeasTV id p {0}) {({0}, p)} :=
      (isFeasibleAssignment_platformPoolSubgraph_singleton_iff hTSet).mpr
        (Or.inr ⟨p, rfl, mem_counterexampleTripSet_iff.mpr rfl,
          counterexampleFeasTV_iff.mpr rfl, rfl⟩)
    have hle := le_maxAssignmentProfit_of_isFeasibleAssignment hm
      (nycSimulationPricing.tripNetProfit counterexampleReqDist counterexampleVMT 1)
    rwa [assignmentProfit_singleton, counterexample_tripNetProfit_eval] at hle

/-- Concrete 2-platform, capacity-4 RTV shared mobility market counterexample under
`nycSimulationPricing` and `defaultInfoRate` ($\gamma = 1 / 10$): platform `0` has marginal pool
valuation `4138 / 1000` and platform `1` has marginal pool valuation `6069 / 1000`; against
platform `1`'s truthful bid, platform `0` loses and earns `0` when bidding truthfully, whereas
overbidding `7` wins the request at fee `6069 / 10000` and achieves strictly higher net profit
`35311 / 10000`, refuting `IsSingleItemDSICOn` on `Set.Ici 0`. -/
theorem marketplace_defaultInfoRate_not_truthful_rtv_counterexample :
    (∀ T ∈ counterexampleTripSet, IsCapacityFeasibleTrip defaultVehicleCapacity T) ∧
    counterexampleValuation 0 = 4138 / 1000 ∧
    counterexampleValuation 1 = 6069 / 1000 ∧
    marketplaceWinner counterexampleValuation = 1 ∧
    singleItemUtility marketplaceWinner (marketplaceInfoFee defaultInfoRate)
      (counterexampleValuation 0)
      (Function.update counterexampleValuation 0 (counterexampleValuation 0)) 0 = 0 ∧
    singleItemUtility marketplaceWinner (marketplaceInfoFee defaultInfoRate)
      (counterexampleValuation 0)
      (Function.update counterexampleValuation 0 7) 0 = 35311 / 10000 ∧
    ¬ IsSingleItemDSICOn (ι := Fin 2) marketplaceWinner
        (marketplaceInfoFee defaultInfoRate) (Set.Ici 0) := by
  have hv₀ : counterexampleValuation 0 = 4138 / 1000 := by simp [counterexampleValuation_eval]
  have hv₁ : counterexampleValuation 1 = 6069 / 1000 := by simp [counterexampleValuation_eval]
  have hcard : 1 < Fintype.card (Fin 2) := by decide
  have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j ↦ by fin_cases j <;> simp
  have hmax_other : maxOtherBid counterexampleValuation 0 = 6069 / 1000 := by
    obtain ⟨j, hj, heq⟩ := exists_ne_bid_eq_maxOtherBid hcard counterexampleValuation 0
    rcases hfin2 j with rfl | rfl
    · exact (hj rfl).elim
    · rw [← heq, hv₁]
  have hwin_true : marketplaceWinner counterexampleValuation = 1 :=
    marketplaceWinner_eq_of_gt fun j hj ↦ (hfin2 j).elim
      (fun h0 ↦ by rw [h0, hv₀, hv₁]; norm_num) (fun h1 ↦ (hj h1).elim)
  have hu_true : singleItemUtility marketplaceWinner (marketplaceInfoFee defaultInfoRate)
      (counterexampleValuation 0)
      (Function.update counterexampleValuation 0 (counterexampleValuation 0)) 0 = 0 := by
    rw [Function.update_eq_self]
    have hne : marketplaceWinner counterexampleValuation ≠ 0 := by rw [hwin_true]; decide
    rw [singleItemUtility_of_ne hne, marketplaceInfoFee_of_ne _ hne, neg_zero]
  have hwin_dev : marketplaceWinner (Function.update counterexampleValuation 0 7) = 0 := by
    apply marketplaceWinner_eq_self_of_gt_maxOtherBid hcard
    rw [maxOtherBid_update_self, Function.update_self, hmax_other]; norm_num
  have hu_dev : singleItemUtility marketplaceWinner (marketplaceInfoFee defaultInfoRate)
      (counterexampleValuation 0) (Function.update counterexampleValuation 0 7) 0 =
      35311 / 10000 := by
    rw [singleItemUtility_of_eq hwin_dev, marketplaceInfoFee_of_eq _ hwin_dev,
      maxOtherBid_update_self, hmax_other, defaultInfoRate_def, hv₀]; norm_num
  have hnot_dsic : ¬ IsSingleItemDSICOn (ι := Fin 2) marketplaceWinner
      (marketplaceInfoFee defaultInfoRate) (Set.Ici 0) := fun hdsic ↦ by
    have hmem : ∀ j : Fin 2, counterexampleValuation j ∈ Set.Ici (0 : ℝ) :=
      marginalPoolValuation_mem_Ici _ _ _ _ _ _
    have hineq := (isSingleItemDSICOn_iff.mp hdsic) 0 (counterexampleValuation 0)
      (hmem 0) counterexampleValuation hmem 7 (Set.mem_Ici.mpr (by norm_num))
    linarith
  exact ⟨fun _ hT ↦ hT, hv₀, hv₁, hwin_true, hu_true, hu_dev, hnot_dsic⟩

/-! ### 4. Sharp $\gamma = 1$ truthfulness equivalence, rescaled equilibrium, and VCG bridge -/

section RepairedMarketplaceCharacterization

variable {Plat : Type*} [Fintype Plat] [Nonempty Plat] [LinearOrder Plat]

/-- Universal upper bound on marketplace single-item utility under `marketplaceInfoFee γ`: at any
bid profile `b`, platform `i`'s utility is at most `max (v_i - γ * maxOtherBid b i) 0`. -/
theorem marketplace_utility_le_max (γ v_i : ℝ) (b : Plat → ℝ) (i : Plat) :
    singleItemUtility marketplaceWinner (marketplaceInfoFee γ) v_i b i ≤
      max (v_i - γ * maxOtherBid b i) 0 := by
  by_cases hwin : marketplaceWinner b = i
  · rw [singleItemUtility_of_eq hwin, marketplaceInfoFee_of_eq γ hwin]; exact le_max_left _ _
  · rw [singleItemUtility_of_ne hwin, marketplaceInfoFee_of_ne γ hwin, neg_zero]
    exact le_max_right _ _

/-- Exact indirect utility of the rescaled bid `v_i / γ`: when `1 < Fintype.card Plat` and
`0 < γ`, bidding `v_i / γ` achieves exact utility `max (v_i - γ * maxOtherBid b i) 0` regardless
of tie-breaking. -/
theorem marketplace_rescaled_utility_eq_max (hcard : 1 < Fintype.card Plat) {γ : ℝ} (hγ : 0 < γ)
    (v_i : ℝ) (b : Plat → ℝ) (i : Plat) :
    singleItemUtility marketplaceWinner (marketplaceInfoFee γ) v_i
      (Function.update b i (v_i / γ)) i = max (v_i - γ * maxOtherBid b i) 0 := by
  by_cases hwin : marketplaceWinner (Function.update b i (v_i / γ)) = i
  · have hle : maxOtherBid b i ≤ v_i / γ := by
      simpa only [maxOtherBid_update_self, Function.update_self] using
        maxOtherBid_le_of_marketplaceWinner hcard hwin
    have hmul : γ * maxOtherBid b i ≤ v_i := by
      have h1 := mul_le_mul_of_nonneg_left hle hγ.le; rwa [mul_div_cancel₀ v_i hγ.ne'] at h1
    rw [singleItemUtility_of_eq hwin, marketplaceInfoFee_of_eq γ hwin, maxOtherBid_update_self,
      max_eq_left (sub_nonneg.mpr hmul)]
  · have hle : v_i / γ ≤ maxOtherBid b i := by
      simpa only [maxOtherBid_update_self, Function.update_self] using
        le_maxOtherBid_of_marketplaceWinner_ne hcard hwin
    have hmul : v_i ≤ γ * maxOtherBid b i := by
      have h1 := mul_le_mul_of_nonneg_left hle hγ.le; rwa [mul_div_cancel₀ v_i hγ.ne'] at h1
    rw [singleItemUtility_of_ne hwin, marketplaceInfoFee_of_ne γ hwin, neg_zero,
      max_eq_right (sub_nonpos.mpr hmul)]

/-- For `1 < Fintype.card Plat` and `0 < γ`, bidding `v_i / γ` is weakly dominant on `ℝ` in
`(marketplaceWinner, marketplaceInfoFee γ)`. -/
theorem isDominantBid_marketplace_rescaled (hcard : 1 < Fintype.card Plat) {γ : ℝ} (hγ : 0 < γ)
    (i : Plat) (v_i : ℝ) :
    IsDominantBid (ι := Plat) marketplaceWinner (marketplaceInfoFee γ) i v_i (v_i / γ) := by
  rw [isDominantBid_iff]; intro b b'_i; rw [marketplace_rescaled_utility_eq_max hcard hγ]
  simpa only [maxOtherBid_update_self] using
    marketplace_utility_le_max γ v_i (Function.update b i b'_i) i

/-- Rescaled dominant-strategy equilibrium and revenue equivalence for `0 < γ`: with at least two
competing platforms and any nonnegative valuation profile `v`, bidding `v i / γ` is weakly dominant
both on `Set.Ici 0` and on `ℝ` for every platform `i`, selects `marketplaceWinner v`, and yields
the classical Vickrey payment `vickreyPay v i`. -/
theorem marketplace_rescaled_dominant_equilibrium (hcard : 1 < Fintype.card Plat)
    {γ : ℝ} (hγ : 0 < γ) {v : Plat → ℝ} (hv : ∀ i : Plat, 0 ≤ v i) :
    (∀ i : Plat,
      IsDominantBidOn (ι := Plat) marketplaceWinner (marketplaceInfoFee γ)
        (Set.Ici 0) i (v i) (v i / γ)) ∧
    (∀ i : Plat,
      IsDominantBid (ι := Plat) marketplaceWinner (marketplaceInfoFee γ)
        i (v i) (v i / γ)) ∧
    marketplaceWinner (fun j ↦ v j / γ) = marketplaceWinner v ∧
    (∀ i : Plat, marketplaceInfoFee γ (fun j ↦ v j / γ) i = vickreyPay v i) := by
  refine ⟨fun i ↦ (isDominantBid_marketplace_rescaled hcard hγ i (v i)).isDominantBidOn
      (Set.mem_Ici.mpr (div_nonneg (hv i) hγ.le)),
    fun i ↦ isDominantBid_marketplace_rescaled hcard hγ i (v i),
    marketplaceWinner_div_gamma hγ v, fun i ↦ ?_⟩
  rw [marketplaceInfoFee_apply, marketplaceWinner_div_gamma hγ, marketplaceWinner_apply,
    maxOtherBid_div_gamma hcard hγ, vickreyPay_apply]
  by_cases hwin : highestBidder v = i
  · simp only [hwin, ↓reduceIte, mul_div_cancel₀ _ hγ.ne']
  · simp only [hwin, ↓reduceIte]

/-- Sharp failure of truthful dominant-strategy incentive compatibility on `Set.Ici 0` whenever
`γ ≠ 1`: with at least two competing platforms, platforms profit from overbidding when `γ < 1` and
from underbidding when `1 < γ`. -/
theorem marketplace_not_truthful_of_gamma_ne_one (hcard : 1 < Fintype.card Plat)
    {γ : ℝ} (hγ : γ ≠ 1) :
    ¬ IsSingleItemDSICOn (ι := Plat) marketplaceWinner (marketplaceInfoFee γ) (Set.Ici 0) := by
  intro hdsic; rw [isSingleItemDSICOn_iff] at hdsic
  obtain ⟨i⟩ := ‹Nonempty Plat›
  let b : Plat → ℝ := fun _ ↦ 1
  have hb_mem : ∀ j, b j ∈ Set.Ici (0 : ℝ) := fun _ ↦ Set.mem_Ici.mpr zero_le_one
  rcases lt_or_gt_of_ne hγ with hlt | hgt
  · let v_i : ℝ := (max γ 0 + 1) / 2
    have hmax_nonneg : 0 ≤ max γ 0 := le_max_right γ 0
    have hmax_lt_one : max γ 0 < 1 := max_lt hlt zero_lt_one
    have hv_mem : v_i ∈ Set.Ici (0 : ℝ) := by change 0 ≤ (max γ 0 + 1) / 2; linarith
    have hv_lt_one : v_i < 1 := by change (max γ 0 + 1) / 2 < 1; linarith
    have hγ_lt_v : γ < v_i := by
      have h1 : γ ≤ max γ 0 := le_max_left γ 0; change γ < (max γ 0 + 1) / 2; linarith
    have hineq := hdsic i v_i hv_mem b hb_mem 2 (Set.mem_Ici.mpr (by norm_num))
    have hlose : marketplaceWinner (Function.update b i v_i) ≠ i := by
      apply marketplaceWinner_ne_self_of_lt_maxOtherBid hcard
      simpa only [Function.update_self, maxOtherBid_update_self, b, maxOtherBid_const hcard] using
        hv_lt_one
    have hwin : marketplaceWinner (Function.update b i 2) = i := by
      apply marketplaceWinner_eq_self_of_gt_maxOtherBid hcard
      simp only [Function.update_self, maxOtherBid_update_self, b, maxOtherBid_const hcard]
      norm_num
    rw [singleItemUtility_of_eq hwin, marketplaceInfoFee_of_eq γ hwin,
      singleItemUtility_of_ne hlose, marketplaceInfoFee_of_ne γ hlose] at hineq
    simp only [maxOtherBid_update_self, b, maxOtherBid_const hcard, mul_one, neg_zero] at hineq
    linarith
  · let v_i : ℝ := (1 + γ) / 2
    have hv_mem : v_i ∈ Set.Ici (0 : ℝ) := by change 0 ≤ (1 + γ) / 2; linarith
    have hone_lt_v : 1 < v_i := by change 1 < (1 + γ) / 2; linarith
    have hv_lt_γ : v_i < γ := by change (1 + γ) / 2 < γ; linarith
    have hineq := hdsic i v_i hv_mem b hb_mem 0 (Set.mem_Ici.mpr le_rfl)
    have hwin : marketplaceWinner (Function.update b i v_i) = i := by
      apply marketplaceWinner_eq_self_of_gt_maxOtherBid hcard
      simpa only [Function.update_self, maxOtherBid_update_self, b, maxOtherBid_const hcard] using
        hone_lt_v
    have hlose : marketplaceWinner (Function.update b i 0) ≠ i := by
      apply marketplaceWinner_ne_self_of_lt_maxOtherBid hcard
      simp only [Function.update_self, maxOtherBid_update_self, b, maxOtherBid_const hcard]
      exact zero_lt_one
    rw [singleItemUtility_of_ne hlose, marketplaceInfoFee_of_ne γ hlose,
      singleItemUtility_of_eq hwin, marketplaceInfoFee_of_eq γ hwin] at hineq
    simp only [maxOtherBid_update_self, b, maxOtherBid_const hcard, mul_one, neg_zero] at hineq
    linarith

/-- Sharp truthfulness characterization on `Set.Ici 0`: with at least two competing platforms,
truthful bidding in the $\gamma$-scaled second-price marketplace mechanism is dominant-strategy
incentive compatible on nonnegative valuations if and only if $\gamma = 1$. -/
theorem marketplace_truthful_iff_gamma_eq_one (hcard : 1 < Fintype.card Plat) (γ : ℝ) :
    IsSingleItemDSICOn (ι := Plat) marketplaceWinner (marketplaceInfoFee γ) (Set.Ici 0) ↔
      γ = 1 := by
  refine ⟨fun h ↦ by_contra fun hne ↦ marketplace_not_truthful_of_gamma_ne_one hcard hne h, ?_⟩
  rintro rfl; rw [marketplaceWinner_def, marketplaceInfoFee_one]
  exact isSingleItemDSICOn_vickrey_Ici hcard

/-- Sharp unrestricted truthfulness characterization on `ℝ`: with at least two competing platforms,
truthful bidding in `(marketplaceWinner, marketplaceInfoFee γ)` is dominant-strategy incentive
compatible on `ℝ` if and only if $\gamma = 1$. -/
theorem marketplace_truthful_unrestricted_iff_gamma_eq_one (hcard : 1 < Fintype.card Plat)
    (γ : ℝ) :
    IsSingleItemDSIC (ι := Plat) marketplaceWinner (marketplaceInfoFee γ) ↔ γ = 1 := by
  refine ⟨fun h ↦ (marketplace_truthful_iff_gamma_eq_one hcard γ).mp
    (h.isSingleItemDSICOn (Set.Ici 0)), ?_⟩
  rintro rfl; rw [marketplaceWinner_def, marketplaceInfoFee_one]
  exact isSingleItemDSIC_vickrey hcard

/-- Bridge from the unit-rate marketplace mechanism `(marketplaceWinner, marketplaceInfoFee 1)` to
the general VCG Clarke-pivot direct revelation mechanism: against nonnegative rival bids, both the
information fee and quasilinear utility coincide identically with the Clarke pivot mechanism on
`singleItemProfile b`. -/
theorem marketplace_vickrey_clarke_bridge (hcard : 1 < Fintype.card Plat)
    (v_i : ℝ) {b : Plat → ℝ} {i : Plat} (hb : ∀ j ≠ i, 0 ≤ b j) :
    clarkePayment singleItemWelfareAlloc (singleItemProfile b) i = marketplaceInfoFee 1 b i ∧
      quasilinearUtility singleItemWelfareAlloc (clarkePayment singleItemWelfareAlloc)
          (singleItemVal v_i i) (singleItemProfile b) i =
        singleItemUtility marketplaceWinner (marketplaceInfoFee 1) v_i b i := by
  rw [marketplaceWinner_def, marketplaceInfoFee_one]
  exact ⟨clarkePayment_singleItemProfile_eq_vickreyPay hcard hb,
    quasilinearUtility_clarkePayment_singleItemProfile hcard v_i hb⟩

end RepairedMarketplaceCharacterization

end Papers.arxiv_2204_03616
