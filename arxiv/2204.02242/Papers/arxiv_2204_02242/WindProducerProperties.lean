module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eike Cramer, Leonard Paeleke, Alexander
   Mitsos, and Manuel Dahmen, "Normalizing Flow-based Day-Ahead Wind Power Scenario Generation for
   Profitable and Reliable Delivery Commitments by Wind Farm Operators", arXiv:2204.02242 (v2),
   https://arxiv.org/abs/2204.02242. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02242.WindProducerModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Properties, Discrepancy Counterexamples, and Non-Vacuity Witnesses for Problem `(WP)`

Simultaneous charging/discharging elimination, strict active-deficit impossibility, surplus-hour
sharpness witness, negative-price zero-bid dominance, revenue upper bound, source statement
discrepancy counterexamples, and intended-domain non-vacuity witnesses on Table 2 `paperSpec`
for Problem `(WP)` in Section 5.1 of Cramer, Paeleke, Mitsos, and Dahmen (`arXiv:2204.02242v2`).

All declarations live in `namespace Papers.arxiv_2204_02242` and use only standard Lean axioms.

## Main declarations

- Simultaneous charging/discharging & negative-price dominance: `HasNoSimultaneousChargeDischarge`,
  `elimSimultaneous`, `isFeasible_elimSimultaneous`,
  `hasNoSimultaneousChargeDischarge_elimSimultaneous`, `objective_le_elimSimultaneous`,
  `objective_lt_elimSimultaneous_of_active_simultaneous`, `exists_isOptimal_noSimultaneous`,
  `IsOptimal.no_simultaneous_of_pos_negImb`, `exists_isOptimal_with_simultaneous_on_paperSpec`,
  `zeroNegPriceBids`, `isFeasible_zeroNegPriceBids`, `objective_le_zeroNegPriceBids`,
  `IsOptimal.bid_eq_zero_of_price_neg`, `objective_le_revenue_upper_bound`.
- Source statement discrepancy counterexamples (`ms.tex` Eq. `(WP)`, lines 380–404):
  `IsBaseWPFeasible`, `IsLiteralWPFeasible`, `IsLiteralUnsummedWPFeasible`,
  `erratum_wp_le_allows_zero_penalty_deficit`, `erratum_wp_le_infeasible_on_surplus`.
- Table 2 (, lines 424–447) non-vacuity witnesses: `examplePrice`,
  `exampleProd`, `exampleSpec`, `isWellPosed_exampleSpec`, `exampleActivePlan`,
  `isFeasible_exampleActivePlan`, `exists_isOptimal_exampleSpec`.
-/

public section

namespace Papers.arxiv_2204_02242

/-! ### Section 1: No Simultaneous Charging/Discharging and Negative-Price Dominance -/

/-- Complementarity property stating the storage never simultaneously charges and discharges. -/
def HasNoSimultaneousChargeDischarge {nS nT nQ : ℕ} (x : BiddingPlan nS nT nQ) : Prop :=
  ∀ s t q, x.pIn s t q = 0 ∨ x.pOut s t q = 0

/-- Definitional unfolding of `HasNoSimultaneousChargeDischarge`. -/
theorem hasNoSimultaneousChargeDischarge_def {nS nT nQ : ℕ} (x : BiddingPlan nS nT nQ) :
    HasNoSimultaneousChargeDischarge x = ∀ s t q, x.pIn s t q = 0 ∨ x.pOut s t q = 0 := by
  simp only [HasNoSimultaneousChargeDischarge]

/-- Simultaneous-operation elimination transform: subtracts `a = min pIn (pOut / η^2)` from `pIn`
and `η^2 * a` from `pOut` at every `(s, t, q)`, preserving `soc` identically while increasing
delivered energy by `δ_q * (1 - η^2) * a`, and tightens `negImb`. -/
noncomputable def elimSimultaneous {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x : BiddingPlan nS nT nQ) : BiddingPlan nS nT nQ where
  bid := x.bid
  pIn s t q := x.pIn s t q - min (x.pIn s t q) (x.pOut s t q / spec.η ^ 2)
  pOut s t q := x.pOut s t q - spec.η ^ 2 * min (x.pIn s t q) (x.pOut s t q / spec.η ^ 2)
  soc := x.soc
  negImb s t := max 0 (shortfall spec (spec.prod s) x.bid
    (fun t' q' ↦ x.pIn s t' q' - min (x.pIn s t' q') (x.pOut s t' q' / spec.η ^ 2))
    (fun t' q' ↦ x.pOut s t' q' - spec.η ^ 2 * min (x.pIn s t' q') (x.pOut s t' q' / spec.η ^ 2)) t)

private lemma socDelta_elimSimultaneous_eq {η δq pIn pOut : ℝ} (hη : η ≠ 0) :
    socDelta η δq (pIn - min pIn (pOut / η ^ 2)) (pOut - η ^ 2 * min pIn (pOut / η ^ 2)) =
    socDelta η δq pIn pOut := by simp only [socDelta_def]; field_simp; ring

private lemma netDischarge_elimSimultaneous_sub {η pIn pOut : ℝ} :
    ((pOut - η ^ 2 * min pIn (pOut / η ^ 2)) - (pIn - min pIn (pOut / η ^ 2))) - (pOut - pIn) =
    (1 - η ^ 2) * min pIn (pOut / η ^ 2) := by ring

private lemma shortfall_elimSimultaneous_le {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    {x : BiddingPlan nS nT nQ} (hx : IsFeasible spec x) (s : Fin nS) (t : Fin nT) :
    shortfall spec (spec.prod s) (elimSimultaneous spec x).bid
      ((elimSimultaneous spec x).pIn s) ((elimSimultaneous spec x).pOut s) t ≤
      shortfall spec (spec.prod s) x.bid (x.pIn s) (x.pOut s) t := by
  simp only [shortfall_def, deliveredEnergy_def, elimSimultaneous]
  have hsum : ∑ q : Fin nQ, (spec.prod s t q + x.pOut s t q - x.pIn s t q) ≤
      ∑ q : Fin nQ, (spec.prod s t q +
        (x.pOut s t q - spec.η ^ 2 * min (x.pIn s t q) (x.pOut s t q / spec.η ^ 2)) -
        (x.pIn s t q - min (x.pIn s t q) (x.pOut s t q / spec.η ^ 2))) := by
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have ha : 0 ≤ min (x.pIn s t q) (x.pOut s t q / spec.η ^ 2) :=
      le_min ((hx.stage2 s).pIn_nonneg t q)
        (div_nonneg ((hx.stage2 s).pOut_nonneg t q) (sq_nonneg spec.η))
    have h1 : 0 ≤ 1 - spec.η ^ 2 := by nlinarith [hspec.η_pos, hspec.η_lt_one]
    nlinarith [netDischarge_elimSimultaneous_sub (η := spec.η) (pIn := x.pIn s t q)
      (pOut := x.pOut s t q)]
  linarith [mul_le_mul_of_nonneg_left hsum (le_of_lt hspec.δq_pos)]

private lemma shortfall_elimSimultaneous_lt {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    {x : BiddingPlan nS nT nQ} (hx : IsFeasible spec x) {s : Fin nS} {t : Fin nT} {q₀ : Fin nQ}
    (hpIn : 0 < x.pIn s t q₀) (hpOut : 0 < x.pOut s t q₀) :
    shortfall spec (spec.prod s) (elimSimultaneous spec x).bid
      ((elimSimultaneous spec x).pIn s) ((elimSimultaneous spec x).pOut s) t <
      shortfall spec (spec.prod s) x.bid (x.pIn s) (x.pOut s) t := by
  simp only [shortfall_def, deliveredEnergy_def, elimSimultaneous]
  have hηsq : 0 < spec.η ^ 2 := sq_pos_of_pos hspec.η_pos
  have h1 : 0 < 1 - spec.η ^ 2 := by nlinarith [hspec.η_pos, hspec.η_lt_one]
  have hsum : ∑ q : Fin nQ, (spec.prod s t q + x.pOut s t q - x.pIn s t q) <
      ∑ q : Fin nQ, (spec.prod s t q +
        (x.pOut s t q - spec.η ^ 2 * min (x.pIn s t q) (x.pOut s t q / spec.η ^ 2)) -
        (x.pIn s t q - min (x.pIn s t q) (x.pOut s t q / spec.η ^ 2))) := by
    refine Finset.sum_lt_sum (fun q _ ↦ ?_) ⟨q₀, Finset.mem_univ _, ?_⟩
    · have ha : 0 ≤ min (x.pIn s t q) (x.pOut s t q / spec.η ^ 2) :=
        le_min ((hx.stage2 s).pIn_nonneg t q)
          (div_nonneg ((hx.stage2 s).pOut_nonneg t q) (le_of_lt hηsq))
      nlinarith [netDischarge_elimSimultaneous_sub (η := spec.η) (pIn := x.pIn s t q)
        (pOut := x.pOut s t q)]
    · have ha_pos : 0 < min (x.pIn s t q₀) (x.pOut s t q₀ / spec.η ^ 2) :=
        lt_min hpIn (div_pos hpOut hηsq)
      nlinarith [netDischarge_elimSimultaneous_sub (η := spec.η) (pIn := x.pIn s t q₀)
        (pOut := x.pOut s t q₀)]
  linarith [mul_lt_mul_of_pos_left hsum hspec.δq_pos]

/-- `elimSimultaneous` preserves feasibility in Problem `(WP)`. -/
theorem isFeasible_elimSimultaneous {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) {x : BiddingPlan nS nT nQ} (hx : IsFeasible spec x) :
    IsFeasible spec (elimSimultaneous spec x) where
  bid_nonneg := hx.bid_nonneg
  bid_le_bidMax := hx.bid_le_bidMax
  stage2 s :=
    { soc_recurrence := fun t q ↦ by
        change x.soc s t q = prevSoc spec.soc0 (x.soc s) t q +
          socDelta spec.η spec.δq (x.pIn s t q - min (x.pIn s t q) (x.pOut s t q / spec.η ^ 2))
            (x.pOut s t q - spec.η ^ 2 * min (x.pIn s t q) (x.pOut s t q / spec.η ^ 2))
        rw [socDelta_elimSimultaneous_eq (ne_of_gt hspec.η_pos)]
        exact (hx.stage2 s).soc_recurrence t q
      soc_terminal := (hx.stage2 s).soc_terminal
      shortfall_le_negImb := fun _ ↦ le_max_right _ _
      negImb_nonneg := fun _ ↦ le_max_left _ _
      pIn_nonneg := fun _ _ ↦ sub_nonneg.mpr (min_le_left _ _)
      pIn_le_rateMax := fun t q ↦ le_trans (sub_le_self _ (le_min ((hx.stage2 s).pIn_nonneg t q)
        (div_nonneg ((hx.stage2 s).pOut_nonneg t q) (sq_nonneg spec.η))))
        ((hx.stage2 s).pIn_le_rateMax t q)
      pOut_nonneg := fun _ _ ↦ by
        have hηsq : 0 < spec.η ^ 2 := sq_pos_of_pos hspec.η_pos
        exact sub_nonneg.mpr (le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
          (le_of_lt hηsq)) (le_of_eq (mul_div_cancel₀ _ (ne_of_gt hηsq))))
      pOut_le_rateMax := fun t q ↦ le_trans (sub_le_self _ (mul_nonneg (sq_nonneg spec.η)
        (le_min ((hx.stage2 s).pIn_nonneg t q)
          (div_nonneg ((hx.stage2 s).pOut_nonneg t q) (sq_nonneg spec.η)))))
        ((hx.stage2 s).pOut_le_rateMax t q)
      soc_nonneg := (hx.stage2 s).soc_nonneg
      soc_le_socMax := (hx.stage2 s).soc_le_socMax }

/-- `elimSimultaneous spec x` has no simultaneous charging and discharging. -/
theorem hasNoSimultaneousChargeDischarge_elimSimultaneous {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec) (x : BiddingPlan nS nT nQ) :
    HasNoSimultaneousChargeDischarge (elimSimultaneous spec x) := by
  intro s t q; dsimp only [elimSimultaneous]
  rcases le_total (x.pIn s t q) (x.pOut s t q / spec.η ^ 2) with h | h
  · left; rw [min_eq_left h, sub_self]
  · right; rw [min_eq_right h, mul_div_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hspec.η_pos)), sub_self]

/-- `elimSimultaneous` never decreases the `(WP)` objective. -/
theorem objective_le_elimSimultaneous {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) {x : BiddingPlan nS nT nQ} (hx : IsFeasible spec x) :
    objective spec x ≤ objective spec (elimSimultaneous spec x) :=
  objective_le_of_same_bid_negImb_le hspec rfl fun s t ↦
    max_le ((hx.stage2 s).negImb_nonneg t)
      (le_trans (shortfall_elimSimultaneous_le hspec hx s t) ((hx.stage2 s).shortfall_le_negImb t))

/-- Strict objective improvement from eliminating simultaneous charging and discharging in an
active deficit hour (`0 < negImb s t`) with positive scenario probability and nonzero price. -/
theorem objective_lt_elimSimultaneous_of_active_simultaneous {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    {x : BiddingPlan nS nT nQ} (hx : IsFeasible spec x) {s₀ : Fin nS} {t₀ : Fin nT} {q₀ : Fin nQ}
    (hprob : 0 < spec.prob s₀) (hprice : spec.price t₀ ≠ 0) (himb : 0 < x.negImb s₀ t₀)
    (hpIn : 0 < x.pIn s₀ t₀ q₀) (hpOut : 0 < x.pOut s₀ t₀ q₀) :
    objective spec x < objective spec (elimSimultaneous spec x) := by
  have hle_all : ∀ s t, (elimSimultaneous spec x).negImb s t ≤ x.negImb s t := fun s t ↦
    max_le ((hx.stage2 s).negImb_nonneg t)
      (le_trans (shortfall_elimSimultaneous_le hspec hx s t) ((hx.stage2 s).shortfall_le_negImb t))
  have hlt_at : (elimSimultaneous spec x).negImb s₀ t₀ < x.negImb s₀ t₀ :=
    max_lt himb (lt_of_lt_of_le (shortfall_elimSimultaneous_lt hspec hx hpIn hpOut)
      ((hx.stage2 s₀).shortfall_le_negImb t₀))
  rw [objective_def, objective_def]
  have hbid_eq : (elimSimultaneous spec x).bid = x.bid := rfl; rw [hbid_eq]
  refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨t₀, Finset.mem_univ _, ?_⟩
  · have hcoef : 0 ≤ spec.ω * |spec.price t| := mul_nonneg (le_of_lt hspec.ω_pos) (abs_nonneg _)
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hle_all s t) (hspec.prob_nonneg s)
    linarith [mul_le_mul_of_nonneg_left hsum hcoef]
  · have hcoef : 0 < spec.ω * |spec.price t₀| := mul_pos hspec.ω_pos (abs_pos.mpr hprice)
    have hsum := Finset.sum_lt_sum
      (fun s (_ : s ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_left (hle_all s t₀) (hspec.prob_nonneg s))
      ⟨s₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt_at hprob⟩
    linarith [mul_lt_mul_of_pos_left hsum hcoef]

/-- Every well-posed instance of `(WP)` admits a global optimum without simultaneous storage use. -/
theorem exists_isOptimal_noSimultaneous {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) :
    ∃ x : BiddingPlan nS nT nQ, IsOptimal spec x ∧ HasNoSimultaneousChargeDischarge x := by
  obtain ⟨xStar, hxStar⟩ := exists_isOptimal hspec
  exact ⟨elimSimultaneous spec xStar,
    ⟨isFeasible_elimSimultaneous hspec hxStar.1, fun x hx ↦
      le_trans (hxStar.2 x hx) (objective_le_elimSimultaneous hspec hxStar.1)⟩,
    hasNoSimultaneousChargeDischarge_elimSimultaneous hspec xStar⟩

/-- At any optimal solution of `(WP)`, simultaneous charging and discharging cannot occur in any
`(s, t)` with `π_s > 0`, `λ^D_t ≠ 0`, and `Δ^-_{s,t} > 0`. -/
theorem IsOptimal.no_simultaneous_of_pos_negImb {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    {x : BiddingPlan nS nT nQ} (hx : IsOptimal spec x) {s : Fin nS} {t : Fin nT}
    (hprob : 0 < spec.prob s) (hprice : spec.price t ≠ 0) (himb : 0 < x.negImb s t)
    (q : Fin nQ) : x.pIn s t q = 0 ∨ x.pOut s t q = 0 := by
  by_contra h; push Not at h
  have hpIn : 0 < x.pIn s t q := lt_of_le_of_ne ((hx.1.stage2 s).pIn_nonneg t q) (Ne.symm h.1)
  have hpOut : 0 < x.pOut s t q := lt_of_le_of_ne ((hx.1.stage2 s).pOut_nonneg t q) (Ne.symm h.2)
  linarith [objective_lt_elimSimultaneous_of_active_simultaneous hspec hx.1 hprob hprice himb
    hpIn hpOut, hx.2 (elimSimultaneous spec x) (isFeasible_elimSimultaneous hspec hx.1)]

/-- Sharpness witness for the simultaneous charging/discharging remark (Section 5.1): on `paperSpec`
with negative prices (`-10`) and surplus wind (`50` MW), there exists a globally optimal schedule
with strictly positive simultaneous charging and discharging everywhere. -/
theorem exists_isOptimal_with_simultaneous_on_paperSpec :
    let spec := paperSpec 1 (fun _ ↦ -10) (fun _ _ _ ↦ 50)
    IsWellPosed spec ∧ ∃ x : BiddingPlan 1 24 4,
      IsOptimal spec x ∧ ∀ s t q, 0 < x.pIn s t q ∧ 0 < x.pOut s t q := by
  dsimp only; set spec := paperSpec 1 (fun _ ↦ -10) (fun _ _ _ ↦ 50)
  have hspec : IsWellPosed spec := isWellPosed_paperSpec Nat.one_pos _ _
  let x : BiddingPlan 1 24 4 :=
    ⟨fun _ ↦ 0, fun _ _ _ ↦ 1, fun _ _ _ ↦ (91 / 100) ^ 2, fun _ _ _ ↦ 25 / 2, fun _ _ ↦ 0⟩
  refine ⟨hspec, x, ⟨⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num [spec, x], fun _ ↦
    ⟨fun _ _ ↦ by simp only [x, spec, prevSoc_def, socDelta_def, paperSpec_soc0, paperSpec_η,
                    paperSpec_δq, BiddingPlan.scenarioPlan_soc, BiddingPlan.scenarioPlan_pIn,
                    BiddingPlan.scenarioPlan_pOut]
                  split_ifs <;> norm_num,
      fun _ _ ↦ rfl,
      fun _ ↦ by simp only [x, spec, shortfall_def, deliveredEnergy_def, paperSpec_δh,
                    paperSpec_δq, paperSpec_prod, BiddingPlan.scenarioPlan_negImb,
                    BiddingPlan.scenarioPlan_pIn, BiddingPlan.scenarioPlan_pOut]; norm_num,
      fun _ ↦ le_rfl, fun _ _ ↦ by norm_num [x],
      fun _ _ ↦ by norm_num [spec, x],
      fun _ _ ↦ by norm_num [x],
      fun _ _ ↦ by norm_num [spec, x],
      fun _ _ ↦ by norm_num [x],
      fun _ _ ↦ by norm_num [spec, x]⟩⟩, ?_⟩,
    fun _ _ _ ↦ by norm_num [x]⟩
  intro x' hx'; have hx_obj : objective spec x = 0 := by simp [objective_def, spec, x]
  rw [hx_obj, objective_def]; refine Finset.sum_nonpos fun t _ ↦ ?_
  have hrev : spec.price t * x'.bid t * spec.δh ≤ 0 := by
    have hbid := hx'.bid_nonneg t; simp only [spec, paperSpec_price, paperSpec_δh]; linarith
  have hpen : 0 ≤ spec.ω * |spec.price t| * ∑ s : Fin 1, spec.prob s * x'.negImb s t :=
    mul_nonneg (mul_nonneg (le_of_lt hspec.ω_pos) (abs_nonneg _))
      (Finset.sum_nonneg fun s _ ↦
        mul_nonneg (hspec.prob_nonneg s) ((hx'.stage2 s).negImb_nonneg t))
  linarith

/-- Bid-zeroing transform on nonpositive-price hours. -/
noncomputable def zeroNegPriceBids {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x : BiddingPlan nS nT nQ) : BiddingPlan nS nT nQ :=
  ⟨fun t ↦ if spec.price t ≤ 0 then 0 else x.bid t, x.pIn, x.pOut, x.soc, x.negImb⟩

/-- Zeroing bids on nonpositive-price hours preserves feasibility in `(WP)`. -/
theorem isFeasible_zeroNegPriceBids {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) {x : BiddingPlan nS nT nQ} (hx : IsFeasible spec x) :
    IsFeasible spec (zeroNegPriceBids spec x) where
  bid_nonneg t := by
    dsimp only [zeroNegPriceBids]; split_ifs <;> [exact le_rfl; exact hx.bid_nonneg t]
  bid_le_bidMax t := by
    dsimp only [zeroNegPriceBids]
    split_ifs <;> [exact hspec.bidMax_nonneg; exact hx.bid_le_bidMax t]
  stage2 s :=
    { soc_recurrence := (hx.stage2 s).soc_recurrence
      soc_terminal := (hx.stage2 s).soc_terminal
      shortfall_le_negImb := fun t ↦ by
        have hbid_le : (zeroNegPriceBids spec x).bid t ≤ x.bid t := by
          dsimp only [zeroNegPriceBids]; split_ifs <;> [exact hx.bid_nonneg t; exact le_rfl]
        have hsf : shortfall spec (spec.prod s) (zeroNegPriceBids spec x).bid (x.pIn s)
            (x.pOut s) t ≤ shortfall spec (spec.prod s) x.bid (x.pIn s) (x.pOut s) t := by
          rw [shortfall_def, shortfall_def]
          linarith [mul_le_mul_of_nonneg_left hbid_le (le_of_lt hspec.δh_pos)]
        exact le_trans hsf ((hx.stage2 s).shortfall_le_negImb t)
      negImb_nonneg := (hx.stage2 s).negImb_nonneg
      pIn_nonneg := (hx.stage2 s).pIn_nonneg
      pIn_le_rateMax := (hx.stage2 s).pIn_le_rateMax
      pOut_nonneg := (hx.stage2 s).pOut_nonneg
      pOut_le_rateMax := (hx.stage2 s).pOut_le_rateMax
      soc_nonneg := (hx.stage2 s).soc_nonneg
      soc_le_socMax := (hx.stage2 s).soc_le_socMax }

/-- Zeroing bids on nonpositive-price hours never decreases the `(WP)` objective. -/
theorem objective_le_zeroNegPriceBids {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) {x : BiddingPlan nS nT nQ} (hx : IsFeasible spec x) :
    objective spec x ≤ objective spec (zeroNegPriceBids spec x) := by
  rw [objective_def, objective_def]; refine Finset.sum_le_sum fun t _ ↦ ?_
  dsimp only [zeroNegPriceBids]
  split_ifs with hp
  · linarith [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hp (hx.bid_nonneg t)) (le_of_lt hspec.δh_pos)]
  · exact le_rfl

/-- Strict negative-price dominance: in any optimal solution of `(WP)`, every hour with
`λ^D_t < 0` receives bid `P^D_t = 0`. -/
theorem IsOptimal.bid_eq_zero_of_price_neg {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    {x : BiddingPlan nS nT nQ} (hx : IsOptimal spec x) {t₀ : Fin nT}
    (hp : spec.price t₀ < 0) : x.bid t₀ = 0 := by
  by_contra hne
  have hpos : 0 < x.bid t₀ := lt_of_le_of_ne (hx.1.bid_nonneg t₀) (Ne.symm hne)
  have hlt : objective spec x < objective spec (zeroNegPriceBids spec x) := by
    rw [objective_def, objective_def]
    refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨t₀, Finset.mem_univ _, ?_⟩
    · dsimp only [zeroNegPriceBids]; split_ifs with hpt
      · linarith [mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hpt (hx.1.bid_nonneg t)) (le_of_lt hspec.δh_pos)]
      · exact le_rfl
    · dsimp only [zeroNegPriceBids]; split_ifs <;>
        linarith [mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hp hpos) hspec.δh_pos]
  linarith [hx.2 (zeroNegPriceBids spec x) (isFeasible_zeroNegPriceBids hspec hx.1)]

/-- Universal profit upper bound: every feasible plan earns at most penalty-free maximum positive
revenue `∑ t, max 0 (λ^D_t) * P^{D,max} * δ_h`. -/
theorem objective_le_revenue_upper_bound {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) {x : BiddingPlan nS nT nQ} (hx : IsFeasible spec x) :
    objective spec x ≤ ∑ t : Fin nT, max 0 (spec.price t) * spec.bidMax * spec.δh := by
  rw [objective_def]; refine Finset.sum_le_sum fun t _ ↦ ?_
  have hrev : spec.price t * x.bid t * spec.δh ≤ max 0 (spec.price t) * spec.bidMax * spec.δh :=
    mul_le_mul_of_nonneg_right
      (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hx.bid_nonneg t))
        (mul_le_mul_of_nonneg_left (hx.bid_le_bidMax t) (le_max_left _ _)))
      (le_of_lt hspec.δh_pos)
  have hpen : 0 ≤ spec.ω * |spec.price t| * ∑ s : Fin nS, spec.prob s * x.negImb s t :=
    mul_nonneg (mul_nonneg (le_of_lt hspec.ω_pos) (abs_nonneg _))
      (Finset.sum_nonneg fun s _ ↦
        mul_nonneg (hspec.prob_nonneg s) ((hx.stage2 s).negImb_nonneg t))
  linarith

/-! ### Section 2: Source Statement Discrepancy Counterexamples (Eq. `(WP)`) -/

/-- Common physical box and battery-dynamics constraints of `(WP)` excluding the hourly
imbalance inequality, shared between literal and repaired formulations. -/
def IsBaseWPFeasible {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x : BiddingPlan nS nT nQ) : Prop :=
  IsFeasibleBid spec x.bid ∧
    (∀ s, (x.pIn s, x.pOut s) ∈ feasibleBatterySet spec) ∧
    (∀ s t q, x.soc s t q =
      prevSoc spec.soc0 (x.soc s) t q + socDelta spec.η spec.δq (x.pIn s t q) (x.pOut s t q)) ∧
    (∀ s t, 0 ≤ x.negImb s t)

/-- Literal `≤` imbalance feasibility matching the inequality sign printed in Eq. `(WP)`
(`ms.tex` line 392) with the aggregated energy shortfall RHS: `Δ^-_{s,t} ≤ shortfall(s, t)`. -/
def IsLiteralWPFeasible {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x : BiddingPlan nS nT nQ) : Prop :=
  IsBaseWPFeasible spec x ∧
    ∀ s t, x.negImb s t ≤ shortfall spec (spec.prod s) x.bid (x.pIn s) (x.pOut s) t

/-- Unsummed literal `≤` feasibility quantifying over the unbound quarter-hour index `q` in the
printed RHS of Eq. `(WP)` (`ms.tex` lines 392–394). -/
def IsLiteralUnsummedWPFeasible {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x : BiddingPlan nS nT nQ) : Prop :=
  IsBaseWPFeasible spec x ∧ ∀ s t q, x.negImb s t ≤
    spec.δh * x.bid t - spec.δq * (∑ q' : Fin nQ, spec.prod s t q') - (x.pOut s t q - x.pIn s t q)

private lemma zero_mem_feasibleBatterySet {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) :
    ((fun (_ : Fin nT) (_ : Fin nQ) ↦ (0 : ℝ)),
      (fun (_ : Fin nT) (_ : Fin nQ) ↦ (0 : ℝ))) ∈ feasibleBatterySet spec := by
  have hzero : ∀ (t : Fin nT) (q : Fin nQ),
      evolveSoc spec.η spec.δq spec.soc0
        (fun (_ : Fin nT) (_ : Fin nQ) ↦ (0 : ℝ))
        (fun (_ : Fin nT) (_ : Fin nQ) ↦ (0 : ℝ)) t q = spec.soc0 :=
    fun _ _ ↦ by simp [evolveSoc_def, socDelta_def]
  rw [mem_feasibleBatterySet]
  exact ⟨fun _ _ ↦ ⟨le_rfl, hspec.rateMax_nonneg⟩, fun _ _ ↦ ⟨le_rfl, hspec.rateMax_nonneg⟩,
    fun t q ↦ by rw [hzero t q]; exact ⟨hspec.soc0_nonneg, hspec.soc0_le_socMax⟩,
    fun _ _ ↦ hzero _ _⟩

/-- Discrepancy 1 counterexample (zero-penalty deficit): on `paperSpec` with zero wind and price
`50` EUR/MWh, bidding `100` MW everywhere with `Δ^- = 0` satisfies both literal `≤` readings of
Eq. `(WP)` and yields profit `120000` EUR despite a `100` MWh deficit every hour, whereas under
repaired `IsFeasible` every plan has profit `≤ 0` (and bidding `100` MW everywhere yields
`≤ -60000` EUR). -/
theorem erratum_wp_le_allows_zero_penalty_deficit :
    let spec := paperSpec 1 (fun _ ↦ 50) (fun _ _ _ ↦ 0)
    IsWellPosed spec ∧
      (∃ x : BiddingPlan 1 24 4,
        IsLiteralWPFeasible spec x ∧ IsLiteralUnsummedWPFeasible spec x ∧
        (∀ t, x.bid t = 100) ∧ (∀ s t, x.negImb s t = 0) ∧
        (∀ s t, shortfall spec (spec.prod s) x.bid (x.pIn s) (x.pOut s) t = 100) ∧
        objective spec x = 120000) ∧
      (∀ y : BiddingPlan 1 24 4, IsFeasible spec y → objective spec y ≤ 0) ∧
      (∀ y : BiddingPlan 1 24 4, IsFeasible spec y → (∀ t, y.bid t = 100) →
        objective spec y ≤ -60000) := by
  dsimp only; set spec := paperSpec 1 (fun _ ↦ 50) (fun _ _ _ ↦ 0)
  have hspec : IsWellPosed spec := isWellPosed_paperSpec Nat.one_pos _ _
  have hbound : ∀ y : BiddingPlan 1 24 4, IsFeasible spec y →
      objective spec y ≤ -25 * ∑ t : Fin 24, y.bid t := by
    intro y hy
    have hcyc : ∑ t : Fin 24, ∑ q : Fin 4, y.pOut 0 t q ≤
        ∑ t : Fin 24, ∑ q : Fin 4, y.pIn 0 t q :=
      (hy.stage2 0).sum_pOut_le_sum_pIn hspec (by decide) (by decide)
    have hdeliv_nonpos :
        ∑ t : Fin 24, deliveredEnergy spec (spec.prod 0) (y.pIn 0) (y.pOut 0) t ≤ 0 := by
      simp only [deliveredEnergy_def, spec, paperSpec_δq, paperSpec_prod, zero_add]
      rw [← Finset.mul_sum]
      have hsub : ∑ t : Fin 24, ∑ q : Fin 4, (y.pOut 0 t q - y.pIn 0 t q) ≤ 0 := by
        simp only [Finset.sum_sub_distrib]; linarith
      linarith
    have himb_ge : ∑ t : Fin 24, y.bid t ≤ ∑ t : Fin 24, y.negImb 0 t := by
      have h1 : ∑ t : Fin 24, shortfall spec (spec.prod 0) y.bid (y.pIn 0) (y.pOut 0) t ≤
          ∑ t : Fin 24, y.negImb 0 t :=
        Finset.sum_le_sum fun t _ ↦ (hy.stage2 0).shortfall_le_negImb t
      have h2 : ∑ t : Fin 24, shortfall spec (spec.prod 0) y.bid (y.pIn 0) (y.pOut 0) t =
          ∑ t : Fin 24, y.bid t -
            ∑ t : Fin 24, deliveredEnergy spec (spec.prod 0) (y.pIn 0) (y.pOut 0) t := by
        simp only [shortfall_def, spec, paperSpec_δh, one_mul, Finset.sum_sub_distrib]
      linarith
    rw [objective_eq_bidRevenue_sub_expected_penalty, bidRevenue_def]
    simp only [scenarioPenalty_def, spec, paperSpec_price, paperSpec_δh, paperSpec_prob,
      paperSpec_ω, Fin.sum_univ_one, Nat.cast_one, div_one, one_mul, mul_one]
    have habs : |(50 : ℝ)| = 50 := by norm_num
    rw [habs]; simp only [← Finset.mul_sum]; linarith
  let x : BiddingPlan 1 24 4 :=
    ⟨fun _ ↦ 100, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ _ ↦ 25 / 2, fun _ _ ↦ 0⟩
  have hxBase : IsBaseWPFeasible spec x :=
    ⟨fun _ ↦ by norm_num [spec, x], fun _ ↦ zero_mem_feasibleBatterySet hspec,
      fun _ _ _ ↦ by simp only [x, spec, prevSoc_def, socDelta_def, paperSpec_soc0, paperSpec_η,
        paperSpec_δq]; split_ifs <;> norm_num,
      fun _ _ ↦ le_rfl⟩
  refine ⟨hspec, ⟨x, ⟨hxBase, fun _ _ ↦ by
      simp [x, spec, shortfall_def, deliveredEnergy_def]⟩,
    ⟨hxBase, fun _ _ _ ↦ by simp [x, spec]⟩, fun _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ by simp [x, spec, shortfall_def, deliveredEnergy_def],
    by simp only [objective_def, x, spec, paperSpec_price, paperSpec_δh, paperSpec_ω,
      paperSpec_prob]; norm_num⟩,
    fun y hy ↦ by linarith [hbound y hy, Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) ↦
      hy.bid_nonneg t],
    fun y hy hbid ↦ by
      have hsum : ∑ t : Fin 24, y.bid t = 2400 := by simp [hbid]; norm_num
      linarith [hbound y hy]⟩

/-- Discrepancy 1 counterexample (surplus infeasibility): on `paperSpec` with constant `100` MW
wind, bidding `0` MW is infeasible under both literal `≤` readings of Eq. `(WP)` even at maximum
charging rate `12.5` MW, whereas `idlePlan spec 0` is feasible under repaired `IsFeasible`. -/
theorem erratum_wp_le_infeasible_on_surplus :
    let spec := paperSpec 1 (fun _ ↦ 50) (fun _ _ _ ↦ 100)
    IsWellPosed spec ∧
      (∀ x : BiddingPlan 1 24 4, x.bid = (fun _ ↦ 0) → ¬ IsLiteralWPFeasible spec x) ∧
      (∀ x : BiddingPlan 1 24 4, x.bid = (fun _ ↦ 0) → ¬ IsLiteralUnsummedWPFeasible spec x) ∧
      IsFeasible spec (idlePlan spec (fun _ ↦ 0)) := by
  dsimp only; set spec := paperSpec 1 (fun _ ↦ 50) (fun _ _ _ ↦ 100)
  have hspec : IsWellPosed spec := isWellPosed_paperSpec Nat.one_pos _ _
  refine ⟨hspec, ?_, ?_, isFeasible_idlePlan hspec (fun _ ↦ ⟨le_rfl, hspec.bidMax_nonneg⟩)⟩
  · intro x hbid ⟨⟨_, hbat, _, himb0⟩, hle⟩
    have hle0 := hle 0 0; have h0 := himb0 0 0
    have hbat0 := (mem_feasibleBatterySet spec _).mp (hbat 0)
    have hsf : shortfall spec (spec.prod 0) x.bid (x.pIn 0) (x.pOut 0) 0 ≤ -175 / 2 := by
      rw [shortfall_def, deliveredEnergy_def, hbid]
      simp only [spec, paperSpec_δh, paperSpec_δq, paperSpec_prod, mul_zero, zero_sub]
      have hsum : (350 : ℝ) ≤ ∑ q : Fin 4, (100 + x.pOut 0 0 q - x.pIn 0 0 q) :=
        calc (350 : ℝ) = ∑ _q : Fin 4, (100 + 0 - 25 / 2 : ℝ) := by norm_num
          _ ≤ ∑ q : Fin 4, (100 + x.pOut 0 0 q - x.pIn 0 0 q) := Finset.sum_le_sum fun q _ ↦ by
              have hpOut := (hbat0.2.1 0 q).1; have hpIn := (hbat0.1 0 q).2
              simp only [spec, paperSpec_rateMax] at hpIn; linarith
      linarith
    linarith
  · intro x hbid ⟨⟨_, hbat, _, himb0⟩, hle⟩
    have hle0 := hle 0 0 0; have h0 := himb0 0 0
    have hbat0 := (mem_feasibleBatterySet spec _).mp (hbat 0)
    have hpOut := (hbat0.2.1 0 0).1; have hpIn := (hbat0.1 0 0).2
    rw [hbid] at hle0
    simp only [spec, paperSpec_δh, paperSpec_δq, paperSpec_prod, paperSpec_rateMax] at hle0 hpIn
    norm_num at hle0; linarith

/-! ### Section 3: Intended-Domain Non-Vacuity Witness on Table 2 `paperSpec` -/

/-- Non-degenerate 24-hour day-ahead price profile with negative overnight prices (`-10`),
moderate daytime prices (`40`), and high evening peak prices (`80` EUR/MWh). -/
def examplePrice (t : Fin 24) : ℝ := if t.val < 6 then -10 else if t.val < 18 then 40 else 80

/-- Two distinct 24-hour quarter-hourly wind scenarios (MW) within `[0, 100]`. -/
def exampleProd (s : Fin 2) (t : Fin 24) (_q : Fin 4) : ℝ :=
  if s.val = 0 then (if t.val < 12 then 30 else 60) else (if t.val < 12 then 50 else 20)

/-- Concrete non-degenerate Table 2 `paperSpec` instance (`nS = 2`, `nT = 24`, `nQ = 4`). -/
noncomputable def exampleSpec : WindProducerSpec 2 24 4 := paperSpec 2 examplePrice exampleProd

/-- `exampleSpec` is physically well-posed. -/
theorem isWellPosed_exampleSpec : IsWellPosed exampleSpec :=
  isWellPosed_paperSpec (by decide) examplePrice exampleProd

/-- Explicit feasible bidding plan on `exampleSpec` with zero bids on negative-price hours,
active charging (`10` MW) during hour `0`, loss-adjusted discharging (`10 * 0.91^2` MW) during
peak hour `18`, and no simultaneous charging and discharging. -/
noncomputable def exampleActivePlan : BiddingPlan 2 24 4 where
  bid t := if t.val < 6 then 0 else 40
  pIn _ t _ := if t.val = 0 then 10 else 0
  pOut _ t _ := if t.val = 18 then 10 * (91 / 100) ^ 2 else 0
  soc := fun _ ↦ evolveSoc (91 / 100) (1 / 4) (25 / 2)
    (fun t _ ↦ if t.val = 0 then 10 else 0)
    (fun t _ ↦ if t.val = 18 then 10 * (91 / 100) ^ 2 else 0)
  negImb s t := max 0 (shortfall exampleSpec (exampleSpec.prod s)
    (fun t' ↦ if t'.val < 6 then 0 else 40)
    (fun t' _ ↦ if t'.val = 0 then 10 else 0)
    (fun t' _ ↦ if t'.val = 18 then 10 * (91 / 100) ^ 2 else 0) t)

/-- Non-vacuity witness: `exampleActivePlan` is feasible for `exampleSpec`, has no simultaneous
charging/discharging, and exhibits strict cyclic round-trip energy loss. -/
theorem isFeasible_exampleActivePlan :
    IsFeasible exampleSpec exampleActivePlan ∧
      HasNoSimultaneousChargeDischarge exampleActivePlan ∧
      (∀ s, ∑ t : Fin 24, ∑ q : Fin 4, exampleActivePlan.pOut s t q <
        ∑ t : Fin 24, ∑ q : Fin 4, exampleActivePlan.pIn s t q) := by
  let pIn₀ : Fin 24 → Fin 4 → ℝ := fun t _ ↦ if t.val = 0 then 10 else 0
  let pOut₀ : Fin 24 → Fin 4 → ℝ := fun t _ ↦ if t.val = 18 then 10 * (91 / 100) ^ 2 else 0
  have hsum_pIn : ∑ t : Fin 24, ∑ q : Fin 4, ((91 / 100 : ℝ) * (1 / 4) * pIn₀ t q) = 91 / 10 := by
    rw [Finset.sum_eq_single (0 : Fin 24)]
    · simp only [pIn₀]; norm_num
    · intro t _ ht; simp [pIn₀, ht]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum_pOut :
      ∑ t : Fin 24, ∑ q : Fin 4, (-(1 / (91 / 100 : ℝ)) * (1 / 4) * pOut₀ t q) = -91 / 10 := by
    rw [Finset.sum_eq_single (⟨18, by decide⟩ : Fin 24)]
    · simp only [pOut₀]; norm_num
    · intro t _ ht
      have htv : t.val ≠ 18 := fun h ↦ ht (Fin.ext h)
      simp [pOut₀, htv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum_delta_le : ∀ S : Finset (Fin (24 * 4)),
      -91 / 10 ≤ ∑ k ∈ S, socDelta (91 / 100) (1 / 4)
        (pIn₀ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
        (pOut₀ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) ∧
      ∑ k ∈ S, socDelta (91 / 100) (1 / 4)
        (pIn₀ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
        (pOut₀ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) ≤ 91 / 10 := by
    intro S
    constructor
    · calc (-91 / 10 : ℝ) = ∑ k : Fin (24 * 4), (-(1 / (91 / 100 : ℝ)) * (1 / 4) *
              pOut₀ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
            rw [Equiv.sum_comp finProdFinEquiv.symm
              (fun p : Fin 24 × Fin 4 ↦ -(1 / (91 / 100 : ℝ)) * (1 / 4) * pOut₀ p.1 p.2),
              Fintype.sum_prod_type, hsum_pOut]
        _ ≤ ∑ k ∈ S, (-(1 / (91 / 100 : ℝ)) * (1 / 4) *
              pOut₀ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) :=
            Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ S) fun k _ _ ↦ by
              dsimp only [pOut₀]; split_ifs <;> norm_num
        _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
            rw [socDelta_def]; dsimp only [pIn₀, pOut₀]; split_ifs <;> norm_num
    · calc _ ≤ ∑ k ∈ S, ((91 / 100 : ℝ) * (1 / 4) *
              pIn₀ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [socDelta_def]; dsimp only [pIn₀, pOut₀]; split_ifs <;> norm_num
        _ ≤ ∑ k : Fin (24 * 4), ((91 / 100 : ℝ) * (1 / 4) *
              pIn₀ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun k _ _ ↦ by
              dsimp only [pIn₀]; split_ifs <;> norm_num
        _ = 91 / 10 := by
            rw [Equiv.sum_comp finProdFinEquiv.symm
              (fun p : Fin 24 × Fin 4 ↦ (91 / 100 : ℝ) * (1 / 4) * pIn₀ p.1 p.2),
              Fintype.sum_prod_type, hsum_pIn]
  have hbat : (pIn₀, pOut₀) ∈ feasibleBatterySet exampleSpec := by
    rw [mem_feasibleBatterySet]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t _; dsimp only [pIn₀, exampleSpec]; simp only [paperSpec_rateMax]
      split_ifs <;> norm_num
    · intro t _; dsimp only [pOut₀, exampleSpec]; simp only [paperSpec_rateMax]
      split_ifs <;> norm_num
    · intro t q
      have hb := hsum_delta_le
        (Finset.univ.filter fun k : Fin (24 * 4) ↦ k ≤ finProdFinEquiv (t, q))
      simp only [exampleSpec, paperSpec_η, paperSpec_δq, paperSpec_soc0, paperSpec_socMax,
        evolveSoc_def]
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · intro ht hq
      simp only [exampleSpec, paperSpec_η, paperSpec_δq, paperSpec_soc0]
      rw [evolveSoc_terminal ht hq]
      have hsum0 : ∑ t : Fin 24, ∑ q : Fin 4,
          socDelta (91 / 100) (1 / 4) (pIn₀ t q) (pOut₀ t q) = 0 := by
        have hsplit : ∑ t : Fin 24, ∑ q : Fin 4,
            socDelta (91 / 100) (1 / 4) (pIn₀ t q) (pOut₀ t q) =
            (∑ t : Fin 24, ∑ q : Fin 4, ((91 / 100 : ℝ) * (1 / 4) * pIn₀ t q)) +
            (∑ t : Fin 24, ∑ q : Fin 4, (-(1 / (91 / 100 : ℝ)) * (1 / 4) * pOut₀ t q)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [socDelta_def]; ring
        rw [hsplit, hsum_pIn, hsum_pOut]; norm_num
      linarith
  have hbat' := (mem_feasibleBatterySet exampleSpec (pIn₀, pOut₀)).mp hbat
  have hfeas : IsFeasible exampleSpec exampleActivePlan := by
    refine ⟨fun t ↦ by dsimp only [exampleActivePlan]; split_ifs <;> norm_num,
      fun t ↦ by
        dsimp only [exampleActivePlan, exampleSpec]; simp only [paperSpec_bidMax]
        split_ifs <;> norm_num,
      fun s ↦ ?_⟩
    refine ⟨fun t q ↦ ?_, fun ht hq ↦ ?_, fun _ ↦ le_max_right _ _, fun _ ↦ le_max_left _ _,
      fun t q ↦ (hbat'.1 t q).1, fun t q ↦ (hbat'.1 t q).2,
      fun t q ↦ (hbat'.2.1 t q).1, fun t q ↦ (hbat'.2.1 t q).2,
      fun t q ↦ ?_, fun t q ↦ ?_⟩
    · simp only [BiddingPlan.scenarioPlan_soc, BiddingPlan.scenarioPlan_pIn,
        BiddingPlan.scenarioPlan_pOut, exampleActivePlan]
      exact evolveSoc_recurrence _ _ _ _ _ t q
    · have h1 := hbat'.2.2.2 ht hq
      simp only [exampleSpec, paperSpec_η, paperSpec_δq, paperSpec_soc0] at h1
      exact h1
    · have h1 := (hbat'.2.2.1 t q).1
      simp only [exampleSpec, paperSpec_η, paperSpec_δq, paperSpec_soc0] at h1
      exact h1
    · have h1 := (hbat'.2.2.1 t q).2
      simp only [exampleSpec, paperSpec_η, paperSpec_δq, paperSpec_soc0] at h1
      exact h1
  refine ⟨hfeas, ?_, fun s ↦ ?_⟩
  · intro s t q; dsimp only [exampleActivePlan]
    by_cases ht0 : t.val = 0
    · right; split_ifs <;> [omega; rfl]
    · left; split_ifs; rfl
  · have hex : ∃ (t : Fin 24) (q : Fin 4),
        0 < (exampleActivePlan.scenarioPlan s).pIn t q ∨
          0 < (exampleActivePlan.scenarioPlan s).pOut t q :=
      ⟨0, 0, Or.inl (by norm_num [exampleActivePlan])⟩
    exact (hfeas.stage2 s).sum_pOut_lt_sum_pIn_of_exists_pos isWellPosed_exampleSpec
      (by decide) (by decide) hex

/-- Existence of a global optimal schedule for `exampleSpec` with no simultaneous storage use
and zero bids during all six negative-price hours. -/
theorem exists_isOptimal_exampleSpec :
    ∃ x : BiddingPlan 2 24 4,
      IsOptimal exampleSpec x ∧ HasNoSimultaneousChargeDischarge x ∧
        ∀ t : Fin 24, t.val < 6 → x.bid t = 0 := by
  obtain ⟨xStar, hxOpt, hxNoSim⟩ := exists_isOptimal_noSimultaneous isWellPosed_exampleSpec
  refine ⟨xStar, hxOpt, hxNoSim, fun t ht ↦ ?_⟩
  refine hxOpt.bid_eq_zero_of_price_neg isWellPosed_exampleSpec ?_
  simp [exampleSpec, examplePrice, ht]

end Papers.arxiv_2204_02242
