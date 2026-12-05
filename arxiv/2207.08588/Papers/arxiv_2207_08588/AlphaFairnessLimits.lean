/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asil Koc, Tho Le-Ngoc, "Nature-Inspired
   Intelligent {\alpha}-Fair Hybrid Precoding in Multiuser Massive Multiple-Input
   Multiple-Output Systems", arXiv:2207.08588 (v1), https://arxiv.org/abs/2207.08588. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08588.SystemModel

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# $\alpha$-Fairness Regimes, Max-Min Convergence, and Performance Metrics

Formalization of the $\alpha$-fairness specialization regimes in Section III
and the performance evaluation metrics in Section V
of Asil Koc and Tho Le-Ngoc, *Nature-Inspired Intelligent $\alpha$-Fair
Hybrid Precoding in Multiuser Massive Multiple-Input Multiple-Output Systems*
(`arXiv:2207.08588v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_08588.hpAlphaFairObj_zero_eq_sumRate`,
  `Papers.arxiv_2207_08588.hpAlphaFairObj_one_eq_sum_log`:
  exact specialization of `hpAlphaFairObj` at $\alpha = 0$ (sum-rate) and $\alpha = 1$
  (proportional fairness).
- `Papers.arxiv_2207_08588.tendsto_alphaUtilityReal_sub_inv_at_one`,
  `Papers.arxiv_2207_08588.tendsto_sum_alphaUtilityReal_sub_at_one`:
  continuous transition as $\alpha \to 1$ after subtracting the rate-independent constant
  $(1 - \alpha)^{-1}$.
- `Papers.arxiv_2207_08588.tendsto_rpow_sum_rpow_atTop`,
  `Papers.arxiv_2207_08588.min_rate_le_of_isMaxOn_alphaFairness`,
  `Papers.arxiv_2207_08588.tendsto_min_rate_of_isMaxOn_alphaFairness`,
  `Papers.arxiv_2207_08588.tendsto_min_ueRate_of_isMaxOn_hpAlphaFairObj`:
  max-min fairness limit as $\alpha \to \infty$ via certainty-equivalent $L^{1-\alpha}$ mean and
  convergence of minimum rates of $\alpha$-fair maximizers.
- `Papers.arxiv_2207_08588.alphaUtilityReal_sum_two_three_tendsto_zero`,
  `Papers.arxiv_2207_08588.exists_feasibleHP_hpAlphaFairObj_tendsto_zero_and_min_rate_two`:
  explicit witnesses showing why the raw unnormalized limit
  $\lim_{\alpha \to \infty} \sum_k R_k^{1-\alpha}/(1-\alpha)$ vanishes on $R = (2, 3)$ rather
  than equaling $\min_k R_k = 2$.
- `Papers.arxiv_2207_08588.energyEfficiency`, `Papers.arxiv_2207_08588.jainsFairnessIndex`,
  `Papers.arxiv_2207_08588.rateGap`, together with bounds and absolute-fairness
  equivalences (`jainsFairnessIndex_mem_Icc`, `jainsFairnessIndex_eq_one_iff`,
  `rateGap_eq_zero_iff_jainsFairnessIndex_eq_one`).

## Source correspondence

- Section III (regimes (i)–(iii)): `hpAlphaFairObj_zero_eq_sumRate`,
  `hpAlphaFairObj_one_eq_sum_log`, `tendsto_alphaUtilityReal_sub_inv_at_one`,
  `tendsto_rpow_sum_rpow_atTop`, `tendsto_min_rate_of_isMaxOn_alphaFairness`.
- Section V: `energyEfficiency`,
  `jainsFairnessIndex`, `rateGap`, `jainsFairnessIndex_mem_Icc`, `jainsFairnessIndex_eq_one_iff`,
  `rateGap_eq_zero_iff_jainsFairnessIndex_eq_one`.
-/

public section

namespace Papers.arxiv_2207_08588

open Filter Matrix Optimization
open scoped Topology

/-! ### Fairness regimes of `hpAlphaFairObj` -/

section FairnessRegimes

/-- Reduction of `hpAlphaFairObj` to the coerced real sum when every UE rate is strictly
positive. -/
theorem hpAlphaFairObj_eq_coe_sum_of_pos {M N_RF K : ℕ} (α : ℝ)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) (σSq : ℝ)
    (hpos : ∀ k : Fin K, 0 < ueRate h F B σSq k) :
    hpAlphaFairObj α h F B σSq =
      ((∑ k : Fin K, alphaUtilityReal α (ueRate h F B σSq k) : ℝ) : EReal) := by
  rw [hpAlphaFairObj_def, alphaFairnessObj_eq_coe_sum_of_pos α hpos]

/-- Regime (i) (`\alpha = 0`): for `0 ≤ σSq`, `hpAlphaFairObj 0` reduces to sum-rate
maximization. -/
theorem hpAlphaFairObj_zero_eq_sumRate {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    {σSq : ℝ} (hσ : 0 ≤ σSq) :
    hpAlphaFairObj 0 h F B σSq = ((sumRate h F B σSq : ℝ) : EReal) := by
  rw [hpAlphaFairObj_def, sumRate_def,
    alphaFairnessObj_zero_eq_coe_sum (ueRate_nonneg h F B hσ)]

/-- Regime (ii) (`\alpha = 1`): when every UE rate is strictly positive, `hpAlphaFairObj 1`
reduces to proportional fairness `\sum_k ln (R_k)`. -/
theorem hpAlphaFairObj_one_eq_sum_log {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq : ℝ) (hpos : ∀ k : Fin K, 0 < ueRate h F B σSq k) :
    hpAlphaFairObj 1 h F B σSq =
      ((∑ k : Fin K, Real.log (ueRate h F B σSq k) : ℝ) : EReal) := by
  rw [hpAlphaFairObj_eq_coe_sum_of_pos 1 h F B σSq hpos]
  simp only [alphaUtilityReal_one]

/-- Continuity of the shifted $\alpha$-fair utility across $\alpha = 1$: for `0 < x`,
`alphaUtilityReal α x - (1 - α)⁻¹ → Real.log x` as `α → 1` (`α ≠ 1`). -/
theorem tendsto_alphaUtilityReal_sub_inv_at_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun α : ℝ ↦ alphaUtilityReal α x - (1 - α)⁻¹)
      (𝓝[{1}ᶜ] 1) (𝓝 (Real.log x)) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ x ^ t) (Real.log x) 0 := by
    have hd := (Real.hasStrictDerivAt_const_rpow hx 0).hasDerivAt
    simpa only [Real.rpow_zero, one_mul] using hd
  have hslope : Tendsto (slope (fun t : ℝ ↦ x ^ t) 0) (𝓝[≠] 0) (𝓝 (Real.log x)) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  have harg : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[{1}ᶜ] 1) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto
      rw [sub_self] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with α hα
      exact sub_ne_zero.mpr (Ne.symm hα)
  refine (hslope.comp harg).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with α hα
  have hα' : α ≠ 1 := hα
  simp only [Function.comp_apply, slope_def_field, sub_zero, Real.rpow_zero,
    alphaUtilityReal_ne_one hα']
  ring

/-- Summed version of the $\alpha \to 1$ transition: subtracting the rate-independent offset
`(#κ) * (1 - α)⁻¹` yields convergence to proportional fairness `\sum_k ln (r k)`. -/
theorem tendsto_sum_alphaUtilityReal_sub_at_one {κ : Type*} [Fintype κ]
    {r : κ → ℝ} (hr : ∀ k, 0 < r k) :
    Tendsto
      (fun α : ℝ ↦ (∑ k : κ, alphaUtilityReal α (r k)) - (Fintype.card κ : ℝ) * (1 - α)⁻¹)
      (𝓝[{1}ᶜ] 1) (𝓝 (∑ k : κ, Real.log (r k))) := by
  have hsum :
      (fun α : ℝ ↦ ∑ k : κ, (alphaUtilityReal α (r k) - (1 - α)⁻¹)) =
        (fun α : ℝ ↦ (∑ k : κ, alphaUtilityReal α (r k)) - (Fintype.card κ : ℝ) * (1 - α)⁻¹) := by
    ext α
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum]
  exact tendsto_finsetSum Finset.univ fun k _ ↦ tendsto_alphaUtilityReal_sub_inv_at_one (hr k)

private lemma inf'_pos_of_pos {κ : Type*} [Fintype κ] [Nonempty κ]
    {r : κ → ℝ} (hr : ∀ k, 0 < r k) :
    0 < Finset.univ.inf' Finset.univ_nonempty r :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hr k

private lemma inf'_rpow_le_sum_rpow {κ : Type*} [Fintype κ] [Nonempty κ]
    {r : κ → ℝ} (hr : ∀ k, 0 < r k) (p : ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty r) ^ p ≤ ∑ k : κ, r k ^ p := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
  rw [hk₀]
  exact Finset.single_le_sum (fun k _ ↦ (Real.rpow_pos_of_pos (hr k) p).le) (Finset.mem_univ k₀)

private lemma sum_rpow_le_card_mul_inf'_rpow {κ : Type*} [Fintype κ] [Nonempty κ]
    {r : κ → ℝ} (hr : ∀ k, 0 < r k) {p : ℝ} (hp : p ≤ 0) :
    ∑ k : κ, r k ^ p ≤ (Fintype.card κ : ℝ) * (Finset.univ.inf' Finset.univ_nonempty r) ^ p := by
  have hm_pos := inf'_pos_of_pos hr
  calc
    ∑ k : κ, r k ^ p
      ≤ ∑ _k : κ, (Finset.univ.inf' Finset.univ_nonempty r) ^ p :=
        Finset.sum_le_sum fun k _ ↦
          Real.rpow_le_rpow_of_nonpos hm_pos (Finset.inf'_le r (Finset.mem_univ k)) hp
    _ = (Fintype.card κ : ℝ) * (Finset.univ.inf' Finset.univ_nonempty r) ^ p := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma card_rpow_inv_mul_inf'_le_rpow_sum_rpow {κ : Type*} [Fintype κ] [Nonempty κ]
    {r : κ → ℝ} (hr : ∀ k, 0 < r k) {α : ℝ} (hα : 1 < α) :
    (Fintype.card κ : ℝ) ^ (1 - α)⁻¹ * Finset.univ.inf' Finset.univ_nonempty r ≤
      (∑ k : κ, r k ^ (1 - α)) ^ (1 - α)⁻¹ := by
  have hm_pos := inf'_pos_of_pos hr
  have h1α : 1 - α < 0 := sub_neg.mpr hα
  have hinv_neg : (1 - α)⁻¹ ≤ 0 := (inv_neg''.mpr h1α).le
  have hsum_pos : 0 < ∑ k : κ, r k ^ (1 - α) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hm_pos _) (inf'_rpow_le_sum_rpow hr (1 - α))
  have hle := Real.rpow_le_rpow_of_nonpos hsum_pos
    (sum_rpow_le_card_mul_inf'_rpow hr h1α.le) hinv_neg
  have hK_nonneg : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  rw [Real.mul_rpow hK_nonneg (Real.rpow_pos_of_pos hm_pos _).le,
    Real.rpow_rpow_inv hm_pos.le h1α.ne] at hle
  exact hle

private lemma rpow_sum_rpow_le_inf' {κ : Type*} [Fintype κ] [Nonempty κ]
    {r : κ → ℝ} (hr : ∀ k, 0 < r k) {α : ℝ} (hα : 1 < α) :
    (∑ k : κ, r k ^ (1 - α)) ^ (1 - α)⁻¹ ≤ Finset.univ.inf' Finset.univ_nonempty r := by
  have hm_pos := inf'_pos_of_pos hr
  have h1α : 1 - α < 0 := sub_neg.mpr hα
  have hinv_neg : (1 - α)⁻¹ ≤ 0 := (inv_neg''.mpr h1α).le
  have hpow_pos : 0 < (Finset.univ.inf' Finset.univ_nonempty r) ^ (1 - α) :=
    Real.rpow_pos_of_pos hm_pos _
  have hle := Real.rpow_le_rpow_of_nonpos hpow_pos (inf'_rpow_le_sum_rpow hr (1 - α)) hinv_neg
  rwa [Real.rpow_rpow_inv hm_pos.le h1α.ne] at hle

private lemma tendsto_const_rpow_inv_one_sub_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun α : ℝ ↦ c ^ (1 - α)⁻¹) atTop (𝓝 1) := by
  have hsub : Tendsto (fun α : ℝ ↦ α - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have hinv : Tendsto (fun α : ℝ ↦ (1 - α)⁻¹) atTop (𝓝 0) := by
    have heq : (fun α : ℝ ↦ (1 - α)⁻¹) = fun α : ℝ ↦ -((α - 1)⁻¹) := by
      ext α
      rw [← inv_neg, neg_sub]
    rw [heq]
    simpa only [Function.comp_apply, neg_zero] using (tendsto_inv_atTop_zero.comp hsub).neg
  have hcont : ContinuousAt (fun t : ℝ ↦ c ^ t) 0 :=
    (Real.hasStrictDerivAt_const_rpow hc 0).hasDerivAt.continuousAt
  simpa only [Function.comp_def, Real.rpow_zero] using hcont.tendsto.comp hinv

/-- Certainty-equivalent max-min limit (`\alpha \to \infty`): for positive rate vectors `r`, the
`L^{1-\alpha}` mean `(\sum_k r_k^{1-\alpha})^{1/(1-\alpha)}` converges to `\min_k r_k`. -/
theorem tendsto_rpow_sum_rpow_atTop {κ : Type*} [Fintype κ] [Nonempty κ]
    {r : κ → ℝ} (hr : ∀ k, 0 < r k) :
    Tendsto (fun α : ℝ ↦ (∑ k : κ, r k ^ (1 - α)) ^ (1 - α)⁻¹)
      atTop (𝓝 (Finset.univ.inf' Finset.univ_nonempty r)) := by
  let m := Finset.univ.inf' Finset.univ_nonempty r
  have hK_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hlower :
      Tendsto (fun α : ℝ ↦ (Fintype.card κ : ℝ) ^ (1 - α)⁻¹ * m) atTop (𝓝 m) := by
    simpa only [one_mul] using
      (tendsto_const_rpow_inv_one_sub_atTop hK_pos).mul tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    exact card_rpow_inv_mul_inf'_le_rpow_sum_rpow hr hα
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    exact rpow_sum_rpow_le_inf' hr hα

private lemma mul_min_rate_le_of_isMaxOn_alphaFairness {κ : Type*} [Fintype κ] [Nonempty κ]
    {R : Set (κ → ℝ)} (hR_pos : ∀ r ∈ R, ∀ k, 0 < r k)
    {α : ℝ} (hα : 1 < α) {rStar : κ → ℝ} (hrStar : rStar ∈ R)
    (hmax : ∀ r ∈ R, alphaFairnessObj α r ≤ alphaFairnessObj α rStar) :
    ∀ r ∈ R,
      (Fintype.card κ : ℝ) ^ (1 - α)⁻¹ * Finset.univ.inf' Finset.univ_nonempty r ≤
        Finset.univ.inf' Finset.univ_nonempty rStar := by
  intro r hr
  have hobj := hmax r hr
  rw [alphaFairnessObj_eq_coe_sum_of_pos α (hR_pos r hr),
    alphaFairnessObj_eq_coe_sum_of_pos α (hR_pos rStar hrStar),
    EReal.coe_le_coe_iff] at hobj
  have h1α : 1 - α < 0 := sub_neg.mpr hα
  have hsum_le : ∑ k : κ, rStar k ^ (1 - α) ≤ ∑ k : κ, r k ^ (1 - α) := by
    have hdiv :
        (∑ k : κ, r k ^ (1 - α)) / (1 - α) ≤ (∑ k : κ, rStar k ^ (1 - α)) / (1 - α) := by
      simpa only [alphaUtilityReal_ne_one hα.ne', Finset.sum_div] using hobj
    exact (div_le_div_right_of_neg h1α).mp hdiv
  have hmStar_pos := inf'_pos_of_pos (hR_pos rStar hrStar)
  have hpow_le :
      (Finset.univ.inf' Finset.univ_nonempty rStar) ^ (1 - α) ≤
        (Fintype.card κ : ℝ) * (Finset.univ.inf' Finset.univ_nonempty r) ^ (1 - α) :=
    (inf'_rpow_le_sum_rpow (hR_pos rStar hrStar) (1 - α)).trans
      (hsum_le.trans (sum_rpow_le_card_mul_inf'_rpow (hR_pos r hr) h1α.le))
  have hinv_neg : (1 - α)⁻¹ ≤ 0 := (inv_neg''.mpr h1α).le
  have hle := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hmStar_pos _) hpow_le hinv_neg
  have hK_nonneg : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hm_pos := inf'_pos_of_pos (hR_pos r hr)
  rw [Real.mul_rpow hK_nonneg (Real.rpow_pos_of_pos hm_pos _).le,
    Real.rpow_rpow_inv hm_pos.le h1α.ne,
    Real.rpow_rpow_inv hmStar_pos.le h1α.ne] at hle
  exact hle

/-- Quantitative max-min lower bound for any `\alpha`-fair maximizer (`\alpha > 1`) over a
strictly positive bounded-above rate set `R`:
`(#κ)^(1-α)⁻¹ * sup_{r ∈ R} min_k r_k ≤ min_k r*_k`. -/
theorem min_rate_le_of_isMaxOn_alphaFairness {κ : Type*} [Fintype κ] [Nonempty κ]
    {R : Set (κ → ℝ)} (hR_pos : ∀ r ∈ R, ∀ k, 0 < r k)
    {α : ℝ} (hα : 1 < α) {rStar : κ → ℝ} (hrStar : rStar ∈ R)
    (hmax : ∀ r ∈ R, alphaFairnessObj α r ≤ alphaFairnessObj α rStar) :
    (Fintype.card κ : ℝ) ^ (1 - α)⁻¹ *
        sSup ((fun r ↦ Finset.univ.inf' Finset.univ_nonempty r) '' R) ≤
      Finset.univ.inf' Finset.univ_nonempty rStar := by
  have hK_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : 0 < (Fintype.card κ : ℝ) ^ (1 - α)⁻¹ := Real.rpow_pos_of_pos hK_pos _
  have hne : ((fun r ↦ Finset.univ.inf' Finset.univ_nonempty r) '' R).Nonempty :=
    ⟨_, ⟨rStar, hrStar, rfl⟩⟩
  have hsup_le :
      sSup ((fun r ↦ Finset.univ.inf' Finset.univ_nonempty r) '' R) ≤
        ((Fintype.card κ : ℝ) ^ (1 - α)⁻¹)⁻¹ * Finset.univ.inf' Finset.univ_nonempty rStar := by
    refine csSup_le hne ?_
    rintro m ⟨r, hr, rfl⟩
    have hmul := mul_min_rate_le_of_isMaxOn_alphaFairness hR_pos hα hrStar hmax r hr
    exact (le_inv_mul_iff₀ hc_pos).mpr hmul
  exact (le_inv_mul_iff₀ hc_pos).mp hsup_le

/-- Convergence of the minimum rate of `\alpha`-fair maximizers as `\alpha → \infty` to the
max-min optimal rate `sup_{r ∈ R} min_k r_k` (rigorous version of Section III item (iii)). -/
theorem tendsto_min_rate_of_isMaxOn_alphaFairness {κ : Type*} [Fintype κ] [Nonempty κ]
    {R : Set (κ → ℝ)} (hR_pos : ∀ r ∈ R, ∀ k, 0 < r k)
    (hR_bdd : BddAbove ((fun r ↦ Finset.univ.inf' Finset.univ_nonempty r) '' R))
    {rStar : ℝ → κ → ℝ}
    (hmax : ∀ α > 1, rStar α ∈ R ∧ ∀ r ∈ R, alphaFairnessObj α r ≤ alphaFairnessObj α (rStar α)) :
    Tendsto (fun α ↦ Finset.univ.inf' Finset.univ_nonempty (rStar α))
      atTop (𝓝 (sSup ((fun r ↦ Finset.univ.inf' Finset.univ_nonempty r) '' R))) := by
  let S := sSup ((fun r ↦ Finset.univ.inf' Finset.univ_nonempty r) '' R)
  have hK_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hlower : Tendsto (fun α : ℝ ↦ (Fintype.card κ : ℝ) ^ (1 - α)⁻¹ * S) atTop (𝓝 S) := by
    simpa only [one_mul] using
      (tendsto_const_rpow_inv_one_sub_atTop hK_pos).mul tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    exact min_rate_le_of_isMaxOn_alphaFairness hR_pos hα (hmax α hα).1 (hmax α hα).2
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    exact le_csSup hR_bdd ⟨rStar α, (hmax α hα).1, rfl⟩

/-- Extension of `tendsto_min_rate_of_isMaxOn_alphaFairness` to nonnegative rate sets `R`
containing at least one strictly positive rate vector: maximizers for `\alpha > 1` are
automatically strictly positive, and their minimum rates converge to `sup_{r ∈ R} min_k r_k`. -/
theorem tendsto_min_rate_of_isMaxOn_alphaFairness_of_nonneg {κ : Type*} [Fintype κ] [Nonempty κ]
    {R : Set (κ → ℝ)} (hR_nonneg : ∀ r ∈ R, ∀ k, 0 ≤ r k)
    (hR_pos_ex : ∃ r₀ ∈ R, ∀ k, 0 < r₀ k)
    (hR_bdd : BddAbove ((fun r ↦ Finset.univ.inf' Finset.univ_nonempty r) '' R))
    {rStar : ℝ → κ → ℝ}
    (hmax : ∀ α > 1, rStar α ∈ R ∧ ∀ r ∈ R, alphaFairnessObj α r ≤ alphaFairnessObj α (rStar α)) :
    Tendsto (fun α ↦ Finset.univ.inf' Finset.univ_nonempty (rStar α))
      atTop (𝓝 (sSup ((fun r ↦ Finset.univ.inf' Finset.univ_nonempty r) '' R))) := by
  let Rpos : Set (κ → ℝ) := {r ∈ R | ∀ k, 0 < r k}
  obtain ⟨r₀, hr₀_mem, hr₀_pos⟩ := hR_pos_ex
  have hRpos_bdd : BddAbove ((fun r ↦ Finset.univ.inf' Finset.univ_nonempty r) '' Rpos) :=
    hR_bdd.mono (Set.image_mono (fun _ hr ↦ hr.1))
  have hrStar_pos : ∀ α > 1, ∀ k, 0 < rStar α k := fun α hα ↦ by
    have hbot0 : alphaFairnessObj α r₀ ≠ ⊥ := by
      rw [alphaFairnessObj_ne_bot_iff]
      intro k
      rw [alphaUtility_of_pos (hr₀_pos k)]
      exact EReal.coe_ne_bot _
    have hbot_star : alphaFairnessObj α (rStar α) ≠ ⊥ := by
      intro hbot
      have hle := (hmax α hα).2 r₀ hr₀_mem
      rw [hbot] at hle
      exact hbot0 (le_bot_iff.mp hle)
    intro k
    have hk_ne_bot := alphaFairnessObj_ne_bot_iff.mp hbot_star k
    rcases eq_or_lt_of_le (hR_nonneg (rStar α) (hmax α hα).1 k) with hk0 | hk_pos
    · rw [← hk0, alphaUtility_zero_of_one_le hα.le] at hk_ne_bot
      exact False.elim (hk_ne_bot rfl)
    · exact hk_pos
  have hsup_eq :
      sSup ((fun r ↦ Finset.univ.inf' Finset.univ_nonempty r) '' Rpos) =
        sSup ((fun r ↦ Finset.univ.inf' Finset.univ_nonempty r) '' R) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ⟨r₀, ⟨hr₀_mem, hr₀_pos⟩, rfl⟩⟩ ?_
      rintro m ⟨r, hr, rfl⟩
      exact le_csSup hR_bdd ⟨r, hr.1, rfl⟩
    · refine csSup_le ⟨_, ⟨r₀, hr₀_mem, rfl⟩⟩ ?_
      rintro m ⟨r, hr, rfl⟩
      by_cases hall : ∀ k, 0 < r k
      · exact le_csSup hRpos_bdd ⟨r, ⟨hr, hall⟩, rfl⟩
      · push Not at hall
        obtain ⟨k, hk⟩ := hall
        have hk0 : r k = 0 := le_antisymm hk (hR_nonneg r hr k)
        have hinf0 : Finset.univ.inf' Finset.univ_nonempty r = 0 :=
          le_antisymm ((Finset.inf'_le r (Finset.mem_univ k)).trans_eq hk0)
            (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ hR_nonneg r hr j)
        dsimp only
        rw [hinf0]
        exact le_trans (inf'_pos_of_pos hr₀_pos).le
          (le_csSup hRpos_bdd ⟨r₀, ⟨hr₀_mem, hr₀_pos⟩, rfl⟩)
  rw [← hsup_eq]
  exact tendsto_min_rate_of_isMaxOn_alphaFairness (fun r (hr : r ∈ Rpos) ↦ hr.2) hRpos_bdd
    fun α hα ↦ ⟨⟨(hmax α hα).1, hrStar_pos α hα⟩, fun r hr ↦ (hmax α hα).2 r hr.1⟩

/-- Specialization of `tendsto_min_rate_of_isMaxOn_alphaFairness_of_nonneg` to `hpAlphaFairObj`
maximizers over `IsFeasibleHP P_T`. -/
theorem tendsto_min_ueRate_of_isMaxOn_hpAlphaFairObj {M N_RF K : ℕ} [NeZero K]
    (h : Fin K → Fin M → ℂ) {σSq P_T : ℝ} (hσ : 0 ≤ σSq)
    (hpos_ex : ∃ (F₀ : Matrix (Fin M) (Fin N_RF) ℂ)
      (B₀ : Fin K → EuclideanSpace ℂ (Fin N_RF)),
      IsFeasibleHP P_T F₀ B₀ ∧ ∀ k : Fin K, 0 < ueRate h F₀ B₀ σSq k)
    (hbdd : BddAbove ((fun r ↦ Finset.univ.inf' Finset.univ_nonempty r) ''
      {r | ∃ (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF)),
        IsFeasibleHP P_T F B ∧ r = ueRate h F B σSq}))
    {FStar : ℝ → Matrix (Fin M) (Fin N_RF) ℂ}
    {BStar : ℝ → Fin K → EuclideanSpace ℂ (Fin N_RF)}
    (hmax : ∀ α > 1, IsFeasibleHP P_T (FStar α) (BStar α) ∧
      ∀ (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF)),
        IsFeasibleHP P_T F B → hpAlphaFairObj α h F B σSq ≤
          hpAlphaFairObj α h (FStar α) (BStar α) σSq) :
    Tendsto (fun α ↦ Finset.univ.inf' Finset.univ_nonempty (ueRate h (FStar α) (BStar α) σSq))
      atTop (𝓝 (sSup ((fun r ↦ Finset.univ.inf' Finset.univ_nonempty r) ''
        {r | ∃ (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF)),
          IsFeasibleHP P_T F B ∧ r = ueRate h F B σSq}))) := by
  refine tendsto_min_rate_of_isMaxOn_alphaFairness_of_nonneg ?_ ?_ hbdd ?_
  · rintro r ⟨F, B, _, rfl⟩ k
    exact ueRate_nonneg h F B hσ k
  · obtain ⟨F₀, B₀, hfeas₀, hpos₀⟩ := hpos_ex
    exact ⟨ueRate h F₀ B₀ σSq, ⟨F₀, B₀, hfeas₀, rfl⟩, hpos₀⟩
  · intro α hα
    refine ⟨⟨FStar α, BStar α, (hmax α hα).1, rfl⟩, ?_⟩
    rintro r ⟨F, B, hfeas, rfl⟩
    simpa only [hpAlphaFairObj_def] using (hmax α hα).2 F B hfeas

private lemma tendsto_alphaUtilityReal_atTop_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    Tendsto (fun α : ℝ ↦ alphaUtilityReal α x) atTop (𝓝 0) := by
  have hsub : Tendsto (fun α : ℝ ↦ α - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have hinv : Tendsto (fun α : ℝ ↦ (1 - α)⁻¹) atTop (𝓝 0) := by
    have heq : (fun α : ℝ ↦ (1 - α)⁻¹) = fun α : ℝ ↦ -((α - 1)⁻¹) := by
      ext α
      rw [← inv_neg, neg_sub]
    rw [heq]
    simpa only [Function.comp_apply, neg_zero] using (tendsto_inv_atTop_zero.comp hsub).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    have h1α : 1 - α < 0 := sub_neg.mpr hα
    rw [alphaUtilityReal_ne_one hα.ne', div_eq_mul_inv]
    have hle1 : x ^ (1 - α) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hx h1α.le
    simpa only [one_mul] using mul_le_mul_of_nonpos_right hle1 (inv_neg''.mpr h1α).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    have h1α : 1 - α < 0 := sub_neg.mpr hα
    rw [alphaUtilityReal_ne_one hα.ne']
    have hpow_nonneg : 0 ≤ x ^ (1 - α) :=
      (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hx) _).le
    exact div_nonpos_of_nonneg_of_nonpos hpow_nonneg h1α.le

/-- **Erratum witness for Section III item (iii)**: on `r = ![2, 3]`, the raw sum of
`\alpha`-fair utilities converges to `0` as `\alpha → \infty`, whereas `\min_k r_k = 2 ≠ 0`. -/
theorem alphaUtilityReal_sum_two_three_tendsto_zero :
    let r : Fin 2 → ℝ := ![2, 3]
    Tendsto (fun α : ℝ ↦ ∑ k : Fin 2, alphaUtilityReal α (r k)) atTop (𝓝 0) ∧
      Finset.univ.inf' Finset.univ_nonempty r = 2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hlim :
        Tendsto (fun α : ℝ ↦ ∑ k : Fin 2, alphaUtilityReal α ((![(2 : ℝ), 3]) k))
          atTop (𝓝 (∑ k : Fin 2, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun k _ ↦ by
        fin_cases k
        · exact tendsto_alphaUtilityReal_atTop_of_one_le (by norm_num)
        · exact tendsto_alphaUtilityReal_atTop_of_one_le (by norm_num)
    simpa only [Finset.sum_const_zero] using hlim
  · refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by norm_num)
    · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      fin_cases k <;> norm_num

/-- Realization of the Section III item (iii) counterexample `ueRate = ![2, 3]` by an explicit
constant-modulus hybrid precoding configuration satisfying `IsFeasibleHP 5 F B`. -/
theorem exists_feasibleHP_hpAlphaFairObj_tendsto_zero_and_min_rate_two :
    ∃ (h : Fin 2 → Fin 2 → ℂ) (F : Matrix (Fin 2) (Fin 2) ℂ)
      (B : Fin 2 → EuclideanSpace ℂ (Fin 2)),
      IsFeasibleHP 5 F B ∧
      ueRate h F B 1 = ![2, 3] ∧
      Tendsto (fun α : ℝ ↦ (hpAlphaFairObj α h F B 1).toReal) atTop (𝓝 0) ∧
      Finset.univ.inf' Finset.univ_nonempty (ueRate h F B 1) = 2 := by
  let s2 : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  let h : Fin 2 → Fin 2 → ℂ := ![ ![1, 1], ![1, -1] ]
  let F : Matrix (Fin 2) (Fin 2) ℂ := !![s2, s2; s2, -s2]
  let B : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![WithLp.toLp 2 ![((Real.sqrt (3 / 2) : ℝ) : ℂ), 0],
      WithLp.toLp 2 ![0, ((Real.sqrt (7 / 2) : ℝ) : ℂ)]]
  have hcm : IsConstantModulus F := by
    rw [isConstantModulus_def]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [F, s2, Complex.norm_real]
  have hmul0 : (F *ᵥ WithLp.ofLp (B 0)) =
      ![s2 * ((Real.sqrt (3 / 2) : ℝ) : ℂ), s2 * ((Real.sqrt (3 / 2) : ℝ) : ℂ)] := by
    ext i
    fin_cases i <;> simp [F, B, Matrix.mulVec, dotProduct]
  have hmul1 : (F *ᵥ WithLp.ofLp (B 1)) =
      ![s2 * ((Real.sqrt (7 / 2) : ℝ) : ℂ), -(s2 * ((Real.sqrt (7 / 2) : ℝ) : ℂ))] := by
    ext i
    fin_cases i <;> simp [F, B, Matrix.mulVec, dotProduct]
  have hpow0 : ∑ m : Fin 2, ‖(F *ᵥ WithLp.ofLp (B 0)) m‖ ^ 2 = (3 / 2 : ℝ) := by
    rw [hmul0, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, s2]
    rw [abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_nonneg (Real.sqrt_nonneg (3 / 2)),
      mul_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    ring
  have hpow1 : ∑ m : Fin 2, ‖(F *ᵥ WithLp.ofLp (B 1)) m‖ ^ 2 = (7 / 2 : ℝ) := by
    rw [hmul1, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, s2]
    rw [abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_nonneg (Real.sqrt_nonneg (7 / 2)),
      mul_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    ring
  have hpower : transmitPower F B ≤ 5 := by
    rw [transmitPower_def, Fin.sum_univ_two, hpow0, hpow1]
    norm_num
  have h00 : ‖h 0 ⬝ᵥ (F *ᵥ WithLp.ofLp (B 0))‖ ^ 2 = 3 := by
    rw [hmul0]
    have hdot : h 0 ⬝ᵥ ![s2 * ((Real.sqrt (3 / 2) : ℝ) : ℂ),
        s2 * ((Real.sqrt (3 / 2) : ℝ) : ℂ)] =
        (((2 * (Real.sqrt 2)⁻¹ * Real.sqrt (3 / 2) : ℝ) : ℂ)) := by
      simp [h, dotProduct, s2]
      ring
    rw [hdot, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have h01 : ‖h 0 ⬝ᵥ (F *ᵥ WithLp.ofLp (B 1))‖ ^ 2 = 0 := by
    rw [hmul1]
    have hdot : h 0 ⬝ᵥ ![s2 * ((Real.sqrt (7 / 2) : ℝ) : ℂ),
        -(s2 * ((Real.sqrt (7 / 2) : ℝ) : ℂ))] = 0 := by
      simp [h, dotProduct]
    rw [hdot, norm_zero, sq, zero_mul]
  have h10 : ‖h 1 ⬝ᵥ (F *ᵥ WithLp.ofLp (B 0))‖ ^ 2 = 0 := by
    rw [hmul0]
    have hdot : h 1 ⬝ᵥ ![s2 * ((Real.sqrt (3 / 2) : ℝ) : ℂ),
        s2 * ((Real.sqrt (3 / 2) : ℝ) : ℂ)] = 0 := by
      simp [h, dotProduct]
    rw [hdot, norm_zero, sq, zero_mul]
  have h11 : ‖h 1 ⬝ᵥ (F *ᵥ WithLp.ofLp (B 1))‖ ^ 2 = 7 := by
    rw [hmul1]
    have hdot : h 1 ⬝ᵥ ![s2 * ((Real.sqrt (7 / 2) : ℝ) : ℂ),
        -(s2 * ((Real.sqrt (7 / 2) : ℝ) : ℂ))] =
        (((2 * (Real.sqrt 2)⁻¹ * Real.sqrt (7 / 2) : ℝ) : ℂ)) := by
      simp [h, dotProduct, s2]
      ring
    rw [hdot, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hrate : ueRate h F B 1 = ![2, 3] := by
    ext k
    fin_cases k
    · have hs0 : sinr h F B 1 0 = 3 := by
        rw [sinr_def, he0, Finset.sum_singleton, h00, h01]
        norm_num
      rw [ueRate_def]
      change Real.logb 2 (1 + sinr h F B 1 0) = ![2, 3] 0
      rw [hs0]
      simp only [Matrix.cons_val_zero]
      rw [show (1 + 3 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      norm_num
    · have hs1 : sinr h F B 1 1 = 7 := by
        rw [sinr_def, he1, Finset.sum_singleton, h11, h10]
        norm_num
      rw [ueRate_def]
      change Real.logb 2 (1 + sinr h F B 1 1) = ![2, 3] 1
      rw [hs1]
      simp only [Matrix.cons_val_one]
      rw [show (1 + 7 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      norm_num
  refine ⟨h, F, B, (isFeasibleHP_iff 5 F B).mpr ⟨hpower, hcm⟩, hrate, ?_, ?_⟩
  · have hw := alphaUtilityReal_sum_two_three_tendsto_zero.1
    refine hw.congr fun α ↦ ?_
    have hpos : ∀ k : Fin 2, 0 < ueRate h F B 1 k := fun k ↦ by
      rw [hrate]
      fin_cases k <;> norm_num
    rw [hpAlphaFairObj_eq_coe_sum_of_pos α h F B 1 hpos, EReal.toReal_coe, hrate]
  · rw [hrate]
    exact alphaUtilityReal_sum_two_three_tendsto_zero.2

end FairnessRegimes

/-! ### Section V performance metrics: energy efficiency, Jain's fairness index, and rate gap -/

section PerformanceMetrics

/-- Energy efficiency `R_{sum}(F, B) / (P_T + N_{RF} * P_{RF})` in bps/Hz/W (Section V). -/
noncomputable def energyEfficiency {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq P_T P_RF : ℝ) : ℝ :=
  sumRate h F B σSq / (P_T + (N_RF : ℝ) * P_RF)

/-- Definitional unfolding of `energyEfficiency`. -/
theorem energyEfficiency_def {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (σSq P_T P_RF : ℝ) :
    energyEfficiency h F B σSq P_T P_RF = sumRate h F B σSq / (P_T + (N_RF : ℝ) * P_RF) := by
  rw [energyEfficiency]

/-- Nonnegativity of `energyEfficiency` when `0 ≤ σSq`, `0 ≤ P_T`, and `0 ≤ P_RF`. -/
theorem energyEfficiency_nonneg {M N_RF K : ℕ} (h : Fin K → Fin M → ℂ)
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (B : Fin K → EuclideanSpace ℂ (Fin N_RF))
    {σSq P_T P_RF : ℝ} (hσ : 0 ≤ σSq) (hPT : 0 ≤ P_T) (hPRF : 0 ≤ P_RF) :
    0 ≤ energyEfficiency h F B σSq P_T P_RF := by
  rw [energyEfficiency_def, sumRate_def]
  exact div_nonneg (Finset.sum_nonneg fun k _ ↦ ueRate_nonneg h F B hσ k) (by positivity)

/-- Jain's fairness index `(\sum_k R_k)^2 / (K * \sum_k R_k^2)` (`\eqref{eq_Jain}`). -/
noncomputable def jainsFairnessIndex {κ : Type*} [Fintype κ] (R : κ → ℝ) : ℝ :=
  (∑ k : κ, R k) ^ 2 / ((Fintype.card κ : ℝ) * ∑ k : κ, R k ^ 2)

/-- Definitional unfolding of `jainsFairnessIndex`. -/
theorem jainsFairnessIndex_def {κ : Type*} [Fintype κ] (R : κ → ℝ) :
    jainsFairnessIndex R =
      (∑ k : κ, R k) ^ 2 / ((Fintype.card κ : ℝ) * ∑ k : κ, R k ^ 2) := by
  rw [jainsFairnessIndex]

/-- Nonnegativity of `jainsFairnessIndex` for any real rate profile. -/
theorem jainsFairnessIndex_nonneg {κ : Type*} [Fintype κ] (R : κ → ℝ) :
    0 ≤ jainsFairnessIndex R := by
  rw [jainsFairnessIndex_def]
  exact div_nonneg (sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Upper bound `jainsFairnessIndex R ≤ 1` for any real profile via Cauchy–Schwarz. -/
theorem jainsFairnessIndex_le_one {κ : Type*} [Fintype κ] (R : κ → ℝ) :
    jainsFairnessIndex R ≤ 1 := by
  rw [jainsFairnessIndex_def]
  have hden : 0 ≤ (Fintype.card κ : ℝ) * ∑ k : κ, R k ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcs : (∑ k : κ, R k) ^ 2 ≤ (Fintype.card κ : ℝ) * ∑ k : κ, R k ^ 2 := by
    simpa only [Finset.card_univ] using (sq_sum_le_card_mul_sum_sq :
      (∑ k ∈ (Finset.univ : Finset κ), R k) ^ 2 ≤
        ((Finset.univ : Finset κ).card : ℝ) * ∑ k ∈ (Finset.univ : Finset κ), R k ^ 2)
  exact div_le_one_of_le₀ hcs hden

/-- Jain's fairness index always lies in `[0, 1]` (`\eqref{eq_Jain}`). -/
theorem jainsFairnessIndex_mem_unit_interval {κ : Type*} [Fintype κ] (R : κ → ℝ) :
    jainsFairnessIndex R ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨jainsFairnessIndex_nonneg R, jainsFairnessIndex_le_one R⟩

private lemma sum_sq_le_sq_sum_of_nonneg {κ : Type*} [Fintype κ]
    {R : κ → ℝ} (hnonneg : ∀ k, 0 ≤ R k) :
    ∑ k : κ, R k ^ 2 ≤ (∑ k : κ, R k) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j ↦ R i * R j)
    (fun j _ ↦ mul_nonneg (hnonneg i) (hnonneg j)) (Finset.mem_univ i)

private lemma sum_sq_pos_of_ne_zero {κ : Type*} [Fintype κ]
    {R : κ → ℝ} (hne : ∃ k, R k ≠ 0) :
    0 < ∑ k : κ, R k ^ 2 := by
  obtain ⟨k₀, hk₀⟩ := hne
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hk₀)
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg (R k)) (Finset.mem_univ k₀))

/-- Jain's fairness index bounds (`\eqref{eq_Jain}`): for nonnegative profiles with at least one
positive entry, `(#κ)⁻¹ ≤ jainsFairnessIndex R ≤ 1`. -/
theorem jainsFairnessIndex_mem_Icc {κ : Type*} [Fintype κ] [Nonempty κ]
    {R : κ → ℝ} (hnonneg : ∀ k, 0 ≤ R k) (hpos : ∃ k, 0 < R k) :
    (Fintype.card κ : ℝ)⁻¹ ≤ jainsFairnessIndex R ∧ jainsFairnessIndex R ≤ 1 := by
  refine ⟨?_, jainsFairnessIndex_le_one R⟩
  rw [jainsFairnessIndex_def]
  have hK_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_sq_pos : 0 < ∑ k : κ, R k ^ 2 :=
    let ⟨k, hk⟩ := hpos
    sum_sq_pos_of_ne_zero ⟨k, hk.ne'⟩
  have hden_pos : 0 < (Fintype.card κ : ℝ) * ∑ k : κ, R k ^ 2 := mul_pos hK_pos hsum_sq_pos
  rw [le_div_iff₀ hden_pos]
  have hmul : (Fintype.card κ : ℝ)⁻¹ * ((Fintype.card κ : ℝ) * ∑ k : κ, R k ^ 2) =
      ∑ k : κ, R k ^ 2 := by
    field_simp [hK_pos.ne']
  rw [hmul]
  exact sum_sq_le_sq_sum_of_nonneg hnonneg

private lemma sum_sub_sq_eq {κ : Type*} [Fintype κ] (R : κ → ℝ) :
    ∑ i : κ, ∑ j : κ, (R i - R j) ^ 2 =
      2 * ((Fintype.card κ : ℝ) * ∑ k : κ, R k ^ 2 - (∑ k : κ, R k) ^ 2) := by
  have hexp : ∀ i j : κ, (R i - R j) ^ 2 = R i ^ 2 - 2 * (R i * R j) + R j ^ 2 := fun i j ↦ by
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  ring

/-- Absolute fairness equivalence: for any nonzero profile `R`, `jainsFairnessIndex R = 1` if and
only if all coordinates are equal (`∀ i j, R i = R j`). -/
theorem jainsFairnessIndex_eq_one_iff {κ : Type*} [Fintype κ] [Nonempty κ]
    {R : κ → ℝ} (hne : ∃ k, R k ≠ 0) :
    jainsFairnessIndex R = 1 ↔ ∀ i j : κ, R i = R j := by
  have hK_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : 0 < (Fintype.card κ : ℝ) * ∑ k : κ, R k ^ 2 :=
    mul_pos hK_pos (sum_sq_pos_of_ne_zero hne)
  rw [jainsFairnessIndex_def, div_eq_one_iff_eq hden_pos.ne']
  constructor
  · intro heq i j
    have hzero : ∑ u : κ, ∑ v : κ, (R u - R v) ^ 2 = 0 := by
      rw [sum_sub_sq_eq, heq, sub_self, mul_zero]
    have hi : ∑ v : κ, (R i - R v) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        Finset.sum_nonneg fun v _ ↦ sq_nonneg _).mp hzero i (Finset.mem_univ i)
    have hij : (R i - R j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · intro hall
    have hzero : ∑ u : κ, ∑ v : κ, (R u - R v) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      rw [hall u v, sub_self, sq, zero_mul]
    rw [sum_sub_sq_eq] at hzero
    linarith

/-- Rate gap `R_{max} - R_{min}` (Section V, Fig. 6(c)). -/
noncomputable def rateGap {κ : Type*} [Fintype κ] [Nonempty κ] (R : κ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty R - Finset.univ.inf' Finset.univ_nonempty R

/-- Definitional unfolding of `rateGap`. -/
theorem rateGap_def {κ : Type*} [Fintype κ] [Nonempty κ] (R : κ → ℝ) :
    rateGap R =
      Finset.univ.sup' Finset.univ_nonempty R - Finset.univ.inf' Finset.univ_nonempty R := by
  rw [rateGap]

/-- Nonnegativity of `rateGap`. -/
theorem rateGap_nonneg {κ : Type*} [Fintype κ] [Nonempty κ] (R : κ → ℝ) :
    0 ≤ rateGap R := by
  rw [rateGap_def]
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  exact sub_nonneg.mpr
    ((Finset.inf'_le R (Finset.mem_univ k₀)).trans (Finset.le_sup' R (Finset.mem_univ k₀)))

/-- `rateGap R = 0` if and only if all coordinates of `R` are equal. -/
theorem rateGap_eq_zero_iff {κ : Type*} [Fintype κ] [Nonempty κ] (R : κ → ℝ) :
    rateGap R = 0 ↔ ∀ i j : κ, R i = R j := by
  rw [rateGap_def, sub_eq_zero]
  constructor
  · intro heq i j
    have hi : R i = Finset.univ.inf' Finset.univ_nonempty R :=
      le_antisymm ((Finset.le_sup' R (Finset.mem_univ i)).trans_eq heq)
        (Finset.inf'_le R (Finset.mem_univ i))
    have hj : R j = Finset.univ.inf' Finset.univ_nonempty R :=
      le_antisymm ((Finset.le_sup' R (Finset.mem_univ j)).trans_eq heq)
        (Finset.inf'_le R (Finset.mem_univ j))
    exact hi.trans hj.symm
  · intro hall
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty R
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty R
    rw [hi, hj, hall i j]

/-- Vanishing of `rateGap` coincides with absolute fairness (`jainsFairnessIndex R = 1`) for any
nonzero rate profile. -/
theorem rateGap_eq_zero_iff_jainsFairnessIndex_eq_one {κ : Type*} [Fintype κ] [Nonempty κ]
    {R : κ → ℝ} (hne : ∃ k, R k ≠ 0) :
    rateGap R = 0 ↔ jainsFairnessIndex R = 1 :=
  (rateGap_eq_zero_iff R).trans (jainsFairnessIndex_eq_one_iff hne).symm

end PerformanceMetrics

end Papers.arxiv_2207_08588
