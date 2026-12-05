module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Bin Li, Zizhan Zheng, Y.
   Thomas Hou, Bo Ji, "Towards Optimal Tradeoff Between Data Freshness and Update Cost in
   Information-update Systems", arXiv:2204.14123 (v1), https://arxiv.org/abs/2204.14123, DOI:
   https://doi.org/10.1109/JIOT.2023.3234872. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14123.BernoulliArrivals
import Mathlib.Tactic

/-!
# General-Measure Policy Design Guidelines for Arbitrary Arrival Processes

This module generalizes the policy design guidelines of Section IV (Lemmas 1 and 2, and the
combined reduction $\Pi \to \Pi^{R+}$) and Eqs. (4)–(5) of `arXiv:2204.14123v1` from finite-support
distributions to arbitrary probability spaces `(Ω, μ)` with measurable arrival processes
`R : Ω → RequestStream`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_14123.measureExpectedTotalCost`,
  `Papers.arxiv_2204_14123.measureExpectedAvgCostN`,
  `Papers.arxiv_2204_14123.HasMeasureLongTermAvgCost`,
  `Papers.arxiv_2204_14123.hasBernoulliLongTermAvgCost_iff_hasMeasureLongTermAvgCost`
* `Papers.arxiv_2204_14123.totalCost_eq_of_isArrivalTime_eq`,
  `Papers.arxiv_2204_14123.measurable_totalCost_of_isOnlinePolicy_comp`,
  `Papers.arxiv_2204_14123.integrable_totalCost_of_isOnline_isCappedReactive_measure`,
  `Papers.arxiv_2204_14123.integrable_totalCost_of_pointwise_le`,
  `Papers.arxiv_2204_14123.integrable_reactifySchedule_of_integrable`
* `Papers.arxiv_2204_14123.reactive_policy_sufficient_measure`,
  `Papers.arxiv_2204_14123.capped_reactive_policy_sufficient_measure`,
  `Papers.arxiv_2204_14123.online_capped_reactive_policy_sufficient_measure`,
  `Papers.arxiv_2204_14123.isCappedReactiveSchedule_iff_isReactiveSchedule_of_lt`

## Source correspondence

* Section III (`sec:model`), Eqs. (4)–(5): `measureExpectedTotalCost`, `measureExpectedAvgCostN`,
  `HasMeasureLongTermAvgCost`, `hasBernoulliLongTermAvgCost_iff_hasMeasureLongTermAvgCost`.
* Section IV (`sec:algDesign`), Lemma 1 (`lemma:reactive_policy_sufficient`), Lemma 2 (`lemma:r+`),
  and Eq. (8): `reactive_policy_sufficient_measure`, `capped_reactive_policy_sufficient_measure`,
  `online_capped_reactive_policy_sufficient_measure`,
  `isCappedReactiveSchedule_iff_isReactiveSchedule_of_lt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_14123

open MeasureTheory Filter
open scoped BigOperators

universe u

/-! ### General-Measure Expected Cost and Long-Term Average Cost -/

/-- Expected total cost $\mathbb{E}[C^\pi(N)]$ of serving `N` requests under policy `π` and a
general request arrival process `R : Ω → RequestStream` with law `μ`. -/
noncomputable def measureExpectedTotalCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → RequestStream) (f : ℕ → ℝ) (p : ℝ) (π : Policy) (N : ℕ) : ℝ :=
  ∫ ω, totalCost f p (π (R ω)) (R ω) N ∂μ

theorem measureExpectedTotalCost_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → RequestStream) (f : ℕ → ℝ) (p : ℝ) (π : Policy) (N : ℕ) :
    measureExpectedTotalCost μ R f p π N = ∫ ω, totalCost f p (π (R ω)) (R ω) N ∂μ := by rfl

@[simp]
theorem measureExpectedTotalCost_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → RequestStream) (f : ℕ → ℝ) (p : ℝ) (π : Policy) :
    measureExpectedTotalCost μ R f p π 0 = 0 := by
  simp [measureExpectedTotalCost]

/-- Expected average cost per request $\mathbb{E}[C^\pi(N)] / N$ over `N` requests under policy
`π` and a general request arrival process `(μ, R)`. -/
noncomputable def measureExpectedAvgCostN {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → RequestStream) (f : ℕ → ℝ) (p : ℝ) (π : Policy) (N : ℕ) : ℝ :=
  measureExpectedTotalCost μ R f p π N / (N : ℝ)

theorem measureExpectedAvgCostN_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → RequestStream) (f : ℕ → ℝ) (p : ℝ) (π : Policy) (N : ℕ) :
    measureExpectedAvgCostN μ R f p π N = measureExpectedTotalCost μ R f p π N / (N : ℝ) := by rfl

/-- Predicate stating that the long-term average expected cost
$\bar{C}^\pi = \lim_{N \to \infty} \mathbb{E}[C^\pi(N)] / N$ under a general arrival process
`(μ, R)` equals `c` (with integrable finite-horizon costs). -/
def HasMeasureLongTermAvgCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → RequestStream) (f : ℕ → ℝ) (p : ℝ) (π : Policy) (c : ℝ) : Prop :=
  (∀ N, Integrable (fun ω ↦ totalCost f p (π (R ω)) (R ω) N) μ) ∧
    Filter.Tendsto (fun N ↦ measureExpectedAvgCostN μ R f p π N) Filter.atTop (nhds c)

theorem hasMeasureLongTermAvgCost_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → RequestStream) (f : ℕ → ℝ) (p : ℝ) (π : Policy) (c : ℝ) :
    HasMeasureLongTermAvgCost μ R f p π c ↔
      (∀ N, Integrable (fun ω ↦ totalCost f p (π (R ω)) (R ω) N) μ) ∧
        Filter.Tendsto (fun N ↦ measureExpectedAvgCostN μ R f p π N) Filter.atTop (nhds c) :=
  Iff.rfl

theorem bernoulliExpectedTotalCost_eq_measureExpectedTotalCost
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (f : ℕ → ℝ) (p : ℝ) (π : Policy) (N : ℕ) :
    bernoulliExpectedTotalCost lam h0 h1 f p π N =
      measureExpectedTotalCost (bernoulliArrivalMeasure lam h0 h1)
        geometricInterarrivalStream f p π N := by
  rw [bernoulliExpectedTotalCost_def, measureExpectedTotalCost_def]

theorem bernoulliExpectedAvgCostN_eq_measureExpectedAvgCostN
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (f : ℕ → ℝ) (p : ℝ) (π : Policy) (N : ℕ) :
    bernoulliExpectedAvgCostN lam h0 h1 f p π N =
      measureExpectedAvgCostN (bernoulliArrivalMeasure lam h0 h1)
        geometricInterarrivalStream f p π N := by
  rw [bernoulliExpectedAvgCostN_def, measureExpectedAvgCostN_def,
    bernoulliExpectedTotalCost_eq_measureExpectedTotalCost]

/-- `HasBernoulliLongTermAvgCost` is the exact specialization of `HasMeasureLongTermAvgCost` to
`bernoulliArrivalMeasure` and `geometricInterarrivalStream`. -/
theorem hasBernoulliLongTermAvgCost_iff_hasMeasureLongTermAvgCost
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (f : ℕ → ℝ) (p : ℝ) (π : Policy) (c : ℝ) :
    HasBernoulliLongTermAvgCost lam h0 h1 f p π c ↔
      HasMeasureLongTermAvgCost (bernoulliArrivalMeasure lam h0 h1)
        geometricInterarrivalStream f p π c := by
  rw [hasBernoulliLongTermAvgCost_iff, hasMeasureLongTermAvgCost_iff]
  simp only [bernoulliExpectedAvgCostN_eq_measureExpectedAvgCostN]

/-- Pointwise sample-path dominance implies expected total-cost dominance under any measure `μ`. -/
theorem measureExpectedTotalCost_le_of_pointwise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → RequestStream) {f : ℕ → ℝ} {p : ℝ} {π' π : Policy} {N : ℕ}
    (hi' : Integrable (fun ω ↦ totalCost f p (π' (R ω)) (R ω) N) μ)
    (hi : Integrable (fun ω ↦ totalCost f p (π (R ω)) (R ω) N) μ)
    (h : ∀ req, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) :
    measureExpectedTotalCost μ R f p π' N ≤ measureExpectedTotalCost μ R f p π N :=
  integral_mono hi' hi (fun ω ↦ h (R ω))

/-- Pointwise sample-path dominance implies expected $N$-request average-cost dominance under any
measure `μ`. -/
theorem measureExpectedAvgCostN_le_of_pointwise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → RequestStream) {f : ℕ → ℝ} {p : ℝ} {π' π : Policy} {N : ℕ}
    (hi' : Integrable (fun ω ↦ totalCost f p (π' (R ω)) (R ω) N) μ)
    (hi : Integrable (fun ω ↦ totalCost f p (π (R ω)) (R ω) N) μ)
    (h : ∀ req, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) :
    measureExpectedAvgCostN μ R f p π' N ≤ measureExpectedAvgCostN μ R f p π N :=
  div_le_div_of_nonneg_right
    (measureExpectedTotalCost_le_of_pointwise μ R hi' hi h) (Nat.cast_nonneg N)

/-- Pointwise sample-path dominance implies long-term average expected cost dominance under any
measure `μ`. -/
theorem hasMeasureLongTermAvgCost_le_of_pointwise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → RequestStream) {f : ℕ → ℝ} {p : ℝ} {π' π : Policy} {c' c : ℝ}
    (hc' : HasMeasureLongTermAvgCost μ R f p π' c')
    (hc : HasMeasureLongTermAvgCost μ R f p π c)
    (h : ∀ req N, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) :
    c' ≤ c :=
  le_of_tendsto_of_tendsto hc'.2 hc.2
    (Filter.Eventually.of_forall (fun N ↦
      measureExpectedAvgCostN_le_of_pointwise μ R (hc'.1 N) (hc.1 N) (fun req ↦ h req N)))

/-! ### Prefix Determination and Measurability of Online-Policy Costs -/

/-- For `N ≥ 1`, the `N`-th request arrival time equals `T` if and only if `T` is an arrival time
and exactly `N` requests arrive in `[1, T]`. -/
theorem RequestStream.r_eq_iff_isArrivalTime_and_card (req : RequestStream) {N : ℕ} (hN : 1 ≤ N)
    (T : ℕ) :
    req.r N = T ↔
      req.isArrivalTime T = true ∧
        ((Finset.Icc 1 T).filter (fun s ↦ req.isArrivalTime s = true)).card = N := by
  have hcard : ∀ k : ℕ, 1 ≤ k →
      ((Finset.Icc 1 (req.r k)).filter (fun s ↦ req.isArrivalTime s = true)).card = k := by
    intro k hk
    have himg : (Finset.Icc 1 (req.r k)).filter (fun s ↦ req.isArrivalTime s = true) =
        (Finset.Icc 1 k).image req.r := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc, req.isArrivalTime_eq_true_iff,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨_, hle⟩, j, hj1, rfl⟩
        exact ⟨j, ⟨hj1, req.r_le_iff.1 hle⟩, rfl⟩
      · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩
        exact ⟨⟨req.one_le_r hj1, req.r_le_iff.2 hjk⟩, j, hj1, rfl⟩
    simp [himg, Finset.card_image_of_injective _ req.injective]
  constructor
  · rintro rfl; exact ⟨req.isArrivalTime_r hN, hcard N hN⟩
  · rintro ⟨harr, hcnt⟩
    obtain ⟨k, hk1, rfl⟩ := (req.isArrivalTime_eq_true_iff T).1 harr
    rw [(hcard k hk1).symm.trans hcnt]

/-- If two request streams have identical arrival indicators up to `T = req₁.r N`, then they have
identical arrival times `r j` for every `j ≤ N`. -/
theorem r_eq_of_isArrivalTime_eq {req₁ req₂ : RequestStream} {N T : ℕ}
    (hrN : req₁.r N = T) (harr : ∀ s ≤ T, req₁.isArrivalTime s = req₂.isArrivalTime s)
    {j : ℕ} (hj : j ≤ N) :
    req₁.r j = req₂.r j := by
  by_cases hj0 : j = 0
  · subst hj0; simp
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    have hleT : req₁.r j ≤ T := (req₁.r_le_iff.2 hj).trans_eq hrN
    have h1 := (req₁.r_eq_iff_isArrivalTime_and_card hj1 (req₁.r j)).1 rfl
    have h2 : req₂.isArrivalTime (req₁.r j) = true ∧
        ((Finset.Icc 1 (req₁.r j)).filter (fun s ↦ req₂.isArrivalTime s = true)).card = j := by
      refine ⟨(harr (req₁.r j) hleT).symm.trans h1.1, ?_⟩
      have hfilt : (Finset.Icc 1 (req₁.r j)).filter (fun s ↦ req₂.isArrivalTime s = true) =
          (Finset.Icc 1 (req₁.r j)).filter (fun s ↦ req₁.isArrivalTime s = true) :=
        Finset.filter_congr (fun s hs ↦ by rw [harr s ((Finset.mem_Icc.1 hs).2.trans hleT)])
      rw [hfilt, h1.2]
    exact ((req₂.r_eq_iff_isArrivalTime_and_card hj1 (req₁.r j)).2 h2).symm

/-- For an online policy `π`, the `N`-request total cost depends only on the arrival indicators up
to time `T = req₁.r N`. -/
theorem totalCost_eq_of_isArrivalTime_eq {f : ℕ → ℝ} {p : ℝ} {π : Policy} (hπ : IsOnlinePolicy π)
    {req₁ req₂ : RequestStream} {N T : ℕ} (hrN : req₁.r N = T)
    (harr : ∀ s ≤ T, req₁.isArrivalTime s = req₂.isArrivalTime s) :
    totalCost f p (π req₁) req₁ N = totalCost f p (π req₂) req₂ N :=
  totalCost_congr
    (fun _ hj ↦ r_eq_of_isArrivalTime_eq hrN harr hj)
    (fun _ ht ↦ hπ.congr (fun s hs ↦ harr s ((hs.trans ht).trans_eq hrN)))

/-- Under any measurable request arrival process `R : Ω → RequestStream`, every online policy `π`
induces a measurable `N`-request total cost function `ω ↦ totalCost f p (π (R ω)) (R ω) N`. -/
theorem measurable_totalCost_of_isOnlinePolicy_comp {Ω : Type*} [MeasurableSpace Ω]
    {R : Ω → RequestStream} (hR : ∀ t, Measurable (fun ω ↦ (R ω).isArrivalTime t))
    (f : ℕ → ℝ) (p : ℝ) {π : Policy} (hπ : IsOnlinePolicy π) (N : ℕ) :
    Measurable (fun ω ↦ totalCost f p (π (R ω)) (R ω) N) := by
  by_cases hN0 : N = 0
  · subst hN0; simp only [totalCost_zero]; exact measurable_const
  · classical
    let term : ℕ → Ω → ℝ := fun T ω ↦
      if (R ω).r N = T then totalCost f p (π (R ω)) (R ω) N else 0
    have hmeas_term : ∀ T, Measurable (term T) := by
      intro T
      let prefixMap : Ω → (Fin (T + 1) → Bool) := fun ω s ↦ (R ω).isArrivalTime s.1
      let evalT : (Fin (T + 1) → Bool) → ℝ := fun b ↦
        if h : ∃ ω, prefixMap ω = b ∧ (R ω).r N = T then
          totalCost f p (π (R h.choose)) (R h.choose) N
        else 0
      have heq : term T = evalT ∘ prefixMap := by
        funext ω
        dsimp only [term, Function.comp_apply, evalT]
        by_cases hT : (R ω).r N = T
        · have hex : ∃ ω', prefixMap ω' = prefixMap ω ∧ (R ω').r N = T := ⟨ω, rfl, hT⟩
          simp only [hT, ↓reduceIte, hex, ↓reduceDIte]
          obtain ⟨hpref, hrN'⟩ := hex.choose_spec
          exact (totalCost_eq_of_isArrivalTime_eq hπ hrN'
            (fun s hs ↦ congrFun hpref ⟨s, Nat.lt_succ_of_le hs⟩)).symm
        · have hnot : ¬ ∃ ω', prefixMap ω' = prefixMap ω ∧ (R ω').r N = T := by
            rintro ⟨ω', hpref, hrN'⟩
            exact hT ((r_eq_of_isArrivalTime_eq hrN'
              (fun s hs ↦ congrFun hpref ⟨s, Nat.lt_succ_of_le hs⟩) le_rfl).symm.trans hrN')
          simp only [hT, ↓reduceIte, hnot, ↓reduceDIte]
      rw [heq]
      exact Measurable.of_discrete.comp (measurable_pi_iff.2 (fun s ↦ hR s.1))
    let F : ℕ → Ω → ℝ := fun M ω ↦ ∑ T ∈ Finset.range M, term T ω
    refine measurable_of_tendsto_metrizable
      (fun M ↦ Finset.measurable_sum (Finset.range M) (fun T _ ↦ hmeas_term T))
      (tendsto_pi_nhds.2 fun ω ↦ tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [eventually_gt_atTop ((R ω).r N)] with M hM
    dsimp only [F, term]
    rw [Finset.sum_eq_single ((R ω).r N)]
    · simp
    · intro T _ hne; simp [Ne.symm hne]
    · intro hnotMem; exact False.elim (hnotMem (Finset.mem_range.2 hM))

/-- Each slot arrival indicator of `geometricInterarrivalStream` is measurable on `ℕ → ℕ`. -/
theorem measurable_isArrivalTime_geometricInterarrivalStream (t : ℕ) :
    Measurable (fun ξ : ℕ → ℕ ↦ (geometricInterarrivalStream ξ).isArrivalTime t) := by
  let restrictT : (ℕ → ℕ) → (Fin t → ℕ) := fun ξ i ↦ ξ i.1
  let evalT : (Fin t → ℕ) → Bool := fun u ↦
    (geometricInterarrivalStream (fun i ↦ if h : i < t then u ⟨i, h⟩ else 0)).isArrivalTime t
  have heq : (fun ξ : ℕ → ℕ ↦ (geometricInterarrivalStream ξ).isArrivalTime t) =
      evalT ∘ restrictT := by
    funext ξ
    dsimp only [Function.comp_apply, evalT, restrictT]
    have hle : t ≤ interarrivalTime ξ t := by
      simpa only [geometricInterarrivalStream_r] using (geometricInterarrivalStream ξ).le_r t
    exact isArrivalTime_geometricInterarrivalStream_congr (fun i hi ↦ by simp [hi]) hle
  rw [heq]
  exact Measurable.of_discrete.comp (measurable_pi_iff.2 (fun i ↦ measurable_pi_apply i.1))

/-! ### Integrability under Capped Reactive and Reactive Transformations -/

/-- Every online capped reactive policy has integrable `N`-request total cost under any finite
measure `μ` (in particular any probability measure) and any measurable request arrival process
`R`, whenever `f 0 = 0`, `∀ d, 0 ≤ f d`, and `0 ≤ p`. -/
theorem integrable_totalCost_of_isOnline_isCappedReactive_measure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {R : Ω → RequestStream} (hR : ∀ t, Measurable (fun ω ↦ (R ω).isArrivalTime t))
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ d, 0 ≤ f d) {p : ℝ} (hp : 0 ≤ p)
    {π : Policy} (hπ_on : IsOnlinePolicy π) (hπ_cap : IsCappedReactivePolicy f p π) (N : ℕ) :
    Integrable (fun ω ↦ totalCost f p (π (R ω)) (R ω) N) μ := by
  refine Integrable.of_bound
    (measurable_totalCost_of_isOnlinePolicy_comp hR f p hπ_on N).aestronglyMeasurable
    ((N : ℝ) * p) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (totalCost_nonneg hf_nn hp (π (R ω)) (R ω) N)]
  exact totalCost_le_mul_p_of_isCappedReactiveSchedule hf0 p (hπ_cap.schedule (R ω)) N

/-- If an online policy `π'` is sample-path dominated by a policy `π` with integrable `N`-request
total cost (under `0 ≤ f` and `0 ≤ p`), then `π'` also has integrable `N`-request total cost. -/
theorem integrable_totalCost_of_pointwise_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {R : Ω → RequestStream}
    (hR : ∀ t, Measurable (fun ω ↦ (R ω).isArrivalTime t))
    {f : ℕ → ℝ} (hf_nn : ∀ d, 0 ≤ f d) {p : ℝ} (hp : 0 ≤ p)
    {π' π : Policy} (hπ' : IsOnlinePolicy π') {N : ℕ}
    (hint : Integrable (fun ω ↦ totalCost f p (π (R ω)) (R ω) N) μ)
    (hle : ∀ req, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) :
    Integrable (fun ω ↦ totalCost f p (π' (R ω)) (R ω) N) μ := by
  refine hint.mono'
    (measurable_totalCost_of_isOnlinePolicy_comp hR f p hπ' N).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (totalCost_nonneg hf_nn hp (π' (R ω)) (R ω) N)]
  exact hle (R ω)

private theorem isOnlinePolicy_reactifySchedule {π : Policy} (hπ : IsOnlinePolicy π) :
    IsOnlinePolicy (fun req ↦ reactifySchedule req (π req)) := by
  rw [isOnlinePolicy_iff]
  refine ⟨fun req ↦ reactifySchedule_zero req (π req), ?_⟩
  intro req₁ req₂ t hEq
  simp only [reactifySchedule_eq_prevArrivalTime]
  have hprev : req₁.prevArrivalTime t = req₂.prevArrivalTime t := by
    rw [RequestStream.prevArrivalTime_def, RequestStream.prevArrivalTime_def]
    congr 1
    apply Finset.filter_congr
    intro s hs
    rw [hEq s (le_of_lt (Finset.mem_Ico.1 hs).2)]
  rw [hEq t le_rfl, hprev]
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq, Finset.card_pos, Finset.Nonempty, Finset.mem_filter]
  refine exists_congr (fun s ↦ and_congr_right (fun hs ↦ ?_))
  rw [hπ.congr (fun r hr ↦ hEq r (hr.trans (Finset.mem_Ioc.1 hs).2))]

/-- If an online policy `π` has integrable `N`-request total cost under `(μ, R)`, then its
reactive modification `fun req ↦ reactifySchedule req (π req)` also has integrable `N`-request
total cost (whenever `0 ≤ f`, `f` is non-decreasing, and `0 ≤ p`). -/
theorem integrable_reactifySchedule_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {R : Ω → RequestStream}
    (hR : ∀ t, Measurable (fun ω ↦ (R ω).isArrivalTime t))
    {f : ℕ → ℝ} (hf_nn : ∀ d, 0 ≤ f d) (hf : Monotone f) {p : ℝ} (hp : 0 ≤ p)
    {π : Policy} (hπ : IsOnlinePolicy π) {N : ℕ}
    (hint : Integrable (fun ω ↦ totalCost f p (π (R ω)) (R ω) N) μ) :
    Integrable (fun ω ↦ totalCost f p (reactifySchedule (R ω) (π (R ω))) (R ω) N) μ :=
  integrable_totalCost_of_pointwise_le hR hf_nn hp (isOnlinePolicy_reactifySchedule hπ) hint
    (fun req ↦ totalCost_reactifySchedule_le hf hp req (π req) N)

/-- For any online policy `π`, `capReactivePolicy f p π` has integrable `N`-request total cost
under any finite measure `μ` and measurable arrival process `R`. -/
theorem integrable_capReactivePolicy_measure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {R : Ω → RequestStream} (hR : ∀ t, Measurable (fun ω ↦ (R ω).isArrivalTime t))
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf : Monotone f) {p : ℝ} (hp : 0 ≤ p)
    {π : Policy} (hπ : IsOnlinePolicy π) (N : ℕ) :
    Integrable (fun ω ↦ totalCost f p (capReactivePolicy f p π (R ω)) (R ω) N) μ :=
  integrable_totalCost_of_isOnline_isCappedReactive_measure μ hR hf0
    (fun d ↦ hf0 ▸ hf (Nat.zero_le d)) hp
    (isOnlinePolicy_capReactivePolicy f p hπ)
    (isCappedReactivePolicy_capReactivePolicy f p π) N

/-- For any online policy `π`, `toCappedReactivePolicy f p π` has integrable `N`-request total cost
under any finite measure `μ` and measurable arrival process `R`. -/
theorem integrable_toCappedReactivePolicy_measure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {R : Ω → RequestStream} (hR : ∀ t, Measurable (fun ω ↦ (R ω).isArrivalTime t))
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf : Monotone f) {p : ℝ} (hp : 0 ≤ p)
    {π : Policy} (hπ : IsOnlinePolicy π) (N : ℕ) :
    Integrable (fun ω ↦ totalCost f p (toCappedReactivePolicy f p π (R ω)) (R ω) N) μ :=
  integrable_totalCost_of_isOnline_isCappedReactive_measure μ hR hf0
    (fun d ↦ hf0 ▸ hf (Nat.zero_le d)) hp
    (isOnlinePolicy_toCappedReactivePolicy f p hπ)
    (isCappedReactivePolicy_toCappedReactivePolicy f p π) N

/-! ### General-Measure Policy Design Guidelines (Section IV, Lemmas 1 and 2) -/

/-- General-measure Lemma 1 (integrable-both-sides variant, requiring no online or measurability
assumptions): for any policy `π`, there exists a reactive policy `π'` dominating `π`
sample-path-wise and in `HasMeasureLongTermAvgCost` on any measure space. -/
theorem reactive_policy_sufficient_measure_of_hasLongTermAvgCost {f : ℕ → ℝ} {p : ℝ}
    (hf : Monotone f) (hp : 0 ≤ p) (π : Policy) :
    ∃ π' : Policy,
      IsReactivePolicy π' ∧ (IsOnlinePolicy π → IsOnlinePolicy π') ∧
      (∀ req N, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) ∧
      (∀ req N, avgCostN f p (π' req) req N ≤ avgCostN f p (π req) req N) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (R : Ω → RequestStream) {c' c : ℝ},
        HasMeasureLongTermAvgCost μ R f p π' c' → HasMeasureLongTermAvgCost μ R f p π c →
        c' ≤ c) := by
  obtain ⟨π', hreact', hon', hcost', havg', _⟩ := reactive_policy_sufficient.{u} hf hp π
  exact ⟨π', hreact', hon', hcost', havg',
    fun μ R _ _ hc' hc ↦ hasMeasureLongTermAvgCost_le_of_pointwise μ R hc' hc hcost'⟩

/-- General-measure Lemma 1 for arbitrary probability spaces `(Ω, μ)` and measurable arrival
processes `R`, automatically proving finite-horizon integrability of `π'` when `π` is online. -/
theorem reactive_policy_sufficient_measure {f : ℕ → ℝ} {p : ℝ}
    (hf_nn : ∀ d, 0 ≤ f d) (hf : Monotone f) (hp : 0 ≤ p) (π : Policy) :
    ∃ π' : Policy,
      IsReactivePolicy π' ∧ (IsOnlinePolicy π → IsOnlinePolicy π') ∧
      (∀ req N, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) ∧
      (∀ req N, avgCostN f p (π' req) req N ≤ avgCostN f p (π req) req N) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (R : Ω → RequestStream) {c' c : ℝ},
        HasMeasureLongTermAvgCost μ R f p π' c' → HasMeasureLongTermAvgCost μ R f p π c →
        c' ≤ c) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (R : Ω → RequestStream) (_ : ∀ t, Measurable (fun ω ↦ (R ω).isArrivalTime t))
        (_ : IsOnlinePolicy π) {c' c : ℝ},
        Filter.Tendsto (fun N ↦ measureExpectedAvgCostN μ R f p π' N) Filter.atTop (nhds c') →
        HasMeasureLongTermAvgCost μ R f p π c →
        HasMeasureLongTermAvgCost μ R f p π' c' ∧ c' ≤ c) := by
  obtain ⟨π', hreact', hon', hcost', havg', _⟩ := reactive_policy_sufficient.{u} hf hp π
  refine ⟨π', hreact', hon', hcost', havg',
    fun μ R _ _ hc' hc ↦ hasMeasureLongTermAvgCost_le_of_pointwise μ R hc' hc hcost',
    fun μ _ R hR hπ_on _ _ htend hc ↦ ?_⟩
  have hc' : HasMeasureLongTermAvgCost μ R f p π' _ :=
    ⟨fun N ↦ integrable_totalCost_of_pointwise_le hR hf_nn hp (hon' hπ_on) (hc.1 N)
      (fun req ↦ hcost' req N), htend⟩
  exact ⟨hc', hasMeasureLongTermAvgCost_le_of_pointwise μ R hc' hc hcost'⟩

/-- General-measure Lemma 2 for arbitrary probability spaces `(Ω, μ)` and measurable arrival
processes `R`, automatically proving finite-horizon integrability of `π'` when `π` is online. -/
theorem capped_reactive_policy_sufficient_measure {f : ℕ → ℝ} {p : ℝ}
    (hf0 : f 0 = 0) (hf : Monotone f) (hp : 0 ≤ p) {π : Policy} (hπ : IsReactivePolicy π) :
    ∃ π' : Policy,
      IsCappedReactivePolicy f p π' ∧ (IsOnlinePolicy π → IsOnlinePolicy π') ∧
      (∀ req N, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) ∧
      (∀ req N, avgCostN f p (π' req) req N ≤ avgCostN f p (π req) req N) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (R : Ω → RequestStream) {c' c : ℝ},
        HasMeasureLongTermAvgCost μ R f p π' c' → HasMeasureLongTermAvgCost μ R f p π c →
        c' ≤ c) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (R : Ω → RequestStream) (_ : ∀ t, Measurable (fun ω ↦ (R ω).isArrivalTime t))
        (_ : IsOnlinePolicy π) {c' c : ℝ},
        Filter.Tendsto (fun N ↦ measureExpectedAvgCostN μ R f p π' N) Filter.atTop (nhds c') →
        HasMeasureLongTermAvgCost μ R f p π c →
        HasMeasureLongTermAvgCost μ R f p π' c' ∧ c' ≤ c) := by
  obtain ⟨π', hcap', hon', hcost', havg', _⟩ := capped_reactive_policy_sufficient.{u} hf0 hf p hπ
  refine ⟨π', hcap', hon', hcost', havg',
    fun μ R _ _ hc' hc ↦ hasMeasureLongTermAvgCost_le_of_pointwise μ R hc' hc hcost',
    fun μ _ R hR hπ_on _ _ htend hc ↦ ?_⟩
  have hf_nn : ∀ d, 0 ≤ f d := fun d ↦ hf0 ▸ hf (Nat.zero_le d)
  have hc' : HasMeasureLongTermAvgCost μ R f p π' _ :=
    ⟨fun N ↦ integrable_totalCost_of_isOnline_isCappedReactive_measure μ hR hf0 hf_nn hp
      (hon' hπ_on) hcap' N, htend⟩
  exact ⟨hc', hasMeasureLongTermAvgCost_le_of_pointwise μ R hc' hc hcost'⟩

/-- General-measure combined reduction from online policies `Π` to online capped reactive policies
`Π^{R+}` for arbitrary probability spaces `(Ω, μ)` and measurable arrival processes `R`. -/
theorem online_capped_reactive_policy_sufficient_measure {f : ℕ → ℝ} {p : ℝ}
    (hf0 : f 0 = 0) (hf : Monotone f) (hp : 0 ≤ p) {π : Policy} (hπ : IsOnlinePolicy π) :
    ∃ π' : Policy,
      IsOnlinePolicy π' ∧ IsCappedReactivePolicy f p π' ∧
      (∀ req N, totalCost f p (π' req) req N ≤ totalCost f p (π req) req N) ∧
      (∀ req N, avgCostN f p (π' req) req N ≤ avgCostN f p (π req) req N) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (R : Ω → RequestStream) {c' c : ℝ},
        HasMeasureLongTermAvgCost μ R f p π' c' → HasMeasureLongTermAvgCost μ R f p π c →
        c' ≤ c) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (R : Ω → RequestStream) (_ : ∀ t, Measurable (fun ω ↦ (R ω).isArrivalTime t))
        {c' c : ℝ},
        Filter.Tendsto (fun N ↦ measureExpectedAvgCostN μ R f p π' N) Filter.atTop (nhds c') →
        HasMeasureLongTermAvgCost μ R f p π c →
        HasMeasureLongTermAvgCost μ R f p π' c' ∧ c' ≤ c) := by
  obtain ⟨π', hon', hcap', hcost', havg', _⟩ :=
    online_capped_reactive_policy_sufficient.{u} hf0 hf hp hπ
  refine ⟨π', hon', hcap', hcost', havg',
    fun μ R _ _ hc' hc ↦ hasMeasureLongTermAvgCost_le_of_pointwise μ R hc' hc hcost',
    fun μ _ R hR _ _ htend hc ↦ ?_⟩
  have hf_nn : ∀ d, 0 ≤ f d := fun d ↦ hf0 ▸ hf (Nat.zero_le d)
  have hc' : HasMeasureLongTermAvgCost μ R f p π' _ :=
    ⟨fun N ↦ integrable_totalCost_of_isOnline_isCappedReactive_measure μ hR hf0 hf_nn hp
      hon' hcap' N, htend⟩
  exact ⟨hc', hasMeasureLongTermAvgCost_le_of_pointwise μ R hc' hc hcost'⟩

/-! ### Unbounded Staleness Threshold ($\Delta^* = \infty$) -/

/-- When `f d < p` for every `d : ℕ` (corresponding to $\Delta^* = \infty$), capped reactive
schedules coincide with reactive schedules. -/
theorem isCappedReactiveSchedule_iff_isReactiveSchedule_of_lt {f : ℕ → ℝ} {p : ℝ}
    (hlt : ∀ d, f d < p) (req : RequestStream) (u : ℕ → Bool) :
    IsCappedReactiveSchedule f p req u ↔ IsReactiveSchedule req u := by
  rw [isCappedReactiveSchedule_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ hge ↦ ?_⟩⟩
  exact False.elim ((not_le_of_gt (hlt _)) hge)

/-- When `f d < p` for every `d : ℕ` ($\Delta^* = \infty$), the class `Π^{R+}` of capped reactive
policies coincides with the class `Π^R` of reactive policies. -/
theorem isCappedReactivePolicy_iff_isReactivePolicy_of_lt {f : ℕ → ℝ} {p : ℝ}
    (hlt : ∀ d, f d < p) (π : Policy) :
    IsCappedReactivePolicy f p π ↔ IsReactivePolicy π := by
  simp only [isCappedReactivePolicy_iff, isReactivePolicy_iff,
    isCappedReactiveSchedule_iff_isReactiveSchedule_of_lt hlt]

end Papers.arxiv_2204_14123
