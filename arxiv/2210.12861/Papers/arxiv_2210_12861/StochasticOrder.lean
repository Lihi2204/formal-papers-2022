module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Huber, "Tight relative estimation in
   the mean of Bernoulli random variables", arXiv:2210.12861 (v1),
   https://arxiv.org/abs/2210.12861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12861.Defs
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2210_12861.GeoExpGamma

/-!
# Uniform Coupling, Stochastic Dominance, and DKLR Interval Tail Bounds

Formalizes the uniform coupling of Bernoulli counts, hitting-time distribution `NegBin(k, p)`,
Theorem 2.1 (stochastic dominance of shifted negative binomial laws in `p`), strong Markov
shifted-stream independence, and interval and partition relative-error tail bounds (both `IsRas`
and `IsStoppingTimeRas`) for the `DKLR` estimator in Section 2 of Mark Huber, *Tight relative
estimation in the mean of Bernoulli random variables* (`arXiv:2210.12861v1`).

## Main declarations

* `Papers.arxiv_2210_12861.uniformBernoulliCount_zero`,
  `Papers.arxiv_2210_12861.uniformBernoulliCount_succ`,
  `Papers.arxiv_2210_12861.uniformBernoulliCount_mono_t`,
  `Papers.arxiv_2210_12861.uniformBernoulliCount_mono_p`,
  `Papers.arxiv_2210_12861.uniformBernoulliCount_le`: basic counting identities and
  monotonicity properties of coupled uniform Bernoulli counts.
* `Papers.arxiv_2210_12861.uniformHittingTime_le_iff`,
  `Papers.arxiv_2210_12861.uniformHittingTime_anti_p`,
  `Papers.arxiv_2210_12861.uniformHittingTime_eq_add_iff`: characterization and pointwise
  anti-monotonicity `T_k(p') ≤ T_k(p)` for `p ≤ p'`.
* `Papers.arxiv_2210_12861.hasLaw_uniformHittingTime_shiftedNegBin`: the `k`-th success hitting
  time `T_k(p)` of iid `Unif([0, 1])` uniforms has law `NegBin(k, p)`
  (`shiftedNegBinMeasure k p`).
* `Papers.arxiv_2210_12861.shiftedNegBin_stochastic_order`,
  `Papers.arxiv_2210_12861.shiftedNegBin_lt_le`,
  `Papers.arxiv_2210_12861.shiftedNegBin_gt_ge`: Theorem 2.1 — if `p ≤ p'`, then
  `ℙ(T_k(p) ≤ a) ≤ ℙ(T_k(p') ≤ a)` and strict/upper-tail monotonicity corollaries.
* `Papers.arxiv_2210_12861.measurable_shiftedStream`,
  `Papers.arxiv_2210_12861.strongMarkov_shiftedStream`,
  `Papers.arxiv_2210_12861.dklr_upper_tail_bound`,
  `Papers.arxiv_2210_12861.dklr_lower_tail_bound`,
  `Papers.arxiv_2210_12861.dklr_interval_isRas`,
  `Papers.arxiv_2210_12861.dklr_partition_isRas`,
  `Papers.arxiv_2210_12861.dklr_interval_isStoppingTimeRas`,
  `Papers.arxiv_2210_12861.dklr_partition_isStoppingTimeRas`: strong Markov shifted-stream
  theorem, interval and partition `(ε, δ)`-ras guarantees for `find_k`, and Bernoulli-stream
  stopping times.

## Source correspondence

* Section 2 (`arXiv:2210.12861v1`, `L295` & Theorem 2.1): `uniformHittingTime_anti_p`,
  `hasLaw_uniformHittingTime_shiftedNegBin`, `shiftedNegBin_stochastic_order`.
* Section 2 (`arXiv:2210.12861v1`, eqs. (9)–(12) & `find_k`): `dklr_upper_tail_bound`,
  `dklr_lower_tail_bound`, `dklr_interval_isRas`, `dklr_partition_isRas`,
  `dklr_interval_isStoppingTimeRas`, `dklr_partition_isStoppingTimeRas`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12861

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal BigOperators

/-! ### Uniform Coupling and Hitting Time Properties -/

@[simp]
theorem uniformBernoulliCount_zero {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) (ω : Ω) :
    uniformBernoulliCount U p 0 ω = 0 := by
  simp [uniformBernoulliCount_def]

theorem uniformBernoulliCount_succ {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) (t : ℕ) (ω : Ω) :
    uniformBernoulliCount U p (t + 1) ω =
      uniformBernoulliCount U p t ω + if U t ω < p then 1 else 0 := by
  simp only [uniformBernoulliCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem uniformBernoulliCount_mono_t {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (ω : Ω) :
    uniformBernoulliCount U p t₁ ω ≤ uniformBernoulliCount U p t₂ ω := by
  simp only [uniformBernoulliCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono ht))

theorem uniformBernoulliCount_mono_p {Ω : Type*} (U : ℕ → Ω → ℝ) {p p' : ℝ}
    (hpp : p ≤ p') (t : ℕ) (ω : Ω) :
    uniformBernoulliCount U p t ω ≤ uniformBernoulliCount U p' t ω := by
  simp only [uniformBernoulliCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, lt_of_lt_of_le hi.2 hpp⟩

theorem uniformBernoulliCount_le {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) (t : ℕ) (ω : Ω) :
    uniformBernoulliCount U p t ω ≤ t := by
  simp only [uniformBernoulliCount_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem uniformHittingTime_le_iff {Ω : Type*} {U : ℕ → Ω → ℝ} {p : ℝ} {k m : ℕ} {ω : Ω}
    (hne : ∃ t : ℕ, k ≤ uniformBernoulliCount U p t ω) :
    uniformHittingTime U p k ω ≤ m ↔ k ≤ uniformBernoulliCount U p m ω := by
  rw [uniformHittingTime_def]
  constructor
  · intro hle
    have hmem : sInf {t : ℕ | k ≤ uniformBernoulliCount U p t ω} ∈
        {t : ℕ | k ≤ uniformBernoulliCount U p t ω} := Nat.sInf_mem hne
    exact hmem.trans (uniformBernoulliCount_mono_t U p hle ω)
  · intro hm
    exact Nat.sInf_le hm

/-- Pointwise monotonicity of coupled hitting times: if `p ≤ p'` and `k` successes eventually occur
at level `p`, then `T_k(p') ≤ T_k(p)`. -/
theorem uniformHittingTime_anti_p {Ω : Type*} (U : ℕ → Ω → ℝ) {p p' : ℝ} (hpp : p ≤ p')
    (k : ℕ) (ω : Ω) (hne : ∃ t : ℕ, k ≤ uniformBernoulliCount U p t ω) :
    uniformHittingTime U p' k ω ≤ uniformHittingTime U p k ω := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hne' : ∃ t : ℕ, k ≤ uniformBernoulliCount U p' t ω :=
    ⟨t₀, ht₀.trans (uniformBernoulliCount_mono_p U hpp t₀ ω)⟩
  rw [uniformHittingTime_le_iff hne']
  have hmem : uniformHittingTime U p k ω ∈ {t : ℕ | k ≤ uniformBernoulliCount U p t ω} := by
    rw [uniformHittingTime_def]
    exact Nat.sInf_mem ⟨t₀, ht₀⟩
  exact hmem.trans (uniformBernoulliCount_mono_p U hpp _ ω)

theorem uniformHittingTime_eq_add_iff {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) (ω : Ω) :
    uniformHittingTime U p k ω = n + k ↔
      uniformBernoulliCount U p (n + k - 1) ω = k - 1 ∧ U (n + k - 1) ω < p := by
  have hnk : n + k - 1 + 1 = n + k := by omega
  constructor
  · intro heq
    have hne : ∃ t : ℕ, k ≤ uniformBernoulliCount U p t ω := by
      by_contra h
      have hemp : {t : ℕ | k ≤ uniformBernoulliCount U p t ω} = ∅ := by
        ext t
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun ht ↦ h ⟨t, ht⟩
      rw [uniformHittingTime_def, hemp, Nat.sInf_empty] at heq
      omega
    have hle : k ≤ uniformBernoulliCount U p (n + k) ω :=
      (uniformHittingTime_le_iff hne).mp heq.le
    have hlt : uniformBernoulliCount U p (n + k - 1) ω < k := by
      by_contra hge
      push Not at hge
      have hle' : uniformHittingTime U p k ω ≤ n + k - 1 :=
        (uniformHittingTime_le_iff hne).mpr hge
      omega
    rw [← hnk, uniformBernoulliCount_succ] at hle
    split_ifs at hle with hU
    · exact ⟨by omega, hU⟩
    · omega
  · rintro ⟨hcount, hU⟩
    have hcount_nk : uniformBernoulliCount U p (n + k) ω = k := by
      rw [← hnk, uniformBernoulliCount_succ, ite_eq_left hU, hcount]
      omega
    have hne : ∃ t : ℕ, k ≤ uniformBernoulliCount U p t ω := ⟨n + k, hcount_nk.ge⟩
    refine le_antisymm ((uniformHittingTime_le_iff hne).mpr hcount_nk.ge) ?_
    rw [uniformHittingTime_def]
    refine le_csInf hne fun t ht ↦ ?_
    by_contra hlt
    push Not at hlt
    have hle_t : uniformBernoulliCount U p t ω ≤ uniformBernoulliCount U p (n + k - 1) ω :=
      uniformBernoulliCount_mono_t U p (by omega) ω
    rw [hcount] at hle_t
    exact absurd (ht.trans hle_t) (by omega)

/-! ### Negative Binomial Distribution of Uniform Hitting Times -/

private lemma uniformMeasure_Iio_real {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Iio p) = p := by
  rw [Measure.real, TauCeti.Probability.uniformMeasure_Iio zero_lt_one hp1,
    ENNReal.toReal_ofReal (by positivity)]
  simp

private lemma uniformMeasure_compl_Iio_real {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Iio p)ᶜ = 1 - p := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hadd := measureReal_add_measureReal_compl
    (μ := TauCeti.Probability.uniformMeasure 0 1) (s := Iio p) measurableSet_Iio
  simp only [Measure.real, measure_univ, ENNReal.toReal_one] at hadd
  have h0 : (TauCeti.Probability.uniformMeasure 0 1).real (Iio p) = p :=
    uniformMeasure_Iio_real hp hp1
  rw [Measure.real] at h0 ⊢
  linarith

private lemma prob_uniformHittingTime_singleton_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hU_meas : ∀ i, Measurable (U i)) (hindep : iIndepFun U P)
    (hU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    P.real {ω | uniformHittingTime U p k ω = n + k} =
      (shiftedNegBinMeasure k p).real {n + k} := by
  set N := n + k - 1
  have hevent : {ω | uniformHittingTime U p k ω = n + k} =
      ⋃ S ∈ (Finset.range N).powersetCard (k - 1),
        ⋂ i ∈ Finset.range (N + 1),
          U i ⁻¹' (if i = N then Iio p else if i ∈ S then Iio p else (Iio p)ᶜ) := by
    ext ω
    simp only [mem_ofPred_eq, uniformHittingTime_eq_add_iff U p hk n ω,
      uniformBernoulliCount_def, mem_iUnion, Finset.mem_powersetCard, mem_iInter, mem_preimage]
    constructor
    · rintro ⟨hcard, hUN⟩
      refine ⟨(Finset.range N).filter fun i ↦ U i ω < p, ⟨Finset.filter_subset _ _, hcard⟩, ?_⟩
      intro i hi
      by_cases hiN : i = N
      · subst hiN
        simpa using hUN
      · simp only [hiN, ↓reduceIte]
        by_cases hUi : U i ω < p
        · have hi_range : i ∈ Finset.range N := by
            simp only [Finset.mem_range] at hi ⊢
            omega
          simp [Finset.mem_filter, hi_range, hUi]
        · simp only [Finset.mem_filter, hUi, and_false, not_false_eq_true, ↓reduceIte,
            mem_compl_iff, mem_Iio]
    · rintro ⟨S, ⟨hSN, hScard⟩, hmem⟩
      have hUN : U N ω < p := by
        have hN_mem := hmem N (Finset.mem_range.mpr (Nat.lt_succ_self N))
        simpa using hN_mem
      have hfilt : ((Finset.range N).filter fun i ↦ U i ω < p) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hiN, hUi⟩
          have hiN_ne : i ≠ N := by omega
          have hi_mem := hmem i (Finset.mem_range.mpr (by omega))
          simp only [hiN_ne, ↓reduceIte] at hi_mem
          split_ifs at hi_mem with hiS
          · exact hiS
          · exact absurd hUi hi_mem
        · intro hiS
          have hi_range : i < N := Finset.mem_range.mp (hSN hiS)
          have hiN_ne : i ≠ N := by omega
          have hi_mem := hmem i (Finset.mem_range.mpr (by omega))
          simp only [hiN_ne, ↓reduceIte, hiS] at hi_mem
          exact ⟨hi_range, hi_mem⟩
      rw [hfilt]
      exact ⟨hScard, hUN⟩
  rw [hevent, Measure.real, measure_biUnion_finset]
  · rw [ENNReal.toReal_sum]
    · have hterm (S : Finset ℕ) (hS : S ∈ (Finset.range N).powersetCard (k - 1)) :
          (P (⋂ i ∈ Finset.range (N + 1),
            U i ⁻¹' (if i = N then Iio p else if i ∈ S then Iio p else (Iio p)ᶜ))).toReal =
            p ^ k * (1 - p) ^ n := by
        rw [hindep.measure_inter_preimage_eq_mul (Finset.range (N + 1)) fun i _ ↦ ?_]
        · rw [ENNReal.toReal_prod]
          simp only [Finset.mem_powersetCard] at hS
          have hmeas_i (i : ℕ) :
              (P (U i ⁻¹' (if i = N then Iio p else if i ∈ S then Iio p else (Iio p)ᶜ))).toReal =
                if i = N then p else if i ∈ S then p else 1 - p := by
            split_ifs with h1 h2
            · rw [← Measure.map_apply (hU_meas i) measurableSet_Iio, (hU i).map_eq]
              exact uniformMeasure_Iio_real hp.le hp1
            · rw [← Measure.map_apply (hU_meas i) measurableSet_Iio, (hU i).map_eq]
              exact uniformMeasure_Iio_real hp.le hp1
            · rw [← Measure.map_apply (hU_meas i) measurableSet_Iio.compl, (hU i).map_eq]
              exact uniformMeasure_compl_Iio_real hp.le hp1
          simp_rw [hmeas_i]
          rw [Finset.range_add_one, Finset.prod_insert Finset.notMem_range_self, ite_eq_left rfl]
          have hprodN : (∏ i ∈ Finset.range N,
              if i = N then p else if i ∈ S then p else 1 - p) =
              ∏ i ∈ Finset.range N, if i ∈ S then p else 1 - p := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have : i ≠ N := ne_of_lt (Finset.mem_range.mp hi)
            simp [this]
          rw [hprodN, ← Finset.prod_filter_mul_prod_filter_not (Finset.range N) (· ∈ S)]
          have hf1 : (Finset.range N).filter (· ∈ S) = S := by
            ext i
            simp only [Finset.mem_filter]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS.1 h, h⟩⟩
          have hf2 : ((Finset.range N).filter (· ∉ S)).card = n := by
            rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff,
              Finset.inter_eq_left.mpr hS.1, Finset.card_range, hS.2]
            omega
          have hprod1 : (∏ x ∈ (Finset.range N).filter (· ∈ S), if x ∈ S then p else 1 - p) =
              p ^ (k - 1) := by
            rw [hf1, Finset.prod_congr rfl (fun x hx ↦ ite_eq_left hx), Finset.prod_const, hS.2]
          have hprod2 : (∏ x ∈ (Finset.range N).filter (· ∉ S), if x ∈ S then p else 1 - p) =
              (1 - p) ^ n := by
            rw [Finset.prod_congr rfl (fun x hx ↦ ite_eq_right (Finset.mem_filter.mp hx).2),
              Finset.prod_const, hf2]
          rw [hprod1, hprod2]
          have hk_pow : p * (p ^ (k - 1) * (1 - p) ^ n) = p ^ k * (1 - p) ^ n := by
            rw [← mul_assoc, ← pow_succ']
            congr 2
            omega
          exact hk_pow
        · split_ifs
          · exact measurableSet_Iio
          · exact measurableSet_Iio
          · exact measurableSet_Iio.compl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_range, nsmul_eq_mul,
        shiftedNegBinMeasure_real_singleton_add hp hp1 (k := k) (n := n)]
      have hchoose : N.choose (k - 1) = N.choose n := by
        have hsub : N - (k - 1) = n := by omega
        rw [← Nat.choose_symm (by omega : k - 1 ≤ N), hsub]
      rw [hchoose]
      ring
    · intro S _
      exact measure_ne_top P _
  · intro S₁ hS₁ S₂ hS₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Finset.mem_coe, Finset.mem_powersetCard, mem_iInter, mem_preimage]
      at hS₁ hS₂ h1 h2
    apply hne
    ext i
    constructor
    · intro hi
      have hiN : i < N := Finset.mem_range.mp (hS₁.1 hi)
      have hi_ne : i ≠ N := by omega
      have h1i := h1 i (Finset.mem_range.mpr (by omega))
      have h2i := h2 i (Finset.mem_range.mpr (by omega))
      simp only [hi_ne, ↓reduceIte, hi] at h1i h2i
      split_ifs at h2i with hi2
      · exact hi2
      · exact absurd h1i h2i
    · intro hi
      have hiN : i < N := Finset.mem_range.mp (hS₂.1 hi)
      have hi_ne : i ≠ N := by omega
      have h1i := h1 i (Finset.mem_range.mpr (by omega))
      have h2i := h2 i (Finset.mem_range.mpr (by omega))
      simp only [hi_ne, ↓reduceIte, hi] at h1i h2i
      split_ifs at h1i with hi1
      · exact hi1
      · exact absurd h2i h1i
  · intro S _
    refine MeasurableSet.biInter (Finset.range (N + 1)).countable_toSet fun i _ ↦ ?_
    refine (hU_meas i) ?_
    split_ifs
    · exact measurableSet_Iio
    · exact measurableSet_Iio
    · exact measurableSet_Iio.compl

private lemma measurable_uniformHittingTime {Ω : Type*} [MeasurableSpace Ω] {U : ℕ → Ω → ℝ}
    (hU : ∀ i, Measurable (U i)) (p : ℝ) (k : ℕ) :
    Measurable (uniformHittingTime U p k) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hcount_meas (t : ℕ) : Measurable (uniformBernoulliCount U p t) := by
    have hsum : uniformBernoulliCount U p t =
        fun ω ↦ ∑ i ∈ Finset.range t, if U i ω < p then (1 : ℕ) else 0 := by
      ext ω
      rw [uniformBernoulliCount_def, Finset.card_filter]
    rw [hsum]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact Measurable.ite (hU i measurableSet_Iio) measurable_const measurable_const
  by_cases hm : m = 0
  · subst hm
    have hpre : uniformHittingTime U p k ⁻¹' {0} =
        {ω | k = 0} ∪ ⋂ t : ℕ, {ω | uniformBernoulliCount U p t ω < k} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_ofPred_eq,
        uniformHittingTime_def, Nat.sInf_eq_zero]
      constructor
      · rintro (h0 | hemp)
        · left
          rw [uniformBernoulliCount_zero] at h0
          exact Nat.eq_zero_of_le_zero h0
        · right
          intro t
          by_contra hge
          push Not at hge
          exact Set.not_nonempty_iff_eq_empty.mpr hemp ⟨t, hge⟩
      · rintro (rfl | hall)
        · left
          simp
        · right
          rw [Set.eq_empty_iff_forall_notMem]
          intro t ht
          exact not_le_of_gt (hall t) ht
    rw [hpre]
    exact (MeasurableSet.const _).union
      (MeasurableSet.iInter fun t ↦ hcount_meas t (measurableSet_Iio))
  · have hpre : uniformHittingTime U p k ⁻¹' {m} =
        {ω | k ≤ uniformBernoulliCount U p m ω} ∩
          ⋂ t < m, {ω | uniformBernoulliCount U p t ω < k} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq,
        uniformHittingTime_def]
      constructor
      · intro heq
        have hne : {t : ℕ | k ≤ uniformBernoulliCount U p t ω}.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty.mp hemp, Nat.sInf_empty] at heq
          exact hm heq.symm
        refine ⟨heq ▸ Nat.sInf_mem hne, fun t htm ↦ ?_⟩
        by_contra hge
        push Not at hge
        exact not_lt_of_ge (Nat.sInf_le hge) (heq ▸ htm)
      · rintro ⟨hm_ge, hlt⟩
        refine le_antisymm (Nat.sInf_le hm_ge) (le_csInf ⟨m, hm_ge⟩ fun t ht ↦ ?_)
        by_contra htm
        push Not at htm
        exact not_le_of_gt (hlt t htm) ht
    rw [hpre]
    exact (hcount_meas m (measurableSet_Ici)).inter
      (MeasurableSet.biInter (Set.to_countable _) fun t _ ↦ hcount_meas t (measurableSet_Iio))

/-- For iid `Unif([0, 1])` uniforms `U_1, U_2, ...` and `k ≥ 1`, `0 < p ≤ 1`, the `k`-th success
hitting time `T_k(p)` has law `NegBin(k, p)` (`shiftedNegBinMeasure k p`). -/
theorem hasLaw_uniformHittingTime_shiftedNegBin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hU_meas : ∀ i, Measurable (U i)) (hindep : iIndepFun U P)
    (hU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (uniformHittingTime U p k) (shiftedNegBinMeasure k p) P := by
  have hT_meas : Measurable (uniformHittingTime U p k) := measurable_uniformHittingTime hU_meas p k
  have : IsProbabilityMeasure (P.map (uniformHittingTime U p k)) :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (shiftedNegBinMeasure k p) :=
    isProbabilityMeasure_shiftedNegBinMeasure hp hp1
  have hadd_eq (n : ℕ) : P {ω | uniformHittingTime U p k ω = n + k} =
      (shiftedNegBinMeasure k p) {n + k} := by
    have hreal := prob_uniformHittingTime_singleton_add hp hp1 hU_meas hindep hU hk n
    rw [Measure.real, Measure.real] at hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  have hge_k_prob : P {ω | k ≤ uniformHittingTime U p k ω} = 1 := by
    have hunion : {ω | k ≤ uniformHittingTime U p k ω} =
        ⋃ n : ℕ, {ω | uniformHittingTime U p k ω = n + k} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h ↦ let ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h; ⟨n, hn⟩,
        fun ⟨n, hn⟩ ↦ hn ▸ Nat.le_add_left k n⟩
    have hdisj : Pairwise fun n₁ n₂ : ℕ ↦
        Disjoint {ω | uniformHittingTime U p k ω = n₁ + k}
          {ω | uniformHittingTime U p k ω = n₂ + k} := by
      intro n₁ n₂ hne
      rw [Set.disjoint_left]
      intro ω h1 h2
      have : n₁ + k = n₂ + k := h1.symm.trans h2
      omega
    rw [hunion, measure_iUnion hdisj fun n ↦ hT_meas (measurableSet_singleton (n + k))]
    simp_rw [hadd_eq]
    have hnb_ge : (⋃ n : ℕ, ({n + k} : Set ℕ)) = {m : ℕ | k ≤ m} := by
      ext m
      simp only [mem_iUnion, mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ Nat.le_add_left k n,
        fun h ↦ let ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h; ⟨n, hn⟩⟩
    have hdisj_nb : Pairwise fun n₁ n₂ : ℕ ↦ Disjoint ({n₁ + k} : Set ℕ) {n₂ + k} := by
      intro n₁ n₂ hne
      rw [Set.disjoint_singleton]
      omega
    rw [← measure_iUnion hdisj_nb fun _ ↦ measurableSet_singleton _, hnb_ge]
    have hcompl_nb : ({m : ℕ | k ≤ m} : Set ℕ)ᶜ = {m : ℕ | m < k} := by
      ext m
      simp
    have hnull_nb : (shiftedNegBinMeasure k p) {m : ℕ | m < k} = 0 := by
      have hunion_lt : {m : ℕ | m < k} = ⋃ m ∈ Finset.range k, ({m} : Set ℕ) := by
        ext m
        simp [Finset.mem_range]
      rw [hunion_lt, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _)]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmk := Finset.mem_range.mp hm
      have hreal := shiftedNegBinMeasure_real_singleton_of_lt hmk p
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
      exact hreal.resolve_right (measure_ne_top _ _)
    have hadd_nb := measure_add_measure_compl
      (μ := shiftedNegBinMeasure k p) (measurableSet_Ici (a := k))
    rw [measure_univ] at hadd_nb
    have hici_eq : (Ici k : Set ℕ) = {m : ℕ | k ≤ m} := rfl
    rw [hici_eq, hcompl_nb, hnull_nb, add_zero] at hadd_nb
    exact hadd_nb
  refine ⟨hT_meas.aemeasurable, Measure.ext_of_singleton fun m ↦ ?_⟩
  rw [Measure.map_apply hT_meas (measurableSet_singleton m)]
  rcases lt_or_ge m k with hmk | hmk
  · have hnb0 : (shiftedNegBinMeasure k p) {m} = 0 := by
      have hreal := shiftedNegBinMeasure_real_singleton_of_lt hmk p
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
      exact hreal.resolve_right (measure_ne_top _ _)
    rw [hnb0]
    have hcompl_P : {ω | k ≤ uniformHittingTime U p k ω}ᶜ =
        {ω | uniformHittingTime U p k ω < k} := by
      ext ω
      simp
    have hadd_P := measure_add_measure_compl (μ := P) (hT_meas (measurableSet_Ici (a := k)))
    have hici_P : (uniformHittingTime U p k ⁻¹' Ici k) =
        {ω | k ≤ uniformHittingTime U p k ω} := rfl
    rw [hici_P, hge_k_prob, measure_univ, hcompl_P] at hadd_P
    have hlt_zero : P {ω | uniformHittingTime U p k ω < k} = 0 :=
      WithTop.add_left_cancel ENNReal.one_ne_top (hadd_P.trans (add_zero 1).symm)
    refine measure_mono_null (fun ω (hω : uniformHittingTime U p k ω = m) ↦ ?_) hlt_zero
    simp only [mem_ofPred_eq]
    omega
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hmk
    exact hadd_eq n

private lemma ae_pos_of_hasLaw_shiftedNegBin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℕ} {k : ℕ} {p : ℝ} (hk : 1 ≤ k)
    (hT : HasLaw T (shiftedNegBinMeasure k p) P) :
    ∀ᵐ ω ∂P, 0 < T ω := by
  have h0 : P {ω | T ω = 0} = 0 := by
    have hpre : {ω | T ω = 0} = T ⁻¹' {0} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hT.aemeasurable (measurableSet_singleton 0)]
    have hne_top : (P.map T) {0} ≠ ⊤ := by
      rw [Measure.map_apply_of_aemeasurable hT.aemeasurable (measurableSet_singleton 0)]
      exact measure_ne_top P _
    rw [hT.map_eq] at hne_top ⊢
    have hreal := shiftedNegBinMeasure_real_singleton_of_lt (m := 0) hk p
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right hne_top
  rw [ae_iff]
  convert h0 using 2
  ext ω
  simp

private lemma measureReal_preimage_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {μ : Measure α} {X : Ω → α} (hX : HasLaw X μ P)
    {s : Set α} (hs : MeasurableSet s) :
    P.real (X ⁻¹' s) = μ.real s := by
  rw [Measure.real, Measure.real, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hs,
    hX.map_eq]

/-! ### Theorem 2.1: Stochastic Dominance of Negative Binomials -/

/-- **Theorem 2.1 (`arXiv:2210.12861v1`)**: Let `0 < p ≤ p' ≤ 1` and `k ≥ 1`. If
`T_k(p) ~ NegBin(k, p)` and `T_k(p') ~ NegBin(k, p')`, then for every real threshold `a`,
`ℙ(T_k(p) ≤ a) ≤ ℙ(T_k(p') ≤ a)`. -/
theorem shiftedNegBin_stochastic_order {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → ℕ} {Y : Ω₂ → ℕ} {k : ℕ} {p p' : ℝ} (hk : 1 ≤ k) (hp : 0 < p)
    (hpp : p ≤ p') (hp'1 : p' ≤ 1)
    (hX : HasLaw X (shiftedNegBinMeasure k p) P₁)
    (hY : HasLaw Y (shiftedNegBinMeasure k p') P₂) (a : ℝ) :
    P₁.real {ω | (X ω : ℝ) ≤ a} ≤ P₂.real {ω | (Y ω : ℝ) ≤ a} := by
  have hp' : 0 < p' := lt_of_lt_of_le hp hpp
  have hp1 : p ≤ 1 := hpp.trans hp'1
  set μU := fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  have : ∀ i : ℕ, IsProbabilityMeasure (μU i) := fun _ ↦
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  set P₀ : Measure (ℕ → ℝ) := Measure.infinitePi μU
  let U : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hU_meas : ∀ i, Measurable (U i) := fun i ↦ measurable_pi_apply i
  have hindep : iIndepFun U P₀ := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P₀ := fun i ↦
    (measurePreserving_eval_infinitePi μU i).hasLaw
  have hTp := hasLaw_uniformHittingTime_shiftedNegBin hp hp1 hU_meas hindep hU hk
  have hTp' := hasLaw_uniformHittingTime_shiftedNegBin hp' hp'1 hU_meas hindep hU hk
  have hmeas_set : MeasurableSet {t : ℕ | (t : ℝ) ≤ a} :=
    measurableSet_le measurable_from_nat measurable_const
  have hP₁_eq : P₁.real {ω | (X ω : ℝ) ≤ a} =
      P₀.real {ω | (uniformHittingTime U p k ω : ℝ) ≤ a} :=
    (measureReal_preimage_of_hasLaw hX hmeas_set).trans
      (measureReal_preimage_of_hasLaw hTp hmeas_set).symm
  have hP₂_eq : P₂.real {ω | (Y ω : ℝ) ≤ a} =
      P₀.real {ω | (uniformHittingTime U p' k ω : ℝ) ≤ a} :=
    (measureReal_preimage_of_hasLaw hY hmeas_set).trans
      (measureReal_preimage_of_hasLaw hTp' hmeas_set).symm
  rw [hP₁_eq, hP₂_eq]
  have hpos_ae : ∀ᵐ ω ∂P₀, 0 < uniformHittingTime U p k ω :=
    ae_pos_of_hasLaw_shiftedNegBin hk hTp
  have hae_sub : {ω | (uniformHittingTime U p k ω : ℝ) ≤ a} ≤ᵐ[P₀]
      {ω | (uniformHittingTime U p' k ω : ℝ) ≤ a} := by
    filter_upwards [hpos_ae] with ω hpos hle
    have hne : ∃ t : ℕ, k ≤ uniformBernoulliCount U p t ω := by
      by_contra h
      have hemp : {t : ℕ | k ≤ uniformBernoulliCount U p t ω} = ∅ := by
        ext t
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro ht
        exact h ⟨t, ht⟩
      rw [uniformHittingTime_def, hemp, Nat.sInf_empty] at hpos
      exact lt_irrefl 0 hpos
    have hanti : (uniformHittingTime U p' k ω : ℝ) ≤ (uniformHittingTime U p k ω : ℝ) :=
      Nat.cast_le.mpr (uniformHittingTime_anti_p U hpp k ω hne)
    exact hanti.trans hle
  rw [Measure.real, Measure.real]
  exact ENNReal.toReal_mono (measure_ne_top P₀ _) (measure_mono_ae hae_sub)

/-! ### DKLR Interval Tail Bounds and `find_k` Guarantees -/

/-- Strict lower-tail monotonicity for `shiftedNegBinMeasure`: if `0 < p ≤ p' ≤ 1` and `k ≥ 1`,
then `ℙ(T_k(p) < x) ≤ ℙ(T_k(p') < x)` for every real `x`. -/
theorem shiftedNegBin_lt_le {k : ℕ} {p p' : ℝ} (hk : 1 ≤ k) (hp : 0 < p) (hpp : p ≤ p')
    (hp'1 : p' ≤ 1) (x : ℝ) :
    (shiftedNegBinMeasure k p).real {t : ℕ | (t : ℝ) < x} ≤
      (shiftedNegBinMeasure k p').real {t : ℕ | (t : ℝ) < x} := by
  rcases le_or_gt x 0 with hx | hx
  · have hemp : {t : ℕ | (t : ℝ) < x} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact hx.trans (Nat.cast_nonneg t)
    simp [hemp]
  · set m : ℕ := ⌈x⌉₊ - 1
    have hset : {t : ℕ | (t : ℝ) < x} = {t : ℕ | (t : ℝ) ≤ (m : ℝ)} := by
      ext t
      simp only [mem_ofPred_eq, Nat.cast_le]
      constructor
      · intro ht
        have ht_ceil : t < ⌈x⌉₊ := Nat.lt_ceil.mpr ht
        omega
      · intro htm
        have hceil_pos : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
        have ht_lt : t < ⌈x⌉₊ := by omega
        exact Nat.lt_ceil.mp ht_lt
    rw [hset]
    exact shiftedNegBin_stochastic_order hk hp hpp hp'1
      ⟨aemeasurable_id, Measure.map_id⟩ ⟨aemeasurable_id, Measure.map_id⟩ (m : ℝ)

/-- Upper-tail anti-monotonicity for `shiftedNegBinMeasure`: if `0 < p ≤ p' ≤ 1` and `k ≥ 1`,
then `ℙ(T_k(p') > y) ≤ ℙ(T_k(p) > y)` for every real `y`. -/
theorem shiftedNegBin_gt_ge {k : ℕ} {p p' : ℝ} (hk : 1 ≤ k) (hp : 0 < p) (hpp : p ≤ p')
    (hp'1 : p' ≤ 1) (y : ℝ) :
    (shiftedNegBinMeasure k p').real {t : ℕ | y < (t : ℝ)} ≤
      (shiftedNegBinMeasure k p).real {t : ℕ | y < (t : ℝ)} := by
  have hp' : 0 < p' := lt_of_lt_of_le hp hpp
  have hp1 : p ≤ 1 := hpp.trans hp'1
  have : IsProbabilityMeasure (shiftedNegBinMeasure k p) :=
    isProbabilityMeasure_shiftedNegBinMeasure hp hp1
  have : IsProbabilityMeasure (shiftedNegBinMeasure k p') :=
    isProbabilityMeasure_shiftedNegBinMeasure hp' hp'1
  have hcompl : {t : ℕ | y < (t : ℝ)} = {t : ℕ | (t : ℝ) ≤ y}ᶜ := by
    ext t
    simp
  have hmeas : MeasurableSet {t : ℕ | (t : ℝ) ≤ y} :=
    measurableSet_le measurable_from_nat measurable_const
  have hadd1 := measureReal_add_measureReal_compl (μ := shiftedNegBinMeasure k p) hmeas
  have hadd2 := measureReal_add_measureReal_compl (μ := shiftedNegBinMeasure k p') hmeas
  simp only [Measure.real, measure_univ, ENNReal.toReal_one] at hadd1 hadd2
  have hle := shiftedNegBin_stochastic_order hk hp hpp hp'1
    ⟨aemeasurable_id, Measure.map_id⟩ ⟨aemeasurable_id, Measure.map_id⟩ y
  simp only [id_eq] at hle
  rw [hcompl, Measure.real, Measure.real] at *
  linarith

/-- Upper-tail relative error bound for `DKLR` on `[p₁, p₂]` (`arXiv:2210.12861v1`, eqs. (9)–(11)):
for `p ∈ [p₁, p₂]`, `ℙ((k - 1)/T_k(p) > (1 + ε) p) ≤ ℙ(T_k(p₂) < (k - 1)/((1 + ε) p₁))`. -/
theorem dklr_upper_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℕ} {k : ℕ} {p p₁ p₂ ε : ℝ} (hk : 2 ≤ k) (hε : 0 < ε)
    (hp₁ : 0 < p₁) (hpp₁ : p₁ ≤ p) (hpp₂ : p ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (hT : HasLaw T (shiftedNegBinMeasure k p) P) :
    P.real {ω | (1 + ε) * p < dklrEstimator k (T ω)} ≤
      (shiftedNegBinMeasure k p₂).real {t : ℕ | (t : ℝ) < ((k : ℝ) - 1) / ((1 + ε) * p₁)} := by
  have hp : 0 < p := lt_of_lt_of_le hp₁ hpp₁
  have hk_sub_pos : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h1e_pos : 0 < 1 + ε := by linarith
  have hpos_ae : ∀ᵐ ω ∂P, 0 < T ω := ae_pos_of_hasLaw_shiftedNegBin (by omega) hT
  have hsub_ae : {ω | (1 + ε) * p < dklrEstimator k (T ω)} ≤ᵐ[P]
      (T ⁻¹' {t : ℕ | (t : ℝ) < ((k : ℝ) - 1) / ((1 + ε) * p₁)}) := by
    filter_upwards [hpos_ae] with ω hTpos hgt
    simp only [mem_ofPred_eq, dklrEstimator_def, mem_preimage] at hgt ⊢
    have hlt_p : (T ω : ℝ) < ((k : ℝ) - 1) / ((1 + ε) * p) := by
      rw [lt_div_iff₀ (mul_pos h1e_pos hp)]
      have := (lt_div_iff₀ (Nat.cast_pos.mpr hTpos)).mp hgt
      linarith
    have hbound : ((k : ℝ) - 1) / ((1 + ε) * p) ≤ ((k : ℝ) - 1) / ((1 + ε) * p₁) :=
      div_le_div_of_nonneg_left hk_sub_pos.le (mul_pos h1e_pos hp₁)
        (mul_le_mul_of_nonneg_left hpp₁ h1e_pos.le)
    exact lt_of_lt_of_le hlt_p hbound
  have hmeas_set : MeasurableSet {t : ℕ | (t : ℝ) < ((k : ℝ) - 1) / ((1 + ε) * p₁)} :=
    measurableSet_lt measurable_from_nat measurable_const
  calc P.real {ω | (1 + ε) * p < dklrEstimator k (T ω)}
      ≤ P.real (T ⁻¹' {t : ℕ | (t : ℝ) < ((k : ℝ) - 1) / ((1 + ε) * p₁)}) := by
        rw [Measure.real, Measure.real]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
    _ = (shiftedNegBinMeasure k p).real {t : ℕ | (t : ℝ) < ((k : ℝ) - 1) / ((1 + ε) * p₁)} :=
        measureReal_preimage_of_hasLaw hT hmeas_set
    _ ≤ (shiftedNegBinMeasure k p₂).real {t : ℕ | (t : ℝ) < ((k : ℝ) - 1) / ((1 + ε) * p₁)} :=
        shiftedNegBin_lt_le (by omega) hp hpp₂ hp₂1 _

/-- Lower-tail relative error bound for `DKLR` on `[p₁, p₂]` (`arXiv:2210.12861v1`, eq. (12)):
for `p ∈ [p₁, p₂]`, `ℙ((k - 1)/T_k(p) < (1 - ε) p) ≤ ℙ(T_k(p₁) > (k - 1)/((1 - ε) p₂))`. -/
theorem dklr_lower_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℕ} {k : ℕ} {p p₁ p₂ ε : ℝ} (hk : 2 ≤ k)
    (hε1 : ε < 1) (hp₁ : 0 < p₁) (hpp₁ : p₁ ≤ p) (hpp₂ : p ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (hT : HasLaw T (shiftedNegBinMeasure k p) P) :
    P.real {ω | dklrEstimator k (T ω) < (1 - ε) * p} ≤
      (shiftedNegBinMeasure k p₁).real {t : ℕ | ((k : ℝ) - 1) / ((1 - ε) * p₂) < (t : ℝ)} := by
  have hp : 0 < p := lt_of_lt_of_le hp₁ hpp₁
  have hp1 : p ≤ 1 := hpp₂.trans hp₂1
  have hk_sub_pos : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h1e_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hpos_ae : ∀ᵐ ω ∂P, 0 < T ω := ae_pos_of_hasLaw_shiftedNegBin (by omega) hT
  have hsub_ae : {ω | dklrEstimator k (T ω) < (1 - ε) * p} ≤ᵐ[P]
      (T ⁻¹' {t : ℕ | ((k : ℝ) - 1) / ((1 - ε) * p₂) < (t : ℝ)}) := by
    filter_upwards [hpos_ae] with ω hTpos hlt
    simp only [mem_ofPred_eq, dklrEstimator_def, mem_preimage] at hlt ⊢
    have hgt_p : ((k : ℝ) - 1) / ((1 - ε) * p) < (T ω : ℝ) := by
      rw [div_lt_iff₀ (mul_pos h1e_pos hp)]
      have := (div_lt_iff₀ (Nat.cast_pos.mpr hTpos)).mp hlt
      linarith
    have hbound : ((k : ℝ) - 1) / ((1 - ε) * p₂) ≤ ((k : ℝ) - 1) / ((1 - ε) * p) :=
      div_le_div_of_nonneg_left hk_sub_pos.le (mul_pos h1e_pos hp)
        (mul_le_mul_of_nonneg_left hpp₂ h1e_pos.le)
    exact lt_of_le_of_lt hbound hgt_p
  have hmeas_set : MeasurableSet {t : ℕ | ((k : ℝ) - 1) / ((1 - ε) * p₂) < (t : ℝ)} :=
    measurableSet_lt measurable_const measurable_from_nat
  calc P.real {ω | dklrEstimator k (T ω) < (1 - ε) * p}
      ≤ P.real (T ⁻¹' {t : ℕ | ((k : ℝ) - 1) / ((1 - ε) * p₂) < (t : ℝ)}) := by
        rw [Measure.real, Measure.real]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
    _ = (shiftedNegBinMeasure k p).real {t : ℕ | ((k : ℝ) - 1) / ((1 - ε) * p₂) < (t : ℝ)} :=
        measureReal_preimage_of_hasLaw hT hmeas_set
    _ ≤ (shiftedNegBinMeasure k p₁).real {t : ℕ | ((k : ℝ) - 1) / ((1 - ε) * p₂) < (t : ℝ)} :=
        shiftedNegBin_gt_ge (by omega) hp₁ hpp₁ hp1 _

/-- Interval guarantee for `find_k` (`arXiv:2210.12861v1`, §2): if `findKError ε a b k ≤ δ`, then
for every `p ∈ [a, b]`, `DKLR` with sample count `k` is an `(ε, δ)`-ras for `p`. -/
theorem dklr_interval_isRas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℕ} {k : ℕ} {p a b ε δ : ℝ} (hk : 2 ≤ k)
    (hε0 : 0 < ε) (hε1 : ε < 1) (ha : 0 < a) (hap : a ≤ p) (hpb : p ≤ b) (hb1 : b ≤ 1)
    (hT : HasLaw T (shiftedNegBinMeasure k p) P) (hfind : findKError ε a b k ≤ δ) :
    IsRas p ε δ P (fun ω ↦ dklrEstimator k (T ω)) := by
  have hp : 0 < p := lt_of_lt_of_le ha hap
  have hsub : {ω | |dklrEstimator k (T ω) / p - 1| > ε} ⊆
      {ω | (1 + ε) * p < dklrEstimator k (T ω)} ∪
        {ω | dklrEstimator k (T ω) < (1 - ε) * p} := by
    intro ω hω
    simp only [mem_ofPred_eq, gt_iff_lt, lt_abs, lt_sub_iff_add_lt, mem_union] at hω ⊢
    rcases hω with hgt | hlt
    · left
      have := (lt_div_iff₀ hp).mp hgt
      linarith
    · right
      have hlt' : dklrEstimator k (T ω) / p < 1 - ε := by linarith
      have := (div_lt_iff₀ hp).mp hlt'
      linarith
  have hunion : P.real {ω | |dklrEstimator k (T ω) / p - 1| > ε} ≤
      P.real {ω | (1 + ε) * p < dklrEstimator k (T ω)} +
        P.real {ω | dklrEstimator k (T ω) < (1 - ε) * p} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hup := dklr_upper_tail_bound hk hε0 ha hap hpb hb1 hT
  have hlow := dklr_lower_tail_bound hk hε1 ha hap hpb hb1 hT
  rw [isRas_iff]
  rw [findKError_def] at hfind
  linarith

/-- Subinterval partition guarantee (`arXiv:2210.12861v1`, §2): if `a = a₀ ≤ a₁ ≤ ⋯ ≤ aₘ = 1`
partitions `[a, 1]` into `m ≥ 1` subintervals and `findKError ε (grid i) (grid (i + 1)) k ≤ δ` for
every `i < m`, then `DKLR` with sample count `k` is an `(ε, δ)`-ras for every `p ∈ [a, 1]`. -/
theorem dklr_partition_isRas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℕ} {k m : ℕ} {a ε δ : ℝ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hε0 : 0 < ε) (hε1 : ε < 1) (ha : 0 < a) (grid : ℕ → ℝ) (hgrid0 : grid 0 = a)
    (hgridm : grid m = 1) (hmono : ∀ i < m, grid i ≤ grid (i + 1))
    (hfind : ∀ i < m, findKError ε (grid i) (grid (i + 1)) k ≤ δ)
    {p : ℝ} (hp_lo : a ≤ p) (hp_hi : p ≤ 1) (hT : HasLaw T (shiftedNegBinMeasure k p) P) :
    IsRas p ε δ P (fun ω ↦ dklrEstimator k (T ω)) := by
  have hex_aux : ∀ d ≤ m, p ≤ grid d → ∃ i < m, grid i ≤ p ∧ p ≤ grid (i + 1) := by
    intro d
    induction d with
    | zero => exact fun _ hp0 ↦ ⟨0, hm, hgrid0.symm ▸ hp_lo, hp0.trans (hmono 0 hm)⟩
    | succ r ih => exact fun hrm hpr1 ↦
        (le_or_gt p (grid r)).elim (ih (by omega)) (fun hpr ↦ ⟨r, by omega, hpr.le, hpr1⟩)
  obtain ⟨i, him, hlo, hhi⟩ := hex_aux m le_rfl (hgridm ▸ hp_hi)
  have hmono_le : ∀ u d, u + d ≤ m → grid u ≤ grid (u + d) := by
    intro u d
    induction d with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      simpa only [Nat.add_assoc] using (ih (by omega)).trans (hmono (u + r) (by omega))
  have hgrid_pos : 0 < grid i := by
    have h0i : grid 0 ≤ grid i := by simpa using hmono_le 0 i (by omega)
    linarith
  have hgrid_le1 : grid (i + 1) ≤ 1 := by
    obtain ⟨d, hmd⟩ := Nat.exists_eq_add_of_le (by omega : i + 1 ≤ m)
    have him1 : grid (i + 1) ≤ grid m := hmd ▸ hmono_le (i + 1) d (by omega)
    linarith
  exact dklr_interval_isRas hk hε0 hε1 hgrid_pos hlo hhi hgrid_le1 hT (hfind i him)

/-! ### Bernoulli-Stream Stopping Times, Sample Complexity, and Strong Markov Property -/

/-- A function `f` that agrees on each `{τ ≤ t}` with an `ℱ t`-measurable function and takes a
constant value on `{τ = ⊤}` is measurable with respect to the stopped σ-algebra `ℱ_τ`. -/
theorem measurable_stopped_of_eqOn {Ω β : Type*} {m : MeasurableSpace Ω} [MeasurableSpace β]
    {ℱ : Filtration ℕ m} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {f : Ω → β}
    (hτ_le : ∀ t : ℕ, ∃ g : Ω → β, Measurable[ℱ t] g ∧ ∀ ω, τ ω ≤ (t : WithTop ℕ) → f ω = g ω)
    (hτ_top : ∃ c : β, ∀ ω, τ ω = ⊤ → f ω = c) :
    @Measurable Ω β hτ.measurableSpace _ f := by
  classical
  rcases hτ_top with ⟨c, hc⟩
  intro s hs
  have hle_meas (t : ℕ) : MeasurableSet[ℱ t] (f ⁻¹' s ∩ {ω | τ ω ≤ (t : WithTop ℕ)}) := by
    obtain ⟨g, hg_meas, hg_eq⟩ := hτ_le t
    have heq : f ⁻¹' s ∩ {ω | τ ω ≤ (t : WithTop ℕ)} =
        g ⁻¹' s ∩ {ω | τ ω ≤ (t : WithTop ℕ)} := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
      exact and_congr_left fun hω ↦ by rw [hg_eq ω hω]
    rw [heq]
    exact (hg_meas hs).inter (hτ t)
  have htop_meas : MeasurableSet[⨆ t, ℱ t] {ω | τ ω = ⊤} := by
    have heq : {ω | τ ω = ⊤} = (⋃ t : ℕ, {ω | τ ω ≤ (t : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro h t
        rw [h]
        exact not_le_of_gt (WithTop.coe_lt_top t)
      · intro h
        by_contra hne
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
        exact h n (hn ▸ le_rfl)
    rw [heq]
    exact (MeasurableSet.iUnion fun t ↦ le_iSup ℱ t _ (hτ t)).compl
  refine ⟨?_, hle_meas⟩
  have heq_pre : f ⁻¹' s =
      (⋃ t : ℕ, (f ⁻¹' s ∩ {ω | τ ω ≤ (t : WithTop ℕ)})) ∪
        (if c ∈ s then {ω | τ ω = ⊤} else ∅) := by
    ext ω
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    by_cases hω : τ ω = ⊤
    · simp only [hω, top_le_iff, WithTop.natCast_ne_top, and_false, exists_false, false_or]
      split_ifs with hcs
      · simp [hc ω hω, hcs, hω]
      · simp [hc ω hω, hcs]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω
      by_cases hcs : c ∈ s
      · simp only [hcs, ↓reduceIte, mem_ofPred_eq, hω, or_false]
        exact ⟨fun h ↦ ⟨n, h, hn ▸ le_rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
      · simp only [hcs, ↓reduceIte, mem_empty_iff_false, or_false]
        exact ⟨fun h ↦ ⟨n, h, hn ▸ le_rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  rw [heq_pre]
  refine (MeasurableSet.iUnion fun t ↦ le_iSup ℱ t _ (hle_meas t)).union ?_
  split_ifs
  · exact htop_meas
  · exact @MeasurableSet.empty Ω (⨆ t, ℱ t)

/-- A function `f` that is `(⨆ t, ℱ t)`-measurable and agrees on each `{τ ≤ t}` with an
`ℱ t`-measurable function is measurable with respect to the stopped σ-algebra `ℱ_τ`. -/
theorem measurable_stopped_of_measurable_of_eqOn {Ω β : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace β] {ℱ : Filtration ℕ m} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    {f : Ω → β} (hf_meas : @Measurable Ω β (⨆ t, ℱ t) _ f)
    (hτ_le : ∀ t : ℕ, ∃ g : Ω → β, Measurable[ℱ t] g ∧ ∀ ω, τ ω ≤ (t : WithTop ℕ) → f ω = g ω) :
    @Measurable Ω β hτ.measurableSpace _ f := by
  intro s hs
  refine ⟨hf_meas hs, fun t ↦ ?_⟩
  obtain ⟨g, hg_meas, hg_eq⟩ := hτ_le t
  convert (hg_meas hs).inter (hτ t) using 1
  ext ω
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  exact and_congr_left fun hω ↦ by rw [hg_eq ω hω]

private lemma measurable_finset_range_sum_nat {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {f : ℕ → Ω → ℕ} (hf : ∀ s ∈ Finset.range n, Measurable (f s)) :
    Measurable (fun ω ↦ ∑ s ∈ Finset.range n, f s ω) :=
  Finset.measurable_sum (Finset.range n) hf

private lemma measurable_ite_const_nat {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Prop}
    (hp : MeasurableSet {ω | p ω}) [DecidablePred p] (a b : ℕ) :
    Measurable (fun ω ↦ if p ω then a else b) :=
  Measurable.ite hp measurable_const measurable_const

private lemma measurable_dklrEstimator_stopped {Ω : Type*} [MeasurableSpace Ω]
    (k : ℕ) {T : Ω → ℕ} (hT : Measurable T) :
    Measurable fun ω ↦ dklrEstimator k (T ω) := by
  simp only [dklrEstimator_def]
  exact measurable_const.div (measurable_from_nat.comp hT)

/-- For any stopping time `τ : Ω → WithTop ℕ`, `(τ ·).untopD 0` is `ℱ_τ`-measurable. -/
theorem measurable_untopD_stopped {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    @Measurable Ω ℕ hτ.measurableSpace _ (fun ω ↦ (τ ω).untopD 0) := by
  refine measurable_stopped_of_eqOn hτ (fun t ↦ ?_) ⟨0, fun ω h ↦ by simp [h]⟩
  refine ⟨fun ω ↦ ∑ s ∈ Finset.range (t + 1), if τ ω ≤ (s : WithTop ℕ) then 0 else 1, ?_, ?_⟩
  · refine @measurable_finset_range_sum_nat Ω (ℱ t) (t + 1) _ fun s hs ↦ ?_
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hs_meas : MeasurableSet[ℱ t] {ω | τ ω ≤ (s : WithTop ℕ)} := ℱ.mono hst _ (hτ s)
    exact @measurable_ite_const_nat Ω (ℱ t) _ hs_meas _ 0 1
  · intro ω hω
    have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) hω
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    have hnt : n ≤ t := WithTop.coe_le_coe.mp (hn ▸ hω)
    have hun : (τ ω).untopD 0 = n := by
      rw [← hn]
      rfl
    rw [hun]
    have hsum : (∑ s ∈ Finset.range (t + 1), if τ ω ≤ (s : WithTop ℕ) then (0 : ℕ) else 1) =
        ∑ s ∈ Finset.range (t + 1), if s < n then 1 else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← hn]
      by_cases hns : n ≤ s
      · have hnot : ¬ s < n := not_lt.mpr hns
        simp [hns, hnot]
      · have hlt : s < n := lt_of_not_ge hns
        simp [hns, hlt]
    change n = ∑ s ∈ Finset.range (t + 1), if τ ω ≤ (s : WithTop ℕ) then (0 : ℕ) else 1
    rw [hsum, ← Finset.card_filter]
    have hfilt : (Finset.range (t + 1)).filter (· < n) = Finset.range n := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
    rw [hfilt, Finset.card_range]

private noncomputable def seqHittingTime (k : ℕ) (x : ℕ → ℕ) : ℕ :=
  (sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | k ≤ ∑ i ∈ Finset.range t, x i})).untopD 0

private lemma measurable_seqHittingTime (k : ℕ) : Measurable (seqHittingTime k) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hcount_meas (t : ℕ) : Measurable fun x : ℕ → ℕ ↦ ∑ i ∈ Finset.range t, x i :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  by_cases hm : m = 0
  · subst hm
    have hpre : seqHittingTime k ⁻¹' {0} =
        {x | k = 0} ∪ ⋂ t : ℕ, {x | ∑ i ∈ Finset.range t, x i < k} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_ofPred_eq,
        seqHittingTime]
      constructor
      · intro h0
        by_cases hk0 : k = 0
        · exact Or.inl hk0
        · right
          intro t
          by_contra hge
          push Not at hge
          have hne : ((Nat.cast : ℕ → WithTop ℕ) ''
              {s : ℕ | k ≤ ∑ i ∈ Finset.range s, x i}).Nonempty := ⟨↑t, t, hge, rfl⟩
          obtain ⟨s, hs, hs_eq⟩ := csInf_mem hne
          have hs0 : s = 0 := by
            have h' : (↑s : WithTop ℕ).untopD 0 = 0 := hs_eq.symm ▸ h0
            have hun : (↑s : WithTop ℕ).untopD 0 = s := rfl
            rwa [hun] at h'
          subst hs0
          simp at hs
          omega
      · rintro (rfl | hall)
        · have h0 : (↑(0 : ℕ) : WithTop ℕ) ∈
              (Nat.cast : ℕ → WithTop ℕ) '' {s : ℕ | 0 ≤ ∑ i ∈ Finset.range s, x i} :=
            ⟨0, Nat.zero_le _, rfl⟩
          have hle : sInf ((Nat.cast : ℕ → WithTop ℕ) ''
              {s : ℕ | 0 ≤ ∑ i ∈ Finset.range s, x i}) ≤ (0 : ℕ) := sInf_le h0
          have heq0 : sInf ((Nat.cast : ℕ → WithTop ℕ) ''
              {s : ℕ | 0 ≤ ∑ i ∈ Finset.range s, x i}) = (0 : ℕ) := le_antisymm hle bot_le
          rw [heq0]
          rfl
        · have hemp : (Nat.cast : ℕ → WithTop ℕ) ''
              {s : ℕ | k ≤ ∑ i ∈ Finset.range s, x i} = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro y ⟨t, ht, _⟩
            exact not_le_of_gt (hall t) ht
          simp [hemp]
    rw [hpre]
    exact (MeasurableSet.const _).union
      (MeasurableSet.iInter fun t ↦ hcount_meas t measurableSet_Iio)
  · have hpre : seqHittingTime k ⁻¹' {m} =
        {x | k ≤ ∑ i ∈ Finset.range m, x i} ∩
          ⋂ t < m, {x | ∑ i ∈ Finset.range t, x i < k} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq,
        seqHittingTime]
      constructor
      · intro heq
        have htop : sInf ((Nat.cast : ℕ → WithTop ℕ) ''
            {s : ℕ | k ≤ ∑ i ∈ Finset.range s, x i}) ≠ ⊤ := by
          intro h
          rw [h] at heq
          exact hm heq.symm
        have hne : ((Nat.cast : ℕ → WithTop ℕ) ''
            {s : ℕ | k ≤ ∑ i ∈ Finset.range s, x i}).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty.mp hemp, _root_.sInf_empty] at htop
          exact htop rfl
        obtain ⟨s, hs, hs_eq⟩ := csInf_mem hne
        have hsm : s = m := by
          have h' : (↑s : WithTop ℕ).untopD 0 = m := hs_eq.symm ▸ heq
          have hun : (↑s : WithTop ℕ).untopD 0 = s := rfl
          rwa [hun] at h'
        subst hsm
        refine ⟨hs, fun t htm ↦ ?_⟩
        by_contra hge
        push Not at hge
        have hle : sInf ((Nat.cast : ℕ → WithTop ℕ) ''
            {r : ℕ | k ≤ ∑ i ∈ Finset.range r, x i}) ≤ (t : WithTop ℕ) := sInf_le ⟨t, hge, rfl⟩
        rw [← hs_eq] at hle
        have hst : s ≤ t := by exact_mod_cast hle
        omega
      · rintro ⟨hm_ge, hlt⟩
        have hle : sInf ((Nat.cast : ℕ → WithTop ℕ) ''
            {s : ℕ | k ≤ ∑ i ∈ Finset.range s, x i}) ≤ (m : WithTop ℕ) := sInf_le ⟨m, hm_ge, rfl⟩
        have hge : (m : WithTop ℕ) ≤ sInf ((Nat.cast : ℕ → WithTop ℕ) ''
            {s : ℕ | k ≤ ∑ i ∈ Finset.range s, x i}) := by
          refine le_csInf ⟨↑m, m, hm_ge, rfl⟩ ?_
          rintro y ⟨t, ht, rfl⟩
          by_contra htm
          have hlt' : t < m := by
            have : ¬ (m ≤ t) := fun h ↦ htm (by exact_mod_cast h)
            omega
          exact not_le_of_gt (hlt t hlt') ht
        have heq_m : sInf ((Nat.cast : ℕ → WithTop ℕ) ''
            {s : ℕ | k ≤ ∑ i ∈ Finset.range s, x i}) = (m : WithTop ℕ) := le_antisymm hle hge
        rw [heq_m]
        rfl
    rw [hpre]
    exact (hcount_meas m measurableSet_Ici).inter
      (MeasurableSet.biInter (Set.to_countable _) fun t _ ↦ hcount_meas t measurableSet_Iio)

/-- `bernoulliHittingTime B k` factors through a Borel measurable function `(ℕ → ℕ) → ℕ`
applied to the stream `ω ↦ (fun i ↦ B i ω)`. -/
theorem exists_measurable_bernoulliHittingTime_comp {Ω : Type*} (B : ℕ → Ω → ℕ) (k : ℕ) :
    ∃ f : (ℕ → ℕ) → ℕ, Measurable f ∧ bernoulliHittingTime B k = f ∘ fun ω i ↦ B i ω := by
  exact ⟨seqHittingTime k, measurable_seqHittingTime k, by
    ext ω
    simp [bernoulliHittingTime_def, bernoulliHittingTimeTop_def, bernoulliCount_def,
      seqHittingTime]⟩

/-- For an iid `Bernoulli(p)` stream `B` (`0 < p ≤ 1`) and `k ≥ 1`, the `k`-th success hitting time
`bernoulliHittingTime B k` has law `shiftedNegBinMeasure k p` (`NegBin(k, p)`). -/
theorem hasLaw_bernoulliHittingTime_shiftedNegBin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hB_meas : ∀ i, Measurable (B i)) (hindep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩) P)
    {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (bernoulliHittingTime B k) (shiftedNegBinMeasure k p) P := by
  let pI : unitInterval := ⟨p, hp.le, hp1⟩
  set μU := fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  have : ∀ i : ℕ, IsProbabilityMeasure (μU i) := fun _ ↦
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  set P₀ : Measure (ℕ → ℝ) := Measure.infinitePi μU
  let U₀ : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ x i
  let B₀ : ℕ → (ℕ → ℝ) → ℕ := fun i x ↦ if U₀ i x < p then 1 else 0
  have hU₀_meas : ∀ i, Measurable (U₀ i) := fun i ↦ measurable_pi_apply i
  have hU₀_indep : iIndepFun U₀ P₀ := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hU₀_law : ∀ i, HasLaw (U₀ i) (TauCeti.Probability.uniformMeasure 0 1) P₀ := fun i ↦
    (measurePreserving_eval_infinitePi μU i).hasLaw
  have hB₀_meas : ∀ i, Measurable (B₀ i) := fun i ↦
    Measurable.ite (hU₀_meas i measurableSet_Iio) measurable_const measurable_const
  have hB₀_indep : iIndepFun B₀ P₀ := by
    refine hU₀_indep.comp (fun i r ↦ if r < p then (1 : ℕ) else 0) fun i ↦ ?_
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hB₀_law : ∀ i, HasLaw (B₀ i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 pI) P₀ := by
    intro i
    refine ⟨(hB₀_meas i).aemeasurable, Measure.ext_of_singleton fun n ↦ ?_⟩
    rw [Measure.map_apply (hB₀_meas i) (measurableSet_singleton n)]
    rcases eq_or_ne n 1 with rfl | h1
    · have hpre : B₀ i ⁻¹' {1} = U₀ i ⁻¹' Iio p := by
        ext x
        simp [B₀]
      rw [hpre, ← Measure.map_apply (hU₀_meas i) measurableSet_Iio, (hU₀_law i).map_eq]
      have hreal := uniformMeasure_Iio_real hp.le hp1
      have hber := ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem (x := (1 : ℕ))
        (y := (0 : ℕ)) pI (measurableSet_singleton (1 : ℕ)) (mem_singleton 1) (by simp)
      rw [Measure.real] at hreal hber
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
        (hreal.trans hber.symm)
    · rcases eq_or_ne n 0 with rfl | h0
      · have hpre : B₀ i ⁻¹' {0} = U₀ i ⁻¹' (Iio p)ᶜ := by
          ext x
          simp [B₀]
        rw [hpre, ← Measure.map_apply (hU₀_meas i) measurableSet_Iio.compl, (hU₀_law i).map_eq]
        have hreal := uniformMeasure_compl_Iio_real hp.le hp1
        have hber := ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem (x := (1 : ℕ))
          (y := (0 : ℕ)) pI (measurableSet_singleton (0 : ℕ)) (by simp) (mem_singleton 0)
        rw [Measure.real] at hreal hber
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
          (hreal.trans hber.symm)
      · have hemp : B₀ i ⁻¹' {n} = ∅ := by
          ext x
          simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false, B₀]
          split_ifs <;> omega
        rw [hemp, measure_empty,
          ProbabilityTheory.bernoulliMeasure_apply pI (measurableSet_singleton n)]
        simp [h1.symm, h0.symm]
  have hPi_B : HasLaw (fun ω i ↦ B i ω)
      (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 pI) P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hB (measurable_pi_iff.mpr hB_meas).aemeasurable).mp hindep
  have hPi_B₀ : HasLaw (fun x i ↦ B₀ i x)
      (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 pI) P₀ :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hB₀_law (measurable_pi_iff.mpr hB₀_meas).aemeasurable).mp
      hB₀_indep
  have hseq_B : bernoulliHittingTime B k = seqHittingTime k ∘ fun ω i ↦ B i ω := by
    ext ω
    simp [bernoulliHittingTime_def, bernoulliHittingTimeTop_def, bernoulliCount_def, seqHittingTime]
  have hseq_B₀ : bernoulliHittingTime B₀ k = seqHittingTime k ∘ fun x i ↦ B₀ i x := by
    ext x
    simp [bernoulliHittingTime_def, bernoulliHittingTimeTop_def, bernoulliCount_def, seqHittingTime]
  have hB₀_eq_unif : bernoulliHittingTime B₀ k = uniformHittingTime U₀ p k := by
    ext x
    have hcnt (t : ℕ) : bernoulliCount B₀ t x = uniformBernoulliCount U₀ p t x := by
      simp only [bernoulliCount_def, uniformBernoulliCount_def, B₀, Finset.card_filter]
    simp only [bernoulliHittingTime_def, bernoulliHittingTimeTop_def, uniformHittingTime_def, hcnt]
    by_cases hne : {t : ℕ | k ≤ uniformBernoulliCount U₀ p t x}.Nonempty
    · have hne' : ((Nat.cast : ℕ → WithTop ℕ) ''
          {t : ℕ | k ≤ uniformBernoulliCount U₀ p t x}).Nonempty :=
        let ⟨t, ht⟩ := hne; ⟨↑t, t, ht, rfl⟩
      have hle1 : sInf ((Nat.cast : ℕ → WithTop ℕ) ''
          {t : ℕ | k ≤ uniformBernoulliCount U₀ p t x}) ≤
          ((sInf {t : ℕ | k ≤ uniformBernoulliCount U₀ p t x} : ℕ) : WithTop ℕ) :=
        sInf_le ⟨_, Nat.sInf_mem hne, rfl⟩
      have hle2 : ((sInf {t : ℕ | k ≤ uniformBernoulliCount U₀ p t x} : ℕ) : WithTop ℕ) ≤
          sInf ((Nat.cast : ℕ → WithTop ℕ) ''
            {t : ℕ | k ≤ uniformBernoulliCount U₀ p t x}) := by
        refine le_csInf hne' ?_
        rintro _ ⟨t : ℕ, ht, rfl⟩
        exact WithTop.coe_le_coe.mpr (Nat.sInf_le ht)
      rw [le_antisymm hle1 hle2]
      rfl
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have hT_meas : Measurable (bernoulliHittingTime B k) := by
    rw [hseq_B]
    exact (measurable_seqHittingTime k).comp (measurable_pi_iff.mpr hB_meas)
  have hT₀_law : HasLaw (bernoulliHittingTime B₀ k) (shiftedNegBinMeasure k p) P₀ := by
    rw [hB₀_eq_unif]
    exact hasLaw_uniformHittingTime_shiftedNegBin hp hp1 hU₀_meas hU₀_indep hU₀_law hk
  refine ⟨hT_meas.aemeasurable, ?_⟩
  rw [hseq_B, ← Measure.map_map (measurable_seqHittingTime k) (measurable_pi_iff.mpr hB_meas),
    hPi_B.map_eq, ← hPi_B₀.map_eq,
    Measure.map_map (measurable_seqHittingTime k) (measurable_pi_iff.mpr hB₀_meas),
    ← hseq_B₀, hT₀_law.map_eq]

/-- For an iid `Bernoulli(p)` stream `B` (`0 < p ≤ 1`) and `k : ℕ`, `bernoulliHittingTimeTop B k`
is almost surely finite. -/
theorem ae_ne_top_bernoulliHittingTimeTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hB_meas : ∀ i, Measurable (B i)) (hindep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩) P)
    (k : ℕ) :
    ∀ᵐ ω ∂P, bernoulliHittingTimeTop B k ω ≠ ⊤ := by
  rcases eq_or_ne k 0 with rfl | hk0
  · refine Eventually.of_forall fun ω ↦ ?_
    have h0 : bernoulliHittingTimeTop B 0 ω ≤ (0 : WithTop ℕ) :=
      (bernoulliHittingTimeTop_le_iff B 0 0 ω).mpr (Nat.zero_le _)
    exact ne_top_of_le_ne_top WithTop.coe_ne_top h0
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hlaw := hasLaw_bernoulliHittingTime_shiftedNegBin hp hp1 hB_meas hindep hB hk
    have hpos := ae_pos_of_hasLaw_shiftedNegBin hk hlaw
    filter_upwards [hpos] with ω hω htop
    rw [bernoulliHittingTime_def, htop] at hω
    simp at hω

/-- Integrability of `bernoulliHittingTime B k` for `0 < p ≤ 1`. -/
theorem integrable_bernoulliHittingTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hB_meas : ∀ i, Measurable (B i)) (hindep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩) P)
    (k : ℕ) :
    Integrable (fun ω ↦ (bernoulliHittingTime B k ω : ℝ)) P := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have heq : (fun ω ↦ (bernoulliHittingTime B 0 ω : ℝ)) = fun _ ↦ 0 := by
      ext ω
      have h0 : bernoulliHittingTimeTop B 0 ω ≤ (0 : WithTop ℕ) :=
        (bernoulliHittingTimeTop_le_iff B 0 0 ω).mpr (Nat.zero_le _)
      have heq0 : bernoulliHittingTimeTop B 0 ω = (0 : ℕ) := le_antisymm h0 bot_le
      simp [bernoulliHittingTime_def, heq0]
    rw [heq]
    exact integrable_zero _ _ _
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hlaw := hasLaw_bernoulliHittingTime_shiftedNegBin hp hp1 hB_meas hindep hB hk
    have hmem2 := memLp_id_map_cast_shiftedNegBinMeasure (k := k) hp hp1
    have : IsProbabilityMeasure (shiftedNegBinMeasure k p) :=
      isProbabilityMeasure_shiftedNegBinMeasure hp hp1
    have : IsProbabilityMeasure ((shiftedNegBinMeasure k p).map (Nat.cast : ℕ → ℝ)) :=
      (Measure.isProbabilityMeasure_map_iff measurable_from_nat.aemeasurable).mpr inferInstance
    have hmem1 : MemLp id 1 ((shiftedNegBinMeasure k p).map (Nat.cast : ℕ → ℝ)) :=
      hmem2.mono_exponent one_le_two
    have hint_map :
        Integrable (fun x : ℝ ↦ x) ((shiftedNegBinMeasure k p).map (Nat.cast : ℕ → ℝ)) :=
      memLp_one_iff_integrable.mp hmem1
    have hlaw_cast : HasLaw (fun ω ↦ (bernoulliHittingTime B k ω : ℝ))
        ((shiftedNegBinMeasure k p).map (Nat.cast : ℕ → ℝ)) P := by
      refine ⟨measurable_from_nat.comp_aemeasurable hlaw.aemeasurable, ?_⟩
      change Measure.map ((Nat.cast : ℕ → ℝ) ∘ bernoulliHittingTime B k) P = _
      rw [← AEMeasurable.map_map_of_aemeasurable measurable_from_nat.aemeasurable hlaw.aemeasurable,
        hlaw.map_eq]
    exact hlaw_cast.integrable_comp hint_map

/-- Expected sample complexity of `bernoulliHittingTime B k` for `0 < p ≤ 1` (`arXiv:2210.12861v1`,
§1–§2): `𝔼[T_k(B)] = k / p`. -/
theorem integral_bernoulliHittingTime_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hB_meas : ∀ i, Measurable (B i)) (hindep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩) P)
    (k : ℕ) :
    ∫ ω, (bernoulliHittingTime B k ω : ℝ) ∂P = (k : ℝ) / p := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have heq : (fun ω ↦ (bernoulliHittingTime B 0 ω : ℝ)) = fun _ ↦ 0 := by
      ext ω
      have h0 : bernoulliHittingTimeTop B 0 ω ≤ (0 : WithTop ℕ) :=
        (bernoulliHittingTimeTop_le_iff B 0 0 ω).mpr (Nat.zero_le _)
      have heq0 : bernoulliHittingTimeTop B 0 ω = (0 : ℕ) := le_antisymm h0 bot_le
      simp [bernoulliHittingTime_def, heq0]
    simp [heq]
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hlaw := hasLaw_bernoulliHittingTime_shiftedNegBin hp hp1 hB_meas hindep hB hk
    have hlaw_cast : HasLaw (fun ω ↦ (bernoulliHittingTime B k ω : ℝ))
        ((shiftedNegBinMeasure k p).map (Nat.cast : ℕ → ℝ)) P := by
      refine ⟨measurable_from_nat.comp_aemeasurable hlaw.aemeasurable, ?_⟩
      change Measure.map ((Nat.cast : ℕ → ℝ) ∘ bernoulliHittingTime B k) P = _
      rw [← AEMeasurable.map_map_of_aemeasurable measurable_from_nat.aemeasurable hlaw.aemeasurable,
        hlaw.map_eq]
    simpa using hlaw_cast.integral_eq.trans (integral_id_map_cast_shiftedNegBinMeasure hp hp1)

/-- Shifting an iid/measurable stream `X` by `(τ ·).untopD 0` preserves measurability. -/
theorem measurable_shiftedStream {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {X : ℕ → Ω → α} (hX_meas : ∀ i, Measurable (X i))
    {τ : Ω → WithTop ℕ} (hτ_meas : Measurable τ) :
    Measurable fun ω (j : ℕ) ↦ X ((τ ω).untopD 0 + j) ω := by
  refine measurable_pi_iff.mpr fun j s hs ↦ ?_
  have hpre : (fun ω ↦ X ((τ ω).untopD 0 + j) ω) ⁻¹' s =
      ({ω | τ ω = ⊤} ∩ X j ⁻¹' s) ∪
        ⋃ t : ℕ, ({ω | τ ω = (t : WithTop ℕ)} ∩ X (t + j) ⁻¹' s) := by
    ext ω
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    by_cases hω : τ ω = ⊤
    · simp [hω]
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hω
      have hun : (τ ω).untopD 0 = t := by
        rw [← ht]
        rfl
      rw [hun, ← ht]
      simp
  rw [hpre]
  refine ((hτ_meas (measurableSet_singleton ⊤)).inter (hX_meas j hs)).union
    (MeasurableSet.iUnion fun t ↦
      (hτ_meas (measurableSet_singleton (t : WithTop ℕ))).inter (hX_meas (t + j) hs))

/-- Strong Markov property for an iid stream `X : ℕ → Ω → α` at an a.e.-finite stopping time `τ`
with respect to `streamFiltration X hX_meas`: the post-`τ` shifted stream
`j ↦ X ((τ ·).untopD 0 + j)` has law `Measure.infinitePi (fun _ ↦ μ)` and is independent of
every `ℱ_τ`-measurable random variable. -/
theorem strongMarkov_shiftedStream {Ω α β : Type*} [m : MeasurableSpace Ω]
    [mα : MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    {μ : Measure α} [IsProbabilityMeasure μ] (hX_law : ∀ i, HasLaw (X i) μ P)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (streamFiltration X hX_meas) τ)
    (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    HasLaw (fun ω (j : ℕ) ↦ X ((τ ω).untopD 0 + j) ω) (Measure.infinitePi fun _ ↦ μ) P ∧
      ∀ {Z : Ω → β}, @Measurable Ω β hτ.measurableSpace _ Z →
        IndepFun Z (fun ω (j : ℕ) ↦ X ((τ ω).untopD 0 + j) ω) P := by
  let Y : Ω → ℕ → α := fun ω j ↦ X ((τ ω).untopD 0 + j) ω
  have hτ_meas : Measurable τ := hτ.measurable'
  have hY_meas : Measurable Y := measurable_shiftedStream hX_meas hτ_meas
  have h_inter (E : Set Ω) (hE : MeasurableSet[hτ.measurableSpace] E)
      {S : Set (ℕ → α)} (hS : MeasurableSet S) :
      P (E ∩ Y ⁻¹' S) = P E * (Measure.infinitePi fun _ ↦ μ) S := by
    have hE_m : MeasurableSet E :=
      (iSup_le fun t ↦ (streamFiltration X hX_meas).le t) _ hE.1
    rcases eq_or_ne (P E) 0 with hE0 | hE_ne0
    · have hle : P (E ∩ Y ⁻¹' S) ≤ P E := measure_mono inter_subset_left
      rw [hE0] at hle ⊢
      rw [zero_mul]
      exact le_antisymm hle bot_le
    · let Q : Measure Ω := (P E)⁻¹ • P.restrict E
      have h_cyl (s : Finset ℕ) (C : ℕ → Set α) (hC : ∀ i, MeasurableSet (C i)) :
          (Q.map Y) (Set.pi (s : Set ℕ) C) = ∏ i ∈ s, μ (C i) := by
        have hS_pi : MeasurableSet (Set.pi (s : Set ℕ) C) :=
          MeasurableSet.pi s.countable_toSet fun i _ ↦ hC i
        rw [Measure.map_apply hY_meas hS_pi, smul_apply, smul_eq_mul,
          Measure.restrict_apply (hY_meas hS_pi), Set.inter_comm]
        have hae_part : E ∩ Y ⁻¹' Set.pi (s : Set ℕ) C =ᵐ[P]
            ⋃ t : ℕ, (E ∩ {ω | τ ω = (t : WithTop ℕ)} ∩
              {ω | ∀ i ∈ s, X (t + i) ω ∈ C i}) := by
          filter_upwards [hτ_fin] with ω hfin
          simp only [mem_inter_iff, mem_preimage, Set.mem_pi, Finset.mem_coe, mem_iUnion,
            mem_ofPred_eq, Y]
          constructor
          · rintro ⟨hωE, hpi⟩
            obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
            have hun : (τ ω).untopD 0 = t := by
              rw [← ht]
              rfl
            refine ⟨t, ⟨hωE, ht.symm⟩, fun i hi ↦ ?_⟩
            simpa [hun] using hpi i hi
          · rintro ⟨t, ⟨hωE, ht⟩, hpi⟩
            have hun : (τ ω).untopD 0 = t := by
              rw [ht]
              rfl
            exact ⟨hωE, fun i hi ↦ by simpa [hun] using hpi i hi⟩
        have hdisj : Pairwise fun t₁ t₂ : ℕ ↦
            Disjoint (E ∩ {ω | τ ω = (t₁ : WithTop ℕ)} ∩ {ω | ∀ i ∈ s, X (t₁ + i) ω ∈ C i})
              (E ∩ {ω | τ ω = (t₂ : WithTop ℕ)} ∩ {ω | ∀ i ∈ s, X (t₂ + i) ω ∈ C i}) := by
          intro t₁ t₂ hne
          rw [Set.disjoint_left]
          intro ω ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩
          exact hne (WithTop.coe_injective (h1.symm.trans h2))
        have hm_term (t : ℕ) :
            MeasurableSet (E ∩ {ω | τ ω = (t : WithTop ℕ)} ∩
              {ω | ∀ i ∈ s, X (t + i) ω ∈ C i}) := by
          refine (hE_m.inter (hτ_meas (measurableSet_singleton _))).inter ?_
          have heq : {ω | ∀ i ∈ s, X (t + i) ω ∈ C i} =
              ⋂ i ∈ s, X (t + i) ⁻¹' C i := by
            ext ω
            simp
          rw [heq]
          exact MeasurableSet.biInter s.countable_toSet fun i _ ↦ hX_meas (t + i) (hC i)
        have hind_term (t : ℕ) :
            P (E ∩ {ω | τ ω = (t : WithTop ℕ)} ∩ {ω | ∀ i ∈ s, X (t + i) ω ∈ C i}) =
              P (E ∩ {ω | τ ω = (t : WithTop ℕ)}) * ∏ i ∈ s, μ (C i) := by
          have h_indep_split : Indep (⨆ i ∈ {i : ℕ | i < t}, MeasurableSpace.comap (X i) mα)
              (⨆ i ∈ {i : ℕ | t ≤ i}, MeasurableSpace.comap (X i) mα) P :=
            indep_iSup_of_disjoint (fun i ↦ (hX_meas i).comap_le) hX_indep
              (Set.disjoint_left.mpr fun i hi1 hi2 ↦
                not_le_of_gt (Set.mem_ofPred.mp hi1) (Set.mem_ofPred.mp hi2))
          have hm1 : MeasurableSet[⨆ i ∈ {i : ℕ | i < t}, MeasurableSpace.comap (X i) mα]
              (E ∩ {ω | τ ω = (t : WithTop ℕ)}) := by
            have heq_lt : streamFiltration X hX_meas t =
                ⨆ i ∈ {i : ℕ | i < t}, MeasurableSpace.comap (X i) mα :=
              streamFiltration_apply X hX_meas t
            rw [← heq_lt]
            have heq_inter : E ∩ {ω | τ ω = (t : WithTop ℕ)} =
                (E ∩ {ω | τ ω ≤ (t : WithTop ℕ)}) ∩ {ω | τ ω = (t : WithTop ℕ)} := by
              ext ω
              simp only [mem_inter_iff, mem_ofPred_eq]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ le_rfl⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
            rw [heq_inter]
            exact (hE.2 t).inter (hτ.measurableSet_eq t)
          have hm2 : MeasurableSet[⨆ i ∈ {i : ℕ | t ≤ i}, MeasurableSpace.comap (X i) mα]
              {ω | ∀ i ∈ s, X (t + i) ω ∈ C i} := by
            have heq : {ω | ∀ i ∈ s, X (t + i) ω ∈ C i} =
                ⋂ i ∈ s, X (t + i) ⁻¹' C i := by
              ext ω
              simp
            rw [heq]
            refine MeasurableSet.biInter s.countable_toSet fun i _ ↦ ?_
            exact le_iSup₂ (f := fun j (_ : j ∈ {j : ℕ | t ≤ j}) ↦
              MeasurableSpace.comap (X j) mα) (t + i) (Nat.le_add_right t i) _
              ⟨C i, hC i, rfl⟩
          have hmul : P ((E ∩ {ω | τ ω = (t : WithTop ℕ)}) ∩ {ω | ∀ i ∈ s, X (t + i) ω ∈ C i}) =
              P (E ∩ {ω | τ ω = (t : WithTop ℕ)}) * P {ω | ∀ i ∈ s, X (t + i) ω ∈ C i} := by
            simpa using h_indep_split _ _ hm1 hm2
          have hpost_indep : iIndepFun (fun i ω ↦ X (t + i) ω) P :=
            hX_indep.precomp (add_right_injective t)
          have hpost_law : HasLaw (fun ω (i : ℕ) ↦ X (t + i) ω)
              (Measure.infinitePi fun _ : ℕ ↦ μ) P :=
            (iIndepFun_iff_hasLaw_Pi_infinitePi (fun i ↦ hX_law (t + i))
              (measurable_pi_iff.mpr fun i ↦ hX_meas (t + i)).aemeasurable).mp hpost_indep
          have hpost_pi : P {ω | ∀ i ∈ s, X (t + i) ω ∈ C i} = ∏ i ∈ s, μ (C i) := by
            have hpre_pi : {ω | ∀ i ∈ s, X (t + i) ω ∈ C i} =
                (fun ω (i : ℕ) ↦ X (t + i) ω) ⁻¹' Set.pi (s : Set ℕ) C := by
              ext ω
              simp [Set.mem_pi]
            rw [hpre_pi, ← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ hX_meas (t + i)) hS_pi,
              hpost_law.map_eq, Measure.infinitePi_pi _ fun i _ ↦ hC i]
          rw [hmul, hpost_pi]
        have hsum_E : (∑' t : ℕ, P (E ∩ {ω | τ ω = (t : WithTop ℕ)})) = P E := by
          have hae_E : E =ᵐ[P] ⋃ t : ℕ, (E ∩ {ω | τ ω = (t : WithTop ℕ)}) := by
            filter_upwards [hτ_fin] with ω hfin
            simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
            constructor
            · intro hωE
              obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
              exact ⟨t, hωE, ht.symm⟩
            · rintro ⟨_, hωE, _⟩
              exact hωE
          have hdisj_E : Pairwise fun t₁ t₂ : ℕ ↦
              Disjoint (E ∩ {ω | τ ω = (t₁ : WithTop ℕ)})
                (E ∩ {ω | τ ω = (t₂ : WithTop ℕ)}) := by
            intro t₁ t₂ hne
            rw [Set.disjoint_left]
            intro ω ⟨_, h1⟩ ⟨_, h2⟩
            exact hne (WithTop.coe_injective (h1.symm.trans h2))
          rw [measure_congr hae_E, measure_iUnion hdisj_E
            fun t ↦ hE_m.inter (hτ_meas (measurableSet_singleton _))]
        rw [measure_congr hae_part, measure_iUnion hdisj hm_term]
        simp_rw [hind_term]
        rw [ENNReal.tsum_mul_right, hsum_E, ← mul_assoc,
          ENNReal.inv_mul_cancel hE_ne0 (measure_ne_top P E), one_mul]
      have hQ_eq : Q.map Y = Measure.infinitePi fun _ : ℕ ↦ μ :=
        Measure.eq_infinitePi (fun _ ↦ μ) h_cyl
      have hQ_apply := congr_arg (fun ν : Measure (ℕ → α) ↦ ν S) hQ_eq
      rw [Measure.map_apply hY_meas hS, smul_apply, smul_eq_mul,
        Measure.restrict_apply (hY_meas hS), Set.inter_comm] at hQ_apply
      have hmul := congr_arg (fun r : ℝ≥0∞ ↦ P E * r) hQ_apply
      rw [← mul_assoc, ENNReal.mul_inv_cancel hE_ne0 (measure_ne_top P E), one_mul] at hmul
      exact hmul
  have hY_law : HasLaw Y (Measure.infinitePi fun _ ↦ μ) P := by
    refine ⟨hY_meas.aemeasurable, ?_⟩
    ext S hS
    rw [Measure.map_apply hY_meas hS]
    have h := h_inter Set.univ MeasurableSet.univ hS
    simpa using h
  refine ⟨hY_law, fun {Z} hZ ↦ ?_⟩
  rw [IndepFun_iff_Indep, Indep_iff]
  rintro E S ⟨E', hE', rfl⟩ ⟨S', hS', rfl⟩
  have hE_z : MeasurableSet[hτ.measurableSpace] (Z ⁻¹' E') := hZ hE'
  have hpi := h_inter (Z ⁻¹' E') hE_z hS'
  rw [← hY_law.map_eq, Measure.map_apply hY_meas hS'] at hpi
  exact hpi

/-- Stopping-time interval guarantee for `find_k` (`arXiv:2210.12861v1`, §1–§2): for an iid
`Bernoulli(p)` stream `B` (`p ∈ [a, b]`), `k ≥ 2` satisfying `findKError ε a b k ≤ δ`, the
`k`-th success hitting time `τ = bernoulliHittingTimeTop B k` and `dklrEstimator k (τ.untopD 0)`
form a full `IsStoppingTimeRas` with respect to `streamFiltration B hB_meas`. -/
theorem dklr_interval_isStoppingTimeRas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℕ} {k : ℕ} {p a b ε δ : ℝ} (hk : 2 ≤ k)
    (hε0 : 0 < ε) (hε1 : ε < 1) (ha : 0 < a) (hap : a ≤ p) (hpb : p ≤ b) (hb1 : b ≤ 1)
    (hB_meas : ∀ i, Measurable (B i)) (hindep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0
      ⟨p, (lt_of_lt_of_le ha hap).le, hpb.trans hb1⟩) P)
    (hfind : findKError ε a b k ≤ δ) :
    IsStoppingTimeRas (streamFiltration B hB_meas) p ε δ P (bernoulliHittingTimeTop B k)
      (fun ω ↦ dklrEstimator k (bernoulliHittingTime B k ω)) := by
  have hp : 0 < p := lt_of_lt_of_le ha hap
  have hp1 : p ≤ 1 := hpb.trans hb1
  have hτ := isStoppingTime_bernoulliHittingTimeTop hB_meas k
  have hfin := ae_ne_top_bernoulliHittingTimeTop hp hp1 hB_meas hindep hB k
  have hint : Integrable (fun ω ↦ (((bernoulliHittingTimeTop B k ω).untopD 0 : ℕ) : ℝ)) P := by
    simpa only [← bernoulliHittingTime_def] using
      integrable_bernoulliHittingTime hp hp1 hB_meas hindep hB k
  have hlaw := hasLaw_bernoulliHittingTime_shiftedNegBin hp hp1 hB_meas hindep hB (by omega : 1 ≤ k)
  have hras := dklr_interval_isRas hk hε0 hε1 ha hap hpb hb1 hlaw hfind
  have hT_meas : @Measurable Ω ℕ hτ.measurableSpace _ (bernoulliHittingTime B k) := by
    rw [show bernoulliHittingTime B k = fun ω ↦ (bernoulliHittingTimeTop B k ω).untopD 0 from
      funext (bernoulliHittingTime_def B k)]
    exact measurable_untopD_stopped hτ
  have hm_stopped : @Measurable Ω ℝ hτ.measurableSpace _
      (fun ω ↦ dklrEstimator k (bernoulliHittingTime B k ω)) :=
    @measurable_dklrEstimator_stopped Ω hτ.measurableSpace k _ hT_meas
  exact IsStoppingTimeRas.mk hτ hfin hint hm_stopped hras

/-- Stopping-time subinterval partition guarantee (`arXiv:2210.12861v1`, §1–§2): for an iid
`Bernoulli(p)` stream `B` (`p ∈ [a, 1]`), `τ = bernoulliHittingTimeTop B k` and
`dklrEstimator k (τ.untopD 0)` form a full `IsStoppingTimeRas` with expected sample complexity
`k / p`. -/
theorem dklr_partition_isStoppingTimeRas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℕ} {k m : ℕ} {a ε δ : ℝ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hε0 : 0 < ε) (hε1 : ε < 1) (ha : 0 < a) (grid : ℕ → ℝ) (hgrid0 : grid 0 = a)
    (hgridm : grid m = 1) (hmono : ∀ i < m, grid i ≤ grid (i + 1))
    (hfind : ∀ i < m, findKError ε (grid i) (grid (i + 1)) k ≤ δ)
    {p : ℝ} (hp_lo : a ≤ p) (hp_hi : p ≤ 1)
    (hB_meas : ∀ i, Measurable (B i)) (hindep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0
      ⟨p, (lt_of_lt_of_le ha hp_lo).le, hp_hi⟩) P) :
    IsStoppingTimeRas (streamFiltration B hB_meas) p ε δ P (bernoulliHittingTimeTop B k)
      (fun ω ↦ dklrEstimator k (bernoulliHittingTime B k ω)) := by
  have hp : 0 < p := lt_of_lt_of_le ha hp_lo
  have hτ := isStoppingTime_bernoulliHittingTimeTop hB_meas k
  have hfin := ae_ne_top_bernoulliHittingTimeTop hp hp_hi hB_meas hindep hB k
  have hint : Integrable (fun ω ↦ (((bernoulliHittingTimeTop B k ω).untopD 0 : ℕ) : ℝ)) P := by
    simpa only [← bernoulliHittingTime_def] using
      integrable_bernoulliHittingTime hp hp_hi hB_meas hindep hB k
  have hlaw := hasLaw_bernoulliHittingTime_shiftedNegBin hp hp_hi hB_meas hindep hB
    (by omega : 1 ≤ k)
  have hras := dklr_partition_isRas (k := k) (m := m) hk hm hε0 hε1 ha grid hgrid0 hgridm hmono
    hfind hp_lo hp_hi hlaw
  have hT_meas : @Measurable Ω ℕ hτ.measurableSpace _ (bernoulliHittingTime B k) := by
    rw [show bernoulliHittingTime B k = fun ω ↦ (bernoulliHittingTimeTop B k ω).untopD 0 from
      funext (bernoulliHittingTime_def B k)]
    exact measurable_untopD_stopped hτ
  have hm_stopped : @Measurable Ω ℝ hτ.measurableSpace _
      (fun ω ↦ dklrEstimator k (bernoulliHittingTime B k ω)) :=
    @measurable_dklrEstimator_stopped Ω hτ.measurableSpace k _ hT_meas
  exact IsStoppingTimeRas.mk hτ hfin hint hm_stopped hras

end Papers.arxiv_2210_12861

end

