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

import Mathlib.Probability.Independence.InfinitePi

/-!
# Uniform Coupling, Stochastic Dominance, and DKLR Interval Tail Bounds

Formalizes the uniform coupling of Bernoulli counts, hitting-time distribution `NegBin(k, p)`,
Theorem 2.1 (stochastic dominance of shifted negative binomial laws in `p`), and interval and
partition relative-error tail bounds for the `DKLR` estimator in Section 2 of Mark Huber,
*Tight relative estimation in the mean of Bernoulli random variables* (`arXiv:2210.12861v1`).

## Main declarations

* `Papers.«arxiv-2210.12861».uniformBernoulliCount_zero`,
  `Papers.«arxiv-2210.12861».uniformBernoulliCount_succ`,
  `Papers.«arxiv-2210.12861».uniformBernoulliCount_mono_t`,
  `Papers.«arxiv-2210.12861».uniformBernoulliCount_mono_p`,
  `Papers.«arxiv-2210.12861».uniformBernoulliCount_le`: basic counting identities and
  monotonicity properties of coupled uniform Bernoulli counts.
* `Papers.«arxiv-2210.12861».uniformHittingTime_le_iff`,
  `Papers.«arxiv-2210.12861».uniformHittingTime_anti_p`,
  `Papers.«arxiv-2210.12861».uniformHittingTime_eq_add_iff`: characterization and pointwise
  anti-monotonicity `T_k(p') ≤ T_k(p)` for `p ≤ p'`.
* `Papers.«arxiv-2210.12861».hasLaw_uniformHittingTime_shiftedNegBin`: the `k`-th success hitting
  time `T_k(p)` of iid `Unif([0, 1])` uniforms has law `NegBin(k, p)`
  (`shiftedNegBinMeasure k p`).
* `Papers.«arxiv-2210.12861».shiftedNegBin_stochastic_order`,
  `Papers.«arxiv-2210.12861».shiftedNegBin_lt_le`,
  `Papers.«arxiv-2210.12861».shiftedNegBin_gt_ge`: Theorem 2.1 — if `p ≤ p'`, then
  `ℙ(T_k(p) ≤ a) ≤ ℙ(T_k(p') ≤ a)` and strict/upper-tail monotonicity corollaries.
* `Papers.«arxiv-2210.12861».dklr_upper_tail_bound`,
  `Papers.«arxiv-2210.12861».dklr_lower_tail_bound`,
  `Papers.«arxiv-2210.12861».dklr_interval_isRas`,
  `Papers.«arxiv-2210.12861».dklr_partition_isRas`: interval and partition `(ε, δ)`-ras
  guarantees for `find_k`.

## Source correspondence

* Section 2 (`arXiv:2210.12861v1`, eq. (8) & Theorem 2.1): `uniformHittingTime_anti_p`,
  `hasLaw_uniformHittingTime_shiftedNegBin`, `shiftedNegBin_stochastic_order`.
* Section 2 (`arXiv:2210.12861v1`, eqs. (9)–(13) & `find_k`): `dklr_upper_tail_bound`,
  `dklr_lower_tail_bound`, `dklr_interval_isRas`, `dklr_partition_isRas`.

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

end Papers.arxiv_2210_12861

end
