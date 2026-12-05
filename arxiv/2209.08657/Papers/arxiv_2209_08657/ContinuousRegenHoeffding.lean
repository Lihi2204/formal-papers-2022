module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v1), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_08657.ContinuousRegenerative

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Bernoulli
import Papers.arxiv_2209_08657.Hoeffding
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.StrongLaw

/-!
# Continuous-Time Regenerative Hoeffding Inequalities

Repaired exponential concentration bounds for bounded continuous-time regenerative processes
(Theorems 1.1 and 2.4, Corollary 2.5) and counterexamples to the verbatim Theorem 2.4 and
Corollary 2.5 inequalities in Owen Shen, *Online Regenerative Learning* (`arXiv:2209.08657v1`).

## Main declarations

- `Papers.«arxiv-2209.08657».regen_hoeffding_continuous_Icc_ge`,
  `Papers.«arxiv-2209.08657».regen_hoeffding_continuous_Icc_le`,
  `Papers.«arxiv-2209.08657».regen_hoeffding_continuous_Icc`: repaired upper, lower, and two-sided
  Hoeffding bounds for `f(X(s)) ∈ [a, b]` (Corollary 2.5).
- `Papers.«arxiv-2209.08657».regen_hoeffding_continuous`: repaired two-sided Hoeffding bound for
  `|f(X(s))| ≤ M` (Theorems 1.1 and 2.4).
- `Papers.«arxiv-2209.08657».not_paper_regen_hoeffding_verbatim`: counterexample to the verbatim
  Theorem 1.1 / 2.4 inequality.
- `Papers.«arxiv-2209.08657».not_paper_regen_hoeffding_cor_verbatim`: counterexample to the
  verbatim Corollary 2.5 lower-tail inequality (missing minus sign on `ε`).

## Source correspondence

- `main.tex` (`arXiv:2209.08657v1`):
  Theorem 1.1 (L200–214), Theorem 2.4 (L297–309), Corollary 2.5 (L315–332), and Appendix proof
  (L1165–1248).

## Formalization notes

See `Papers/arxiv-2209.08657/README.md` (`## Formalization Notes`),
`not_paper_regen_hoeffding_verbatim`, and `not_paper_regen_hoeffding_cor_verbatim`: the verbatim
Theorem 2.4 (`main.tex:297-309`, `arXiv:2209.08657v1`) bound underestimates the variance proxy by a
factor of `4` and conflates `E[τ₀]` with `1 / E[τ₀]`; the verbatim Corollary 2.5
(`main.tex:318-320`) lower tail omits the minus sign on `ε`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability (arrival arrival_def arrival_succ monotone_arrival
  ae_tendsto_arrival_atTop iIndepFun_eval_infinitePi)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2209_08657

private def negContinuous {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → α}
    {f : α → ℝ} (P : ContinuousRegenerativeProcess μ X f) :
    ContinuousRegenerativeProcess μ X (-f) where
  initialDelay := P.initialDelay
  cycleLen := P.cycleLen
  measurable_initialDelay := P.measurable_initialDelay
  measurable_cycleLen := P.measurable_cycleLen
  measurable_eval := P.measurable_eval.neg
  intervalIntegrable_eval ω t ht := (P.intervalIntegrable_eval ω t ht).neg
  iIndepFun_cycle := (P.iIndepFun_cycle.comp (fun _ p ↦ (p.1, -p.2.1, p.2.2))
    fun _ ↦ measurable_fst.prodMk (measurable_snd.fst.neg.prodMk measurable_snd.snd)).congr fun _ ↦
    Eventually.of_forall fun _ ↦ by simp [intervalIntegral.integral_neg]
  identDistrib_cycle k := by
    have hid := (P.identDistrib_cycle k).comp
      (measurable_fst.prodMk (measurable_snd.fst.neg.prodMk measurable_snd.snd))
    exact ⟨hid.aemeasurable_fst.congr (Eventually.of_forall fun _ ↦ by
        simp [intervalIntegral.integral_neg]),
      hid.aemeasurable_snd.congr (Eventually.of_forall fun _ ↦ by
        simp [intervalIntegral.integral_neg]),
      by simpa [Function.comp_def, intervalIntegral.integral_neg] using hid.map_eq⟩

private lemma negContinuous_cycleLen {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℝ → Ω → α} {f : α → ℝ} (P : ContinuousRegenerativeProcess μ X f) :
    (negContinuous P).cycleLen = P.cycleLen := rfl

private lemma negContinuous_cycleMean {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℝ → Ω → α} {f : α → ℝ} (P : ContinuousRegenerativeProcess μ X f) :
    (negContinuous P).cycleMean = -P.cycleMean := by
  simp [ContinuousRegenerativeProcess.cycleMean_def,
    ContinuousRegenerativeProcess.cycleIntegral_def, negContinuous,
    ContinuousRegenerativeProcess.cycleTime_def, intervalIntegral.integral_neg,
    integral_neg, neg_div]

private lemma continuous_hoeffding_event_bounds {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ → Ω → α} {f : α → ℝ}
    (P : ContinuousRegenerativeProcess μ X f) {a b T t ε δ K : ℝ}
    (hf_mem : ∀ᵐ ω ∂μ, ∀ s ≥ 0, f (X s ω) ∈ Set.Icc a b)
    (hT0_le : ∀ᵐ ω ∂μ, (P.initialDelay ω : ℝ) ≤ T)
    (hτ_le : ∀ k, ∀ᵐ ω ∂μ, (P.cycleLen k ω : ℝ) ≤ T)
    (hτ_pos : 0 < ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)
    (ht : 0 < t) (hε : 0 < ε) (hδ : 0 < δ) (hK : 2 < K) (hba : ε ≤ b - a)
    (ht_cond : (b - a) * T * K / ε < t) :
    let μ_τ := ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ; let m_hi := ⌈(1 / μ_τ + δ) * t⌉₊
    let Y : ℕ → Ω → ℝ := fun k ω ↦ P.cycleIntegral k ω - P.cycleMean * (P.cycleLen k ω : ℝ)
    let E_hi : Set Ω := {ω | ∑ k ∈ Finset.range m_hi, ((P.cycleLen k ω : ℝ) - μ_τ) ≤ -(δ * μ_τ * t)}
    let E_max : Set Ω := {ω | ((K - 2) / K * ε * t) ≤
      (Finset.range (m_hi + 1)).sup' Finset.nonempty_range_add_one
        (fun m ↦ ∑ k ∈ Finset.range m, Y k ω)}
    (∃ N₀ : Set Ω, μ N₀ = 0 ∧
      {ω | ε ≤ (1 / t) * ∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean)} ⊆ N₀ ∪ E_hi ∪ E_max) ∧
    μ.real E_hi ≤ Real.exp (-2 * (δ * μ_τ * t) ^ 2 / ((m_hi : ℝ) * T ^ 2)) ∧
    μ.real E_max ≤
      Real.exp (-2 * ((K - 2) / K * ε * t) ^ 2 / ((m_hi : ℝ) * (b - a) ^ 2 * T ^ 2)) := by
  intro μ_τ m_hi Y E_hi E_max
  obtain ⟨hR0_int, hα_mem, hcyc⟩ := P.cycleIntegral_bounds hf_mem hτ_le hτ_pos
  have hτ_int : Integrable (fun ω ↦ (P.cycleLen 0 ω : ℝ)) μ := Integrable.of_mem_Icc 0 T
    (measurable_coe_nnreal_real.comp (P.measurable_cycleLen 0)).aemeasurable
    ((hτ_le 0).mono fun ω hω ↦ ⟨(P.cycleLen 0 ω).coe_nonneg, hω⟩)
  have hT_pos : 0 < T := lt_of_lt_of_le hτ_pos
    (by simpa using integral_mono_ae hτ_int (integrable_const T) (hτ_le 0))
  have ht_gt_T : T < t := by
    have h1 : T * K ≤ (b - a) * T * K / ε :=
      (le_div_iff₀ hε).mpr (by nlinarith [mul_pos hT_pos (by linarith : 0 < K)])
    nlinarith
  have hm_pos : 0 < m_hi := Nat.ceil_pos.mpr (by positivity)
  have hY_meas (k : ℕ) : Measurable (Y k) := (P.measurable_cycleIntegral k).sub
    ((measurable_coe_nnreal_real.comp (P.measurable_cycleLen k)).const_mul P.cycleMean)
  have hY_indep : iIndepFun Y μ := (P.iIndepFun_cycle.comp
    (fun _ p ↦ p.2.1 - P.cycleMean * (p.1 : ℝ)) fun _ ↦ measurable_snd.fst.sub
      ((measurable_coe_nnreal_real.comp measurable_fst).const_mul P.cycleMean)).congr fun k ↦
        Eventually.of_forall fun ω ↦ by
          simp only [Function.comp_apply, Y, P.cycleIntegral_def, P.cycleTime_def]
  have hY_mem (k : ℕ) : ∀ᵐ ω ∂μ, Y k ω ∈ Set.Icc ((a - P.cycleMean) * T) ((b - P.cycleMean) * T) :=
    (hcyc k).and (hτ_le k) |>.mono fun ω ⟨hω, hτk⟩ ↦
      ⟨by nlinarith [hω.1, hα_mem.1, (P.cycleLen k ω).coe_nonneg],
       by nlinarith [hω.2, hα_mem.2, (P.cycleLen k ω).coe_nonneg]⟩
  have hY_mean (k : ℕ) : ∫ ω, Y k ω ∂μ = 0 := by
    have hid : IdentDistrib (Y k) (Y 0) μ μ := by
      have hid0 := (P.identDistrib_cycle k).comp
        (measurable_snd.fst.sub
          ((measurable_coe_nnreal_real.comp measurable_fst).const_mul P.cycleMean))
      exact ⟨(hY_meas k).aemeasurable, (hY_meas 0).aemeasurable, by
        simpa only [Function.comp_def, Pi.sub_apply, zero_add, Y, P.cycleIntegral_def,
          P.cycleTime_def] using hid0.map_eq⟩
    rw [hid.integral_eq, integral_sub hR0_int (hτ_int.const_mul P.cycleMean), integral_const_mul,
      P.cycleMean_def, div_mul_cancel₀ _ hτ_pos.ne', sub_self]
  have hae_arr := ae_tendsto_arrival_atTop P.cycleLen_iIndep P.cycleLen_identDistrib
    (P.cycle_prob_zero_lt_one hτ_pos)
  refine ⟨⟨{ω | ¬ (Tendsto (fun n ↦ arrival P.cycleLen n ω) atTop atTop ∧
      (∀ s ≥ 0, f (X s ω) ∈ Set.Icc a b) ∧ (P.initialDelay ω : ℝ) ≤ T ∧
      (∀ k, (P.cycleLen k ω : ℝ) ≤ T))},
    ae_iff.mp (hae_arr.and (hf_mem.and (hT0_le.and (ae_all_iff.mpr hτ_le)))),
    fun ω hω ↦ ?_⟩, ?_, ?_⟩
  · by_cases hωg : Tendsto (fun n ↦ arrival P.cycleLen n ω) atTop atTop ∧
        (∀ s ≥ 0, f (X s ω) ∈ Set.Icc a b) ∧ (P.initialDelay ω : ℝ) ≤ T ∧
        (∀ k, (P.cycleLen k ω : ℝ) ≤ T); swap; · exact Or.inl (Or.inl hωg)
    rcases hωg with ⟨hω_arr, hω_f, hω_T0, hω_τ⟩
    have hT0_lt : (P.initialDelay ω : ℝ) ≤ t := hω_T0.trans ht_gt_T.le
    have hsplit := P.integral_sub_const_zero_to_eq_split (c := P.cycleMean) hω_arr hT0_lt
    have hbd := P.cycleTime_renewalCount_le hω_arr hT0_lt
    have hsub_le : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v - u ≤ T →
        ∫ s in u..v, (f (X s ω) - P.cycleMean) ≤ (b - a) * T := fun hu huv hlen ↦
      (intervalIntegral.integral_mono_on huv ((P.intervalIntegrable_on ω hu huv).sub
        intervalIntegrable_const) (intervalIntegrable_const (c := b - P.cycleMean)) fun s hs ↦
        sub_le_sub_right (hω_f s (hu.trans hs.1)).2 _).trans (by
          simp only [intervalIntegral.integral_const, smul_eq_mul]
          nlinarith [hα_mem.1, sub_nonneg.mpr huv])
    have hI1 := hsub_le le_rfl (P.initialDelay ω).coe_nonneg (by linarith)
    have hI2 := hsub_le (P.cycleTime_nonneg _ ω) hbd.1
      (by linarith [hω_τ (P.renewalCount t ω), hbd.2, P.cycleTime_succ (P.renewalCount t ω) ω])
    simp only [Set.mem_ofPred_eq, one_div, inv_mul_eq_div, le_div_iff₀ ht] at hω
    have hK0 : K ≠ 0 := by linarith
    have hbd_sum : 2 * (b - a) * T < 2 / K * ε * t := by
      have h1 : (b - a) * T * K / K < t * ε / K :=
        div_lt_div_of_pos_right ((div_lt_iff₀ hε).mp ht_cond) (by linarith)
      rw [mul_div_cancel_right₀ _ hK0] at h1
      linarith [show 2 / K * ε * t = 2 * (t * ε / K) by ring]
    have hS_ge : (K - 2) / K * ε * t ≤ ∑ k ∈ Finset.range (P.renewalCount t ω), Y k ω := by
      linarith [show (K - 2) / K * ε * t = ε * t - 2 / K * ε * t by field_simp [hK0]]
    by_cases hm_lt : m_hi < P.renewalCount t ω
    · refine Or.inl (Or.inr ?_)
      have h1 : (arrival P.cycleLen m_hi ω : ℝ) ≤ P.cycleTime (P.renewalCount t ω) ω := by
        rw [P.cycleTime_def]
        linarith [NNReal.coe_le_coe.mpr (monotone_arrival P.cycleLen ω hm_lt.le),
          (P.initialDelay ω).coe_nonneg]
      rw [arrival_def] at h1; push_cast at h1
      have hm_mul : t + δ * μ_τ * t ≤ (m_hi : ℝ) * μ_τ := by
        calc t + δ * μ_τ * t = (1 / μ_τ + δ) * t * μ_τ := by
              rw [add_mul, add_mul, one_div, mul_right_comm μ_τ⁻¹ t μ_τ,
                inv_mul_cancel₀ hτ_pos.ne', one_mul]; ring
          _ ≤ (m_hi : ℝ) * μ_τ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hτ_pos.le
      simp only [Set.mem_ofPred_eq, E_hi, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]; linarith [hbd.1]
    · exact Or.inr (hS_ge.trans (Finset.le_sup' (fun m ↦ ∑ k ∈ Finset.range m, Y k ω)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hm_lt)))))
  · have h := hoeffding_sum_le_neg_le (Z := fun k ω ↦ (P.cycleLen k ω : ℝ))
      (s := Finset.range m_hi) (a := 0) (b := T) (t := δ * μ_τ * t) (by positivity)
      (P.cycleLen_iIndep.comp (fun _ x ↦ (x : ℝ)) fun _ ↦ measurable_coe_nnreal_real)
      (fun k _ ↦ (measurable_coe_nnreal_real.comp (P.measurable_cycleLen k)).aemeasurable)
      (fun k _ ↦ (hτ_le k).mono fun ω hω ↦ ⟨(P.cycleLen k ω).coe_nonneg, hω⟩)
    have hint_eq (k : ℕ) : ∫ ω', (P.cycleLen k ω' : ℝ) ∂μ = μ_τ :=
      (P.cycleLen_identDistrib k).comp measurable_coe_nnreal_real |>.integral_eq
    rw [show E_hi = {ω | ∑ k ∈ Finset.range m_hi,
        ((P.cycleLen k ω : ℝ) - ∫ ω', (P.cycleLen k ω' : ℝ) ∂μ) ≤ -(δ * μ_τ * t)} from by
      ext ω; simp only [E_hi, hint_eq]]
    simpa only [Finset.card_range, sub_zero] using h
  · refine (iid_maximal_exp_tail_le hY_meas hY_indep hY_mean hY_mem hm_pos
      (c := (K - 2) / K * ε * t) (by positivity)).trans_eq ?_
    congr 2; rw [show (b - P.cycleMean) * T - (a - P.cycleMean) * T = (b - a) * T by ring]; ring

private lemma continuous_hoeffding_vacuous_of_lt {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ → Ω → α} {f : α → ℝ}
    (P : ContinuousRegenerativeProcess μ X f) {a b T t ε : ℝ}
    (hf_mem : ∀ᵐ ω ∂μ, ∀ s ≥ 0, f (X s ω) ∈ Set.Icc a b)
    (hτ_le : ∀ k, ∀ᵐ ω ∂μ, (P.cycleLen k ω : ℝ) ≤ T)
    (hτ_pos : 0 < ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) (ht : 0 < t) (hba_lt : b - a < ε) :
    μ.real {ω | ε ≤ |(1 / t) * ∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean)|} = 0 := by
  have hα_mem := (P.cycleIntegral_bounds hf_mem hτ_le hτ_pos).2.1
  have hae0 : ∀ᵐ ω ∂μ, |(1 / t) * ∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean)| < ε := by
    filter_upwards [hf_mem] with ω hω
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) ht.le
      (f := fun s ↦ f (X s ω) - P.cycleMean)
    have h2 := intervalIntegral.integral_mono_on ht.le ((P.intervalIntegrable_on ω le_rfl ht.le).sub
      (intervalIntegrable_const (c := P.cycleMean))).abs (intervalIntegrable_const (c := b - a))
      fun s hs ↦ by
        rw [abs_le]; constructor <;> linarith [(hω s hs.1).1, (hω s hs.1).2, hα_mem.1, hα_mem.2]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    rw [abs_mul, abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]
    exact ((div_le_iff₀ ht).mpr (h1.trans (h2.trans_eq (mul_comm t _)))).trans_lt hba_lt
  rw [Measure.real, measure_mono_null (fun _ (hω : _) ↦ not_lt.mpr hω) (ae_iff.mp hae0),
    ENNReal.toReal_zero]

private lemma continuous_hoeffding_Icc_two_sided_aux {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ → Ω → α} {f : α → ℝ}
    (P : ContinuousRegenerativeProcess μ X f) {a b T t ε δ K : ℝ}
    (hf_mem : ∀ᵐ ω ∂μ, ∀ s ≥ 0, f (X s ω) ∈ Set.Icc a b)
    (hT0_le : ∀ᵐ ω ∂μ, (P.initialDelay ω : ℝ) ≤ T)
    (hτ_le : ∀ k, ∀ᵐ ω ∂μ, (P.cycleLen k ω : ℝ) ≤ T)
    (hτ_pos : 0 < ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)
    (ht : 0 < t) (hε : 0 < ε) (hδ : 0 < δ) (hK : 2 < K) (ht_cond : (b - a) * T * K / ε < t) :
    μ.real {ω | ε < (1 / t) * |∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean)|} ≤
      Real.exp (-2 * (δ * (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) * t) ^ 2 /
          ((⌈(1 / (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) + δ) * t⌉₊ : ℝ) * T ^ 2)) +
        2 * Real.exp (-2 * ((K - 2) / K * ε * t) ^ 2 /
          ((⌈(1 / (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) + δ) * t⌉₊ : ℝ) * (b - a) ^ 2 * T ^ 2)) := by
  by_cases hba : b - a < ε
  · have hsub : {ω | ε < (1 / t) * |∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean)|} ⊆
        {ω | ε ≤ |(1 / t) * ∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean)|} := fun _ hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [abs_mul, abs_of_nonneg (by positivity)]; exact hω.le
    rw [le_antisymm ((measureReal_mono hsub).trans_eq
      (continuous_hoeffding_vacuous_of_lt P hf_mem hτ_le hτ_pos ht hba)) measureReal_nonneg]
    positivity
  obtain ⟨⟨N₁, hN₁, hsub₁⟩, hhi, hmax₁⟩ := continuous_hoeffding_event_bounds P hf_mem hT0_le hτ_le
    hτ_pos ht hε hδ hK (not_lt.mp hba) ht_cond
  obtain ⟨⟨N₂, hN₂, hsub₂⟩, _, hmax₂⟩ := continuous_hoeffding_event_bounds (negContinuous P)
    (a := -b) (b := -a)
    (hf_mem.mono fun _ hω s hs ↦ ⟨neg_le_neg (hω s hs).2, neg_le_neg (hω s hs).1⟩)
    hT0_le hτ_le hτ_pos ht hε hδ hK (by linarith [not_lt.mp hba])
    (by simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using ht_cond)
  let μ_τ := ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ; let m_hi := ⌈(1 / μ_τ + δ) * t⌉₊
  have hsub_tot : {ω | ε < (1 / t) * |∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean)|} ⊆
      N₁ ∪ N₂ ∪ {ω | ∑ k ∈ Finset.range m_hi, ((P.cycleLen k ω : ℝ) - μ_τ) ≤ -(δ * μ_τ * t)} ∪
        ({ω | ((K - 2) / K * ε * t) ≤ (Finset.range (m_hi + 1)).sup' Finset.nonempty_range_add_one
            (fun m ↦ ∑ k ∈ Finset.range m,
              (P.cycleIntegral k ω - P.cycleMean * (P.cycleLen k ω : ℝ)))} ∪
         {ω | ((K - 2) / K * ε * t) ≤ (Finset.range (m_hi + 1)).sup' Finset.nonempty_range_add_one
            (fun m ↦ ∑ k ∈ Finset.range m,
              ((negContinuous P).cycleIntegral k ω -
                (negContinuous P).cycleMean * (P.cycleLen k ω : ℝ)))}) := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω
    rw [← abs_of_nonneg (by positivity : 0 ≤ 1 / t), ← abs_mul] at hω
    rcases le_abs.mp hω.le with hpos | hneg
    · rcases hsub₁ hpos with (h | h) | h <;>
        [exact Or.inl (Or.inl (Or.inl h)); exact Or.inl (Or.inr h); exact Or.inr (Or.inl h)]
    · have hneg' :
          ε ≤ (1 / t) * ∫ s in (0 : ℝ)..t, ((-f) (X s ω) - (negContinuous P).cycleMean) := by
        simp only [Pi.neg_apply, negContinuous_cycleMean, sub_neg_eq_add]
        have heq : ∫ s in (0 : ℝ)..t, (-f (X s ω) + P.cycleMean) =
            -∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean) := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
        rw [heq, mul_neg]; linarith
      rcases hsub₂ hneg' with (h | h) | h <;>
        [exact Or.inl (Or.inl (Or.inr h)); exact Or.inl (Or.inr h); exact Or.inr (Or.inr h)]
  have hN₁r : μ.real N₁ = 0 := by simp [Measure.real, hN₁]
  have hN₂r : μ.real N₂ = 0 := by simp [Measure.real, hN₂]
  simp only [negContinuous_cycleLen, show -a - -b = b - a by ring] at hmax₂
  have hle := (measureReal_mono hsub_tot).trans ((measureReal_union_le _ _).trans <| add_le_add
    ((measureReal_union_le _ _).trans <| add_le_add
      ((measureReal_union_le _ _).trans <| by rw [hN₁r, hN₂r, zero_add]) hhi)
    ((measureReal_union_le _ _).trans <| add_le_add hmax₁ hmax₂))
  linarith

/-- **Repaired continuous-time regenerative Hoeffding bound (upper tail on `[a, b]`)**
(Corollary 2.5). -/
theorem regen_hoeffding_continuous_Icc_ge {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ → Ω → α} {f : α → ℝ}
    (P : ContinuousRegenerativeProcess μ X f) {a b T t ε δ K : ℝ}
    (hf_mem : ∀ᵐ ω ∂μ, ∀ s ≥ 0, f (X s ω) ∈ Set.Icc a b)
    (hT0_le : ∀ᵐ ω ∂μ, (P.initialDelay ω : ℝ) ≤ T)
    (hτ_le : ∀ k, ∀ᵐ ω ∂μ, (P.cycleLen k ω : ℝ) ≤ T)
    (hτ_pos : 0 < ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)
    (ht : 0 < t) (hε : 0 < ε) (hδ : 0 < δ) (hK : 2 < K)
    (ht_cond : 2 * T * (b - a) * K / ε < t) :
    μ.real {ω | ε ≤ (1 / t) * ∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean)} ≤
      Real.exp (-2 * (δ * (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) * t) ^ 2 /
          ((⌈(1 / (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) + δ) * t⌉₊ : ℝ) * T ^ 2)) +
        Real.exp (-2 * ((K - 2) / K * ε * t) ^ 2 /
          ((⌈(1 / (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) + δ) * t⌉₊ : ℝ) * (b - a) ^ 2 * T ^ 2)) := by
  by_cases hba : b - a < ε
  · have hsub : {ω | ε ≤ (1 / t) * ∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean)} ⊆
        {ω | ε ≤ |(1 / t) * ∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean)|} := fun _ (h : _) ↦ by
      simp only [Set.mem_ofPred_eq] at h ⊢; exact h.trans (le_abs_self _)
    rw [le_antisymm ((measureReal_mono hsub).trans_eq
      (continuous_hoeffding_vacuous_of_lt P hf_mem hτ_le hτ_pos ht hba)) measureReal_nonneg]
    positivity
  obtain ⟨ω₀, hω₀⟩ := hT0_le.exists; have hT0 : 0 ≤ T := (P.initialDelay ω₀).coe_nonneg.trans hω₀
  obtain ⟨⟨N₀, hN₀, hsub⟩, hhi, hmax⟩ := continuous_hoeffding_event_bounds P hf_mem hT0_le hτ_le
    hτ_pos ht hε hδ hK (not_lt.mp hba)
    ((div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (by linarith : 0 ≤ b - a) hT0])
      hε.le).trans_lt ht_cond)
  have hN₀r : μ.real N₀ = 0 := by simp [Measure.real, hN₀]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans <| add_le_add
    ((measureReal_union_le _ _).trans <| by rw [hN₀r, zero_add]; exact hhi) hmax)

/-- **Repaired continuous-time regenerative Hoeffding bound (lower tail on `[a, b]`)**
(Corollary 2.5). -/
theorem regen_hoeffding_continuous_Icc_le {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ → Ω → α} {f : α → ℝ}
    (P : ContinuousRegenerativeProcess μ X f) {a b T t ε δ K : ℝ}
    (hf_mem : ∀ᵐ ω ∂μ, ∀ s ≥ 0, f (X s ω) ∈ Set.Icc a b)
    (hT0_le : ∀ᵐ ω ∂μ, (P.initialDelay ω : ℝ) ≤ T)
    (hτ_le : ∀ k, ∀ᵐ ω ∂μ, (P.cycleLen k ω : ℝ) ≤ T)
    (hτ_pos : 0 < ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)
    (ht : 0 < t) (hε : 0 < ε) (hδ : 0 < δ) (hK : 2 < K)
    (ht_cond : 2 * T * (b - a) * K / ε < t) :
    μ.real {ω | (1 / t) * ∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean) ≤ -ε} ≤
      Real.exp (-2 * (δ * (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) * t) ^ 2 /
          ((⌈(1 / (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) + δ) * t⌉₊ : ℝ) * T ^ 2)) +
        Real.exp (-2 * ((K - 2) / K * ε * t) ^ 2 /
          ((⌈(1 / (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) + δ) * t⌉₊ : ℝ) * (b - a) ^ 2 * T ^ 2)) := by
  have h := regen_hoeffding_continuous_Icc_ge (negContinuous P) (a := -b) (b := -a)
    (hf_mem.mono fun _ hω s hs ↦ ⟨neg_le_neg (hω s hs).2, neg_le_neg (hω s hs).1⟩)
    hT0_le hτ_le hτ_pos ht hε hδ hK
    (by simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using ht_cond)
  rw [show {ω | (1 / t) * ∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean) ≤ -ε} =
      {ω | ε ≤ (1 / t) * ∫ s in (0 : ℝ)..t, ((-f) (X s ω) - (negContinuous P).cycleMean)} from by
    ext ω; simp only [Set.mem_ofPred_eq, Pi.neg_apply, negContinuous_cycleMean, sub_neg_eq_add]
    have heq : ∫ s in (0 : ℝ)..t, (-f (X s ω) + P.cycleMean) =
        -∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [heq, mul_neg]; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩]
  simpa only [negContinuous_cycleLen, show -a - -b = b - a by ring] using h

/-- **Repaired continuous-time regenerative Hoeffding bound (two-sided on `[a, b]`)**
(Corollary 2.5). -/
theorem regen_hoeffding_continuous_Icc {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ → Ω → α} {f : α → ℝ}
    (P : ContinuousRegenerativeProcess μ X f) {a b T t ε δ K : ℝ}
    (hf_mem : ∀ᵐ ω ∂μ, ∀ s ≥ 0, f (X s ω) ∈ Set.Icc a b)
    (hT0_le : ∀ᵐ ω ∂μ, (P.initialDelay ω : ℝ) ≤ T)
    (hτ_le : ∀ k, ∀ᵐ ω ∂μ, (P.cycleLen k ω : ℝ) ≤ T)
    (hτ_pos : 0 < ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)
    (ht : 0 < t) (hε : 0 < ε) (hδ : 0 < δ) (hK : 2 < K)
    (ht_cond : 2 * T * (b - a) * K / ε < t) :
    μ.real {ω | ε < (1 / t) * |∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean)|} ≤
      Real.exp (-2 * (δ * (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) * t) ^ 2 /
          ((⌈(1 / (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) + δ) * t⌉₊ : ℝ) * T ^ 2)) +
        2 * Real.exp (-2 * ((K - 2) / K * ε * t) ^ 2 /
          ((⌈(1 / (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) + δ) * t⌉₊ : ℝ) * (b - a) ^ 2 * T ^ 2)) := by
  obtain ⟨ω₀, hω₀⟩ := hf_mem.exists; obtain ⟨ω₁, hω₁⟩ := hT0_le.exists
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr ((hω₀ 0 le_rfl).1.trans (hω₀ 0 le_rfl).2)
  have hT0 : 0 ≤ T := (P.initialDelay ω₁).coe_nonneg.trans hω₁
  exact continuous_hoeffding_Icc_two_sided_aux P hf_mem hT0_le hτ_le hτ_pos ht hε hδ hK
    ((div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hba0 hT0]) hε.le).trans_lt ht_cond)

/-- **Repaired continuous-time regenerative Hoeffding bound for bounded `|f(X(s))| ≤ M`**
(Theorems 1.1 and 2.4). -/
theorem regen_hoeffding_continuous {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ → Ω → α} {f : α → ℝ}
    (P : ContinuousRegenerativeProcess μ X f) {M T t ε δ K : ℝ}
    (hf_bdd : ∀ᵐ ω ∂μ, ∀ s ≥ 0, |f (X s ω)| ≤ M)
    (hT0_le : ∀ᵐ ω ∂μ, (P.initialDelay ω : ℝ) ≤ T)
    (hτ_le : ∀ k, ∀ᵐ ω ∂μ, (P.cycleLen k ω : ℝ) ≤ T)
    (hτ_pos : 0 < ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)
    (ht : 0 < t) (hε : 0 < ε) (hδ : 0 < δ) (hK : 2 < K)
    (ht_cond : 2 * T * M * K / ε < t) :
    μ.real {ω | ε < (1 / t) * |∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean)|} ≤
      Real.exp (-2 * (δ * (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) * t) ^ 2 /
          ((⌈(1 / (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) + δ) * t⌉₊ : ℝ) * T ^ 2)) +
        2 * Real.exp (-((K - 2) / K * ε * t) ^ 2 /
          (2 * (⌈(1 / (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) + δ) * t⌉₊ : ℝ) * M ^ 2 * T ^ 2)) := by
  refine (continuous_hoeffding_Icc_two_sided_aux P
    (hf_bdd.mono fun _ hω s hs ↦ abs_le.mp (hω s hs)) hT0_le hτ_le hτ_pos ht hε hδ hK
    (by rwa [show (M - -M) * T * K / ε = 2 * T * M * K / ε by ring])).trans_eq ?_
  simp only [one_div, show M - -M = 2 * M by ring]
  by_cases h0 : (⌈((∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)⁻¹ + δ) * t⌉₊ : ℝ) * M ^ 2 * T ^ 2 = 0
  · simp [show (⌈((∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)⁻¹ + δ) * t⌉₊ : ℝ) * (2 * M) ^ 2 * T ^ 2 =
        4 * ((⌈((∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)⁻¹ + δ) * t⌉₊ : ℝ) * M ^ 2 * T ^ 2) by ring,
      show 2 * (⌈((∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)⁻¹ + δ) * t⌉₊ : ℝ) * M ^ 2 * T ^ 2 =
        2 * ((⌈((∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)⁻¹ + δ) * t⌉₊ : ℝ) * M ^ 2 * T ^ 2) by ring, h0]
  · congr 3; field_simp [h0]

/-- **Source-statement counterexample to the verbatim Theorem 1.1 / 2.4 bound**
(`arXiv:2209.08657v1`). -/
theorem not_paper_regen_hoeffding_verbatim :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℝ → Ω → ℝ) (P : ContinuousRegenerativeProcess μ X id),
      (∀ ω s, 0 ≤ s → |X s ω| ≤ 100) ∧ (∀ ω, (P.initialDelay ω : ℝ) ≤ 1) ∧
      (∀ k ω, (P.cycleLen k ω : ℝ) ≤ 1) ∧ (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ = 1) ∧
      P.cycleMean = 0 ∧ let M : ℝ := 100; let T : ℝ := 1; let lam : ℝ := 1; let ε : ℝ := 99
      let t : ℝ := 100; let K : ℝ := 98; let δ : ℝ := 47 / 100
      (T * M * K / ε < t) ∧
      2 * Real.exp (-2 * ε ^ 2 * (K - 2) ^ 2 / (K ^ 2 * lam * M ^ 2 * T ^ 2) * t) +
        (2 * Real.exp (-δ ^ 2 * t / ((lam - δ) ^ 2 * lam ^ 2 * T ^ 2)) +
          Real.exp ((2 * δ * M - (K - 2) / K * ε) * t)) <
        μ.real {ω | ε < (1 / t) * |∫ s in (0 : ℝ)..t, (X s ω - P.cycleMean)|} := by
  let Q : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ Q
  let rad : Bool → ℝ := fun b ↦ if b then 100 else -100
  let X : ℝ → (ℕ → Bool) → ℝ := fun s ω ↦ if 0 ≤ s then rad (ω ⌊s⌋₊) else 0
  have hpi_eval : Measurable (fun q : (ℕ → Bool) × ℕ ↦ q.1 q.2) := fun s hs ↦ by
    rw [show (fun q : (ℕ → Bool) × ℕ ↦ q.1 q.2) ⁻¹' s =
        ⋃ n : ℕ, ((fun ω : ℕ → Bool ↦ ω n) ⁻¹' s) ×ˢ ({n} : Set ℕ) from by ext ⟨_, _⟩; simp]
    exact MeasurableSet.iUnion fun n ↦ (measurable_pi_apply n hs).prod (measurableSet_singleton n)
  have hrad_meas : Measurable rad := measurable_of_countable rad
  have hX_meas : Measurable (fun p : (ℕ → Bool) × ℝ ↦ id (X p.2 p.1)) := Measurable.ite
    (measurableSet_le measurable_const measurable_snd)
    (hrad_meas.comp (hpi_eval.comp
      (measurable_fst.prodMk (Nat.measurable_floor.comp measurable_snd)))) measurable_const
  have hX_bdd : ∀ ω s, 0 ≤ s → |X s ω| ≤ 100 := fun ω s hs ↦ by
    simp only [X, hs, ↓reduceIte, rad]; split_ifs <;> norm_num
  have hunit (g : ℝ → ℝ) (k : ℕ) (ω : ℕ → Bool) :
      ∫ s in ((0 : ℝ≥0) : ℝ) + (arrival (fun _ _ ↦ (1 : ℝ≥0)) k ω : ℝ)..
        ((0 : ℝ≥0) : ℝ) + (arrival (fun _ _ ↦ (1 : ℝ≥0)) (k + 1) ω : ℝ),
        g (X s ω) = g (rad (ω k)) := by
    have harr (m : ℕ) : ((0 : ℝ≥0) : ℝ) + (arrival (fun _ _ ↦ (1 : ℝ≥0)) m ω : ℝ) = (m : ℝ) := by
      simp [arrival_def]
    rw [harr k, harr (k + 1), Nat.cast_add, Nat.cast_one,
      intervalIntegral.integral_of_le (by linarith)]
    have hae : EqOn (fun s ↦ g (X s ω)) (fun _ ↦ g (rad (ω k)))
        (Set.Ioo (k : ℝ) ((k : ℝ) + 1)) := fun s hs ↦ by
      have hs0 : 0 ≤ s := (Nat.cast_nonneg k).trans hs.1.le
      simp [X, hs0, (Nat.floor_eq_iff hs0).mpr ⟨hs.1.le, hs.2⟩]
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_fun measurableSet_Ioo hae,
      setIntegral_const, Measure.real, Real.volume_Ioo]; simp
  have hcyc_eq (m : ℕ) : (fun ω : ℕ → Bool ↦ ((1 : ℝ≥0),
      ∫ s in ((0 : ℝ≥0) : ℝ) + (arrival (fun _ _ ↦ (1 : ℝ≥0)) m ω : ℝ)..
        ((0 : ℝ≥0) : ℝ) + (arrival (fun _ _ ↦ (1 : ℝ≥0)) (m + 1) ω : ℝ), id (X s ω),
      ∫ s in ((0 : ℝ≥0) : ℝ) + (arrival (fun _ _ ↦ (1 : ℝ≥0)) m ω : ℝ)..
        ((0 : ℝ≥0) : ℝ) + (arrival (fun _ _ ↦ (1 : ℝ≥0)) (m + 1) ω : ℝ), |id (X s ω)|)) =
      (fun b ↦ ((1 : ℝ≥0), rad b, |rad b|)) ∘ fun ω ↦ ω m := funext fun ω ↦ by
    have h1 := hunit id m ω; have h2 := hunit abs m ω
    simp only [Function.comp_apply, id_eq] at h1 h2 ⊢; rw [h1, h2]
  have hg_meas : Measurable (fun b : Bool ↦ ((1 : ℝ≥0), rad b, |rad b|)) :=
    measurable_const.prodMk (hrad_meas.prodMk (continuous_abs.measurable.comp hrad_meas))
  let P : ContinuousRegenerativeProcess μ X id :=
    { initialDelay := fun _ ↦ 0, cycleLen := fun _ _ ↦ 1
      measurable_initialDelay := measurable_const, measurable_cycleLen := fun _ ↦ measurable_const
      measurable_eval := hX_meas
      intervalIntegrable_eval := fun ω t ht ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr <|
        IntegrableOn.of_bound measure_Ioc_lt_top
          (hX_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 100
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ by
            simpa [Real.norm_eq_abs] using hX_bdd ω s hs.1.le))
      iIndepFun_cycle := ((iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).comp
        (fun _ b ↦ ((1 : ℝ≥0), rad b, |rad b|)) fun _ ↦ hg_meas).congr fun k ↦
          Eventually.of_forall (congrFun (hcyc_eq k).symm)
      identDistrib_cycle := fun k ↦ by
        simpa only [hcyc_eq k, hcyc_eq 0] using (Q.identDistrib_eval_infinitePi k 0).comp hg_meas }
  have hmean0 : P.cycleMean = 0 := by
    have hR0 : ∫ ω, P.cycleIntegral 0 ω ∂μ = 0 := by
      have heq : P.cycleIntegral 0 = fun ω : ℕ → Bool ↦ rad (ω 0) := by
        ext ω; simpa [P.cycleIntegral_def, P.cycleTime_def, P] using hunit id 0 ω
      rw [heq, ← integral_map (measurable_pi_apply 0).aemeasurable hrad_meas.aestronglyMeasurable,
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0).map_eq]
      simp [Q, ProbabilityTheory.integral_bernoulliMeasure, rad]; norm_num
    simp [P.cycleMean_def, hR0]
  have htail_ge : (1 / 2 : ℝ) ^ 100 ≤
      μ.real {ω | (99 : ℝ) < (1 / 100) * |∫ s in (0 : ℝ)..100, (X s ω - P.cycleMean)|} := by
    let S : Set (ℕ → Bool) := ⋂ k ∈ Finset.range 100, (fun ω : ℕ → Bool ↦ ω k) ⁻¹' {true}
    have hS_sub : S ⊆ {ω | (99 : ℝ) < (1 / 100) * |∫ s in (0 : ℝ)..100,
        (X s ω - P.cycleMean)|} := by
      intro ω hω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_range, S] at hω
      have harr_top : Tendsto (fun n ↦ arrival P.cycleLen n ω) atTop atTop :=
        NNReal.tendsto_coe_atTop.mp (by
          simpa [P, arrival_def] using (tendsto_natCast_atTop_atTop (R := ℝ)))
      have hsplit := P.integral_zero_to_eq_split harr_top
        (by norm_num [P] : ((P.initialDelay ω : ℝ) ≤ 100))
      have hint_val : ∫ s in (0 : ℝ)..100, (X s ω - P.cycleMean) = 10000 := by
        simp only [hmean0, sub_zero]; change ∫ s in (0 : ℝ)..100, id (X s ω) = 10000
        rw [hsplit, show P.renewalCount 100 ω = 100 by simp [P.renewalCount_def, P],
          show P.cycleTime 100 ω = 100 by simp [P.cycleTime_def, P, arrival_def]]
        have hsum : ∑ k ∈ Finset.range 100, P.cycleIntegral k ω = 10000 := by
          have hk100 (k : ℕ) (hk : k ∈ Finset.range 100) : P.cycleIntegral k ω = 100 := by
            have hk_eq := hunit id k ω
            simp only [P.cycleIntegral_def, P.cycleTime_def, P, id_eq] at hk_eq ⊢
            rw [hk_eq, hω k (Finset.mem_range.mp hk)]; norm_num [rad]
          rw [Finset.sum_congr rfl hk100]; norm_num
        simp [P, hsum]
      simp [Set.mem_ofPred_eq, hint_val]; norm_num
    have hS_prob : μ.real S = (1 / 2 : ℝ) ^ 100 := by
      have hind := (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).measure_inter_preimage_eq_mul
        (Finset.range 100) (sets := fun _ ↦ {true}) (fun _ _ ↦ measurableSet_singleton true)
      have hQt : Q {true} = (1 / 2 : ℝ≥0∞) := by
        have h1 : Q.real {true} = 1 / 2 := by
          rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
            (measurableSet_singleton true) rfl (by decide)]
        simp only [Measure.real] at h1
        rw [← ENNReal.ofReal_toReal (measure_ne_top Q {true}), h1,
          ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      have hm_eq : μ S = ∏ _k ∈ Finset.range 100, (1 / 2 : ℝ≥0∞) := by
        dsimp only [S]; rw [hind]; refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton true),
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) k).map_eq]; exact hQt
      simp only [Measure.real, hm_eq, Finset.prod_const, Finset.card_range, ENNReal.toReal_pow]
      norm_num
    exact hS_prob ▸ measureReal_mono hS_sub
  refine ⟨ℕ → Bool, inferInstance, μ, inferInstance, X, P, hX_bdd, fun _ ↦ by norm_num [P],
    fun _ _ ↦ by norm_num [P], by simp [P], hmean0, by norm_num, ?_⟩
  have hlhs : Real.exp (-70) < (1 / 2 : ℝ) ^ 100 := by
    rw [← Real.rpow_natCast (1 / 2 : ℝ) 100, Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_lt_exp.mpr
      (by rw [one_div, Real.log_inv]; norm_num; linarith [Real.log_two_lt_d9])
  have he8 : Real.exp (-8 : ℝ) < 1 / 256 := by
    have h256 : (256 : ℝ) < Real.exp 8 := by
      have h2 := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
        (by positivity) (by norm_num : 8 ≠ 0)
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; exact h2
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by positivity) h256
  have h1 := Real.exp_le_exp.mpr (by norm_num :
    -2 * 99 ^ 2 * (98 - 2) ^ 2 / (98 ^ 2 * 1 * 100 ^ 2 * 1 ^ 2) * 100 ≤ (-78 : ℝ))
  have h2 := Real.exp_le_exp.mpr (by norm_num :
    -(47 / 100) ^ 2 * 100 / ((1 - 47 / 100) ^ 2 * 1 ^ 2 * 1 ^ 2) ≤ (-78 : ℝ))
  have h3 := Real.exp_le_exp.mpr (by norm_num :
    (2 * (47 / 100) * 100 - (98 - 2) / 98 * 99) * 100 ≤ (-78 : ℝ))
  have h5 : 5 * Real.exp (-78 : ℝ) < Real.exp (-70 : ℝ) := by
    rw [show Real.exp (-78 : ℝ) = Real.exp (-8 : ℝ) * Real.exp (-70 : ℝ) by
      rw [← Real.exp_add]; norm_num]; nlinarith [Real.exp_pos (-70 : ℝ)]
  exact (by linarith : _ < Real.exp (-70)).trans (hlhs.trans_le htail_ge)

/-- **Source-statement counterexample to the verbatim Corollary 2.5 lower-tail inequality**
(`arXiv:2209.08657v1`, L318–320): the verbatim inequality omits the minus sign on `ε` in the
lower tail, writing `P((1/t) ∫₀^t (f(X(s)) - α) ds < ε) ≤ ...`. On a bounded process taking
values in `(-1, 1)` with `f ≡ 0` (`α = 0`), the left-hand side equals `1` for every `ε > 0`
and `t > 0`, while the right-hand side is strictly less than `1` for large `t`. -/
theorem not_paper_regen_hoeffding_cor_verbatim :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℝ → Ω → ℝ) (P : ContinuousRegenerativeProcess μ X id),
      let a : ℝ := -1; let b : ℝ := 1; let M : ℝ := max |a| |b|
      let T : ℝ := 1; let lam : ℝ := 1; let ε : ℝ := 1 / 2
      let t : ℝ := 300; let K : ℝ := 4; let δ : ℝ := 1 / 10
      (∀ ω s, 0 ≤ s → X s ω ∈ Set.Ioo a b) ∧
      (∀ ω, (P.initialDelay ω : ℝ) ≤ T) ∧
      (∀ k ω, (P.cycleLen k ω : ℝ) ≤ T) ∧
      (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ = lam) ∧
      P.cycleMean = 0 ∧
      (T * M * K / ε < t) ∧
      Real.exp (-2 * ε ^ 2 * (K - 2) ^ 2 / (K ^ 2 * lam * (b - a) ^ 2 * T ^ 2) * t) +
        (2 * Real.exp (-δ ^ 2 * t / ((lam - δ) ^ 2 * lam ^ 2 * T ^ 2)) +
          Real.exp ((2 * δ * M - (K - 2) / K * ε) * t)) <
        μ.real {ω | (1 / t) * ∫ s in (0 : ℝ)..t, (X s ω - P.cycleMean) < ε} := by
  let Q : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ Q
  let X : ℝ → (ℕ → Bool) → ℝ := fun _ _ ↦ 0
  let P : ContinuousRegenerativeProcess μ X id :=
    { initialDelay := fun _ ↦ 0
      cycleLen := fun _ _ ↦ 1
      measurable_initialDelay := measurable_const
      measurable_cycleLen := fun _ ↦ measurable_const
      measurable_eval := measurable_const
      intervalIntegrable_eval := fun _ _ _ ↦ intervalIntegrable_const
      iIndepFun_cycle := ((iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).comp
        (fun _ _ ↦ ((1 : ℝ≥0), (0 : ℝ), (0 : ℝ))) fun _ ↦ measurable_const).congr fun _ ↦
          Eventually.of_forall fun _ ↦ by simp [X]
      identDistrib_cycle := fun _ ↦ by
        simpa [X] using
          IdentDistrib.refl (measurable_const (a := ((1 : ℝ≥0), (0 : ℝ), (0 : ℝ)))).aemeasurable }
  have hmean0 : P.cycleMean = 0 := by
    simp [P.cycleMean_def, P.cycleIntegral_def, X]
  have hlhs_one : μ.real {ω | (1 / (300 : ℝ)) * ∫ s in (0 : ℝ)..300,
      (X s ω - P.cycleMean) < 1 / 2} = 1 := by
    have huniv : {ω | (1 / (300 : ℝ)) * ∫ s in (0 : ℝ)..300, (X s ω - P.cycleMean) < 1 / 2} =
        Set.univ := by
      ext ω; simp [X, hmean0]
    rw [huniv, probReal_univ]
  have he3 : Real.exp (-3 : ℝ) < 1 / 8 := by
    have h8 : (8 : ℝ) < Real.exp 3 := by
      have h2 := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
        (by positivity) (by norm_num : 3 ≠ 0)
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; exact h2
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by positivity) h8
  refine ⟨ℕ → Bool, inferInstance, μ, inferInstance, X, P, fun _ _ _ ↦ by norm_num [X],
    fun _ ↦ by norm_num [P], fun _ _ ↦ by norm_num [P], by simp [P], hmean0, by norm_num, ?_⟩
  rw [hlhs_one]
  have hM : max |(-1 : ℝ)| |(1 : ℝ)| = 1 := by norm_num
  have h1 := Real.exp_le_exp.mpr (by norm_num :
    -2 * (1 / 2 : ℝ) ^ 2 * (4 - 2) ^ 2 / (4 ^ 2 * 1 * (1 - -1) ^ 2 * 1 ^ 2) * 300 ≤ (-3 : ℝ))
  have h2 := Real.exp_le_exp.mpr (by norm_num :
    -(1 / 10 : ℝ) ^ 2 * 300 / ((1 - 1 / 10) ^ 2 * 1 ^ 2 * 1 ^ 2) ≤ (-3 : ℝ))
  have h3 := Real.exp_le_exp.mpr (by rw [hM]; norm_num :
    (2 * (1 / 10 : ℝ) * max |(-1 : ℝ)| |(1 : ℝ)| - (4 - 2) / 4 * (1 / 2)) * 300 ≤ (-3 : ℝ))
  linarith

end Papers.arxiv_2209_08657

end
end
