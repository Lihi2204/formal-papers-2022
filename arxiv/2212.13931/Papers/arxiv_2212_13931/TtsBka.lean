module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v3),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_13931.ChannelHelpers
public import Papers.arxiv_2212_13931.CanonicalSpace

import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Relations

/-!
# Traditional Transmitter Selection in the BKA Case (`TTS-BKA`)

This module formalizes Section III-D (`\label{sub_sec_tts_bka}`, Lemma 4 and Eqs. (25)–(28))
of `arXiv:2212.13931v3`: the CDF of $\hat{\Gamma}_{\mathrm{SD}}^{(n^*)}$, the corrected CDF
of the end-to-end SNR ratio $\Gamma_{\mathrm{R}}^{(n^*)}$, the secrecy outage probability (SOP),
the non-zero secrecy rate (NZSR), and an explicit counterexample to the missing factor $q$ in the
exponent of the literal printed expression in Eq. (27) (`BACKHAUL_BW.tex:546`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13931

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators

/-! ### Private Measurability and Integration Helpers -/

private lemma measurable_sup'_finset {N : ℕ} (A : Finset (Fin N)) (hA : A.Nonempty) :
    Measurable (fun v : Fin N → ℝ ↦ A.sup' hA v) := by
  have hfun : (fun v : Fin N → ℝ ↦ A.sup' hA v) = fun v ↦ v (argMaxFinset A hA v) := by
    ext v; exact (apply_argMaxFinset_eq_sup' A hA v).symm
  rw [hfun]
  intro u hu
  have hpre : (fun v : Fin N → ℝ ↦ v (argMaxFinset A hA v)) ⁻¹' u =
      ⋃ n : Fin N, ((fun v : Fin N → ℝ ↦ v n) ⁻¹' u) ∩
        ((argMaxFinset A hA) ⁻¹' {n}) := by
    ext v; simp [eq_comm]
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦
    (measurable_pi_apply n hu).inter
      ((measurable_argMaxFinset A hA fun m ↦ measurable_pi_apply m) (measurableSet_singleton n))

private lemma measurable_maxDestSnrBka_canonical (N : ℕ) :
    Measurable (maxDestSnrBka (fun n (q : (Fin N → Bool) × (Fin N → ℝ)) ↦ q.1 n)
      (fun n (q : (Fin N → Bool) × (Fin N → ℝ)) ↦ q.2 n)) := by
  let b0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) → Bool := fun n q ↦ q.1 n
  let d0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) → ℝ := fun n q ↦ q.2 n
  have hg_sum : maxDestSnrBka b0 d0 = fun q ↦
      ∑ A : Finset (Fin N),
        if q.1 = (fun n ↦ decide (n ∈ A)) then
          (if hA : A.Nonempty then A.sup' hA fun n ↦ d0 n q else 0)
        else 0 := by
    ext q
    have huniq := (activeTransmitters_eq_iff q.1 (activeTransmitters b0 q)).mp rfl
    rw [Finset.sum_eq_single (activeTransmitters b0 q)]
    · simp only [huniq, ↓reduceIte]; rfl
    · intro A _ hne
      have hne' : q.1 ≠ (fun n ↦ decide (n ∈ A)) :=
        fun heq ↦ hne ((activeTransmitters_eq_iff q.1 A).mpr heq).symm
      simp only [hne', ↓reduceIte]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  change Measurable (maxDestSnrBka b0 d0)
  rw [hg_sum]
  refine Finset.measurable_sum Finset.univ fun A _ ↦
    Measurable.ite (measurable_fst (measurableSet_singleton _)) ?_ measurable_const
  by_cases hA : A.Nonempty
  · simp only [hA, ↓reduceDIte]
    exact (measurable_sup'_finset A hA).comp measurable_snd
  · simp only [hA, ↓reduceDIte]
    exact measurable_const

private lemma measurable_snrRatioTtsBka_canonical (N : ℕ) :
    Measurable (snrRatioTtsBka (fun n (p : CanonicalChannelTuple N) ↦ p.1 n)
      (fun n (p : CanonicalChannelTuple N) ↦ p.2.1 n)
      (fun n (p : CanonicalChannelTuple N) ↦ p.2.2 n)) := by
  let b0 : Fin N → CanonicalChannelTuple N → Bool := fun n p ↦ p.1 n
  let d0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.1 n
  let e0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.2 n
  have hg_sum : snrRatioTtsBka b0 d0 e0 = fun p ↦
      ∑ A : Finset (Fin N),
        if p.1 = (fun n ↦ decide (n ∈ A)) then
          (if hA : A.Nonempty then
            let nStar := argMaxFinset A hA fun n ↦ d0 n p
            snrRatio (d0 nStar) (e0 nStar) p
          else 1)
        else 0 := by
    ext p
    have huniq := (activeTransmitters_eq_iff p.1 (activeTransmitters b0 p)).mp rfl
    rw [Finset.sum_eq_single (activeTransmitters b0 p)]
    · simp only [huniq, ↓reduceIte]; rfl
    · intro A _ hne
      have hne' : p.1 ≠ (fun n ↦ decide (n ∈ A)) :=
        fun heq ↦ hne ((activeTransmitters_eq_iff p.1 A).mpr heq).symm
      simp only [hne', ↓reduceIte]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  change Measurable (snrRatioTtsBka b0 d0 e0)
  rw [hg_sum]
  refine Finset.measurable_sum Finset.univ fun A _ ↦
    Measurable.ite (measurable_fst (measurableSet_singleton _)) ?_ measurable_const
  by_cases hA : A.Nonempty
  · simp only [hA, ↓reduceDIte]
    let sel : CanonicalChannelTuple N → Fin N := fun p ↦ argMaxFinset A hA fun n ↦ d0 n p
    have hn_meas : Measurable sel :=
      (measurable_argMaxFinset A hA fun n ↦ measurable_pi_apply n).comp
        (measurable_fst.comp measurable_snd)
    have hd_meas : Measurable (fun p : CanonicalChannelTuple N ↦ d0 (sel p) p) := by
      intro u hu
      have hpre : (fun p : CanonicalChannelTuple N ↦ d0 (sel p) p) ⁻¹' u =
          ⋃ n : Fin N, (d0 n ⁻¹' u) ∩ (sel ⁻¹' {n}) := by
        ext p; simp [eq_comm]
      rw [hpre]
      exact MeasurableSet.iUnion fun n ↦
        (((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)) hu).inter
          (hn_meas (measurableSet_singleton n))
    have he_meas : Measurable (fun p : CanonicalChannelTuple N ↦ e0 (sel p) p) := by
      intro u hu
      have hpre : (fun p : CanonicalChannelTuple N ↦ e0 (sel p) p) ⁻¹' u =
          ⋃ n : Fin N, (e0 n ⁻¹' u) ∩ (sel ⁻¹' {n}) := by
        ext p; simp [eq_comm]
      rw [hpre]
      exact MeasurableSet.iUnion fun n ↦
        (((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)) hu).inter
          (hn_meas (measurableSet_singleton n))
    exact (measurable_const.add hd_meas).div (measurable_const.add he_meas)
  · simp only [hA, ↓reduceDIte]
    exact measurable_const

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (M : Finset ι) {f : ι → α → ℝ} (hf : ∀ m ∈ M, Integrable (f m) μ) :
    Integrable (fun x ↦ ∑ m ∈ M, f m x) μ := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (M : Finset ι) {f : ι → α → ℝ} (hf : ∀ m ∈ M, Integrable (f m) μ) :
    (∫ x, ∑ m ∈ M, f m x ∂μ) = ∑ m ∈ M, ∫ x, f m x ∂μ := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)),
      ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)]

private lemma integral_pow_cdf_exp_hypo {K : ℕ} [NeZero K] {lamD : ℝ} {lamE : Fin K → ℝ}
    (hlamD : 0 < lamD) (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (m : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    ∫ x, (cdf (expMeasure lamD) (y * (x + 1) - 1)) ^ m
        ∂(TauCeti.Probability.hypoexponentialMeasure lamE) =
      1 - ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 m,
        (Nat.choose m q : ℝ) * (-1 : ℝ) ^ (q + 1) *
          (hypoDistinctPDFWeight lamE k * Real.exp (-((q : ℝ) * lamD * (y - 1))) /
            ((q : ℝ) * y * lamD + lamE k)) := by
  let ν := TauCeti.Probability.hypoexponentialMeasure lamE
  let _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  have hν_nonneg : ∀ᵐ x ∂ν, 0 ≤ x :=
    (TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE).mono fun _ h ↦ h.le
  have hcongr : ∫ x, (cdf (expMeasure lamD) (y * (x + 1) - 1)) ^ m ∂ν =
      ∫ x, (1 - ∑ q ∈ Finset.Icc 1 m,
        (Nat.choose m q : ℝ) * (-1 : ℝ) ^ (q + 1) *
          (1 - cdf (expMeasure ((q : ℝ) * lamD)) (y * (x + 1) - 1))) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hν_nonneg] with x hx
    have hu : 0 ≤ y * (x + 1) - 1 := by nlinarith
    rw [cdf_expMeasure_eq hlamD]
    simp only [hu, ↓reduceIte]
    rw [one_sub_pow_eq_sum_Icc]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_pos : 0 < (q : ℝ) * lamD := by
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      positivity
    rw [cdf_expMeasure_eq hq_pos]
    simp only [hu, ↓reduceIte]
    have hexp : Real.exp (-(lamD * (y * (x + 1) - 1))) ^ q =
        Real.exp (-((q : ℝ) * lamD * (y * (x + 1) - 1))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    ring
  have hint_q : ∀ q ∈ Finset.Icc 1 m,
      Integrable (fun x : ℝ ↦ (Nat.choose m q : ℝ) * (-1 : ℝ) ^ (q + 1) *
        (1 - cdf (expMeasure ((q : ℝ) * lamD)) (y * (x + 1) - 1))) ν := by
    intro q _
    have hm_cdf : Measurable (fun x : ℝ ↦
        cdf (expMeasure ((q : ℝ) * lamD)) (y * (x + 1) - 1)) :=
      (monotone_cdf _).measurable.comp
        ((measurable_const.mul (measurable_id.add measurable_const)).sub measurable_const)
    have hint1 : Integrable (fun x : ℝ ↦
        1 - cdf (expMeasure ((q : ℝ) * lamD)) (y * (x + 1) - 1)) ν := by
      refine Integrable.of_bound (measurable_const.sub hm_cdf).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (cdf_le_one _ _))]
      linarith [cdf_nonneg (expMeasure ((q : ℝ) * lamD)) (y * (x + 1) - 1)]
    exact hint1.const_mul _
  rw [hcongr, integral_sub (integrable_const 1) (integrable_finset_sum_aux _ hint_q),
    integral_const, probReal_univ, one_smul, integral_finset_sum_aux _ hint_q]
  congr 1
  have hterm : ∀ q ∈ Finset.Icc 1 m,
      ∫ x, (Nat.choose m q : ℝ) * (-1 : ℝ) ^ (q + 1) *
          (1 - cdf (expMeasure ((q : ℝ) * lamD)) (y * (x + 1) - 1)) ∂ν =
        ∑ k : Fin K, (Nat.choose m q : ℝ) * (-1 : ℝ) ^ (q + 1) *
          (hypoDistinctPDFWeight lamE k * Real.exp (-((q : ℝ) * lamD * (y - 1))) /
            ((q : ℝ) * y * lamD + lamE k)) := by
    intro q hq
    have hq_pos : 0 < (q : ℝ) * lamD := by
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      positivity
    have hm_cdf : Measurable (fun x : ℝ ↦
        cdf (expMeasure ((q : ℝ) * lamD)) (y * (x + 1) - 1)) :=
      (monotone_cdf _).measurable.comp
        ((measurable_const.mul (measurable_id.add measurable_const)).sub measurable_const)
    have hint_cdf : Integrable (fun x : ℝ ↦
        cdf (expMeasure ((q : ℝ) * lamD)) (y * (x + 1) - 1)) ν := by
      refine Integrable.of_bound hm_cdf.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
    rw [integral_const_mul, integral_sub (integrable_const 1) hint_cdf, integral_const,
      probReal_univ, one_smul,
      integral_exp_hypo_cdf_comp_mul_add_sub hlamE_pos hlamE_inj hq_pos hy,
      sub_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring_nf
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]

/-! ### Lemma 4: CDF of Effective Maximum Destination SNR in `TTS-BKA` -/

/-- **Lemma 4** (`\label{lemma4}`, Eq. (28) / `CDF_SD_TTS_with`): CDF of the effective maximum
destination SNR $\hat{\Gamma}_{\mathrm{SD}}^{(n^*)}$ in `TTS-BKA` for $x \ge 0$,
$$F_{\hat{\Gamma}_{\mathrm{SD}}^{(n^*)}}(x) = 1 - \sum_{n=1}^N \sum_{q=1}^n
\binom{N}{n}\binom{n}{q} (1 - s)^{N-n} s^n (-1)^{q+1} e^{-q \lambda_{\mathrm{D}} x}.$$ -/
theorem cdf_maxDestSnrBka_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD : Fin N → Ω → ℝ}
    {s lamD : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hB_SD : IndepFun (fun ω n ↦ B n ω) (fun ω n ↦ SD n ω) P)
    {x : ℝ} (hx : 0 ≤ x) :
    cdf (P.map (maxDestSnrBka B SD)) x =
      1 - ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) * Real.exp (-((q : ℝ) * lamD * x)) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let μB : Measure (Fin N → Bool) := Measure.pi fun _ ↦ bernoulliBool s
  let μD : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ expMeasure lamD
  let _ : IsProbabilityMeasure μB := inferInstance
  let _ : IsProbabilityMeasure μD := inferInstance
  let Q2 := μB.prod μD
  let _ : IsProbabilityMeasure Q2 := inferInstance
  let b0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) → Bool := fun n q ↦ q.1 n
  let d0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) → ℝ := fun n q ↦ q.2 n
  have hg_meas : Measurable (maxDestSnrBka b0 d0) := measurable_maxDestSnrBka_canonical N
  have hΦ_aemeas : AEMeasurable (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω)) P :=
    (aemeasurable_pi_iff.mpr fun n ↦ (hB_law n).aemeasurable).prodMk
      (aemeasurable_pi_iff.mpr fun n ↦ (hSD_law n).aemeasurable)
  have hmap_eq : P.map (maxDestSnrBka B SD) = Q2.map (maxDestSnrBka b0 d0) := by
    have hcomp : maxDestSnrBka B SD =
        (maxDestSnrBka b0 d0) ∘ (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω)) := rfl
    have hmap2 : P.map (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω)) = Q2 := by
      rw [hB_SD.map_prod_eq_prod_map_map
        (aemeasurable_pi_iff.mpr fun n ↦ (hB_law n).aemeasurable)
        (aemeasurable_pi_iff.mpr fun n ↦ (hSD_law n).aemeasurable)]
      congr 1
      · rw [hB_indep.map_fun_eq_pi_map (fun n ↦ (hB_law n).aemeasurable)]
        congr 1; funext n; exact (hB_law n).map_eq
      · rw [hSD_indep.map_fun_eq_pi_map (fun n ↦ (hSD_law n).aemeasurable)]
        congr 1; funext n; exact (hSD_law n).map_eq
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hΦ_aemeas, hmap2]
  rw [hmap_eq, MeasureTheory.Measure.cdf_map Q2 (maxDestSnrBka b0 d0) hg_meas.aemeasurable x]
  change Q2.real {q | maxDestSnrBka b0 d0 q ≤ x} = _
  rw [measureReal_bka_partition b0 (fun n ↦ (measurable_pi_apply n).comp measurable_fst) hg_meas x]
  have hd0_indep : iIndepFun d0 Q2 := by
    have hcomp : (fun (q : (Fin N → Bool) × (Fin N → ℝ)) n ↦ d0 n q) = id ∘ Prod.snd := rfl
    rw [iIndepFun_iff_map_fun_eq_pi_map (by fun_prop), hcomp,
      ← Measure.map_map measurable_id measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_id]
    dsimp only [μD]
    congr 1; funext n
    have hcomp_n : d0 n = (fun g : Fin N → ℝ ↦ g n) ∘ Prod.snd := rfl
    rw [hcomp_n, ← Measure.map_map (measurable_pi_apply n) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, (measurePreserving_eval (fun _ : Fin N ↦ expMeasure lamD) n).map_eq]
  have hd0_law : ∀ n : Fin N, HasLaw (d0 n) (expMeasure lamD) Q2 := fun n ↦ by
    refine ⟨by fun_prop, ?_⟩
    have hcomp_n : d0 n = (fun g : Fin N → ℝ ↦ g n) ∘ Prod.snd := rfl
    rw [hcomp_n, ← Measure.map_map (measurable_pi_apply n) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, (measurePreserving_eval (fun _ : Fin N ↦ expMeasure lamD) n).map_eq]
  have hterm : ∀ A : Finset (Fin N),
      (Q2 {q : (Fin N → Bool) × (Fin N → ℝ) |
        (fun n ↦ b0 n q) = (fun n ↦ decide (n ∈ A)) ∧ maxDestSnrBka b0 d0 q ≤ x}).toReal =
        (1 - s) ^ (N - A.card) * s ^ A.card * (1 - Real.exp (-(lamD * x))) ^ A.card := by
    intro A
    by_cases hA : A.Nonempty
    · let _ : NeZero A.card := ⟨hA.card_pos.ne'⟩
      have hset_eq : {q : (Fin N → Bool) × (Fin N → ℝ) |
          (fun n ↦ b0 n q) = (fun n ↦ decide (n ∈ A)) ∧ maxDestSnrBka b0 d0 q ≤ x} =
          (Prod.fst ⁻¹' {fun n ↦ decide (n ∈ A)}) ∩
            (Prod.snd ⁻¹' {d : Fin N → ℝ | A.sup' hA d ≤ x}) := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hq1, hmax⟩
          have hact : activeTransmitters b0 q = A := (activeTransmitters_eq_iff q.1 A).mpr hq1
          rw [maxDestSnrBka_apply] at hmax
          simp only [hact ▸ hA, ↓reduceDIte] at hmax
          have hsup : A.sup' hA (fun n ↦ d0 n q) ≤ x := by
            convert hmax using 2
            exact hact.symm
          exact ⟨hq1, hsup⟩
        · rintro ⟨hq1, hsup⟩
          have hact : activeTransmitters b0 q = A := (activeTransmitters_eq_iff q.1 A).mpr hq1
          refine ⟨hq1, ?_⟩
          rw [maxDestSnrBka_apply]
          simp only [hact ▸ hA, ↓reduceDIte]
          convert hsup using 2
      have hindep2 : IndepFun (Prod.fst : (Fin N → Bool) × (Fin N → ℝ) → Fin N → Bool)
          Prod.snd Q2 :=
        indepFun_prod measurable_id measurable_id
      have hmax_meas : MeasurableSet {d : Fin N → ℝ | A.sup' hA d ≤ x} :=
        (measurable_sup'_finset A hA) measurableSet_Iic
      rw [hset_eq, hindep2.measure_inter_preimage_eq_mul _ _
        (measurableSet_singleton _) hmax_meas, ENNReal.toReal_mul]
      congr 1
      · rw [← Measure.map_apply measurable_fst (measurableSet_singleton _),
          Measure.map_fst_prod, measure_univ, one_smul,
          measure_pi_bernoulliBool_eq_singleton hs0 hs1 A,
          ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (sub_nonneg.mpr hs1) _) (pow_nonneg hs0 _))]
      · let fSub : Fin A.card → ((Fin N → Bool) × (Fin N → ℝ)) → ℝ :=
          fun j q ↦ d0 ((Finset.equivFin A).symm j).1 q
        have hfSub_indep : iIndepFun fSub Q2 :=
          hd0_indep.precomp (Subtype.val_injective.comp (Finset.equivFin A).symm.injective)
        have hfSub_law : ∀ j : Fin A.card, HasLaw (fSub j) (expMeasure lamD) Q2 :=
          fun j ↦ hd0_law ((Finset.equivFin A).symm j).1
        have hcdf_sub := TauCeti.Probability.cdf_max_iid hfSub_indep hfSub_law x
        rw [Fintype.card_fin, cdf_expMeasure_eq hlamD] at hcdf_sub
        simp only [hx, ↓reduceIte] at hcdf_sub
        have hfSub_meas : Measurable (fun q ↦
            Finset.univ.sup' Finset.univ_nonempty fun j ↦ fSub j q) := by
          have hfun : (fun q : (Fin N → Bool) × (Fin N → ℝ) ↦
              Finset.univ.sup' Finset.univ_nonempty fun j ↦ fSub j q) =
              (fun d : Fin N → ℝ ↦ A.sup' hA d) ∘ Prod.snd := by
            ext q; exact (sup'_finset_eq_univ_sup'_equivFin A hA q.2).symm
          rw [hfun]
          exact (measurable_sup'_finset A hA).comp measurable_snd
        rw [MeasureTheory.Measure.cdf_map Q2 _ hfSub_meas.aemeasurable x, measureReal_def]
          at hcdf_sub
        have hpre_sub : (fun q ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ fSub j q) ⁻¹'
            Iic x = Prod.snd ⁻¹' {d : Fin N → ℝ | A.sup' hA d ≤ x} := by
          ext q
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
          rw [sup'_finset_eq_univ_sup'_equivFin A hA q.2]
        rw [hpre_sub] at hcdf_sub
        exact hcdf_sub
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      simp only [Finset.card_empty, tsub_zero, pow_zero, mul_one]
      have hset_eq : {q : (Fin N → Bool) × (Fin N → ℝ) |
          (fun n ↦ b0 n q) = (fun n ↦ decide (n ∈ (∅ : Finset (Fin N)))) ∧
            maxDestSnrBka b0 d0 q ≤ x} =
          Prod.fst ⁻¹' {fun n ↦ decide (n ∈ (∅ : Finset (Fin N)))} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · exact fun h ↦ h.1
        · intro hq1
          refine ⟨hq1, ?_⟩
          have hact : activeTransmitters b0 q = ∅ := (activeTransmitters_eq_iff q.1 ∅).mpr hq1
          rw [maxDestSnrBka_apply]
          simp only [hact, Finset.not_nonempty_empty, ↓reduceDIte]
          exact hx
      rw [hset_eq, ← Measure.map_apply measurable_fst (measurableSet_singleton _),
        Measure.map_fst_prod, measure_univ, one_smul,
        measure_pi_bernoulliBool_eq_singleton hs0 hs1 ∅]
      simp [ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hs1) _)]
  simp_rw [hterm]
  rw [sum_powerset_term (fun n ↦ (1 - s) ^ (N - n) * s ^ n * (1 - Real.exp (-(lamD * x))) ^ n)]
  simp only [tsub_zero, pow_zero, mul_one]
  have hsum_eq : (1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
      (Nat.choose N n : ℝ) * ((1 - s) ^ (N - n) * s ^ n * (1 - Real.exp (-(lamD * x))) ^ n) =
      (1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * (1 - Real.exp (-(lamD * x))) ^ n := by
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsum_eq, sum_Icc_choose_one_sub_pow s (Real.exp (-(lamD * x))) N]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Real.exp_nat_mul]
  congr 2
  ring

/-! ### Corrected Eq. (27): End-to-End SNR Ratio CDF in `TTS-BKA` -/

/-- **Corrected Eq. (27)** (`\label{gamma_r_tts_with}`, `BACKHAUL_BW.tex:541-547`): CDF of the
end-to-end SNR ratio $\Gamma_{\mathrm{R}}^{(n^*)}$ for `TTS-BKA` at any $y \ge 1$,
$$F_{\Gamma_{\mathrm{R}}^{(n^*)}}(y) = 1 - \sum_{n=1}^N \sum_{k=1}^K \sum_{q=1}^n
\binom{N}{n}\binom{n}{q} (1 - s)^{N-n} s^n (-1)^{q+1}
\frac{\Big(\prod_{m=1}^K \lambda_{\mathrm{E}}^{(m)}\Big) e^{-q \lambda_{\mathrm{D}} (y - 1)}}
{(q y \lambda_{\mathrm{D}} + \lambda_{\mathrm{E}}^{(k)})
\prod_{j \ne k} (\lambda_{\mathrm{E}}^{(j)} - \lambda_{\mathrm{E}}^{(k)})}.$$
Note that the literal printed formula in `BACKHAUL_BW.tex:546` omits the factor $q$ in the
exponent (see `counterexample_gamma_r_tts_with_literal`). -/
theorem cdf_snrRatioTtsBka_eq {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P)
    {y : ℝ} (hy : 1 ≤ y) :
    cdf (P.map (snrRatioTtsBka B SD SE)) y =
      1 - ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) *
          (hypoDistinctPDFWeight lamE k * Real.exp (-((q : ℝ) * lamD * (y - 1))) /
            ((q : ℝ) * y * lamD + lamE k)) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  let Q := canonicalChannelMeasure N s lamD lamE
  let _ : IsProbabilityMeasure Q :=
    isProbabilityMeasure_canonicalChannelMeasure N K hs0 hs1 hlamD hlamE_pos
  let b0 : Fin N → CanonicalChannelTuple N → Bool := fun n p ↦ p.1 n
  let d0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.1 n
  let e0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.2 n
  have hg_meas : Measurable (snrRatioTtsBka b0 d0 e0) := measurable_snrRatioTtsBka_canonical N
  have hΦ_aemeas : AEMeasurable (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω)) P :=
    (aemeasurable_pi_iff.mpr fun n ↦ (hB_law n).aemeasurable).prodMk
      ((aemeasurable_pi_iff.mpr fun n ↦ (hSD_law n).aemeasurable).prodMk
        (aemeasurable_pi_iff.mpr fun n ↦ (hSE_law n).aemeasurable))
  have hmap_eq : P.map (snrRatioTtsBka B SD SE) = Q.map (snrRatioTtsBka b0 d0 e0) := by
    have hcomp : snrRatioTtsBka B SD SE =
        (snrRatioTtsBka b0 d0 e0) ∘
          (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hΦ_aemeas,
      map_triples_eq_canonicalChannelMeasure hs0 hs1 hlamD hlamE_pos
        hB_indep hB_law hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE]
  rw [hmap_eq, MeasureTheory.Measure.cdf_map Q (snrRatioTtsBka b0 d0 e0) hg_meas.aemeasurable y]
  change Q.real {p | snrRatioTtsBka b0 d0 e0 p ≤ y} = _
  rw [measureReal_bka_partition b0 (fun n ↦ (measurable_pi_apply n).comp measurable_fst) hg_meas y]
  have hd0_indep : iIndepFun d0 Q := by
    have hcomp : (fun (p : CanonicalChannelTuple N) n ↦ d0 n p) =
        id ∘ (Prod.fst ∘ Prod.snd) := rfl
    dsimp only [Q]
    rw [iIndepFun_iff_map_fun_eq_pi_map (by fun_prop), hcomp, canonicalChannelMeasure_def,
      ← Measure.map_map measurable_id (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id]
    congr 1; funext n
    have hcomp_n : d0 n = (fun g : Fin N → ℝ ↦ g n) ∘ (Prod.fst ∘ Prod.snd) := rfl
    rw [hcomp_n, ← Measure.map_map (measurable_pi_apply n) (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul,
      (measurePreserving_eval (fun _ : Fin N ↦ expMeasure lamD) n).map_eq]
  have hd0_law : ∀ n : Fin N, HasLaw (d0 n) (expMeasure lamD) Q := fun n ↦ by
    refine ⟨by fun_prop, ?_⟩
    have hcomp_n : d0 n = (fun g : Fin N → ℝ ↦ g n) ∘ (Prod.fst ∘ Prod.snd) := rfl
    dsimp only [Q]
    rw [canonicalChannelMeasure_def, hcomp_n,
      ← Measure.map_map (measurable_pi_apply n) (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul,
      (measurePreserving_eval (fun _ : Fin N ↦ expMeasure lamD) n).map_eq]
  have he0_law : ∀ n : Fin N, HasLaw (e0 n) (TauCeti.Probability.hypoexponentialMeasure lamE) Q :=
    fun n ↦ by
      refine ⟨by fun_prop, ?_⟩
      have hcomp_n : e0 n = (fun g : Fin N → ℝ ↦ g n) ∘ (Prod.snd ∘ Prod.snd) := rfl
      dsimp only [Q]
      rw [canonicalChannelMeasure_def, hcomp_n,
        ← Measure.map_map (measurable_pi_apply n) (measurable_snd.comp measurable_snd),
        ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ,
          one_smul,
        Measure.map_snd_prod, measure_univ, one_smul,
        (measurePreserving_eval (fun _ : Fin N ↦
          TauCeti.Probability.hypoexponentialMeasure lamE) n).map_eq]
  have hE_D : IndepFun (fun (p : CanonicalChannelTuple N) n ↦ e0 n p)
      (fun p : CanonicalChannelTuple N ↦ p.2.1) Q := by
    dsimp only [Q]
    rw [canonicalChannelMeasure_def]
    exact (indepFun_prod_right _ _ _).comp measurable_id measurable_snd
  have hterm : ∀ A : Finset (Fin N),
      (Q {p : CanonicalChannelTuple N |
        (fun n ↦ b0 n p) = (fun n ↦ decide (n ∈ A)) ∧ snrRatioTtsBka b0 d0 e0 p ≤ y}).toReal =
        (1 - s) ^ (N - A.card) * s ^ A.card *
          (1 - ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 A.card,
            (Nat.choose A.card q : ℝ) * (-1 : ℝ) ^ (q + 1) *
              (hypoDistinctPDFWeight lamE k * Real.exp (-((q : ℝ) * lamD * (y - 1))) /
                ((q : ℝ) * y * lamD + lamE k))) := by
    intro A
    by_cases hA : A.Nonempty
    · let _ : NeZero A.card := ⟨hA.card_pos.ne'⟩
      have hsub_eq := active_subset_integral_helper hs0 hs1 hlamD hlamE_pos A
        (sel := fun d _ ↦ argMaxFinset A hA d)
        ((measurable_argMaxFinset A hA fun n ↦ measurable_pi_apply n).comp measurable_fst)
        (g := snrRatioTtsBka b0 d0 e0)
        (fun p hp1 ↦ by
          have hact : activeTransmitters b0 p = A := (activeTransmitters_eq_iff p.1 A).mpr hp1
          rw [snrRatioTtsBka_apply]
          simp only [hact ▸ hA, ↓reduceDIte]
          simp only [snrRatio_apply, b0, d0, e0, hact])
        y
      rw [hsub_eq, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (sub_nonneg.mpr hs1) _) (pow_nonneg hs0 _))]
      congr 1
      obtain ⟨heStar_law, heStar_indep⟩ := hasLaw_and_indepFun_eval_of_indepFun
        (fun n ↦ by fun_prop) he0_law (measurable_fst.comp measurable_snd) hE_D
        (measurable_argMaxFinset A hA fun n ↦ measurable_pi_apply n)
      let dStar : CanonicalChannelTuple N → ℝ := fun p ↦ A.sup' hA p.2.1
      let eStar : CanonicalChannelTuple N → ℝ := fun p ↦ e0 (argMaxFinset A hA p.2.1) p
      have hdStar_eq : (fun p : CanonicalChannelTuple N ↦ p.2.1 (argMaxFinset A hA p.2.1)) =
          dStar := by
        ext p; exact apply_argMaxFinset_eq_sup' A hA p.2.1
      have hdStar_meas : Measurable dStar :=
        (measurable_sup'_finset A hA).comp (measurable_fst.comp measurable_snd)
      have hdStar_law : HasLaw dStar (Q.map dStar) Q := ⟨hdStar_meas.aemeasurable, rfl⟩
      let _ : IsProbabilityMeasure (Q.map dStar) := ⟨by
        rw [Measure.map_apply hdStar_meas MeasurableSet.univ]
        exact measure_univ⟩
      have hd_e_indep : IndepFun dStar eStar Q := by
        have hcomp : dStar = (fun d : Fin N → ℝ ↦ A.sup' hA d) ∘
            (fun p : CanonicalChannelTuple N ↦ p.2.1) := rfl
        rw [hcomp]
        exact heStar_indep.symm.comp (measurable_sup'_finset A hA) measurable_id
      have heStar_law' : HasLaw eStar (TauCeti.Probability.hypoexponentialMeasure lamE) Q :=
        heStar_law
      have he_nonneg : ∀ᵐ p ∂Q, 0 ≤ eStar p := by
        have hpos : ∀ᵐ x ∂(Q.map eStar), 0 < x := by
          rw [heStar_law'.map_eq]
          exact TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE
        exact (ae_of_ae_map heStar_law'.aemeasurable hpos).mono fun _ h ↦ h.le
      have hcdf_r := cdf_snrRatio_eq_integral hd_e_indep hdStar_law heStar_law' he_nonneg y
      have hr_meas : AEMeasurable (snrRatio dStar eStar) Q :=
        (measurable_const.add hdStar_meas).aemeasurable.div
          (measurable_const.aemeasurable.add heStar_law'.aemeasurable)
      rw [MeasureTheory.Measure.cdf_map Q (snrRatio dStar eStar) hr_meas y, measureReal_def]
        at hcdf_r
      have hpre_eq : {p : CanonicalChannelTuple N |
          snrRatio (fun q ↦ q.2.1 (argMaxFinset A hA q.2.1))
            (fun q ↦ q.2.2 (argMaxFinset A hA q.2.1)) p ≤ y} =
          snrRatio dStar eStar ⁻¹' Iic y := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, snrRatio_apply, eStar, e0]
        rw [congrFun hdStar_eq p]
      rw [hpre_eq, hcdf_r]
      let fSub : Fin A.card → CanonicalChannelTuple N → ℝ :=
        fun j p ↦ d0 ((Finset.equivFin A).symm j).1 p
      have hfSub_indep : iIndepFun fSub Q :=
        hd0_indep.precomp (Subtype.val_injective.comp (Finset.equivFin A).symm.injective)
      have hfSub_law : ∀ j : Fin A.card, HasLaw (fSub j) (expMeasure lamD) Q :=
        fun j ↦ hd0_law ((Finset.equivFin A).symm j).1
      have hdStar_cdf : ∀ u : ℝ, cdf (Q.map dStar) u = (cdf (expMeasure lamD) u) ^ A.card := by
        intro u
        have hcomp_d : dStar = fun p ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ fSub j p := by
          ext p; exact sup'_finset_eq_univ_sup'_equivFin A hA p.2.1
        rw [hcomp_d, TauCeti.Probability.cdf_max_iid hfSub_indep hfSub_law u, Fintype.card_fin]
      simp_rw [hdStar_cdf]
      exact integral_pow_cdf_exp_hypo hlamD hlamE_pos hlamE_inj A.card hy
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      simp only [Finset.card_empty, tsub_zero, pow_zero, mul_one, Finset.Icc_eq_empty_of_lt
        Nat.zero_lt_one, Finset.sum_empty, Finset.sum_const_zero]
      have hset_eq : {p : CanonicalChannelTuple N |
          (fun n ↦ b0 n p) = (fun n ↦ decide (n ∈ (∅ : Finset (Fin N)))) ∧
            snrRatioTtsBka b0 d0 e0 p ≤ y} =
          Prod.fst ⁻¹' {fun n ↦ decide (n ∈ (∅ : Finset (Fin N)))} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · exact fun h ↦ h.1
        · intro hp1
          refine ⟨hp1, ?_⟩
          have hact : activeTransmitters b0 p = ∅ := (activeTransmitters_eq_iff p.1 ∅).mpr hp1
          rw [snrRatioTtsBka_apply]
          simp only [hact, Finset.not_nonempty_empty, ↓reduceDIte]
          exact hy
      rw [hset_eq, ← Measure.map_apply measurable_fst (measurableSet_singleton _)]
      dsimp only [Q]
      rw [canonicalChannelMeasure_def, Measure.map_fst_prod, measure_univ, one_smul,
        measure_pi_bernoulliBool_eq_singleton hs0 hs1 ∅]
      simp [ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hs1) _)]
  simp_rw [hterm]
  rw [sum_powerset_term (fun n ↦ (1 - s) ^ (N - n) * s ^ n *
    (1 - ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
      (Nat.choose n q : ℝ) * (-1 : ℝ) ^ (q + 1) *
        (hypoDistinctPDFWeight lamE k * Real.exp (-((q : ℝ) * lamD * (y - 1))) /
          ((q : ℝ) * y * lamD + lamE k))))]
  simp only [tsub_zero, pow_zero, mul_one, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.sum_empty, Finset.sum_const_zero]
  have hsum_s : (1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
      (Nat.choose N n : ℝ) * ((1 - s) ^ (N - n) * s ^ n) = 1 := by
    have h0 := sum_Icc_choose_one_sub_pow s 0 N
    have hzero : ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) * (0 : ℝ) ^ q = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun q hq ↦ ?_
      have hq0 : q ≠ 0 := by
        have h1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        omega
      simp [zero_pow hq0]
    rw [hzero, sub_zero] at h0
    refine Eq.trans ?_ h0
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [one_pow, mul_one]
    ring
  have hsplit : (1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
      (Nat.choose N n : ℝ) * ((1 - s) ^ (N - n) * s ^ n *
        (1 - ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
          (Nat.choose n q : ℝ) * (-1 : ℝ) ^ (q + 1) *
            (hypoDistinctPDFWeight lamE k * Real.exp (-((q : ℝ) * lamD * (y - 1))) /
              ((q : ℝ) * y * lamD + lamE k)))) =
      ((1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * ((1 - s) ^ (N - n) * s ^ n)) -
      ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) *
          (hypoDistinctPDFWeight lamE k * Real.exp (-((q : ℝ) * lamD * (y - 1))) /
            ((q : ℝ) * y * lamD + lamE k)) := by
    have hcongr : ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * ((1 - s) ^ (N - n) * s ^ n *
          (1 - ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
            (Nat.choose n q : ℝ) * (-1 : ℝ) ^ (q + 1) *
              (hypoDistinctPDFWeight lamE k * Real.exp (-((q : ℝ) * lamD * (y - 1))) /
                ((q : ℝ) * y * lamD + lamE k)))) =
        ∑ n ∈ Finset.Icc 1 N,
          ((Nat.choose N n : ℝ) * ((1 - s) ^ (N - n) * s ^ n) -
            ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
              (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
                (-1 : ℝ) ^ (q + 1) *
                (hypoDistinctPDFWeight lamE k * Real.exp (-((q : ℝ) * lamD * (y - 1))) /
                  ((q : ℝ) * y * lamD + lamE k))) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_sub, mul_one, mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hcongr, Finset.sum_sub_distrib, add_sub_assoc]
  rw [hsplit, hsum_s]

/-! ### Positivity, Measurability, SOP, and NZSR for `TTS-BKA` -/

/-- Almost-sure positivity of `snrRatioTtsBka B SD SE`. -/
lemma ae_pos_snrRatioTtsBka {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {lamD : ℝ} {lamE : Fin K → ℝ}
    (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P) :
    ∀ᵐ ω ∂P, 0 < snrRatioTtsBka B SD SE ω := by
  have hD_pos : ∀ᵐ ω ∂P, ∀ n : Fin N, 0 < SD n ω :=
    ae_all_iff.mpr fun n ↦
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hSD_law n)
  have hE_pos : ∀ᵐ ω ∂P, ∀ n : Fin N, 0 < SE n ω :=
    ae_all_iff.mpr fun n ↦ by
      have hpos : ∀ᵐ x ∂(P.map (SE n)), 0 < x := by
        rw [(hSE_law n).map_eq]
        exact TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE
      exact ae_of_ae_map (hSE_law n).aemeasurable hpos
  filter_upwards [hD_pos, hE_pos] with ω hD hE
  simp only [snrRatioTtsBka_apply, snrRatio_apply]
  split_ifs with hS
  · exact div_pos
      (by linarith [hD (argMaxFinset (activeTransmitters B ω) hS fun n ↦ SD n ω)])
      (by linarith [hE (argMaxFinset (activeTransmitters B ω) hS fun n ↦ SD n ω)])
  · exact zero_lt_one

/-- AEMeasurability of `snrRatioTtsBka B SD SE`. -/
lemma aemeasurable_snrRatioTtsBka {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    (hB : ∀ n, AEMeasurable (B n) P) (hSD : ∀ n, AEMeasurable (SD n) P)
    (hSE : ∀ n, AEMeasurable (SE n) P) :
    AEMeasurable (snrRatioTtsBka B SD SE) P :=
  (measurable_snrRatioTtsBka_canonical N).comp_aemeasurable
    ((aemeasurable_pi_iff.mpr hB).prodMk
      ((aemeasurable_pi_iff.mpr hSD).prodMk (aemeasurable_pi_iff.mpr hSE)))

/-- Secrecy outage probability $\mathcal{P}_{\mathrm{out}}(R_{th})$ for `TTS-BKA`
for any threshold rate $R_{th} \ge 0$ ($\rho = 2^{R_{th}}$). -/
theorem sop_ttsBka_eq {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P)
    {Rth : ℝ} (hRth : 0 ≤ Rth) :
    sop P (snrRatioTtsBka B SD SE) Rth =
      1 - ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) *
          (hypoDistinctPDFWeight lamE k * Real.exp (-((q : ℝ) * lamD * ((2 : ℝ) ^ Rth - 1))) /
            ((q : ℝ) * (2 : ℝ) ^ Rth * lamD + lamE k)) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ Rth := Real.one_le_rpow (by norm_num) hRth
  rw [sop_eq_cdf_exp2 (aemeasurable_snrRatioTtsBka (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable))
    (ae_pos_snrRatioTtsBka hSD_law hSE_law) hRth]
  exact cdf_snrRatioTtsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
    hSE_indep hSE_law hB_SDSE hSD_BSE h1

/-- Non-zero secrecy rate $\mathcal{P}_{\mathrm{NZ}}$ for `TTS-BKA`. -/
theorem nzsr_ttsBka_eq {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P) :
    nzsr P (snrRatioTtsBka B SD SE) =
      ∑ n ∈ Finset.Icc 1 N, ∑ k : Fin K, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) * (hypoDistinctPDFWeight lamE k / ((q : ℝ) * lamD + lamE k)) := by
  rw [nzsr_eq_one_sub_sop_zero (aemeasurable_snrRatioTtsBka (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable))
    (ae_pos_snrRatioTtsBka hSD_law hSE_law),
    sop_ttsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law
      hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE le_rfl]
  simp

/-! ### Case-1 Counterexample to Literal Eq. (27) (`BACKHAUL_BW.tex:546`) -/

/-- Counterexample showing that the literal printed expression in Eq. (27)
(`\label{gamma_r_tts_with}`, `BACKHAUL_BW.tex:546`), which writes $e^{-\lambda_{\mathrm{D}}(y-1)}$
instead of $e^{-q \lambda_{\mathrm{D}}(y-1)}$, fails to equal the true CDF
$F_{\Gamma_{\mathrm{R}}^{(n^*)}}(y)$ on `CanonicalBackhaulOmega 2 1` with $s = 1$,
$\lambda_{\mathrm{D}} = 1$, $\lambda_{\mathrm{E}} = (1)$, and $y = 2$. -/
theorem counterexample_gamma_r_tts_with_literal :
    cdf ((canonicalBackhaulMeasure 2 1 1 1 ![(1 : ℝ)]).map
      (snrRatioTtsBka (canonicalBackhaulB 2 1) (canonicalBackhaulSD 2 1)
        (canonicalBackhaulSE 2 1))) 2 ≠
      1 - ∑ n ∈ Finset.Icc 1 2, ∑ k : Fin 1, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose 2 n : ℝ) * (Nat.choose n q : ℝ) * (1 - (1 : ℝ)) ^ (2 - n) * (1 : ℝ) ^ n *
          (-1 : ℝ) ^ (q + 1) *
          (hypoDistinctPDFWeight ![(1 : ℝ)] k * Real.exp (-((1 : ℝ) * ((2 : ℝ) - 1))) /
            ((q : ℝ) * (2 : ℝ) * (1 : ℝ) + ![(1 : ℝ)] k)) := by
  have hs0 : (0 : ℝ) ≤ 1 := zero_le_one
  have hs1 : (1 : ℝ) ≤ 1 := le_rfl
  have hlamD : (0 : ℝ) < 1 := zero_lt_one
  have hlamE_pos : ∀ k : Fin 1, 0 < ![(1 : ℝ)] k := Fin.forall_fin_one.mpr zero_lt_one
  have hlamE_inj : Function.Injective ![(1 : ℝ)] := Function.injective_of_subsingleton _
  let _ : IsProbabilityMeasure (canonicalBackhaulMeasure 2 1 1 1 ![(1 : ℝ)]) :=
    isProbabilityMeasure_canonicalBackhaulMeasure 2 1 hs0 hs1 hlamD hlamE_pos
  have hsum_meas : Measurable (fun (g : Fin 2 → Fin 1 → ℝ) (n : Fin 2) ↦ ∑ k : Fin 1, g n k) :=
    Measurable.of_eval fun n ↦
      Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_pi_apply k).comp (measurable_pi_apply n)
  have hB_SDSE : IndepFun (fun ω n ↦ canonicalBackhaulB 2 1 n ω)
      (fun ω ↦ (fun n ↦ canonicalBackhaulSD 2 1 n ω, fun n ↦ canonicalBackhaulSE 2 1 n ω))
      (canonicalBackhaulMeasure 2 1 1 1 ![(1 : ℝ)]) :=
    (indepFun_canonicalBackhaul_B_SD_SE 2 1 hs0 hs1 hlamD hlamE_pos).comp
      measurable_id (measurable_id.prodMap hsum_meas)
  have hSD_BSE : IndepFun (fun ω n ↦ canonicalBackhaulSD 2 1 n ω)
      (fun ω ↦ (fun n ↦ canonicalBackhaulB 2 1 n ω, fun n ↦ canonicalBackhaulSE 2 1 n ω))
      (canonicalBackhaulMeasure 2 1 1 1 ![(1 : ℝ)]) :=
    (indepFun_canonicalBackhaul_SD_B_SE 2 1 hs0 hs1 hlamD hlamE_pos).comp
      measurable_id (measurable_id.prodMap hsum_meas)
  rw [cdf_snrRatioTtsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj
    (iIndepFun_canonicalBackhaulB 2 1 hs0 hs1 hlamD hlamE_pos)
    (hasLaw_canonicalBackhaulB 2 1 hs0 hs1 hlamD hlamE_pos)
    (iIndepFun_canonicalBackhaulSD 2 1 hs0 hs1 hlamD hlamE_pos)
    (hasLaw_canonicalBackhaulSD 2 1 hs0 hs1 hlamD hlamE_pos)
    (iIndepFun_canonicalBackhaulSE 2 1 hs0 hs1 hlamD hlamE_pos)
    (hasLaw_canonicalBackhaulSE 2 1 hs0 hs1 hlamD hlamE_pos)
    hB_SDSE hSD_BSE (by norm_num : (1 : ℝ) ≤ 2)]
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hpdf : hypoDistinctPDFWeight ![(1 : ℝ)] 0 = 1 := by simp
  simp only [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Fin.sum_univ_one, hIcc1,
    Finset.sum_singleton, hpdf, Matrix.cons_val_zero, Nat.reduceSub, sub_self, pow_one, pow_zero,
    one_pow, mul_zero, zero_mul, zero_add, Nat.choose_self, Nat.choose_one_right,
    Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul]
  norm_num

end Papers.arxiv_2212_13931
