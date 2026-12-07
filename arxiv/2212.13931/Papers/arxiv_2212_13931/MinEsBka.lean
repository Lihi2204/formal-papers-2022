module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v3),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_13931.MinEsBku

/-!
# Minimal Eavesdropping Selection in the BKA Case (`MIN-ES-BKA`)

This module formalizes Section III-B (`\label{sub_sec_min_es_bka}`, Lemma 2 and Eqs. (15)–(20))
of `arXiv:2212.13931v3`: the CDF of $\hat{\Gamma}_{\mathrm{SE}}^{(n^*)}$, the CDF of the
end-to-end SNR ratio $\Gamma_{\mathrm{R}}^{(n^*)}$, the secrecy outage probability (SOP), and
the non-zero secrecy rate (NZSR) for `MIN-ES-BKA`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_13931

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators

/-- **Lemma 2** (`\label{lemma2}`, Eqs. (17)–(19)): CDF of the effective minimum colluding
eavesdropper SNR $\hat{\Gamma}_{\mathrm{SE}}^{(n^*)}$ in `MIN-ES-BKA` for $x \ge 0$,
$$F_{\hat{\Gamma}_{\mathrm{SE}}^{(n^*)}}(x) = (1 - s)^N +
\sum_{n=1}^N \binom{N}{n} (1 - s)^{N-n} s^n
\left(1 - \sum_{\mathbf{i} \in \mathcal{M}^{(n)}} \binom{n}{i_1,\dots,i_K}
\left(\prod_{k=1}^K w_k^{i_k}\right) e^{-\tilde{\lambda}_{\mathrm{E}}(\mathbf{i}) x}\right).$$ -/
theorem cdf_minEavesSnrBka_eq {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SE : Fin N → Ω → ℝ}
    {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SE : IndepFun (fun ω n ↦ B n ω) (fun ω n ↦ SE n ω) P)
    {x : ℝ} (hx : 0 ≤ x) :
    cdf (P.map (minEavesSnrBka B SE)) x =
      (1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (1 - ∑ i ∈ multiIndexSet K n,
            hypoMinWeight lamE i * Real.exp (-(tildeLamE lamE i * x))) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  let μB : Measure (Fin N → Bool) := Measure.pi fun _ ↦ bernoulliBool s
  let μE : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ TauCeti.Probability.hypoexponentialMeasure lamE
  let _ : IsProbabilityMeasure μB := inferInstance
  let _ : IsProbabilityMeasure μE := inferInstance
  let Q2 := μB.prod μE
  let _ : IsProbabilityMeasure Q2 := inferInstance
  let b0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) → Bool := fun n q ↦ q.1 n
  let e0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) → ℝ := fun n q ↦ q.2 n
  have hsub_meas : ∀ A : Finset (Fin N),
      Measurable (fun q : (Fin N → Bool) × (Fin N → ℝ) ↦
        if hA : A.Nonempty then A.inf' hA fun n ↦ e0 n q else 0) := by
    intro A
    by_cases hA : A.Nonempty
    · have hfn : (fun q : (Fin N → Bool) × (Fin N → ℝ) ↦
          if hA' : A.Nonempty then A.inf' hA' fun n ↦ e0 n q else 0) =
          fun q ↦ A.inf' hA fun n ↦ e0 n q := by
        ext q; simp [hA]
      rw [hfn]
      let _ : NeZero A.card := ⟨hA.card_pos.ne'⟩
      have hfun : (fun q : (Fin N → Bool) × (Fin N → ℝ) ↦ A.inf' hA fun n ↦ e0 n q) =
          minEavesSnrBku (fun j : Fin A.card ↦ fun q ↦ e0 ((Finset.equivFin A).symm j).1 q) := by
        ext q; exact inf'_finset_eq_univ_inf'_equivFin A hA (fun n ↦ e0 n q)
      rw [hfun]
      let eSub : ((Fin N → Bool) × (Fin N → ℝ)) → (Fin A.card → ℝ) :=
        fun q j ↦ q.2 ((Finset.equivFin A).symm j).1
      have heSub : Measurable eSub := by fun_prop
      have hmin_meas : Measurable (fun v : Fin A.card → ℝ ↦
          Finset.univ.inf' Finset.univ_nonempty v) := by
        have hfun2 : (fun v : Fin A.card → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty v) =
            fun v ↦ v (argMinFin v) := by
          ext v; exact (apply_argMinFin_eq_inf' v).symm
        rw [hfun2]
        intro u hu
        have hpre : (fun v : Fin A.card → ℝ ↦ v (argMinFin v)) ⁻¹' u =
            ⋃ j : Fin A.card, ((fun v : Fin A.card → ℝ ↦ v j) ⁻¹' u) ∩
              ((argMinFin (N := A.card)) ⁻¹' {j}) := by
          ext v; simp [eq_comm]
        rw [hpre]
        exact MeasurableSet.iUnion fun j ↦
          (measurable_pi_apply j hu).inter
            ((measurable_argMinFin (N := A.card) fun m ↦ measurable_pi_apply m)
              (measurableSet_singleton j))
      exact hmin_meas.comp heSub
    · have hfn : (fun q : (Fin N → Bool) × (Fin N → ℝ) ↦
          if hA' : A.Nonempty then A.inf' hA' fun n ↦ e0 n q else 0) = fun _ ↦ 0 := by
        ext q; simp [hA]
      rw [hfn]
      exact measurable_const
  have hg_sum : minEavesSnrBka b0 e0 = fun q ↦
      ∑ A : Finset (Fin N),
        if q.1 = (fun n ↦ decide (n ∈ A)) then
          (if hA : A.Nonempty then A.inf' hA fun n ↦ e0 n q else 0)
        else 0 := by
    ext q
    have huniq := (activeTransmitters_eq_iff q.1 (activeTransmitters b0 q)).mp rfl
    rw [Finset.sum_eq_single (activeTransmitters b0 q)]
    · simp only [huniq, ↓reduceIte]; rfl
    · intro A _ hne
      have hneq : q.1 ≠ fun n ↦ decide (n ∈ A) :=
        fun heq ↦ hne ((activeTransmitters_eq_iff q.1 A).mpr heq).symm
      simp [hneq]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hg_meas : Measurable (minEavesSnrBka b0 e0) := by
    rw [hg_sum]
    exact Finset.measurable_sum Finset.univ fun A _ ↦
      Measurable.ite (measurable_fst (measurableSet_singleton _)) (hsub_meas A) measurable_const
  have hΦ_aemeas : AEMeasurable (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P :=
    (aemeasurable_pi_iff.mpr fun n ↦ (hB_law n).aemeasurable).prodMk
      (aemeasurable_pi_iff.mpr fun n ↦ (hSE_law n).aemeasurable)
  have hmap_eq : P.map (minEavesSnrBka B SE) = Q2.map (minEavesSnrBka b0 e0) := by
    have hcomp : minEavesSnrBka B SE =
        (minEavesSnrBka b0 e0) ∘ (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) := rfl
    have hmap2 : P.map (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) = Q2 := by
      rw [hB_SE.map_prod_eq_prod_map_map
        (aemeasurable_pi_iff.mpr fun n ↦ (hB_law n).aemeasurable)
        (aemeasurable_pi_iff.mpr fun n ↦ (hSE_law n).aemeasurable)]
      congr 1
      · rw [hB_indep.map_fun_eq_pi_map (fun n ↦ (hB_law n).aemeasurable)]
        congr 1; funext n; exact (hB_law n).map_eq
      · rw [hSE_indep.map_fun_eq_pi_map (fun n ↦ (hSE_law n).aemeasurable)]
        congr 1; funext n; exact (hSE_law n).map_eq
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hΦ_aemeas, hmap2]
  rw [hmap_eq, MeasureTheory.Measure.cdf_map Q2 (minEavesSnrBka b0 e0) hg_meas.aemeasurable x]
  change Q2.real {ω | minEavesSnrBka b0 e0 ω ≤ x} = _
  rw [measureReal_bka_partition b0 (fun n ↦ (measurable_pi_apply n).comp measurable_fst) hg_meas x]
  have he0_indep : iIndepFun e0 Q2 := by
    have hcomp : (fun (q : (Fin N → Bool) × (Fin N → ℝ)) n ↦ e0 n q) =
        id ∘ Prod.snd := rfl
    rw [iIndepFun_iff_map_fun_eq_pi_map (by fun_prop), hcomp,
      ← Measure.map_map measurable_id measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_id]
    dsimp only [μE]
    congr 1; funext n
    have hcomp_n : e0 n = (fun g : Fin N → ℝ ↦ g n) ∘ Prod.snd := rfl
    rw [hcomp_n, ← Measure.map_map (measurable_pi_apply n) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul,
      (measurePreserving_eval (fun _ : Fin N ↦
        TauCeti.Probability.hypoexponentialMeasure lamE) n).map_eq]
  have he0_law : ∀ n : Fin N, HasLaw (e0 n) (TauCeti.Probability.hypoexponentialMeasure lamE) Q2 :=
    fun n ↦ by
      refine ⟨by fun_prop, ?_⟩
      have hcomp_n : e0 n = (fun g : Fin N → ℝ ↦ g n) ∘ Prod.snd := rfl
      rw [hcomp_n, ← Measure.map_map (measurable_pi_apply n) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul,
        (measurePreserving_eval (fun _ : Fin N ↦
          TauCeti.Probability.hypoexponentialMeasure lamE) n).map_eq]
  have hterm : ∀ A : Finset (Fin N),
      (Q2 {q : (Fin N → Bool) × (Fin N → ℝ) |
        (fun n ↦ b0 n q) = (fun n ↦ decide (n ∈ A)) ∧ minEavesSnrBka b0 e0 q ≤ x}).toReal =
        (1 - s) ^ (N - A.card) * s ^ A.card *
          (if A.card = 0 then 1 else
            1 - ∑ i ∈ multiIndexSet K A.card,
              hypoMinWeight lamE i * Real.exp (-(tildeLamE lamE i * x))) := by
    intro A
    by_cases hA : A.Nonempty
    · have hcard_ne : A.card ≠ 0 := hA.card_pos.ne'
      simp only [hcard_ne, ↓reduceIte]
      let _ : NeZero A.card := ⟨hcard_ne⟩
      have hset_eq : {q : (Fin N → Bool) × (Fin N → ℝ) |
          (fun n ↦ b0 n q) = (fun n ↦ decide (n ∈ A)) ∧ minEavesSnrBka b0 e0 q ≤ x} =
          (Prod.fst ⁻¹' {fun n ↦ decide (n ∈ A)}) ∩
            (Prod.snd ⁻¹' {e : Fin N → ℝ | A.inf' hA e ≤ x}) := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hq1, hmin⟩
          have hact : activeTransmitters b0 q = A := (activeTransmitters_eq_iff q.1 A).mpr hq1
          simp only [minEavesSnrBka_apply, hact, hA, ↓reduceDIte] at hmin
          exact ⟨hq1, hmin⟩
        · rintro ⟨hq1, hinf⟩
          have hact : activeTransmitters b0 q = A := (activeTransmitters_eq_iff q.1 A).mpr hq1
          refine ⟨hq1, ?_⟩
          simp only [minEavesSnrBka_apply, hact, hA, ↓reduceDIte]
          exact hinf
      have hindep2 : IndepFun (Prod.fst : (Fin N → Bool) × (Fin N → ℝ) → Fin N → Bool)
          Prod.snd Q2 := by
        dsimp only [Q2]
        exact indepFun_prod measurable_id measurable_id
      have hmin_meas2 : MeasurableSet {e : Fin N → ℝ | A.inf' hA e ≤ x} := by
        have hfun : (fun e : Fin N → ℝ ↦ A.inf' hA e) =
            (fun q : (Fin N → Bool) × (Fin N → ℝ) ↦ A.inf' hA fun n ↦ e0 n q) ∘
              (fun e : Fin N → ℝ ↦ (fun _ ↦ false, e)) := rfl
        have hm : Measurable (fun e : Fin N → ℝ ↦ A.inf' hA e) := by
          rw [hfun]
          have h1 := hsub_meas A
          simp only [hA, ↓reduceDIte] at h1
          exact h1.comp (measurable_const.prodMk measurable_id)
        exact hm measurableSet_Iic
      rw [hset_eq, hindep2.measure_inter_preimage_eq_mul _ _
        (measurableSet_singleton _) hmin_meas2, ENNReal.toReal_mul]
      congr 1
      · rw [← Measure.map_apply measurable_fst (measurableSet_singleton _),
          Measure.map_fst_prod, measure_univ, one_smul,
          measure_pi_bernoulliBool_eq_singleton hs0 hs1 A,
          ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (sub_nonneg.mpr hs1) _) (pow_nonneg hs0 _))]
      · let fSub : Fin A.card → ((Fin N → Bool) × (Fin N → ℝ)) → ℝ :=
          fun j q ↦ e0 ((Finset.equivFin A).symm j).1 q
        have hfSub_indep : iIndepFun fSub Q2 :=
          he0_indep.precomp (Subtype.val_injective.comp (Finset.equivFin A).symm.injective)
        have hfSub_law : ∀ j : Fin A.card,
            HasLaw (fSub j) (TauCeti.Probability.hypoexponentialMeasure lamE) Q2 :=
          fun j ↦ he0_law ((Finset.equivFin A).symm j).1
        have hcdf_sub := cdf_minEavesSnrBku_eq hlamE_pos hlamE_inj hfSub_indep hfSub_law hx
        have hfSub_meas : Measurable (minEavesSnrBku fSub) := by
          have hfun : minEavesSnrBku fSub =
              (fun q : (Fin N → Bool) × (Fin N → ℝ) ↦ A.inf' hA fun n ↦ e0 n q) := by
            ext q; exact (inf'_finset_eq_univ_inf'_equivFin A hA (fun n ↦ e0 n q)).symm
          rw [hfun]
          have h1 := hsub_meas A
          simp only [hA, ↓reduceDIte] at h1
          exact h1
        rw [MeasureTheory.Measure.cdf_map Q2 (minEavesSnrBku fSub) hfSub_meas.aemeasurable x]
          at hcdf_sub
        have hpre_sub : minEavesSnrBku fSub ⁻¹' Iic x =
            Prod.snd ⁻¹' {e : Fin N → ℝ | A.inf' hA e ≤ x} := by
          ext q
          simp only [Set.mem_preimage, Set.mem_Iic, minEavesSnrBku_apply, Set.mem_ofPred_eq]
          rw [inf'_finset_eq_univ_inf'_equivFin A hA (fun n ↦ e0 n q)]
        rw [hpre_sub] at hcdf_sub
        exact hcdf_sub
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      simp only [Finset.card_empty, tsub_zero, pow_zero, mul_one, ↓reduceIte]
      have hset_eq : {q : (Fin N → Bool) × (Fin N → ℝ) |
          (fun n ↦ b0 n q) = (fun n ↦ decide (n ∈ (∅ : Finset (Fin N)))) ∧
            minEavesSnrBka b0 e0 q ≤ x} =
          Prod.fst ⁻¹' {fun n ↦ decide (n ∈ (∅ : Finset (Fin N)))} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, b0,
          and_iff_left_iff_imp]
        intro hq1
        have hact : activeTransmitters (fun n q ↦ q.1 n) q = ∅ :=
          (activeTransmitters_eq_iff q.1 ∅).mpr hq1
        simp only [minEavesSnrBka_apply, hact, Finset.not_nonempty_empty, ↓reduceDIte]
        exact hx
      rw [hset_eq, ← Measure.map_apply measurable_fst (measurableSet_singleton _),
        Measure.map_fst_prod, measure_univ, one_smul,
        measure_pi_bernoulliBool_eq_singleton hs0 hs1 ∅]
      simp [ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hs1) _)]
  simp_rw [hterm]
  rw [sum_powerset_term (fun n ↦ (1 - s) ^ (N - n) * s ^ n *
    (if n = 0 then 1 else
      1 - ∑ i ∈ multiIndexSet K n,
        hypoMinWeight lamE i * Real.exp (-(tildeLamE lamE i * x))))]
  simp only [tsub_zero, pow_zero, mul_one, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte]
  ring

/-- **Eq. (16)** (`\label{gamma_r_min_with}`): CDF of the end-to-end SNR ratio
$\Gamma_{\mathrm{R}}^{(n^*)}$ for `MIN-ES-BKA` at any $y \ge 1$,
$$F_{\Gamma_{\mathrm{R}}^{(n^*)}}(y) = 1 - \sum_{n=1}^N \sum_{\mathbf{i} \in \mathcal{M}^{(n)}}
\binom{N}{n} \binom{n}{i_1,\dots,i_K} (1 - s)^{N-n} s^n
\left(\prod_{k=1}^K w_k^{i_k}\right)
\frac{\tilde{\lambda}_{\mathrm{E}}(\mathbf{i}) e^{-\lambda_{\mathrm{D}}(y - 1)}}
{y \lambda_{\mathrm{D}} + \tilde{\lambda}_{\mathrm{E}}(\mathbf{i})}.$$ -/
theorem cdf_snrRatioMinEsBka_eq {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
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
    cdf (P.map (snrRatioMinEsBka B SD SE)) y =
      1 - ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * hypoMinWeight lamE i * (1 - s) ^ (N - n) * s ^ n *
          (tildeLamE lamE i * Real.exp (-(lamD * (y - 1))) /
            (y * lamD + tildeLamE lamE i)) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  let Q := canonicalChannelMeasure N s lamD lamE
  let _ : IsProbabilityMeasure Q :=
    isProbabilityMeasure_canonicalChannelMeasure N K hs0 hs1 hlamD hlamE_pos
  let b0 : Fin N → CanonicalChannelTuple N → Bool := fun n p ↦ p.1 n
  let d0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.1 n
  let e0 : Fin N → CanonicalChannelTuple N → ℝ := fun n p ↦ p.2.2 n
  have hsub_meas : ∀ A : Finset (Fin N),
      Measurable (fun p : CanonicalChannelTuple N ↦
        if hA : A.Nonempty then
          let nStar := argMinFinset A hA fun n ↦ e0 n p
          snrRatio (d0 nStar) (e0 nStar) p
        else 1) := by
    intro A
    by_cases hA : A.Nonempty
    · have hfn : (fun p : CanonicalChannelTuple N ↦
          if hA' : A.Nonempty then
            let nStar := argMinFinset A hA' fun n ↦ e0 n p
            snrRatio (d0 nStar) (e0 nStar) p
          else 1) =
          fun p ↦
            let nStar := argMinFinset A hA fun n ↦ e0 n p
            snrRatio (d0 nStar) (e0 nStar) p := by
        ext p; simp [hA]
      rw [hfn]
      let sel : CanonicalChannelTuple N → Fin N := fun p ↦ argMinFinset A hA fun n ↦ e0 n p
      have hn_meas : Measurable sel :=
        (measurable_argMinFinset A hA fun n ↦ measurable_pi_apply n).comp
          (measurable_snd.comp measurable_snd)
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
    · have hfn : (fun p : CanonicalChannelTuple N ↦
          if hA' : A.Nonempty then
            let nStar := argMinFinset A hA' fun n ↦ e0 n p
            snrRatio (d0 nStar) (e0 nStar) p
          else 1) = fun _ ↦ 1 := by
        ext p; simp [hA]
      rw [hfn]
      exact measurable_const
  have hg_sum : snrRatioMinEsBka b0 d0 e0 = fun p ↦
      ∑ A : Finset (Fin N),
        if p.1 = (fun n ↦ decide (n ∈ A)) then
          (if hA : A.Nonempty then
            let nStar := argMinFinset A hA fun n ↦ e0 n p
            snrRatio (d0 nStar) (e0 nStar) p
          else 1)
        else 0 := by
    ext p
    have huniq := (activeTransmitters_eq_iff p.1 (activeTransmitters b0 p)).mp rfl
    rw [Finset.sum_eq_single (activeTransmitters b0 p)]
    · simp only [huniq, ↓reduceIte]; rfl
    · intro A _ hne
      have hneq : p.1 ≠ fun n ↦ decide (n ∈ A) :=
        fun heq ↦ hne ((activeTransmitters_eq_iff p.1 A).mpr heq).symm
      simp [hneq]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hg_meas : Measurable (snrRatioMinEsBka b0 d0 e0) := by
    rw [hg_sum]
    exact Finset.measurable_sum Finset.univ fun A _ ↦
      Measurable.ite (measurable_fst (measurableSet_singleton _)) (hsub_meas A) measurable_const
  have hΦ_aemeas : AEMeasurable (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω)) P :=
    (aemeasurable_pi_iff.mpr fun n ↦ (hB_law n).aemeasurable).prodMk
      ((aemeasurable_pi_iff.mpr fun n ↦ (hSD_law n).aemeasurable).prodMk
        (aemeasurable_pi_iff.mpr fun n ↦ (hSE_law n).aemeasurable))
  have hmap_eq : P.map (snrRatioMinEsBka B SD SE) = Q.map (snrRatioMinEsBka b0 d0 e0) := by
    have hcomp : snrRatioMinEsBka B SD SE =
        (snrRatioMinEsBka b0 d0 e0) ∘
          (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hΦ_aemeas,
      map_triples_eq_canonicalChannelMeasure hs0 hs1 hlamD hlamE_pos
        hB_indep hB_law hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE]
  rw [hmap_eq, MeasureTheory.Measure.cdf_map Q (snrRatioMinEsBka b0 d0 e0) hg_meas.aemeasurable y]
  change Q.real {p | snrRatioMinEsBka b0 d0 e0 p ≤ y} = _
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
  have he0_indep : iIndepFun e0 Q := by
    have hcomp : (fun (p : CanonicalChannelTuple N) n ↦ e0 n p) =
        id ∘ (Prod.snd ∘ Prod.snd) := rfl
    dsimp only [Q]
    rw [iIndepFun_iff_map_fun_eq_pi_map (by fun_prop), hcomp, canonicalChannelMeasure_def,
      ← Measure.map_map measurable_id (measurable_snd.comp measurable_snd),
      ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_id]
    congr 1; funext n
    have hcomp_n : e0 n = (fun g : Fin N → ℝ ↦ g n) ∘ (Prod.snd ∘ Prod.snd) := rfl
    rw [hcomp_n, ← Measure.map_map (measurable_pi_apply n) (measurable_snd.comp measurable_snd),
      ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul,
      (measurePreserving_eval (fun _ : Fin N ↦
        TauCeti.Probability.hypoexponentialMeasure lamE) n).map_eq]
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
  have hD_E : IndepFun (fun (p : CanonicalChannelTuple N) n ↦ d0 n p)
      (fun p : CanonicalChannelTuple N ↦ p.2.2) Q :=
    (indepFun_prod_mid _ _ _).comp measurable_id measurable_snd
  have hterm : ∀ A : Finset (Fin N),
      (Q {p : CanonicalChannelTuple N |
        (fun n ↦ b0 n p) = (fun n ↦ decide (n ∈ A)) ∧ snrRatioMinEsBka b0 d0 e0 p ≤ y}).toReal =
        (1 - s) ^ (N - A.card) * s ^ A.card *
          (if A.card = 0 then 1 else
            1 - ∑ i ∈ multiIndexSet K A.card, hypoMinWeight lamE i *
              (tildeLamE lamE i * Real.exp (-(lamD * (y - 1))) /
                (y * lamD + tildeLamE lamE i))) := by
    intro A
    by_cases hA : A.Nonempty
    · have hcard_ne : A.card ≠ 0 := hA.card_pos.ne'
      simp only [hcard_ne, ↓reduceIte]
      let _ : NeZero A.card := ⟨hcard_ne⟩
      have hsub_eq := active_subset_integral_helper hs0 hs1 hlamD hlamE_pos A
        (sel := fun _ e ↦ argMinFinset A hA e)
        ((measurable_argMinFinset A hA fun n ↦ measurable_pi_apply n).comp measurable_snd)
        (g := snrRatioMinEsBka b0 d0 e0)
        (fun p hp1 ↦ by
          have hact : activeTransmitters b0 p = A := (activeTransmitters_eq_iff p.1 A).mpr hp1
          simp only [snrRatioMinEsBka_apply, hact, hA, ↓reduceDIte, snrRatio_apply]
          rfl)
        y
      rw [hsub_eq, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (sub_nonneg.mpr hs1) _) (pow_nonneg hs0 _))]
      congr 1
      obtain ⟨hdStar_law, hdStar_indep⟩ := hasLaw_and_indepFun_eval_of_indepFun
        (fun n ↦ by fun_prop) hd0_law measurable_snd.snd hD_E
        (measurable_argMinFinset A hA fun n ↦ measurable_pi_apply n)
      let dStar : CanonicalChannelTuple N → ℝ := fun p ↦ d0 (argMinFinset A hA p.2.2) p
      let eStar : CanonicalChannelTuple N → ℝ := fun p ↦ A.inf' hA p.2.2
      have heStar_eq : (fun p : CanonicalChannelTuple N ↦ p.2.2 (argMinFinset A hA p.2.2)) =
          eStar := by
        ext p; exact apply_argMinFinset_eq_inf' A hA p.2.2
      let fSub : Fin A.card → CanonicalChannelTuple N → ℝ :=
        fun j p ↦ e0 ((Finset.equivFin A).symm j).1 p
      have hfSub_indep : iIndepFun fSub Q :=
        he0_indep.precomp (Subtype.val_injective.comp (Finset.equivFin A).symm.injective)
      have hfSub_law : ∀ j : Fin A.card,
          HasLaw (fSub j) (TauCeti.Probability.hypoexponentialMeasure lamE) Q :=
        fun j ↦ he0_law ((Finset.equivFin A).symm j).1
      have heStar_comp : eStar = minEavesSnrBku fSub := by
        ext p; exact inf'_finset_eq_univ_inf'_equivFin A hA p.2.2
      have heStar_meas : Measurable eStar := by
        rw [heStar_comp]
        have h1 := hsub_meas A
        simp only [hA, ↓reduceDIte] at h1
        intro u hu
        have hpre : minEavesSnrBku fSub ⁻¹' u =
            ⋃ n : Fin N, (e0 n ⁻¹' u) ∩
              ((fun p : CanonicalChannelTuple N ↦ argMinFinset A hA p.2.2) ⁻¹' {n}) := by
          ext p
          simp only [Set.mem_preimage, ← heStar_comp, eStar, Set.mem_iUnion, Set.mem_inter_iff,
            Set.mem_singleton_iff]
          constructor
          · intro hp; refine ⟨argMinFinset A hA p.2.2, ?_, rfl⟩
            change p.2.2 (argMinFinset A hA p.2.2) ∈ u
            rwa [apply_argMinFinset_eq_inf' A hA p.2.2]
          · rintro ⟨n, hn, harg⟩
            have hinf := apply_argMinFinset_eq_inf' A hA p.2.2
            rw [harg] at hinf
            rw [← hinf]
            exact hn
        rw [hpre]
        exact MeasurableSet.iUnion fun n ↦
          (((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)) hu).inter
            (((measurable_argMinFinset A hA fun m ↦ measurable_pi_apply m).comp
              (measurable_snd.comp measurable_snd)) (measurableSet_singleton n))
      have heStar_law : HasLaw eStar (Q.map eStar) Q := ⟨heStar_meas.aemeasurable, rfl⟩
      have hd_e_indep : IndepFun dStar eStar Q := by
        have hcomp : eStar = (fun e : Fin N → ℝ ↦ A.inf' hA e) ∘
            (fun p : CanonicalChannelTuple N ↦ p.2.2) := rfl
        have hinf_meas : Measurable (fun e : Fin N → ℝ ↦ A.inf' hA e) := by
          have hcomp2 : (fun e : Fin N → ℝ ↦ A.inf' hA e) =
              eStar ∘ (fun e : Fin N → ℝ ↦ (fun _ ↦ false, fun _ ↦ 0, e)) := rfl
          rw [hcomp2]
          exact heStar_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        rw [hcomp]
        exact hdStar_indep.comp measurable_id hinf_meas
      have he_nonneg : ∀ᵐ p ∂Q, 0 ≤ eStar p := by
        have hae : ∀ᵐ p ∂Q, ∀ n : Fin N, 0 < e0 n p := by
          rw [ae_all_iff]
          intro n
          have hpos : ∀ᵐ x ∂(Q.map (e0 n)), 0 < x := by
            rw [(he0_law n).map_eq]
            exact TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE
          exact ae_of_ae_map (he0_law n).aemeasurable hpos
        filter_upwards [hae] with p hp
        rw [Finset.le_inf'_iff]
        intro n _
        exact (hp n).le
      have hcdf_r := cdf_snrRatio_eq_integral hd_e_indep hdStar_law heStar_law he_nonneg y
      have hr_meas : AEMeasurable (snrRatio dStar eStar) Q :=
        ((aemeasurable_const (b := (1 : ℝ))).add hdStar_law.aemeasurable).div
          ((aemeasurable_const (b := (1 : ℝ))).add heStar_meas.aemeasurable)
      rw [MeasureTheory.Measure.cdf_map Q (snrRatio dStar eStar) hr_meas y] at hcdf_r
      have hpre_eq : (fun p : CanonicalChannelTuple N ↦
          snrRatio (fun q ↦ q.2.1 (argMinFinset A hA p.2.2))
            (fun q ↦ q.2.2 (argMinFinset A hA p.2.2)) p) ⁻¹' Iic y =
          snrRatio dStar eStar ⁻¹' Iic y := by
        ext p
        simp only [Set.mem_preimage, Set.mem_Iic, snrRatio_apply, dStar]
        rw [← congrFun heStar_eq p]
      change (Q.real ((fun p : CanonicalChannelTuple N ↦
          snrRatio (fun q ↦ q.2.1 (argMinFinset A hA p.2.2))
            (fun q ↦ q.2.2 (argMinFinset A hA p.2.2)) p) ⁻¹' Iic y)) = _
      rw [hpre_eq, hcdf_r]
      let ν := Q.map eStar
      let _ : IsProbabilityMeasure ν :=
        ⟨by rw [Measure.map_apply heStar_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hν_nonneg : ∀ᵐ x ∂ν, 0 ≤ x :=
        (ae_map_iff heStar_meas.aemeasurable measurableSet_Ici).mpr he_nonneg
      have hF : ∀ t : ℝ, 0 < t → 1 - cdf ν t =
          ∑ i ∈ multiIndexSet K A.card,
            hypoMinWeight lamE i * Real.exp (-(tildeLamE lamE i * t)) := fun t ht ↦ by
        dsimp only [ν]
        rw [heStar_comp, cdf_minEavesSnrBku_eq hlamE_pos hlamE_inj hfSub_indep hfSub_law ht.le]
        ring
      have hint := integral_exp_cdf_comp_mul_add_sub hν_nonneg (multiIndexSet K A.card)
        (hypoMinWeight lamE) (tildeLamE lamE)
        (fun i hi ↦ tildeLamE_pos hlamE_pos hA.card_pos hi) hF hlamD hy
      rw [hint]
      have hsplit : (1 : ℝ) - ∑ i ∈ multiIndexSet K A.card,
          hypoMinWeight lamE i * (lamD * y) / (lamD * y + tildeLamE lamE i) =
          ∑ i ∈ multiIndexSet K A.card,
            hypoMinWeight lamE i * tildeLamE lamE i / (lamD * y + tildeLamE lamE i) := by
        have hsum1 : (1 : ℝ) = ∑ i ∈ multiIndexSet K A.card, hypoMinWeight lamE i :=
          (sum_hypoMinWeight_eq_one hlamE_pos hlamE_inj A.card).symm
        rw [hsum1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hpos_i := tildeLamE_pos hlamE_pos hA.card_pos hi
        have hden : lamD * y + tildeLamE lamE i ≠ 0 := by positivity
        field_simp [hden]
        ring
      rw [hsplit, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      simp only [Finset.card_empty, tsub_zero, pow_zero, mul_one, ↓reduceIte]
      have hset_eq : {p : CanonicalChannelTuple N |
          (fun n ↦ b0 n p) = (fun n ↦ decide (n ∈ (∅ : Finset (Fin N)))) ∧
            snrRatioMinEsBka b0 d0 e0 p ≤ y} =
          Prod.fst ⁻¹' {fun n ↦ decide (n ∈ (∅ : Finset (Fin N)))} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, b0,
          and_iff_left_iff_imp]
        intro hp1
        have hact : activeTransmitters (fun n p ↦ p.1 n) p = ∅ :=
          (activeTransmitters_eq_iff p.1 ∅).mpr hp1
        simp only [snrRatioMinEsBka_apply, hact, Finset.not_nonempty_empty, ↓reduceDIte]
        exact hy
      dsimp only [Q]
      rw [hset_eq, ← Measure.map_apply measurable_fst (measurableSet_singleton _),
        canonicalChannelMeasure_def, Measure.map_fst_prod, measure_univ, one_smul,
        measure_pi_bernoulliBool_eq_singleton hs0 hs1 ∅]
      simp [ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hs1) _)]
  simp_rw [hterm]
  rw [sum_powerset_term (fun n ↦ (1 - s) ^ (N - n) * s ^ n *
    (if n = 0 then 1 else
      1 - ∑ i ∈ multiIndexSet K n, hypoMinWeight lamE i *
        (tildeLamE lamE i * Real.exp (-(lamD * (y - 1))) /
          (y * lamD + tildeLamE lamE i))))]
  simp only [tsub_zero, pow_zero, mul_one, ↓reduceIte]
  have hsum_s : (1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
      (Nat.choose N n : ℝ) * ((1 - s) ^ (N - n) * s ^ n * 1) = 1 := by
    have hbin := add_pow s (1 - s) N
    rw [add_comm s (1 - s), sub_add_cancel, one_pow, Finset.sum_range_succ'] at hbin
    simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero, one_mul, mul_one] at hbin
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show Order.succ N - 1 = N from rfl, add_comm ((1 - s) ^ N)]
    refine Eq.trans ?_ hbin.symm
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [add_comm 1 n]
    ring
  have hstep : (1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) *
      ((1 - s) ^ (N - n) * s ^ n *
        (if n = 0 then 1 else
          1 - ∑ i ∈ multiIndexSet K n, hypoMinWeight lamE i *
            (tildeLamE lamE i * Real.exp (-(lamD * (y - 1))) /
              (y * lamD + tildeLamE lamE i)))) =
      ((1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * ((1 - s) ^ (N - n) * s ^ n * 1)) -
      ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * hypoMinWeight lamE i * (1 - s) ^ (N - n) * s ^ n *
          (tildeLamE lamE i * Real.exp (-(lamD * (y - 1))) /
            (y * lamD + tildeLamE lamE i)) := by
    have hcongr : ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) *
        ((1 - s) ^ (N - n) * s ^ n *
          (if n = 0 then 1 else
            1 - ∑ i ∈ multiIndexSet K n, hypoMinWeight lamE i *
              (tildeLamE lamE i * Real.exp (-(lamD * (y - 1))) /
                (y * lamD + tildeLamE lamE i)))) =
        ∑ n ∈ Finset.Icc 1 N,
          ((Nat.choose N n : ℝ) * ((1 - s) ^ (N - n) * s ^ n * 1) -
            ∑ i ∈ multiIndexSet K n,
              (Nat.choose N n : ℝ) * hypoMinWeight lamE i * (1 - s) ^ (N - n) * s ^ n *
                (tildeLamE lamE i * Real.exp (-(lamD * (y - 1))) /
                  (y * lamD + tildeLamE lamE i))) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte, mul_one, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hcongr, Finset.sum_sub_distrib]
    ring
  rw [hstep, hsum_s]

/-- Almost-sure positivity of `snrRatioMinEsBka B SD SE`. -/
lemma ae_pos_snrRatioMinEsBka {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    {lamD : ℝ} {lamE : Fin K → ℝ} (_hlamD : 0 < lamD) (_hlamE_pos : ∀ k, 0 < lamE k)
    (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P) :
    ∀ᵐ ω ∂P, 0 < snrRatioMinEsBka B SD SE ω := by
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
  simp only [snrRatioMinEsBka_apply, snrRatio_apply]
  split_ifs with hS
  · exact div_pos
      (by linarith [hD (argMinFinset (activeTransmitters B ω) hS fun n ↦ SE n ω)])
      (by linarith [hE (argMinFinset (activeTransmitters B ω) hS fun n ↦ SE n ω)])
  · exact zero_lt_one

/-- AEMeasurability of `snrRatioMinEsBka B SD SE`. -/
lemma aemeasurable_snrRatioMinEsBka {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    (hB : ∀ n, AEMeasurable (B n) P) (hSD : ∀ n, AEMeasurable (SD n) P)
    (hSE : ∀ n, AEMeasurable (SE n) P) :
    AEMeasurable (snrRatioMinEsBka B SD SE) P := by
  let b0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) → Bool := fun n p ↦ p.1 n
  let d0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun n p ↦ p.2.1 n
  let e0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun n p ↦ p.2.2 n
  have hg_sum : snrRatioMinEsBka b0 d0 e0 = fun p ↦
      ∑ A : Finset (Fin N),
        if p.1 = (fun n ↦ decide (n ∈ A)) then
          (if hA : A.Nonempty then
            let nStar := argMinFinset A hA fun n ↦ e0 n p
            snrRatio (d0 nStar) (e0 nStar) p
          else 1)
        else 0 := by
    ext p
    have huniq := (activeTransmitters_eq_iff p.1 (activeTransmitters b0 p)).mp rfl
    rw [Finset.sum_eq_single (activeTransmitters b0 p)]
    · simp only [huniq, ↓reduceIte]; rfl
    · intro A _ hne
      have hneq : p.1 ≠ fun n ↦ decide (n ∈ A) :=
        fun heq ↦ hne ((activeTransmitters_eq_iff p.1 A).mpr heq).symm
      simp [hneq]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hg_meas : Measurable (snrRatioMinEsBka b0 d0 e0) := by
    rw [hg_sum]
    refine Finset.measurable_sum Finset.univ fun A _ ↦
      Measurable.ite (measurable_fst (measurableSet_singleton _)) ?_ measurable_const
    by_cases hA : A.Nonempty
    · have hfn : (fun p : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) ↦
          if hA' : A.Nonempty then
            let nStar := argMinFinset A hA' fun n ↦ e0 n p
            snrRatio (d0 nStar) (e0 nStar) p
          else 1) =
          fun p ↦
            let nStar := argMinFinset A hA fun n ↦ e0 n p
            snrRatio (d0 nStar) (e0 nStar) p := by
        ext p; simp [hA]
      rw [hfn]
      let sel : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) → Fin N :=
        fun p ↦ argMinFinset A hA fun n ↦ e0 n p
      have hn_meas : Measurable sel :=
        (measurable_argMinFinset A hA fun n ↦ measurable_pi_apply n).comp
          (measurable_snd.comp measurable_snd)
      have hd_meas : Measurable (fun p : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) ↦
          d0 (sel p) p) := by
        intro u hu
        have hpre : (fun p : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) ↦
            d0 (sel p) p) ⁻¹' u =
            ⋃ n : Fin N, (d0 n ⁻¹' u) ∩ (sel ⁻¹' {n}) := by ext p; simp [eq_comm]
        rw [hpre]
        exact MeasurableSet.iUnion fun n ↦
          (((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)) hu).inter
            (hn_meas (measurableSet_singleton n))
      have he_meas : Measurable (fun p : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) ↦
          e0 (sel p) p) := by
        intro u hu
        have hpre : (fun p : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) ↦
            e0 (sel p) p) ⁻¹' u =
            ⋃ n : Fin N, (e0 n ⁻¹' u) ∩ (sel ⁻¹' {n}) := by ext p; simp [eq_comm]
        rw [hpre]
        exact MeasurableSet.iUnion fun n ↦
          (((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)) hu).inter
            (hn_meas (measurableSet_singleton n))
      exact (measurable_const.add hd_meas).div (measurable_const.add he_meas)
    · have hfn : (fun p : (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ) ↦
          if hA' : A.Nonempty then
            let nStar := argMinFinset A hA' fun n ↦ e0 n p
            snrRatio (d0 nStar) (e0 nStar) p
          else 1) = fun _ ↦ 1 := by
        ext p; simp [hA]
      rw [hfn]
      exact measurable_const
  exact hg_meas.comp_aemeasurable
    ((aemeasurable_pi_iff.mpr hB).prodMk
      ((aemeasurable_pi_iff.mpr hSD).prodMk (aemeasurable_pi_iff.mpr hSE)))

/-- Secrecy outage probability $\mathcal{P}_{\text{out}}(R_{th})$ for `MIN-ES-BKA`
for any threshold rate $R_{th} \ge 0$ ($\rho = 2^{R_{th}}$). -/
theorem sop_minEsBka_eq {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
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
    sop P (snrRatioMinEsBka B SD SE) Rth =
      1 - ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * hypoMinWeight lamE i * (1 - s) ^ (N - n) * s ^ n *
          (tildeLamE lamE i * Real.exp (-(lamD * ((2 : ℝ) ^ Rth - 1))) /
            ((2 : ℝ) ^ Rth * lamD + tildeLamE lamE i)) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ Rth := Real.one_le_rpow (by norm_num) hRth
  rw [sop_eq_cdf_exp2 (aemeasurable_snrRatioMinEsBka (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable))
    (ae_pos_snrRatioMinEsBka hlamD hlamE_pos hSD_law hSE_law) hRth]
  exact cdf_snrRatioMinEsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law hSD_indep hSD_law
    hSE_indep hSE_law hB_SDSE hSD_BSE h1

/-- Non-zero secrecy rate $\mathcal{P}_{\text{NZ}}$ for `MIN-ES-BKA`. -/
theorem nzsr_minEsBka_eq {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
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
    nzsr P (snrRatioMinEsBka B SD SE) =
      ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * hypoMinWeight lamE i * (1 - s) ^ (N - n) * s ^ n *
          (tildeLamE lamE i / (lamD + tildeLamE lamE i)) := by
  rw [nzsr_eq_one_sub_sop_zero (aemeasurable_snrRatioMinEsBka (fun n ↦ (hB_law n).aemeasurable)
    (fun n ↦ (hSD_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable))
    (ae_pos_snrRatioMinEsBka hlamD hlamE_pos hSD_law hSE_law),
    sop_minEsBka_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law
      hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE le_rfl]
  simp

end Papers.arxiv_2212_13931
