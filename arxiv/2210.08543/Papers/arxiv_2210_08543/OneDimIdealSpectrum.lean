module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.IdealMeasureCentrality
public import Papers.arxiv_2210_08543.LatticeUniqueness

import TauCeti.Probability.Exchangeability.PathSpace.Exchangeable.Ergodic
import TauCeti.Probability.Exchangeability.PathSpace.Exchangeable.Sigma

/-!
# Tail Ergodicity, Chain Spectrum, and Necessity Bridges (`arXiv:2210.08543`)

Lean 4 formalization of tail ergodicity and empirical chain spectrum of `idealCentralMeasure`
(`isTailErgodic_idealCentralMeasure`, `hasChainSpectrum_idealCentralMeasure`), unconditional
existence of the canonical chain spectrum `idealChainSpectrum I μ` for arbitrary tail-ergodic
ideal-central probability measures
(`hasChainSpectrum_idealChainSpectrum_of_isIdealCentral_isTailErgodic`,
`exists_hasChainSpectrum_of_isIdealCentral_isTailErgodic`, derived via `ErgodicFrequencies.lean` and
tail ergodicity on `tailSigma (Fin d → ℕ)` without assuming `HasChainSpectrum`), and the necessity
and tail-decoding bridge theorems (`exists_firstHitCode_measure_pos_of_isProbability`,
`isOffsetLatticeCentral_cond_map_decodeTail`,
`hasEmpiricalFreqs_map_decodeTail_of_isIdealCentral_isTailErgodic`,
`isProbabilityVector_and_antitone_idealChainSpectrum_of_isIdealCentral_isTailErgodic`,
`agreesWithOrder_idealChainSpectrum_of_nondegenerate`,
`forall_pos_idealChainSpectrum_of_isIdealCentral_isTailErgodic`), supporting Theorem 1 of
A. M. Vershik, *One-dimensional central measures on numberings of ordered sets*
(`arXiv:2210.08543v1`, `main.tex`, Section 1.3, lines 100–129,
before `\end{document}`), under standard Lean axioms.

## Formalization notes
Uses the non-strict `offsetLatticeSequences` repair documented in `LatticeSequences.lean`
(`main.tex`, line 137).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

private lemma measure_sdiff_eq_zero_of_inter_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A s : Set α} (hs : MeasurableSet s) (hA_top : μ A ≠ ⊤)
    (hinter : μ (A ∩ s) = μ A) : μ (A \ s) = 0 := by
  have hadd := measure_inter_add_sdiff (μ := μ) A hs
  rw [hinter] at hadd
  have hsdiff_top : μ (A \ s) ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt hA_top.lt_top).ne
  have htr := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hA_top hsdiff_top] at htr
  have hz : (μ (A \ s)).toReal = 0 := by linarith
  exact (ENNReal.ofReal_toReal hsdiff_top).symm.trans (by rw [hz, ENNReal.ofReal_zero])

/-! ### 1. Tail ergodicity and chain spectrum of `idealCentralMeasure` -/

section ErgodicityAndSpectrum

/-- `idealCentralMeasure I hΛ` is tail ergodic on `ℕ → Fin d → ℕ`. -/
theorem isTailErgodic_idealCentralMeasure {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) (hord : AgreesWithOrder Λ) :
    IsTailErgodic (idealCentralMeasure I hΛ) := by
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have := isProbabilityMeasure_idealCentralMeasure I hΛ hpos hord
  let μ := idealCentralMeasure I hΛ
  have hcent := isIdealCentral_idealCentralMeasure I hΛ hpos hord
  rw [isTailErgodic_iff]; intro s hs
  rw [tailSigma_def] at hs
  have hs_meas : MeasurableSet s :=
    (iInf_le (fun n ↦ MeasurableSpace.comap (shiftTail n) inferInstance) 0).trans
      (measurable_shiftTail 0).comap_le s hs
  have hzero_one_p : ∀ p : FirstHitCode I, (μ[|prefixCyl p.1.2]) s = 0 ∨
      (μ[|prefixCyl p.1.2]) s = 1 := by
    intro p
    rw [idealCentralMeasure_cond_eq_map_encodeSeq I hΛ hpos hord p,
      Measure.map_apply (measurable_encodeSeq I p) hs_meas,
      offsetLatticeBernoulliMeasure_apply]
    let E := encodeSeq I p ⁻¹' s
    have hE_meas : MeasurableSet E := (measurable_encodeSeq I p) hs_meas
    have hE_exch : MeasurableSet[exchangeableSigma (RayIndex I)ᵒᵈ] E := by
      refine measurableSet_exchangeableSigma_of_forall_permReindex hE_meas fun π hπ ↦ ?_
      obtain ⟨N₀, hN₀⟩ := eventually_eq_self_of_finite_compl_fixedBy hπ
      rw [MeasurableSpace.measurableSet_iInf] at hs
      rcases hs (p.1.1 + N₀) with ⟨t, ht, hst⟩
      ext r; simp only [Set.mem_preimage, E]
      have hshift_eq : shiftTail (p.1.1 + N₀) (encodeSeq I p (permReindex π r)) =
          shiftTail (p.1.1 + N₀) (encodeSeq I p r) := by
        funext k
        rw [shiftTail_apply, shiftTail_apply, Nat.add_assoc, encodeSeq_add, encodeSeq_add]
        have hfix : permReindex π r (N₀ + k) = r (N₀ + k) := by
          rw [permReindex_apply, hN₀ (N₀ + k) (Nat.le_add_right N₀ k)]
        have hcnt : prefixCount (permReindex π r) (N₀ + k) (r (N₀ + k)) =
            prefixCount r (N₀ + k) (r (N₀ + k)) := by
          classical
          have hlt : ∀ i : ℕ, i < N₀ + k → π i < N₀ + k := fun i hi ↦ by
            by_contra! hge
            have := hN₀ (π i) (hge.trans' (Nat.le_add_right N₀ k))
            exact absurd ((π.injective this) ▸ hge) hi.not_ge
          have hlt_inv : ∀ i : ℕ, i < N₀ + k → π.symm i < N₀ + k := fun i hi ↦ by
            by_contra! hge
            have h1 := hN₀ (π.symm i) (hge.trans' (Nat.le_add_right N₀ k))
            rw [Equiv.apply_symm_apply] at h1
            exact absurd (h1 ▸ hge) hi.not_ge
          rw [prefixCount_def, prefixCount_def]
          refine Finset.card_bij (fun i _ ↦ π i)
            (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
              (hlt i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)),
              by simpa [permReindex_apply] using (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h ↦ π.injective h)
            (fun j hj ↦ ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
              (hlt_inv j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)),
              by simpa [permReindex_apply] using (Finset.mem_filter.mp hj).2⟩,
              π.apply_symm_apply j⟩)
        dsimp only; rw [hfix, hcnt]
      rw [← hst, Set.mem_preimage, Set.mem_preimage, hshift_eq]
    have : ErgodicSMul FinitaryPerm (ℕ → (RayIndex I)ᵒᵈ) (bernoulliSeqMeasure hΛ) := by
      rw [bernoulliSeqMeasure_def]; exact ergodicSMul_infinitePi_const _
    rcases measure_eq_zero_or_one_of_ergodicSMul (ρ := bernoulliSeqMeasure hΛ) hE_exch with
        h0 | h1
    · left; rw [measure_mono_null Set.inter_subset_right h0, mul_zero]
    · right
      have hpos_lat := (measure_offsetLatticeSequences_pos hΛ hord (firstHitOffset_mono I p)).ne'
      have htop_lat := measure_ne_top (bernoulliSeqMeasure hΛ)
        (offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p))
      have hinter_eq : bernoulliSeqMeasure hΛ
          (offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p) ∩ E) =
          bernoulliSeqMeasure hΛ (offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p)) := by
        have hc : bernoulliSeqMeasure hΛ Eᶜ = 0 := by
          rw [measure_compl hE_meas (measure_ne_top _ _), measure_univ, h1, tsub_self]
        have hadd := measure_inter_add_sdiff (μ := bernoulliSeqMeasure hΛ)
          (offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p)) hE_meas
        rwa [measure_mono_null (fun _ (hx : _ ∈ _ \ E) ↦ hx.2) hc, add_zero] at hadd
      rw [hinter_eq, ENNReal.inv_mul_cancel hpos_lat htop_lat]
  have hcontra : ∀ q₁ q₂ : FirstHitCode I,
      (μ[|prefixCyl q₁.1.2]) s = 0 → (μ[|prefixCyl q₂.1.2]) s = 1 → False := fun p₁ p₂ h0 h1 ↦ by
    let K : FinLowerSet (Fin d → ℕ) := firstHitIdeal p₁ ⊔ firstHitIdeal p₂
    have hK_le : K.toLowerSet ≤ I.1 :=
      sup_le (firstHitIdeal_le_ideal p₁) (firstHitIdeal_le_ideal p₂)
    obtain ⟨u₁, hu₁, _, hW₁_rng⟩ := exists_encodePrefix_eq_finLowerSet I p₁ le_sup_left hK_le
    obtain ⟨u₂, hu₂, _, hW₂_rng⟩ := exists_encodePrefix_eq_finLowerSet I p₂ le_sup_right hK_le
    let W₁ := encodePrefix I p₁ u₁
    let W₂ := encodePrefix I p₂ u₂
    have hV₁ := encodePrefix_valid I p₁ hu₁
    have hV₂ := encodePrefix_valid I p₂ hu₂
    let m₁ := K.card - p₁.1.1
    let m₂ := K.card - p₂.1.1
    have hK₁ : p₁.1.1 ≤ K.card := by
      rw [← card_firstHitIdeal p₁]; exact FinLowerSet.card_le_card_of_le le_sup_left
    have hK₂ : p₂.1.1 ≤ K.card := by
      rw [← card_firstHitIdeal p₂]; exact FinLowerSet.card_le_card_of_le le_sup_right
    have hm_eq : p₁.1.1 + m₁ = p₂.1.1 + m₂ := by omega
    let W₂' : Fin (p₁.1.1 + m₁) → Fin d → ℕ := fun i ↦ W₂ (Fin.cast hm_eq i)
    have hW₁_valid : IsValidIdealPrefix I W₁ K :=
      (isValidIdealPrefix_iff I W₁ K).mpr ⟨hV₁.1, hW₁_rng, hK_le, hV₁.2.2.2⟩
    have hW₂'_inj : Function.Injective W₂' := fun i₁ i₂ h ↦ Fin.cast_injective hm_eq (hV₂.1 h)
    have hW₂'_rng : Set.range W₂' = (K : Set (Fin d → ℕ)) := by
      rw [← hW₂_rng]
      exact Set.ext fun z ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hm_eq i, hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨Fin.cast hm_eq.symm i, by simpa [W₂'] using hi⟩⟩
    have hW₂'_mono : ∀ ⦃i₁ i₂ : Fin (p₁.1.1 + m₁)⦄, W₂' i₁ < W₂' i₂ → i₁ < i₂ :=
      fun i₁ i₂ hlt ↦ (Fin.cast_strictMono hm_eq).lt_iff_lt.mp (hV₂.2.2.2 hlt)
    have hW₂'_valid : IsValidIdealPrefix I W₂' K :=
      (isValidIdealPrefix_iff I W₂' K).mpr ⟨hW₂'_inj, hW₂'_rng, hK_le, hW₂'_mono⟩
    have hOK : overlapLowerSet I ≤ K := (overlapLowerSet_le_firstHitIdeal p₁).trans le_sup_left
    have hW₂_pos : 0 < μ (prefixCyl W₂') :=
      idealCentralMeasure_prefixCyl_valid_pos I hΛ hpos hord hW₂'_valid hOK
    have hmult : prefixMultiset W₁ = prefixMultiset W₂' := Multiset.ext.mpr fun z ↦ by
      rw [count_prefixMultiset, count_prefixMultiset]
      by_cases hz : z ∈ (K : Set (Fin d → ℕ))
      · obtain ⟨i₁, hi₁⟩ := (Set.ext_iff.mp hW₁_rng z).mpr hz
        obtain ⟨i₂, hi₂⟩ := (Set.ext_iff.mp hW₂'_rng z).mpr hz
        rw [Finset.card_eq_one.mpr ⟨i₁, by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h ↦ hV₁.1 (h.trans hi₁.symm), fun h ↦ h ▸ hi₁⟩⟩,
          Finset.card_eq_one.mpr ⟨i₂, by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h ↦ hW₂'_inj (h.trans hi₂.symm), fun h ↦ h ▸ hi₂⟩⟩]
      · have h1 : z ∉ Set.range W₁ := hW₁_rng.symm ▸ hz
        have h2 : z ∉ Set.range W₂' := hW₂'_rng.symm ▸ hz
        rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h ↦ h1 ⟨i, h⟩),
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h ↦ h2 ⟨i, h⟩)]
    rw [MeasurableSpace.measurableSet_iInf] at hs
    rcases hs (p₁.1.1 + m₁) with ⟨t, ht, hst⟩
    have hEq_s := ((isSetCentral_iff _ μ).mp ((isIdealCentral_iff _ _).mp hcent)).2 (p₁.1.1 + m₁)
      W₁ W₂' hmult ht
    have htail_iff : ∀ y : ℕ → Fin d → ℕ,
        prependPrefix W₁ y ∈ IdealNumberingSeq I.1 ↔ prependPrefix W₂' y ∈ IdealNumberingSeq I.1 :=
      fun y ↦ by
        rw [prependPrefix_mem_idealNumberingSeq_iff (encodePrefix_mem I p₁ u₁) hV₁.1 hW₁_rng
            K.isLowerSet hV₁.2.2.2 y,
          prependPrefix_mem_idealNumberingSeq_iff (fun i ↦ encodePrefix_mem I p₂ u₂ _) hW₂'_inj
            hW₂'_rng K.isLowerSet hW₂'_mono y]
    have hcompl := (idealCentralMeasure_idealNumberingSeq_eq_one I hΛ hpos hord).2
    have hW₁_s : μ (prefixCyl W₁ ∩ s) = μ (prefixCyl W₂' ∩ s) := by
      have h1 : prefixCyl W₁ ∩ s = prefixCyl W₁ ∩ shiftTail (p₁.1.1 + m₁) ⁻¹' t := by rw [← hst]
      have h2 : prefixCyl W₂' ∩ s = prefixCyl W₂' ∩ shiftTail (p₁.1.1 + m₁) ⁻¹' t := by rw [← hst]
      rw [h1, h2,
        ← measure_inter_conull (s := prefixCyl W₁ ∩ shiftTail (p₁.1.1 + m₁) ⁻¹' t) hcompl,
        ← measure_inter_conull (s := prefixCyl W₂' ∩ shiftTail (p₁.1.1 + m₁) ⁻¹' t) hcompl]
      have he1 : (prefixCyl W₁ ∩ shiftTail (p₁.1.1 + m₁) ⁻¹' t) ∩ IdealNumberingSeq I.1 =
          prefixCyl W₁ ∩ shiftTail (p₁.1.1 + m₁) ⁻¹'
            (t ∩ { y | prependPrefix W₁ y ∈ IdealNumberingSeq I.1 ∧
              prependPrefix W₂' y ∈ IdealNumberingSeq I.1 }) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        refine ⟨fun ⟨⟨hx1, hx2⟩, hxI⟩ ↦ ⟨hx1, hx2, ?_, (htail_iff _).mp ?_⟩,
          fun ⟨hx1, hx2, h1', _⟩ ↦ ⟨⟨hx1, hx2⟩, (prependPrefix_shiftTail_eq hx1) ▸ h1'⟩⟩
        · rwa [prependPrefix_shiftTail_eq hx1]
        · rwa [prependPrefix_shiftTail_eq hx1]
      have he2 : (prefixCyl W₂' ∩ shiftTail (p₁.1.1 + m₁) ⁻¹' t) ∩ IdealNumberingSeq I.1 =
          prefixCyl W₂' ∩ shiftTail (p₁.1.1 + m₁) ⁻¹'
            (t ∩ { y | prependPrefix W₁ y ∈ IdealNumberingSeq I.1 ∧
              prependPrefix W₂' y ∈ IdealNumberingSeq I.1 }) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        refine ⟨fun ⟨⟨hx1, hx2⟩, hxI⟩ ↦ ⟨hx1, hx2, (htail_iff _).mpr ?_, ?_⟩,
          fun ⟨hx1, hx2, _, h2'⟩ ↦ ⟨⟨hx1, hx2⟩, (prependPrefix_shiftTail_eq hx1) ▸ h2'⟩⟩
        · rwa [prependPrefix_shiftTail_eq hx1]
        · rwa [prependPrefix_shiftTail_eq hx1]
      rw [he1, he2]; exact hEq_s
    have hW₁_zero : μ (prefixCyl W₁ ∩ s) = 0 := by
      have hsub : prefixCyl W₁ ⊆ prefixCyl p₁.1.2 := fun x hx ↦ mem_prefixCyl.mpr fun i ↦ by
        have := mem_prefixCyl.mp hx ⟨i.1, Nat.lt_add_right m₁ i.isLt⟩
        dsimp only [W₁] at this
        rwa [encodePrefix_lt I p₁ u₁ i.isLt] at this
      have hp1_zero : μ (prefixCyl p₁.1.2 ∩ s) = 0 := by
        rw [cond_apply (measurableSet_prefixCyl p₁.1.2), mul_eq_zero] at h0
        rcases h0 with hinv | hmeas
        · exact absurd hinv (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _))
        · exact hmeas
      exact measure_mono_null (Set.inter_subset_inter_left s hsub) hp1_zero
    have hW₂_eq : μ (prefixCyl W₂' ∩ s) = μ (prefixCyl W₂') := by
      have hsub : prefixCyl W₂' ⊆ prefixCyl p₂.1.2 := fun x hx ↦ mem_prefixCyl.mpr fun i ↦ by
        have := mem_prefixCyl.mp hx (Fin.cast hm_eq.symm ⟨i.1, Nat.lt_add_right m₂ i.isLt⟩)
        dsimp only [W₂', W₂] at this
        rw [Fin.cast_cast, Fin.cast_eq_self, encodePrefix_lt I p₂ u₂ i.isLt] at this
        exact this
      have hp2_one : μ (prefixCyl p₂.1.2 \ s) = 0 := by
        have hpos2 : 0 < μ (prefixCyl p₂.1.2) := by
          rw [idealCentralMeasure_prefixCyl_firstHit I hΛ hpos p₂]
          exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (firstHitTotalWeight_ne_top I hΛ hpos))
            (firstHitWeight_pos I hΛ hpos hord p₂).ne'
        rw [cond_apply (measurableSet_prefixCyl p₂.1.2)] at h1
        have hinter : μ (prefixCyl p₂.1.2 ∩ s) = μ (prefixCyl p₂.1.2) := by
          have := congrArg (μ (prefixCyl p₂.1.2) * ·) h1
          rw [← mul_assoc, ENNReal.mul_inv_cancel hpos2.ne' (measure_ne_top μ _), one_mul,
            mul_one] at this
          exact this
        exact measure_sdiff_eq_zero_of_inter_eq hs_meas (measure_ne_top μ _) hinter
      have hadd := measure_inter_add_sdiff (μ := μ) (prefixCyl W₂') hs_meas
      rwa [measure_mono_null (Set.sdiff_subset_sdiff_left hsub) hp2_one, add_zero] at hadd
    rw [hW₁_s, hW₂_eq] at hW₁_zero
    exact hW₂_pos.ne' hW₁_zero
  have hsame : ∀ p₁ p₂ : FirstHitCode I,
      (μ[|prefixCyl p₁.1.2]) s = (μ[|prefixCyl p₂.1.2]) s := fun p₁ p₂ ↦ by
    rcases hzero_one_p p₁ with h1 | h1 <;> rcases hzero_one_p p₂ with h2 | h2
    · exact h1.trans h2.symm
    · exact False.elim (hcontra p₁ p₂ h1 h2)
    · exact False.elim (hcontra p₂ p₁ h2 h1)
    · exact h1.trans h2.symm
  obtain ⟨p₀⟩ := instNonemptyFirstHitCode I
  have hpart : μ s = ∑' p : FirstHitCode I, μ (s ∩ (prefixCyl p.1.2 ∩ IdealNumberingSeq I.1)) := by
    have hdisj : Pairwise (Function.onFun Disjoint
        fun p : FirstHitCode I ↦ s ∩ (prefixCyl p.1.2 ∩ IdealNumberingSeq I.1)) :=
      fun p₁ p₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        Set.disjoint_left.mp (firstHitCode_pairwiseDisjoint I (Set.mem_univ p₁) (Set.mem_univ p₂)
          hne) hx₁.2 hx₂.2
    conv_lhs =>
      rw [← measure_inter_conull (s := s)
          (idealCentralMeasure_idealNumberingSeq_eq_one I hΛ hpos hord).2,
        ← iUnion_firstHitCode_prefixCyl I, Set.inter_iUnion,
        measure_iUnion hdisj fun p ↦ hs_meas.inter
          ((measurableSet_prefixCyl p.1.2).inter (measurableSet_idealNumberingSeq _))]
  rcases hzero_one_p p₀ with h0 | h1
  · left; rw [hpart]
    refine tsum_eq_zero_iff.mpr fun p ↦ ?_
    have hp := (hsame p p₀).trans h0
    rw [cond_apply (measurableSet_prefixCyl p.1.2), mul_eq_zero] at hp
    rcases hp with hinv | hinter
    · exact absurd hinv (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _))
    · exact measure_mono_null
        (show s ∩ (prefixCyl p.1.2 ∩ IdealNumberingSeq I.1) ⊆ prefixCyl p.1.2 ∩ s from
          fun _ hx ↦ ⟨hx.2.1, hx.1⟩) hinter
  · right; rw [hpart]
    have hterm : ∀ p : FirstHitCode I,
        μ (s ∩ (prefixCyl p.1.2 ∩ IdealNumberingSeq I.1)) =
          μ (prefixCyl p.1.2 ∩ IdealNumberingSeq I.1) := fun p ↦ by
      have hp := (hsame p p₀).trans h1
      have hpos_p : 0 < μ (prefixCyl p.1.2) := by
        rw [idealCentralMeasure_prefixCyl_firstHit I hΛ hpos p]
        exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (firstHitTotalWeight_ne_top I hΛ hpos))
          (firstHitWeight_pos I hΛ hpos hord p).ne'
      rw [cond_apply (measurableSet_prefixCyl p.1.2)] at hp
      have hinter : μ (prefixCyl p.1.2 ∩ s) = μ (prefixCyl p.1.2) := by
        have := congrArg (μ (prefixCyl p.1.2) * ·) hp
        rwa [← mul_assoc, ENNReal.mul_inv_cancel hpos_p.ne' (measure_ne_top μ _), one_mul,
          mul_one] at this
      have hcompl_p : μ (prefixCyl p.1.2 \ s) = 0 :=
        measure_sdiff_eq_zero_of_inter_eq hs_meas (measure_ne_top μ _) hinter
      have hadd := measure_inter_add_sdiff (μ := μ) (prefixCyl p.1.2 ∩ IdealNumberingSeq I.1)
        hs_meas
      rw [measure_mono_null (Set.sdiff_subset_sdiff_left Set.inter_subset_left) hcompl_p,
        add_zero, Set.inter_comm] at hadd
      exact hadd
    simp_rw [hterm]
    rw [← measure_iUnion (fun p₁ p₂ hne ↦
          firstHitCode_pairwiseDisjoint I (Set.mem_univ p₁) (Set.mem_univ p₂) hne)
        (fun p ↦ (measurableSet_prefixCyl p.1.2).inter (measurableSet_idealNumberingSeq _)),
      iUnion_firstHitCode_prefixCyl I]
    exact (idealCentralMeasure_idealNumberingSeq_eq_one I hΛ hpos hord).1

/-- `idealCentralMeasure I hΛ` has chain spectrum `fun c ↦ Λ (OrderDual.toDual c)` along
`rayChain I`. -/
theorem hasChainSpectrum_idealCentralMeasure {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) (hord : AgreesWithOrder Λ) :
    HasChainSpectrum (idealCentralMeasure I hΛ) (rayChain I)
      fun c ↦ Λ (OrderDual.toDual c) := by
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have := isProbabilityMeasure_idealCentralMeasure I hΛ hpos hord
  rw [hasChainSpectrum_def]
  intro c
  rw [ae_iff]
  let Bad := { x : ℕ → Fin d → ℕ | ¬ HasChainFreq x (rayChain I c) (Λ (OrderDual.toDual c)) }
  have hsub : Bad ⊆ (IdealNumberingSeq I.1)ᶜ ∪
      ⋃ p : FirstHitCode I, Bad ∩ (prefixCyl p.1.2 ∩ IdealNumberingSeq I.1) := by
    intro x hx
    by_cases hxI : x ∈ IdealNumberingSeq I.1
    · right; rw [← iUnion_firstHitCode_prefixCyl I, Set.mem_iUnion] at hxI
      obtain ⟨p, hp⟩ := hxI
      exact Set.mem_iUnion.mpr ⟨p, hx, hp⟩
    · exact Or.inl hxI
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff]
  refine ⟨(idealCentralMeasure_idealNumberingSeq_eq_one I hΛ hpos hord).2,
    measure_iUnion_null fun p ↦ ?_⟩
  have hfreq := hasEmpiricalFreqs_offsetLatticeBernoulliMeasure hΛ hord (firstHitOffset_mono I p)
  have hmap := idealCentralMeasure_cond_map_decodeTail I hΛ hpos hord p
  have hnull_emp : offsetLatticeBernoulliMeasure hΛ (firstHitOffset I p) (empFreqSet Λ)ᶜ = 0 :=
    measure_compl_empFreqSet_eq_zero hfreq
  rw [← hmap, Measure.map_apply (measurable_decodeTail I p.1.1) (measurableSet_empFreqSet Λ).compl,
    cond_apply (measurableSet_prefixCyl p.1.2), mul_eq_zero] at hnull_emp
  have hinv_ne : (idealCentralMeasure I hΛ (prefixCyl p.1.2))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  have hnull_pre :
      idealCentralMeasure I hΛ (prefixCyl p.1.2 ∩ decodeTail I p.1.1 ⁻¹' (empFreqSet Λ)ᶜ) = 0 :=
    hnull_emp.resolve_left hinv_ne
  refine measure_mono_null ?_ hnull_pre
  rintro x ⟨hxBad, hx_cyl, hxI⟩
  refine ⟨hx_cyl, fun hmem ↦ hxBad ?_⟩
  exact (hasChainFreq_rayChain_iff_empFreq hx_cyl hxI c _).mpr
    (mem_empFreqSet.mp hmem (OrderDual.toDual c))

end ErgodicityAndSpectrum

/-! ### 2. Necessity and tail-decoding bridges for ideal-central measures -/

section NecessityAndBridges

/-- Any ideal-central probability measure assigns strictly positive probability to at least one
First-Hit cylinder `prefixCyl p.1.2`. -/
theorem exists_firstHitCode_measure_pos_of_isProbability {d : ℕ}
    {I : MinOneIdealPoset (Fin d → ℕ)} {μ : Measure (ℕ → Fin d → ℕ)}
    [IsProbabilityMeasure μ] (hcent : IsIdealCentral I.1 μ) :
    ∃ p : FirstHitCode I, 0 < μ (prefixCyl p.1.2) := by
  by_contra! hle
  have hzero : ∀ p : FirstHitCode I, μ (prefixCyl p.1.2 ∩ IdealNumberingSeq I.1) = 0 := fun p ↦
    le_antisymm ((measure_mono Set.inter_subset_left).trans (hle p)) zero_le
  have hI0 : μ (IdealNumberingSeq I.1) = 0 := by
    rw [← iUnion_firstHitCode_prefixCyl I]
    exact measure_iUnion_null hzero
  have hcompl : μ (IdealNumberingSeq I.1)ᶜ = 0 :=
    ((isSetCentral_iff _ μ).mp ((isIdealCentral_iff _ _).mp hcent)).1
  have hadd := measure_add_measure_compl (μ := μ) (measurableSet_idealNumberingSeq I.1)
  rw [hI0, hcompl, add_zero, measure_univ] at hadd
  exact zero_ne_one hadd

/-- Transfer of `IsIdealCentral I.1 μ` along conditioning on `prefixCyl p.1.2` and decoding
via `decodeTail I p.1.1`. -/
theorem isOffsetLatticeCentral_cond_map_decodeTail {d : ℕ}
    {I : MinOneIdealPoset (Fin d → ℕ)} {μ : Measure (ℕ → Fin d → ℕ)}
    (hcent : IsIdealCentral I.1 μ) (p : FirstHitCode I)
    [MeasurableSpace (RayIndex I)ᵒᵈ] [DiscreteMeasurableSpace (RayIndex I)ᵒᵈ] :
    IsOffsetLatticeCentral (RayIndex I)ᵒᵈ (firstHitOffset I p)
      ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1)) := by
  have hcond : μ[|prefixCyl p.1.2] = (μ (prefixCyl p.1.2))⁻¹ • μ.restrict (prefixCyl p.1.2) := by
    ext s hs
    rw [cond_apply (measurableSet_prefixCyl p.1.2), smul_apply, smul_eq_mul,
      Measure.restrict_apply hs, Set.inter_comm]
  rw [hcond, Measure.map_smul, isOffsetLatticeCentral_def, isSetCentral_iff]
  · have hbase := (isSetCentral_iff _ _).mp
      ((isOffsetLatticeCentral_def _ _ _).mp (isOffsetLatticeCentral_map_decodeTail hcent p))
    refine ⟨by simp [hbase.1], fun n w₁ w₂ hm B hB ↦ ?_⟩
    simp only [smul_apply, smul_eq_mul, hbase.2 n w₁ w₂ hm hB]
  · exact (measurable_decodeTail I p.1.1).aemeasurable

private lemma measurableSet_tendsto_prefixCount {P : Type*} [MeasurableSpace P]
    [MeasurableSingletonClass P] (a : P) (r : ℝ) :
    MeasurableSet { y : ℕ → P |
      Tendsto (fun n : ℕ ↦ (prefixCount y n a : ℝ) / n) atTop (𝓝 r) } := by
  have hchar : { y : ℕ → P |
      Tendsto (fun n : ℕ ↦ (prefixCount y n a : ℝ) / n) atTop (𝓝 r) } =
      ⋂ k : ℕ, ⋃ M : ℕ, ⋂ n ≥ M,
        { y : ℕ → P | |(prefixCount y n a : ℝ) / n - r| ≤ 1 / ((k : ℝ) + 1) } := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      Metric.tendsto_atTop, Real.dist_eq]
    refine ⟨fun hy k ↦ (hy (1 / ((k : ℝ) + 1)) (by positivity)).imp fun M hM n hn ↦
      (hM n hn).le, fun hy ε hε ↦ ?_⟩
    let k : ℕ := Nat.ceil (1 / ε)
    obtain ⟨M, hM⟩ := hy k
    refine ⟨M, fun n hn ↦ (hM n hn).trans_lt ?_⟩
    have hk : 1 / ε < (k : ℝ) + 1 := (Nat.le_ceil (1 / ε)).trans_lt (lt_add_one _)
    exact (div_lt_iff₀ (by positivity)).mpr (((div_lt_iff₀ hε).mp hk).trans_eq (mul_comm _ _))
  rw [hchar]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun M ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hcnt : Measurable fun y : ℕ → P ↦ (prefixCount y n a : ℝ) :=
    (measurable_from_top (α := ℕ) (β := ℝ)).comp (measurable_prefixCount' n a)
  exact measurableSet_le (continuous_abs.measurable.comp ((hcnt.div_const _).sub measurable_const))
    measurable_const

private lemma chainPrefixCount_add_eq {P : Type*} (x : ℕ → P) (k m : ℕ) (L : Set P) :
    chainPrefixCount x (k + m) L =
      chainPrefixCount x k L + chainPrefixCount (shiftTail k x) m L := by
  classical
  have hsucc : ∀ (y : ℕ → P) (n : ℕ),
      chainPrefixCount y (n + 1) L = chainPrefixCount y n L + if y n ∈ L then 1 else 0 := by
    intro y n
    rw [chainPrefixCount_def, chainPrefixCount_def, Finset.range_add_one, Finset.filter_insert]
    split_ifs <;> simp
  induction m with
  | zero => simp [chainPrefixCount_def]
  | succ m ih =>
    rw [← Nat.add_assoc, hsucc, ih, hsucc (shiftTail k x) m, shiftTail_apply, Nat.add_assoc]

private lemma chainPrefixCount_div_nonneg {P : Type*} (x : ℕ → P) (n : ℕ) (L : Set P) :
    (0 : ℝ) ≤ (chainPrefixCount x n L : ℝ) / n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma chainPrefixCount_div_le_one {P : Type*} (x : ℕ → P) (n : ℕ) (L : Set P) :
    (chainPrefixCount x n L : ℝ) / n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (chainPrefixCount_le x n L))

private lemma tendsto_chainPrefixCount_add_sub {P : Type*} (x : ℕ → P) (k : ℕ) (L : Set P) :
    Tendsto
      (fun m : ℕ ↦
        (chainPrefixCount x (k + m) L : ℝ) / ((k + m : ℕ) : ℝ) -
          (chainPrefixCount (shiftTail k x) m L : ℝ) / (m : ℝ))
      atTop (𝓝 0) := by
  let C : ℝ := (chainPrefixCount x k L : ℝ) + (k : ℝ)
  have hbound : ∀ m : ℕ, 1 ≤ m →
      ‖(chainPrefixCount x (k + m) L : ℝ) / ((k + m : ℕ) : ℝ) -
        (chainPrefixCount (shiftTail k x) m L : ℝ) / (m : ℝ)‖ ≤ C / (m : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hkm_pos : (0 : ℝ) < (k : ℝ) + (m : ℝ) := by positivity
    rw [Real.norm_eq_abs, chainPrefixCount_add_eq x k m L, Nat.cast_add, Nat.cast_add]
    have hdiff :
        ((chainPrefixCount x k L : ℝ) + (chainPrefixCount (shiftTail k x) m L : ℝ)) /
            ((k : ℝ) + (m : ℝ)) -
          (chainPrefixCount (shiftTail k x) m L : ℝ) / (m : ℝ) =
        ((chainPrefixCount x k L : ℝ) -
          (k : ℝ) * ((chainPrefixCount (shiftTail k x) m L : ℝ) / (m : ℝ))) /
            ((k : ℝ) + (m : ℝ)) := by
      field_simp; ring
    rw [hdiff, abs_div, abs_of_pos hkm_pos]
    have hu_le : (chainPrefixCount (shiftTail k x) m L : ℝ) / (m : ℝ) ≤ 1 :=
      chainPrefixCount_div_le_one (shiftTail k x) m L
    have hu_nn : 0 ≤ (chainPrefixCount (shiftTail k x) m L : ℝ) / (m : ℝ) :=
      chainPrefixCount_div_nonneg (shiftTail k x) m L
    have hnum :
        |(chainPrefixCount x k L : ℝ) -
          (k : ℝ) * ((chainPrefixCount (shiftTail k x) m L : ℝ) / (m : ℝ))| ≤ C := by
      rw [abs_le]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hck_nn : (0 : ℝ) ≤ (chainPrefixCount x k L : ℝ) := Nat.cast_nonneg _
      constructor <;> dsimp [C] <;> nlinarith
    exact (div_le_div_of_nonneg_right hnum hkm_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hm_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  refine squeeze_zero_norm' (a := fun m : ℕ ↦ C / (m : ℝ)) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact hbound m hm

private theorem hasChainFreq_shiftTail_iff {P : Type*} (x : ℕ → P) (L : Set P) (r : ℝ)
    (k : ℕ) :
    HasChainFreq x L r ↔ HasChainFreq (shiftTail k x) L r := by
  have hsub := tendsto_chainPrefixCount_add_sub x k L
  constructor
  · intro hx
    rw [hasChainFreq_iff] at hx ⊢
    have hshift :
        Tendsto (fun m : ℕ ↦ (chainPrefixCount x (k + m) L : ℝ) / ((k + m : ℕ) : ℝ))
          atTop (𝓝 r) :=
      (hx.comp (tendsto_add_atTop_nat k)).congr fun m ↦ by simp [Nat.add_comm]
    simpa only [sub_zero, sub_sub_cancel] using hshift.sub hsub
  · intro hxs
    rw [hasChainFreq_iff] at hxs ⊢
    have hadd :
        Tendsto (fun m : ℕ ↦ (chainPrefixCount x (k + m) L : ℝ) / ((k + m : ℕ) : ℝ))
          atTop (𝓝 r) := by
      simpa only [zero_add, sub_add_cancel] using hsub.add hxs
    rw [← tendsto_add_atTop_iff_nat k]
    exact hadd.congr fun m ↦ by simp [Nat.add_comm]

private lemma measurableSet_hasChainFreq {P : Type*} [Countable P] [MeasurableSpace P]
    [MeasurableSingletonClass P] (L : Set P) (r : ℝ) :
    MeasurableSet { x : ℕ → P | HasChainFreq x L r } := by
  have hL_meas : MeasurableSet L := (Set.to_countable L).measurableSet
  have hcnt_meas : ∀ n : ℕ, Measurable fun x : ℕ → P ↦ (chainPrefixCount x n L : ℝ) := by
    intro n
    classical
    have hnat : Measurable fun x : ℕ → P ↦ chainPrefixCount x n L := by
      rw [show (fun x : ℕ → P ↦ chainPrefixCount x n L) =
          fun x ↦ ∑ k ∈ Finset.range n, if x k ∈ L then (1 : ℕ) else 0 from
        funext fun x ↦ by rw [chainPrefixCount_def, Finset.card_filter]]
      refine Finset.measurable_sum _ fun k _ ↦
        Measurable.ite ?_ measurable_const measurable_const
      exact (measurable_pi_apply k) hL_meas
    exact (measurable_from_top (α := ℕ) (β := ℝ)).comp hnat
  have hchar : { x : ℕ → P | HasChainFreq x L r } =
      ⋂ k : ℕ, ⋃ M : ℕ, ⋂ n ≥ M,
        { x : ℕ → P | |(chainPrefixCount x n L : ℝ) / n - r| ≤ 1 / ((k : ℝ) + 1) } := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, hasChainFreq_iff,
      Metric.tendsto_atTop, Real.dist_eq]
    refine ⟨fun hx k ↦ (hx (1 / ((k : ℝ) + 1)) (by positivity)).imp fun M hM n hn ↦
      (hM n hn).le, fun hx ε hε ↦ ?_⟩
    let k : ℕ := Nat.ceil (1 / ε)
    obtain ⟨M, hM⟩ := hx k
    refine ⟨M, fun n hn ↦ (hM n hn).trans_lt ?_⟩
    have hk : 1 / ε < (k : ℝ) + 1 := (Nat.le_ceil (1 / ε)).trans_lt (lt_add_one _)
    exact (div_lt_iff₀ (by positivity)).mpr (((div_lt_iff₀ hε).mp hk).trans_eq (mul_comm _ _))
  rw [hchar]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun M ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_le
    (continuous_abs.measurable.comp (((hcnt_meas n).div_const _).sub measurable_const))
    measurable_const

private theorem measurableSet_tail_hasChainFreq {P : Type*} [Countable P]
    [MeasurableSpace P] [MeasurableSingletonClass P] (L : Set P) (r : ℝ) :
    MeasurableSet[tailSigma P] { x : ℕ → P | HasChainFreq x L r } := by
  rw [tailSigma_def, MeasurableSpace.measurableSet_iInf]
  intro k
  refine ⟨{ x : ℕ → P | HasChainFreq x L r }, measurableSet_hasChainFreq L r, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact (hasChainFreq_shiftTail_iff x L r k).symm

/-- Canonical chain spectrum of a measure `μ` on `ℕ → Fin d → ℕ` along `rayChain I` (equal to
`lam` whenever `HasChainSpectrum μ (rayChain I) lam` and `[IsProbabilityMeasure μ]`). -/
def idealChainSpectrum {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (μ : Measure (ℕ → Fin d → ℕ)) : RayIndex I → ℝ :=
  let _ := Classical.propDecidable (∃ lam : RayIndex I → ℝ, HasChainSpectrum μ (rayChain I) lam)
  if h : ∃ lam : RayIndex I → ℝ, HasChainSpectrum μ (rayChain I) lam then h.choose else 0

/-- If `[IsProbabilityMeasure μ]` and `HasChainSpectrum μ (rayChain I) lam`, then
`idealChainSpectrum I μ = lam`. -/
theorem idealChainSpectrum_eq_of_hasChainSpectrum {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {μ : Measure (ℕ → Fin d → ℕ)} [IsProbabilityMeasure μ]
    {lam : RayIndex I → ℝ} (hlam : HasChainSpectrum μ (rayChain I) lam) :
    idealChainSpectrum I μ = lam := by
  classical
  have hex : ∃ lam' : RayIndex I → ℝ, HasChainSpectrum μ (rayChain I) lam' := ⟨lam, hlam⟩
  rw [idealChainSpectrum, dite_eq_left hex]
  funext c
  obtain ⟨x, hx1, hx2⟩ :=
    ((hasChainSpectrum_def μ (rayChain I) _).mp hex.choose_spec c).and
      ((hasChainSpectrum_def μ (rayChain I) lam).mp hlam c) |>.exists
  rw [hasChainFreq_iff] at hx1 hx2
  exact tendsto_nhds_unique hx1 hx2

/-- Every tail-ergodic ideal-central probability measure `μ` has chain spectrum
`idealChainSpectrum I μ` along `rayChain I`. -/
theorem hasChainSpectrum_idealChainSpectrum_of_isIdealCentral_isTailErgodic {d : ℕ}
    (I : MinOneIdealPoset (Fin d → ℕ)) {μ : Measure (ℕ → Fin d → ℕ)}
    [IsProbabilityMeasure μ] (hcent : IsIdealCentral I.1 μ) (herg : IsTailErgodic μ) :
    HasChainSpectrum μ (rayChain I) (idealChainSpectrum I μ) := by
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨p, hp_pos⟩ := exists_firstHitCode_measure_pos_of_isProbability hcent
  have hcond_prob : IsProbabilityMeasure (μ[|prefixCyl p.1.2]) :=
    cond_isProbabilityMeasure_of_finite hp_pos.ne' (measure_ne_top μ _)
  have hmap_prob : IsProbabilityMeasure ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1)) :=
    ⟨by rw [Measure.map_apply (measurable_decodeTail I p.1.1) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hmap_cent := isOffsetLatticeCentral_cond_map_decodeTail hcent p
  have hmap_erg := isTailErgodic_map_decodeTail herg p hp_pos (measure_ne_top μ _)
  obtain ⟨Λ, hΛ⟩ := exists_hasEmpiricalFreqs_of_isOffsetLatticeCentral_isTailErgodic
    (firstHitOffset_mono I p) hmap_cent hmap_erg
  let lam : RayIndex I → ℝ := fun c ↦ Λ (OrderDual.toDual c)
  have hspec : HasChainSpectrum μ (rayChain I) lam := by
    rw [hasChainSpectrum_def]
    intro c
    let S : Set (ℕ → Fin d → ℕ) := { x | HasChainFreq x (rayChain I c) (lam c) }
    have hS_tail : MeasurableSet[tailSigma (Fin d → ℕ)] S :=
      measurableSet_tail_hasChainFreq (rayChain I c) (lam c)
    have hS_meas : MeasurableSet S := by
      rw [tailSigma_def] at hS_tail
      exact (iInf_le (fun n ↦ MeasurableSpace.comap (shiftTail n) inferInstance) 0).trans
        (measurable_shiftTail 0).comap_le S hS_tail
    let T : Set (ℕ → (RayIndex I)ᵒᵈ) :=
      { r | ¬ Tendsto (fun n : ℕ ↦ (prefixCount r n (OrderDual.toDual c) : ℝ) / n)
        atTop (𝓝 (lam c)) }
    have hT_meas : MeasurableSet T :=
      (measurableSet_tendsto_prefixCount (OrderDual.toDual c) (lam c)).compl
    have hnull_T : (μ[|prefixCyl p.1.2]) (decodeTail I p.1.1 ⁻¹' T) = 0 := by
      have hfreq_c : ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1)) T = 0 :=
        ae_iff.mp ((hasEmpiricalFreqs_iff _ Λ).mp hΛ (OrderDual.toDual c))
      rwa [Measure.map_apply (measurable_decodeTail I p.1.1) hT_meas] at hfreq_c
    have hnull_I : (μ[|prefixCyl p.1.2]) (IdealNumberingSeq I.1)ᶜ = 0 := by
      have hcompl : μ (IdealNumberingSeq I.1)ᶜ = 0 :=
        ((isSetCentral_iff _ μ).mp ((isIdealCentral_iff _ _).mp hcent)).1
      rw [cond_apply (measurableSet_prefixCyl p.1.2),
        measure_mono_null Set.inter_subset_right hcompl, mul_zero]
    have hnull_cyl : (μ[|prefixCyl p.1.2]) (prefixCyl p.1.2)ᶜ = 0 := by
      rw [cond_apply (measurableSet_prefixCyl p.1.2), Set.inter_compl_self, measure_empty,
        mul_zero]
    have hsub_compl :
        Sᶜ ⊆ (prefixCyl p.1.2)ᶜ ∪ (IdealNumberingSeq I.1)ᶜ ∪ decodeTail I p.1.1 ⁻¹' T := by
      intro x hx
      by_cases hxc : x ∈ prefixCyl p.1.2
      · by_cases hxI : x ∈ IdealNumberingSeq I.1
        · right
          change x ∉ S at hx
          simp only [S, Set.mem_ofPred_eq] at hx
          rw [hasChainFreq_rayChain_iff_empFreq hxc hxI c (lam c)] at hx
          exact hx
        · exact Or.inl (Or.inr hxI)
      · exact Or.inl (Or.inl hxc)
    have hcond_compl : (μ[|prefixCyl p.1.2]) Sᶜ = 0 :=
      measure_mono_null hsub_compl
        (measure_union_null (measure_union_null hnull_cyl hnull_I) hnull_T)
    have hS_ne_zero : μ S ≠ 0 := fun hzero ↦ by
      have hcond_S : (μ[|prefixCyl p.1.2]) S = 0 := by
        rw [cond_apply (measurableSet_prefixCyl p.1.2),
          measure_mono_null Set.inter_subset_right hzero, mul_zero]
      have hadd := measure_add_measure_compl (μ := μ[|prefixCyl p.1.2]) hS_meas
      rw [hcond_S, hcond_compl, add_zero, measure_univ] at hadd
      exact zero_ne_one hadd
    have hS_one : μ S = 1 :=
      ((isTailErgodic_iff μ).mp herg S hS_tail).resolve_left hS_ne_zero
    rw [ae_iff, show { x | ¬ HasChainFreq x (rayChain I c) (lam c) } = Set.univ \ S by
      ext x; simp [S]]
    exact measure_sdiff_eq_zero_of_inter_eq hS_meas (measure_ne_top μ _)
      (by rw [Set.univ_inter, hS_one, measure_univ])
  have hex : ∃ lam' : RayIndex I → ℝ, HasChainSpectrum μ (rayChain I) lam' := ⟨lam, hspec⟩
  rw [idealChainSpectrum, dite_eq_left hex]
  exact hex.choose_spec

/-- Existence of a chain spectrum along `rayChain I` for any tail-ergodic ideal-central
probability measure `μ`. -/
theorem exists_hasChainSpectrum_of_isIdealCentral_isTailErgodic {d : ℕ}
    (I : MinOneIdealPoset (Fin d → ℕ)) {μ : Measure (ℕ → Fin d → ℕ)}
    [IsProbabilityMeasure μ] (hcent : IsIdealCentral I.1 μ) (herg : IsTailErgodic μ) :
    ∃ lam : RayIndex I → ℝ, HasChainSpectrum μ (rayChain I) lam :=
  ⟨idealChainSpectrum I μ,
    hasChainSpectrum_idealChainSpectrum_of_isIdealCentral_isTailErgodic I hcent herg⟩

private theorem hasEmpiricalFreqs_map_decodeTail_of_hasChainSpectrum {d : ℕ}
    {I : MinOneIdealPoset (Fin d → ℕ)} {μ : Measure (ℕ → Fin d → ℕ)}
    (hcent : IsIdealCentral I.1 μ) {lam : RayIndex I → ℝ}
    (hspec : HasChainSpectrum μ (rayChain I) lam) (p : FirstHitCode I)
    [m : MeasurableSpace (RayIndex I)ᵒᵈ] [instD : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ] :
    HasEmpiricalFreqs ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1))
      fun d' ↦ lam (OrderDual.ofDual d') := by
  have hm_top : m = ⊤ := MeasurableSpace.ext fun s ↦
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top, fun _ ↦ .of_discrete⟩
  clear instD; subst hm_top
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  rw [hasEmpiricalFreqs_iff]
  intro d'
  let c := OrderDual.ofDual d'
  let S : Set (ℕ → (RayIndex I)ᵒᵈ) :=
    { r | ¬ Tendsto (fun n : ℕ ↦ (prefixCount r n d' : ℝ) / n) atTop (𝓝 (lam c)) }
  have hS_meas : MeasurableSet S := (measurableSet_tendsto_prefixCount d' (lam c)).compl
  rw [ae_iff, Measure.map_apply (measurable_decodeTail I p.1.1) hS_meas,
    cond_apply (measurableSet_prefixCyl p.1.2)]
  have hsub : prefixCyl p.1.2 ∩ decodeTail I p.1.1 ⁻¹' S ⊆
      (IdealNumberingSeq I.1)ᶜ ∪
        { x : ℕ → Fin d → ℕ | ¬ HasChainFreq x (rayChain I c) (lam c) } := by
    rintro x ⟨hx_cyl, hxS⟩
    by_cases hxI : x ∈ IdealNumberingSeq I.1
    · right
      change ¬ HasChainFreq x (rayChain I c) (lam c)
      rw [hasChainFreq_rayChain_iff_empFreq hx_cyl hxI c (lam c)]
      simpa [S, c] using hxS
    · exact Or.inl hxI
  have hnull1 : μ (IdealNumberingSeq I.1)ᶜ = 0 :=
    ((isSetCentral_iff _ μ).mp ((isIdealCentral_iff _ _).mp hcent)).1
  have hnull2 : μ { x : ℕ → Fin d → ℕ | ¬ HasChainFreq x (rayChain I c) (lam c) } = 0 :=
    ae_iff.mp ((hasChainSpectrum_def μ (rayChain I) lam).mp hspec c)
  rw [measure_mono_null hsub (measure_union_null hnull1 hnull2), mul_zero]

private theorem isProbabilityVector_and_antitone_of_isIdealCentral_hasChainSpectrum {d : ℕ}
    {I : MinOneIdealPoset (Fin d → ℕ)} {μ : Measure (ℕ → Fin d → ℕ)}
    [IsProbabilityMeasure μ] (hcent : IsIdealCentral I.1 μ) {lam : RayIndex I → ℝ}
    (hspec : HasChainSpectrum μ (rayChain I) lam) :
    IsProbabilityVector (fun d' : (RayIndex I)ᵒᵈ ↦ lam (OrderDual.ofDual d')) ∧ Antitone lam := by
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨p, hp_pos⟩ := exists_firstHitCode_measure_pos_of_isProbability hcent
  have : IsProbabilityMeasure (μ[|prefixCyl p.1.2]) :=
    cond_isProbabilityMeasure_of_finite hp_pos.ne' (measure_ne_top μ _)
  have : IsProbabilityMeasure ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1)) :=
    ⟨by rw [Measure.map_apply (measurable_decodeTail I p.1.1) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hcent_map := isOffsetLatticeCentral_cond_map_decodeTail hcent p
  have hfreq_map := hasEmpiricalFreqs_map_decodeTail_of_hasChainSpectrum hcent hspec p
  refine ⟨isProbabilityVector_of_hasEmpiricalFreqs hfreq_map, fun c₁ c₂ hle ↦ ?_⟩
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hdual : OrderDual.toDual c₂ < OrderDual.toDual c₁ := hlt
    exact le_of_lt_of_offsetLatticeCentral_hasEmpiricalFreqs hcent_map hfreq_map hdual

private theorem agreesWithOrder_of_nondegenerate_isIdealCentral_hasChainSpectrum {d : ℕ}
    {I : MinOneIdealPoset (Fin d → ℕ)} {μ : Measure (ℕ → Fin d → ℕ)}
    [IsProbabilityMeasure μ] (hcent : IsIdealCentral I.1 μ) {lam : RayIndex I → ℝ}
    (hspec : HasChainSpectrum μ (rayChain I) lam) (hinj : IsNondegenerateSpectrum lam) :
    AgreesWithOrder fun d' : (RayIndex I)ᵒᵈ ↦ lam (OrderDual.ofDual d') := by
  have hanti := (isProbabilityVector_and_antitone_of_isIdealCentral_hasChainSpectrum hcent hspec).2
  rw [agreesWithOrder_iff]
  intro a b hba
  have hlt : OrderDual.ofDual a < OrderDual.ofDual b := hba
  exact lt_of_le_of_ne (hanti hlt.le) fun heq ↦
    hlt.ne ((isNondegenerateSpectrum_iff lam).mp hinj heq.symm)

/-- Any tail-ergodic ideal-central measure `μ` transfers under conditioning on `prefixCyl p.1.2`
and `decodeTail I p.1.1` to a measure with empirical frequencies
`fun d' ↦ idealChainSpectrum I μ (OrderDual.ofDual d')`. -/
theorem hasEmpiricalFreqs_map_decodeTail_of_isIdealCentral_isTailErgodic {d : ℕ}
    {I : MinOneIdealPoset (Fin d → ℕ)} {μ : Measure (ℕ → Fin d → ℕ)}
    [IsProbabilityMeasure μ] (hcent : IsIdealCentral I.1 μ) (herg : IsTailErgodic μ)
    (p : FirstHitCode I)
    [MeasurableSpace (RayIndex I)ᵒᵈ] [DiscreteMeasurableSpace (RayIndex I)ᵒᵈ] :
    HasEmpiricalFreqs ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1))
      fun d' ↦ idealChainSpectrum I μ (OrderDual.ofDual d') :=
  hasEmpiricalFreqs_map_decodeTail_of_hasChainSpectrum hcent
    (hasChainSpectrum_idealChainSpectrum_of_isIdealCentral_isTailErgodic I hcent herg) p

/-- Any tail-ergodic ideal-central probability measure `μ` has `idealChainSpectrum I μ` forming a
probability vector that is antitone along `RayIndex I`. -/
theorem isProbabilityVector_and_antitone_idealChainSpectrum_of_isIdealCentral_isTailErgodic
    {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) {μ : Measure (ℕ → Fin d → ℕ)}
    [IsProbabilityMeasure μ] (hcent : IsIdealCentral I.1 μ) (herg : IsTailErgodic μ) :
    IsProbabilityVector
        (fun d' : (RayIndex I)ᵒᵈ ↦ idealChainSpectrum I μ (OrderDual.ofDual d')) ∧
      Antitone (idealChainSpectrum I μ) :=
  isProbabilityVector_and_antitone_of_isIdealCentral_hasChainSpectrum hcent
    (hasChainSpectrum_idealChainSpectrum_of_isIdealCentral_isTailErgodic I hcent herg)

/-- Under nondegeneracy (`IsNondegenerateSpectrum (idealChainSpectrum I μ)`), the canonical chain
spectrum of a tail-ergodic ideal-central probability measure strictly agrees with the dual order on
`RayIndex I`. -/
theorem agreesWithOrder_idealChainSpectrum_of_nondegenerate {d : ℕ}
    (I : MinOneIdealPoset (Fin d → ℕ)) {μ : Measure (ℕ → Fin d → ℕ)}
    [IsProbabilityMeasure μ] (hcent : IsIdealCentral I.1 μ) (herg : IsTailErgodic μ)
    (hinj : IsNondegenerateSpectrum (idealChainSpectrum I μ)) :
    AgreesWithOrder fun d' : (RayIndex I)ᵒᵈ ↦ idealChainSpectrum I μ (OrderDual.ofDual d') :=
  agreesWithOrder_of_nondegenerate_isIdealCentral_hasChainSpectrum hcent
    (hasChainSpectrum_idealChainSpectrum_of_isIdealCentral_isTailErgodic I hcent herg) hinj

/-- Under `AgreesWithOrder`, any tail-ergodic ideal-central probability measure assigns strictly
positive frequency `0 < idealChainSpectrum I μ c` to every ray `c : RayIndex I`. -/
theorem forall_pos_idealChainSpectrum_of_isIdealCentral_isTailErgodic {d : ℕ}
    (I : MinOneIdealPoset (Fin d → ℕ)) {μ : Measure (ℕ → Fin d → ℕ)}
    [IsProbabilityMeasure μ] (hcent : IsIdealCentral I.1 μ) (herg : IsTailErgodic μ)
    (hord : AgreesWithOrder fun d' : (RayIndex I)ᵒᵈ ↦ idealChainSpectrum I μ (OrderDual.ofDual d'))
      :
    ∀ c : RayIndex I, 0 < idealChainSpectrum I μ c := by
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨p, hp_pos⟩ := exists_firstHitCode_measure_pos_of_isProbability hcent
  have : IsProbabilityMeasure (μ[|prefixCyl p.1.2]) :=
    cond_isProbabilityMeasure_of_finite hp_pos.ne' (measure_ne_top μ _)
  have : IsProbabilityMeasure ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1)) :=
    ⟨by rw [Measure.map_apply (measurable_decodeTail I p.1.1) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hcent_map := isOffsetLatticeCentral_cond_map_decodeTail hcent p
  have herg_map := isTailErgodic_map_decodeTail herg p hp_pos (measure_ne_top μ _)
  have hfreq_map := hasEmpiricalFreqs_map_decodeTail_of_isIdealCentral_isTailErgodic hcent herg p
  have hemp_eq :
      empiricalFreq ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1)) =
        fun d' ↦ idealChainSpectrum I μ (OrderDual.ofDual d') :=
    empiricalFreq_eq_of_hasEmpiricalFreqs hfreq_map
  let Λ : (RayIndex I)ᵒᵈ → ℝ := empiricalFreq ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1))
  have hΛ : IsProbabilityVector Λ :=
    isProbabilityVector_empiricalFreq_of_isOffsetLatticeCentral (firstHitOffset_mono I p)
      hcent_map herg_map
  have hord_emp : AgreesWithOrder Λ := by
    dsimp [Λ]; rw [hemp_eq]; exact hord
  have heq_map :
      ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1)) =
        offsetLatticeBernoulliMeasure hΛ (firstHitOffset I p) :=
    eq_offsetLatticeBernoulliMeasure_of_isOffsetLatticeCentral_isTailErgodic
      (firstHitOffset_mono I p) hcent_map herg_map hord_emp
  intro c
  by_contra! hle
  let d' : (RayIndex I)ᵒᵈ := OrderDual.toDual c
  have hzero : Λ d' = 0 := le_antisymm (by
    change empiricalFreq ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1)) d' ≤ 0
    rw [hemp_eq]; exact hle) (hΛ.nonneg d')
  let E : Set (ℕ → (RayIndex I)ᵒᵈ) := { r | ∃ m : ℕ, r m = d' }
  have hE_eq : E = ⋃ m : ℕ, (shiftTail m) ⁻¹' prefixCyl (fun _ : Fin 1 ↦ d') := by
    ext r; simp only [E, Set.mem_iUnion, Set.mem_preimage, mem_prefixCyl, shiftTail_apply,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, fun _ ↦ by simpa using hm⟩,
      fun ⟨m, hm⟩ ↦ ⟨m, by simpa using hm 0⟩⟩
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact MeasurableSet.iUnion fun m ↦ (measurable_shiftTail m) (measurableSet_prefixCyl _)
  have hbern_E : bernoulliSeqMeasure hΛ E = 0 := by
    rw [hE_eq]
    refine measure_iUnion_null fun m ↦ ?_
    have hpre_eq : (shiftTail m) ⁻¹' prefixCyl (fun _ : Fin 1 ↦ d') =
        Set.pi ({m} : Finset ℕ) (fun _ ↦ ({d'} : Set (RayIndex I)ᵒᵈ)) := by
      ext r; simp [mem_prefixCyl, shiftTail_apply]
    rw [hpre_eq, bernoulliSeqMeasure_def, Measure.infinitePi_pi (X := fun _ : ℕ ↦ (RayIndex I)ᵒᵈ)
        (μ := fun _ : ℕ ↦ (bernoulliProbMeasure hΛ : Measure (RayIndex I)ᵒᵈ))
        (s := {m}) (fun _ _ ↦ measurableSet_singleton d'),
      Finset.prod_singleton, bernoulliProbMeasure_singleton, hzero, ENNReal.ofReal_zero]
  have hlat_E : offsetLatticeBernoulliMeasure hΛ (firstHitOffset I p) E = 0 := by
    rw [offsetLatticeBernoulliMeasure_apply, measure_mono_null Set.inter_subset_right hbern_E,
      mul_zero]
  have hmap_E : ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1)) E = 0 := by
    rw [heq_map, hlat_E]
  rw [Measure.map_apply (measurable_decodeTail I p.1.1) hE_meas] at hmap_E
  have hsub : prefixCyl p.1.2 ∩ IdealNumberingSeq I.1 ⊆ decodeTail I p.1.1 ⁻¹' E := by
    intro x ⟨hx_cyl, hxI⟩
    obtain ⟨m, hm⟩ := (decodeTail_mem_of_mem_idealNumberingSeq hx_cyl hxI).2 d' |>.nonempty
    exact ⟨m, hm⟩
  have hcond_full : (μ[|prefixCyl p.1.2]) (prefixCyl p.1.2 ∩ IdealNumberingSeq I.1) = 1 := by
    have hcompl : μ (IdealNumberingSeq I.1)ᶜ = 0 :=
      ((isSetCentral_iff _ μ).mp ((isIdealCentral_iff _ _).mp hcent)).1
    rw [cond_apply (measurableSet_prefixCyl p.1.2),
      show prefixCyl p.1.2 ∩ (prefixCyl p.1.2 ∩ IdealNumberingSeq I.1) =
        prefixCyl p.1.2 ∩ IdealNumberingSeq I.1 by ext x; simp,
      measure_inter_conull hcompl, ENNReal.inv_mul_cancel hp_pos.ne' (measure_ne_top μ _)]
  have h1 : (μ[|prefixCyl p.1.2]) (prefixCyl p.1.2 ∩ IdealNumberingSeq I.1) ≤ 0 :=
    hmap_E ▸ measure_mono hsub
  rw [hcond_full] at h1
  exact not_le_of_gt zero_lt_one h1

end NecessityAndBridges

end Papers.arxiv_2210_08543
