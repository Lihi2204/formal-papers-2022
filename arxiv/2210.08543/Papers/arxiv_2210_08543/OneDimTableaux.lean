module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.NatProdIdeals
public import Papers.arxiv_2210_08543.OneDimIdealSpectrum
public import Mathlib.Order.Sum.Order

import Mathlib.Data.Finset.Sort

/-!
# Theorem 1, Component Reduction, `d = 2` Specialization, and Example (c) (`arXiv:2210.08543`)

Lean 4 formalization of the culminating results of Section 1 of A. M. Vershik, *One-dimensional
central measures on numberings of ordered sets* (`arXiv:2210.08543v1`,
`main.tex`, lines 68–129, before `\end{document}`), deriving the
canonical chain spectrum `idealChainSpectrum I μ` unconditionally from `IsIdealCentral I.1 μ` and
`IsTailErgodic μ` via `OneDimIdealSpectrum.lean`, under standard Lean axioms:

1. **Theorem 1 uniqueness, classification, and counterexamples (`main.tex`, lines 118–120)**:
   `eq_idealCentralMeasure_of_isIdealCentral_isTailErgodic`,
   `eq_idealCentralMeasure_of_isIdealCentral_isTailErgodic_of_nondegenerate`,
   `existsUnique_idealCentral_of_agreesWithOrder`,
   `existsUnique_idealCentral_of_nondegenerateSpectrum`, `not_exists_idealCentral_of_eq_zero`,
   `idealCentral_agreesWithOrder_iff`, `nondegenerate_idealCentral_iff`,
   `existsUnique_idealCentral_of_subsingleton_rayIndex`,
   `exists_two_idealCentral_of_unordered_spectrum_rectStrip11`,
   and `not_exists_idealCentral_finset_zero_one_rectStrip20`.
2. **Irreducible component reduction (`main.tex`, lines 124–129)**:
   `truncatedRayChain`, `truncatedRayChain_pairwiseDisjoint`,
   `hasChainFreq_truncatedRayChain_iff`, `hasChainSpectrum_truncatedRayChain_iff`, and
   `hasChainSpectrum_truncatedRayChain_idealChainSpectrum`.
3. **Planar Young-graph (`d = 2`) specialization (`main.tex`, lines 33, 71–75, 118–120)**:
   `finTwoFunOrderIsoNatProd`, `rectStripIdealFin2`,
   `rayIndexOrderIsoFin_rectStripIdealFin2`, `rayIndexOrderIsoSum_rectStripIdealFin2`,
   `existsUnique_measure_of_finset_spectrum_rectStripIdealFin2_prod`, and
   `existsUnique_measure_of_finset_spectrum_rectStripIdealFin2`.
4. **Section 1.2 Example (c) (`main.tex`, lines 87–88)**:
   `chainFamilyFinLowerSetOrderIsoSubIdeal` and `rayIdealOrderIsoSubIdeal`.

## Formalization notes
1. Uses the non-strict `offsetLatticeSequences` repair documented in `LatticeSequences.lean`
   (`main.tex`, line 137).
2. Literal unordered-spectrum phrasing of Theorem 1 (`main.tex`, lines 118–120) is disproved by
   `exists_two_idealCentral_of_unordered_spectrum_rectStrip11` and
   `not_exists_idealCentral_finset_zero_one_rectStrip20`; Theorem 1 holds with the ideal `I` fixed
   and strictly positive ray-indexed frequencies agreeing with `(RayIndex I)ᵒᵈ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### 1. Global uniqueness and Theorem 1 on `MinOneIdealPoset (Fin d → ℕ)` -/

section Theorem1Uniqueness

private lemma map_encodeSeq_decodeTail_eq_self {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {ν : Measure (ℕ → Fin d → ℕ)} {p : FirstHitCode I}
    [MeasurableSpace (RayIndex I)ᵒᵈ] [DiscreteMeasurableSpace (RayIndex I)ᵒᵈ]
    (hfull : ν (prefixCyl p.1.2 ∩ IdealNumberingSeq I.1)ᶜ = 0) :
    (ν.map (decodeTail I p.1.1)).map (encodeSeq I p) = ν := by
  rw [Measure.map_map (measurable_encodeSeq I p) (measurable_decodeTail I p.1.1)]
  have hae : (encodeSeq I p ∘ decodeTail I p.1.1) =ᵐ[ν] id := by
    filter_upwards [ae_iff.mpr hfull] with x hx
    exact encodeSeq_decodeTail_eq hx.1 hx.2
  rw [Measure.map_congr hae, Measure.map_id]

/-- **Uniqueness of ideal-central measures (`arXiv:2210.08543`, Theorem 1)**: any tail-ergodic
ideal-central probability measure `μ` on `ℕ → Fin d → ℕ` whose canonical chain spectrum
`idealChainSpectrum I μ` agrees strictly with the dual ray order equals
`idealCentralMeasure I`. -/
theorem eq_idealCentralMeasure_of_isIdealCentral_isTailErgodic {d : ℕ}
    {I : MinOneIdealPoset (Fin d → ℕ)} {μ : Measure (ℕ → Fin d → ℕ)}
    [IsProbabilityMeasure μ] (hcent : IsIdealCentral I.1 μ) (herg : IsTailErgodic μ)
    (hord : AgreesWithOrder fun d' : (RayIndex I)ᵒᵈ ↦
      idealChainSpectrum I μ (OrderDual.ofDual d')) :
    μ = idealCentralMeasure I
      (isProbabilityVector_and_antitone_idealChainSpectrum_of_isIdealCentral_isTailErgodic
        I hcent herg).1 := by
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  let Λ : (RayIndex I)ᵒᵈ → ℝ := fun d' ↦ idealChainSpectrum I μ (OrderDual.ofDual d')
  let hΛ : IsProbabilityVector Λ :=
    (isProbabilityVector_and_antitone_idealChainSpectrum_of_isIdealCentral_isTailErgodic
      I hcent herg).1
  have hpos_ray : ∀ c : RayIndex I, 0 < idealChainSpectrum I μ c :=
    forall_pos_idealChainSpectrum_of_isIdealCentral_isTailErgodic I hcent herg hord
  have hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c := fun c ↦ hpos_ray (OrderDual.ofDual c)
  let μ₀ := idealCentralMeasure I hΛ
  have hprob₀ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_idealCentralMeasure I hΛ hpos hord
  have hcent₀ : IsIdealCentral I.1 μ₀ := isIdealCentral_idealCentralMeasure I hΛ hpos hord
  have hcompl_μ : μ (IdealNumberingSeq I.1)ᶜ = 0 :=
    ((isSetCentral_iff _ μ).mp ((isIdealCentral_iff _ _).mp hcent)).1
  have hcompl_μ₀ : μ₀ (IdealNumberingSeq I.1)ᶜ = 0 :=
    (idealCentralMeasure_idealNumberingSeq_eq_one I hΛ hpos hord).2
  let r : FirstHitCode I → ℝ≥0∞ := fun p ↦ μ (prefixCyl p.1.2) * (μ₀ (prefixCyl p.1.2))⁻¹
  have hcond_eq : ∀ p : FirstHitCode I, 0 < μ (prefixCyl p.1.2) →
      μ[|prefixCyl p.1.2] = μ₀[|prefixCyl p.1.2] := fun p hp_pos ↦ by
    have hpos₀ : 0 < μ₀ (prefixCyl p.1.2) := by
      rw [idealCentralMeasure_prefixCyl_firstHit I hΛ hpos p]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (firstHitTotalWeight_ne_top I hΛ hpos))
        (firstHitWeight_pos I hΛ hpos hord p).ne'
    have hprob_p : IsProbabilityMeasure (μ[|prefixCyl p.1.2]) :=
      cond_isProbabilityMeasure_of_finite hp_pos.ne' (measure_ne_top μ _)
    have hprob₀_p : IsProbabilityMeasure (μ₀[|prefixCyl p.1.2]) :=
      cond_isProbabilityMeasure_of_finite hpos₀.ne' (measure_ne_top μ₀ _)
    have hprob_map : IsProbabilityMeasure ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1)) :=
      ⟨by rw [Measure.map_apply (measurable_decodeTail I p.1.1) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hmap_cent := isOffsetLatticeCentral_cond_map_decodeTail hcent p
    have hmap_erg := isTailErgodic_map_decodeTail herg p hp_pos (measure_ne_top μ _)
    have hfreq_map := hasEmpiricalFreqs_map_decodeTail_of_isIdealCentral_isTailErgodic hcent herg p
    have hemp_eq : empiricalFreq ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1)) = Λ :=
      empiricalFreq_eq_of_hasEmpiricalFreqs hfreq_map
    have hord_emp :
        AgreesWithOrder (empiricalFreq ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1))) :=
      hemp_eq.symm ▸ hord
    have hmap_eq' := eq_offsetLatticeBernoulliMeasure_of_isOffsetLatticeCentral_isTailErgodic
      (firstHitOffset_mono I p) hmap_cent hmap_erg hord_emp
    have hmap_eq : (μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1) =
        offsetLatticeBernoulliMeasure hΛ (firstHitOffset I p) := by
      refine hmap_eq'.trans ?_
      have hcongr : ∀ (Λ₁ Λ₂ : (RayIndex I)ᵒᵈ → ℝ) (h₁ : IsProbabilityVector Λ₁)
          (h₂ : IsProbabilityVector Λ₂), Λ₁ = Λ₂ →
          offsetLatticeBernoulliMeasure h₁ (firstHitOffset I p) =
            offsetLatticeBernoulliMeasure h₂ (firstHitOffset I p) :=
        fun _ _ _ _ heq ↦ by subst heq; rfl
      exact hcongr _ _ _ _ hemp_eq
    have hmap₀_eq : (μ₀[|prefixCyl p.1.2]).map (decodeTail I p.1.1) =
        offsetLatticeBernoulliMeasure hΛ (firstHitOffset I p) :=
      idealCentralMeasure_cond_map_decodeTail I hΛ hpos hord p
    have hfull : ∀ (ν : Measure (ℕ → Fin d → ℕ)),
        ν (IdealNumberingSeq I.1)ᶜ = 0 →
        (ν[|prefixCyl p.1.2]) (prefixCyl p.1.2 ∩ IdealNumberingSeq I.1)ᶜ = 0 := fun ν hν ↦ by
      rw [cond_apply (measurableSet_prefixCyl p.1.2), mul_eq_zero]
      right
      refine measure_mono_null (fun x hx ↦ ?_) hν
      intro hxI
      exact hx.2 ⟨hx.1, hxI⟩
    have h1 := map_encodeSeq_decodeTail_eq_self (ν := μ[|prefixCyl p.1.2]) (hfull μ hcompl_μ)
    have h2 := map_encodeSeq_decodeTail_eq_self (ν := μ₀[|prefixCyl p.1.2]) (hfull μ₀ hcompl_μ₀)
    rw [← h1, hmap_eq, ← hmap₀_eq, h2]
  have hr_mul : ∀ p : FirstHitCode I, 0 < μ (prefixCyl p.1.2) →
      ∀ ⦃A : Set (ℕ → Fin d → ℕ)⦄, MeasurableSet A →
      μ (prefixCyl p.1.2 ∩ A) = r p * μ₀ (prefixCyl p.1.2 ∩ A) := fun p hp_pos A hA ↦ by
    have hcond_A := congrArg (fun m : Measure (ℕ → Fin d → ℕ) ↦ m A) (hcond_eq p hp_pos)
    rw [cond_apply (measurableSet_prefixCyl p.1.2),
      cond_apply (measurableSet_prefixCyl p.1.2)] at hcond_A
    have hmul := congrArg (μ (prefixCyl p.1.2) * ·) hcond_A
    rw [← mul_assoc, ENNReal.mul_inv_cancel hp_pos.ne' (measure_ne_top μ _), one_mul] at hmul
    rw [hmul]; dsimp only [r]; ring
  obtain ⟨p₁, hp₁_pos⟩ := exists_firstHitCode_measure_pos_of_isProbability hcent
  have hr_eq : ∀ p₂ : FirstHitCode I, 0 < μ (prefixCyl p₂.1.2) ∧ r p₂ = r p₁ := by
    intro p₂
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
    have hW₁_pos₀ : 0 < μ₀ (prefixCyl W₁) :=
      idealCentralMeasure_prefixCyl_valid_pos I hΛ hpos hord hW₁_valid hOK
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
    have htail_iff : ∀ y : ℕ → Fin d → ℕ,
        prependPrefix W₁ y ∈ IdealNumberingSeq I.1 ↔ prependPrefix W₂' y ∈ IdealNumberingSeq I.1 :=
      fun y ↦ by
        rw [prependPrefix_mem_idealNumberingSeq_iff (encodePrefix_mem I p₁ u₁) hV₁.1 hW₁_rng
            K.isLowerSet hV₁.2.2.2 y,
          prependPrefix_mem_idealNumberingSeq_iff (fun i ↦ encodePrefix_mem I p₂ u₂ _) hW₂'_inj
            hW₂'_rng K.isLowerSet hW₂'_mono y]
    have hcyl_eq : ∀ {ν : Measure (ℕ → Fin d → ℕ)}, IsIdealCentral I.1 ν →
        ν (prefixCyl W₁) = ν (prefixCyl W₂') := fun {ν} hν ↦ by
      have hν_compl : ν (IdealNumberingSeq I.1)ᶜ = 0 :=
        ((isSetCentral_iff _ ν).mp ((isIdealCentral_iff _ _).mp hν)).1
      have hEq := ((isSetCentral_iff _ ν).mp ((isIdealCentral_iff _ _).mp hν)).2 (p₁.1.1 + m₁)
        W₁ W₂' hmult MeasurableSet.univ
      have he1 : prefixCyl W₁ ∩ IdealNumberingSeq I.1 =
          prefixCyl W₁ ∩ shiftTail (p₁.1.1 + m₁) ⁻¹'
            (Set.univ ∩ { y | prependPrefix W₁ y ∈ IdealNumberingSeq I.1 ∧
              prependPrefix W₂' y ∈ IdealNumberingSeq I.1 }) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, true_and,
          Set.mem_ofPred_eq]
        refine ⟨fun ⟨hx1, hxI⟩ ↦ ⟨hx1, ?_, (htail_iff _).mp ?_⟩,
          fun ⟨hx1, h1', _⟩ ↦ ⟨hx1, (prependPrefix_shiftTail_eq hx1) ▸ h1'⟩⟩
        · rwa [prependPrefix_shiftTail_eq hx1]
        · rwa [prependPrefix_shiftTail_eq hx1]
      have he2 : prefixCyl W₂' ∩ IdealNumberingSeq I.1 =
          prefixCyl W₂' ∩ shiftTail (p₁.1.1 + m₁) ⁻¹'
            (Set.univ ∩ { y | prependPrefix W₁ y ∈ IdealNumberingSeq I.1 ∧
              prependPrefix W₂' y ∈ IdealNumberingSeq I.1 }) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, true_and,
          Set.mem_ofPred_eq]
        refine ⟨fun ⟨hx1, hxI⟩ ↦ ⟨hx1, (htail_iff _).mpr ?_, ?_⟩,
          fun ⟨hx1, _, h2'⟩ ↦ ⟨hx1, (prependPrefix_shiftTail_eq hx1) ▸ h2'⟩⟩
        · rwa [prependPrefix_shiftTail_eq hx1]
        · rwa [prependPrefix_shiftTail_eq hx1]
      rw [← measure_inter_conull (s := prefixCyl W₁) hν_compl,
        ← measure_inter_conull (s := prefixCyl W₂') hν_compl, he1, he2, hEq]
    have hsub₁ : prefixCyl W₁ ⊆ prefixCyl p₁.1.2 := fun x hx ↦ mem_prefixCyl.mpr fun i ↦ by
      have := mem_prefixCyl.mp hx ⟨i.1, Nat.lt_add_right m₁ i.isLt⟩
      dsimp only [W₁] at this; rwa [encodePrefix_lt I p₁ u₁ i.isLt] at this
    have hsub₂ : prefixCyl W₂' ⊆ prefixCyl p₂.1.2 := fun x hx ↦ mem_prefixCyl.mpr fun i ↦ by
      have := mem_prefixCyl.mp hx (Fin.cast hm_eq.symm ⟨i.1, Nat.lt_add_right m₂ i.isLt⟩)
      dsimp only [W₂', W₂] at this
      rw [Fin.cast_cast, Fin.cast_eq_self, encodePrefix_lt I p₂ u₂ i.isLt] at this
      exact this
    have hW₁_μ : μ (prefixCyl W₁) = r p₁ * μ₀ (prefixCyl W₁) := by
      have h' := hr_mul p₁ hp₁_pos (measurableSet_prefixCyl W₁)
      rwa [Set.inter_eq_right.mpr hsub₁] at h'
    have hr₁_pos : 0 < r p₁ := by
      have hpos₀ : 0 < μ₀ (prefixCyl p₁.1.2) := by
        rw [idealCentralMeasure_prefixCyl_firstHit I hΛ hpos p₁]
        exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (firstHitTotalWeight_ne_top I hΛ hpos))
          (firstHitWeight_pos I hΛ hpos hord p₁).ne'
      exact ENNReal.mul_pos hp₁_pos.ne' (ENNReal.inv_ne_zero.mpr (measure_ne_top μ₀ _))
    have hW₂'_pos_μ : 0 < μ (prefixCyl W₂') := by
      rw [← hcyl_eq hcent, hW₁_μ]
      exact ENNReal.mul_pos hr₁_pos.ne' hW₁_pos₀.ne'
    have hp₂_pos : 0 < μ (prefixCyl p₂.1.2) :=
      lt_of_lt_of_le hW₂'_pos_μ (measure_mono hsub₂)
    have hW₂'_μ : μ (prefixCyl W₂') = r p₂ * μ₀ (prefixCyl W₂') := by
      have h' := hr_mul p₂ hp₂_pos (measurableSet_prefixCyl W₂')
      rwa [Set.inter_eq_right.mpr hsub₂] at h'
    have hmul_eq : r p₂ * μ₀ (prefixCyl W₁) = r p₁ * μ₀ (prefixCyl W₁) := by
      calc r p₂ * μ₀ (prefixCyl W₁)
          = r p₂ * μ₀ (prefixCyl W₂') := by rw [hcyl_eq hcent₀]
        _ = μ (prefixCyl W₂') := hW₂'_μ.symm
        _ = μ (prefixCyl W₁) := (hcyl_eq hcent).symm
        _ = r p₁ * μ₀ (prefixCyl W₁) := hW₁_μ
    have hinv_cancel := congrArg (· * (μ₀ (prefixCyl W₁))⁻¹) hmul_eq
    conv_lhs at hinv_cancel =>
      rw [mul_assoc, ENNReal.mul_inv_cancel hW₁_pos₀.ne' (measure_ne_top μ₀ _), mul_one]
    conv_rhs at hinv_cancel =>
      rw [mul_assoc, ENNReal.mul_inv_cancel hW₁_pos₀.ne' (measure_ne_top μ₀ _), mul_one]
    exact ⟨hp₂_pos, hinv_cancel⟩
  have hscale : ∀ ⦃B : Set (ℕ → Fin d → ℕ)⦄, MeasurableSet B →
      μ B = r p₁ * μ₀ B := fun B hB ↦ by
    have hdisj : Pairwise (Function.onFun Disjoint
        fun p : FirstHitCode I ↦ B ∩ (prefixCyl p.1.2 ∩ IdealNumberingSeq I.1)) :=
      fun q₁ q₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        Set.disjoint_left.mp (firstHitCode_pairwiseDisjoint I (Set.mem_univ q₁) (Set.mem_univ q₂)
          hne) hx₁.2 hx₂.2
    have hpart : ∀ (ν : Measure (ℕ → Fin d → ℕ)), ν (IdealNumberingSeq I.1)ᶜ = 0 →
        ν B = ∑' p : FirstHitCode I,
          ν (prefixCyl p.1.2 ∩ (B ∩ IdealNumberingSeq I.1)) := fun ν hν ↦ by
      rw [← measure_inter_conull (s := B) hν]
      conv_lhs =>
        rw [← iUnion_firstHitCode_prefixCyl I, Set.inter_iUnion,
          measure_iUnion hdisj fun p ↦ hB.inter
            ((measurableSet_prefixCyl p.1.2).inter (measurableSet_idealNumberingSeq _))]
      exact tsum_congr fun p ↦ congrArg ν (by ext x; simp; tauto)
    rw [hpart μ hcompl_μ, hpart μ₀ hcompl_μ₀, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    rw [hr_mul p (hr_eq p).1 (hB.inter (measurableSet_idealNumberingSeq _)), (hr_eq p).2]
  have hc_one : r p₁ = 1 := by
    have h1 := hscale MeasurableSet.univ
    rwa [measure_univ, measure_univ, mul_one, eq_comm] at h1
  ext B hB
  rw [hscale hB, hc_one, one_mul]

/-- **Uniqueness of ideal-central measures (`arXiv:2210.08543`, Theorem 1, nondegenerate
spectrum)**: any tail-ergodic ideal-central probability measure `μ` on `ℕ → Fin d → ℕ` whose
canonical chain spectrum `idealChainSpectrum I μ` is nondegenerate automatically satisfies
`AgreesWithOrder` and equals `idealCentralMeasure I`. -/
theorem eq_idealCentralMeasure_of_isIdealCentral_isTailErgodic_of_nondegenerate {d : ℕ}
    {I : MinOneIdealPoset (Fin d → ℕ)} {μ : Measure (ℕ → Fin d → ℕ)}
    [IsProbabilityMeasure μ] (hcent : IsIdealCentral I.1 μ) (herg : IsTailErgodic μ)
    (hinj : IsNondegenerateSpectrum (idealChainSpectrum I μ)) :
    μ = idealCentralMeasure I
      (isProbabilityVector_and_antitone_idealChainSpectrum_of_isIdealCentral_isTailErgodic
        I hcent herg).1 :=
  eq_idealCentralMeasure_of_isIdealCentral_isTailErgodic hcent herg
    (agreesWithOrder_idealChainSpectrum_of_nondegenerate I hcent herg hinj)

/-- **Theorem 1 (`arXiv:2210.08543`, order-compatible frequencies)**: on any one-dimensional
minimal ideal `I : MinOneIdealPoset (Fin d → ℕ)`, every strictly positive probability vector `Λ`
along `RayIndex I` agreeing with the dual ray order determines a unique ideal-central tail-ergodic
probability measure on `ℕ → Fin d → ℕ` with canonical chain spectrum `Λ`. -/
theorem existsUnique_idealCentral_of_agreesWithOrder {d : ℕ}
    (I : MinOneIdealPoset (Fin d → ℕ)) {Λ : (RayIndex I)ᵒᵈ → ℝ}
    (hΛ : IsProbabilityVector Λ) (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c)
    (hord : AgreesWithOrder Λ) :
    ∃! μ : Measure (ℕ → Fin d → ℕ),
      IsProbabilityMeasure μ ∧ IsIdealCentral I.1 μ ∧ IsTailErgodic μ ∧
        idealChainSpectrum I μ = fun c ↦ Λ (OrderDual.toDual c) := by
  refine ⟨idealCentralMeasure I hΛ, ?_, ?_⟩
  · have := isProbabilityMeasure_idealCentralMeasure I hΛ hpos hord
    exact ⟨this,
      isIdealCentral_idealCentralMeasure I hΛ hpos hord,
      isTailErgodic_idealCentralMeasure I hΛ hpos hord,
      idealChainSpectrum_eq_of_hasChainSpectrum I
        (hasChainSpectrum_idealCentralMeasure I hΛ hpos hord)⟩
  · rintro μ ⟨hprob, hcent, herg, hspec⟩
    have hord' : AgreesWithOrder fun d' : (RayIndex I)ᵒᵈ ↦
        idealChainSpectrum I μ (OrderDual.ofDual d') := by
      simpa [hspec] using hord
    have hμ := eq_idealCentralMeasure_of_isIdealCentral_isTailErgodic hcent herg hord'
    refine hμ.trans ?_
    have hΛ_eq : (fun d' : (RayIndex I)ᵒᵈ ↦ idealChainSpectrum I μ (OrderDual.ofDual d')) = Λ := by
      funext d'; simp [hspec]
    have hcongr : ∀ (Λ₁ Λ₂ : (RayIndex I)ᵒᵈ → ℝ) (h₁ : IsProbabilityVector Λ₁)
        (h₂ : IsProbabilityVector Λ₂), Λ₁ = Λ₂ →
        idealCentralMeasure I h₁ = idealCentralMeasure I h₂ :=
      fun _ _ _ _ heq ↦ by subst heq; rfl
    exact hcongr _ _ _ _ hΛ_eq

/-- **Theorem 1 (`arXiv:2210.08543`, nondegenerate finite spectrum)**: every positive, antitone,
pairwise-distinct collection of ray frequencies `lam : RayIndex I → ℝ` summing to `1` determines a
unique ideal-central tail-ergodic probability measure on `ℕ → Fin d → ℕ` with canonical chain
spectrum `lam` along `rayChain I`. -/
theorem existsUnique_idealCentral_of_nondegenerateSpectrum {d : ℕ}
    (I : MinOneIdealPoset (Fin d → ℕ)) {lam : RayIndex I → ℝ}
    (hpos : ∀ c : RayIndex I, 0 < lam c) (hsum : ∑ c : RayIndex I, lam c = 1)
    (hanti : Antitone lam) (hinj : IsNondegenerateSpectrum lam) :
    ∃! μ : Measure (ℕ → Fin d → ℕ),
      IsProbabilityMeasure μ ∧ IsIdealCentral I.1 μ ∧ IsTailErgodic μ ∧
        idealChainSpectrum I μ = lam := by
  let Λ : (RayIndex I)ᵒᵈ → ℝ := fun d' ↦ lam (OrderDual.ofDual d')
  have hΛ : IsProbabilityVector Λ := by
    refine (isProbabilityVector_iff Λ).mpr ⟨fun d' ↦ (hpos (OrderDual.ofDual d')).le, ?_⟩
    exact (Equiv.sum_comp OrderDual.ofDual lam).trans hsum
  have hpos' : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c := fun c ↦ hpos (OrderDual.ofDual c)
  have hord : AgreesWithOrder Λ := by
    rw [agreesWithOrder_iff]
    intro a b hba
    have hlt : OrderDual.ofDual a < OrderDual.ofDual b := hba
    exact lt_of_le_of_ne (hanti hlt.le) fun heq ↦
      hlt.ne ((isNondegenerateSpectrum_iff lam).mp hinj heq.symm)
  exact existsUnique_idealCentral_of_agreesWithOrder I hΛ hpos' hord

/-- Zero ray frequency `lam c ≤ 0` cannot occur for any tail-ergodic ideal-central probability
measure whose spectrum agrees with the dual order on `RayIndex I`. -/
theorem not_exists_idealCentral_of_eq_zero {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {lam : RayIndex I → ℝ}
    (hord : AgreesWithOrder fun d' : (RayIndex I)ᵒᵈ ↦ lam (OrderDual.ofDual d'))
    {c₀ : RayIndex I} (hzero : lam c₀ ≤ 0) :
    ¬ ∃ μ : Measure (ℕ → Fin d → ℕ),
      IsProbabilityMeasure μ ∧ IsIdealCentral I.1 μ ∧ IsTailErgodic μ ∧
        idealChainSpectrum I μ = lam := by
  rintro ⟨μ, hprob, hcent, herg, hspec⟩
  have hord' : AgreesWithOrder fun d' : (RayIndex I)ᵒᵈ ↦
      idealChainSpectrum I μ (OrderDual.ofDual d') := by
    simpa [hspec] using hord
  have hpos := forall_pos_idealChainSpectrum_of_isIdealCentral_isTailErgodic I hcent herg hord' c₀
  rw [hspec] at hpos
  exact not_lt_of_ge hzero hpos

/-- **Theorem 1 (`arXiv:2210.08543`, order-compatible stratum)**: a probability measure `μ` on
`ℕ → Fin d → ℕ` is ideal-central, tail ergodic, and has canonical chain spectrum
`idealChainSpectrum I μ` strictly agreeing with `(RayIndex I)ᵒᵈ` if and only if
`μ = idealCentralMeasure I hΛ` for some strictly positive probability vector `Λ` agreeing strictly
with `(RayIndex I)ᵒᵈ`. -/
theorem idealCentral_agreesWithOrder_iff {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (μ : Measure (ℕ → Fin d → ℕ)) [IsProbabilityMeasure μ] :
    (IsIdealCentral I.1 μ ∧ IsTailErgodic μ ∧
        AgreesWithOrder fun d' : (RayIndex I)ᵒᵈ ↦
          idealChainSpectrum I μ (OrderDual.ofDual d')) ↔
      ∃ (Λ : (RayIndex I)ᵒᵈ → ℝ) (hΛ : IsProbabilityVector Λ),
        (∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) ∧ AgreesWithOrder Λ ∧
          μ = idealCentralMeasure I hΛ := by
  constructor
  · rintro ⟨hcent, herg, hord⟩
    refine ⟨_,
      (isProbabilityVector_and_antitone_idealChainSpectrum_of_isIdealCentral_isTailErgodic
        I hcent herg).1,
      fun d' ↦ forall_pos_idealChainSpectrum_of_isIdealCentral_isTailErgodic
        I hcent herg hord (OrderDual.ofDual d'),
      hord,
      eq_idealCentralMeasure_of_isIdealCentral_isTailErgodic hcent herg hord⟩
  · rintro ⟨Λ, hΛ, hpos, hord, rfl⟩
    have := isProbabilityMeasure_idealCentralMeasure I hΛ hpos hord
    have hspec : idealChainSpectrum I (idealCentralMeasure I hΛ) =
        fun c ↦ Λ (OrderDual.toDual c) :=
      idealChainSpectrum_eq_of_hasChainSpectrum I
        (hasChainSpectrum_idealCentralMeasure I hΛ hpos hord)
    exact ⟨isIdealCentral_idealCentralMeasure I hΛ hpos hord,
      isTailErgodic_idealCentralMeasure I hΛ hpos hord,
      by simpa [hspec] using hord⟩

/-- **Characterization of the nondegenerate 1D stratum (`arXiv:2210.08543`, Theorem 1)**: a
probability measure `μ` on `ℕ → Fin d → ℕ` is ideal-central, tail ergodic, and has nondegenerate
canonical chain spectrum `idealChainSpectrum I μ` if and only if `μ = idealCentralMeasure I hΛ`
for some strictly positive injective probability vector `Λ` agreeing strictly with `(RayIndex I)ᵒᵈ`.
-/
theorem nondegenerate_idealCentral_iff {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (μ : Measure (ℕ → Fin d → ℕ)) [IsProbabilityMeasure μ] :
    (IsIdealCentral I.1 μ ∧ IsTailErgodic μ ∧
        IsNondegenerateSpectrum (idealChainSpectrum I μ)) ↔
      ∃ (Λ : (RayIndex I)ᵒᵈ → ℝ) (hΛ : IsProbabilityVector Λ),
        Function.Injective Λ ∧ (∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) ∧ AgreesWithOrder Λ ∧
          μ = idealCentralMeasure I hΛ := by
  constructor
  · rintro ⟨hcent, herg, hinj⟩
    have hord : AgreesWithOrder fun d' : (RayIndex I)ᵒᵈ ↦
        idealChainSpectrum I μ (OrderDual.ofDual d') :=
      agreesWithOrder_idealChainSpectrum_of_nondegenerate I hcent herg hinj
    have hinjΛ : Function.Injective fun d' : (RayIndex I)ᵒᵈ ↦
        idealChainSpectrum I μ (OrderDual.ofDual d') :=
      (isNondegenerateSpectrum_iff _).mp hinj |>.comp OrderDual.ofDual.injective
    refine ⟨_,
      (isProbabilityVector_and_antitone_idealChainSpectrum_of_isIdealCentral_isTailErgodic
        I hcent herg).1,
      hinjΛ,
      fun d' ↦ forall_pos_idealChainSpectrum_of_isIdealCentral_isTailErgodic
        I hcent herg hord (OrderDual.ofDual d'),
      hord,
      eq_idealCentralMeasure_of_isIdealCentral_isTailErgodic_of_nondegenerate hcent herg hinj⟩
  · rintro ⟨Λ, hΛ, hinj, hpos, hord, rfl⟩
    have := isProbabilityMeasure_idealCentralMeasure I hΛ hpos hord
    have hspec : idealChainSpectrum I (idealCentralMeasure I hΛ) =
        fun c ↦ Λ (OrderDual.toDual c) :=
      idealChainSpectrum_eq_of_hasChainSpectrum I
        (hasChainSpectrum_idealCentralMeasure I hΛ hpos hord)
    refine ⟨isIdealCentral_idealCentralMeasure I hΛ hpos hord,
      isTailErgodic_idealCentralMeasure I hΛ hpos hord, ?_⟩
    rw [hspec, isNondegenerateSpectrum_iff]
    exact hinj.comp OrderDual.toDual.injective

/-- **Single-ray uniqueness (`arXiv:2210.08543`, Theorem 1)**: when `RayIndex I` is a
subsingleton, there is a unique tail-ergodic ideal-central probability measure on
`ℕ → Fin d → ℕ`. -/
theorem existsUnique_idealCentral_of_subsingleton_rayIndex {d : ℕ}
    (I : MinOneIdealPoset (Fin d → ℕ)) [Subsingleton (RayIndex I)] :
    ∃! μ : Measure (ℕ → Fin d → ℕ),
      IsProbabilityMeasure μ ∧ IsIdealCentral I.1 μ ∧ IsTailErgodic μ := by
  let Λ : (RayIndex I)ᵒᵈ → ℝ := fun _ ↦ 1
  have hcard : Fintype.card (RayIndex I)ᵒᵈ = 1 :=
    Fintype.card_eq_one_iff.mpr
      ⟨OrderDual.toDual (Classical.arbitrary (RayIndex I)), fun d' ↦ Subsingleton.elim _ _⟩
  have hΛ : IsProbabilityVector Λ :=
    (isProbabilityVector_iff Λ).mpr ⟨fun _ ↦ zero_le_one, by simp [Λ, hcard]⟩
  have hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c := fun _ ↦ zero_lt_one
  have hord : AgreesWithOrder Λ :=
    (agreesWithOrder_iff Λ).mpr fun a b hba ↦ absurd (Subsingleton.elim b a) hba.ne
  obtain ⟨μ₀, ⟨hprob₀, hcent₀, herg₀, _⟩, huniq⟩ :=
    existsUnique_idealCentral_of_agreesWithOrder I hΛ hpos hord
  refine ⟨μ₀, ⟨hprob₀, hcent₀, herg₀⟩, ?_⟩
  rintro μ ⟨hprob, hcent, herg⟩
  have hΛ_μ :=
    (isProbabilityVector_and_antitone_idealChainSpectrum_of_isIdealCentral_isTailErgodic
      I hcent herg).1
  have hspec : idealChainSpectrum I μ = fun c ↦ Λ (OrderDual.toDual c) := by
    funext c
    have hsum := ((isProbabilityVector_iff _).mp hΛ_μ).2
    have huniq_eq : ∀ d' : (RayIndex I)ᵒᵈ, d' = OrderDual.toDual c := fun d' ↦
      Subsingleton.elim d' (OrderDual.toDual c)
    rw [Finset.sum_eq_single (OrderDual.toDual c) (fun b _ hb ↦ absurd (huniq_eq b) hb)
      (fun hb ↦ absurd (Finset.mem_univ _) hb)] at hsum
    simpa [Λ] using hsum
  exact huniq μ ⟨hprob, hcent, herg, hspec⟩

end Theorem1Uniqueness

/-! ### 2. Irreducible component reduction (Section 1.3) -/

section ComponentReduction

/-- The truncated ray chain `rayChain I c \ overlapLowerSet I`, disjoint across all `c : RayIndex I`
after deleting the finite overlap ideal `overlapLowerSet I`. -/
def truncatedRayChain {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (c : RayIndex I) :
    Set (Fin d → ℕ) :=
  rayChain I c \ (overlapLowerSet I : Set (Fin d → ℕ))

/-- Membership characterization for `truncatedRayChain`. -/
@[simp] lemma mem_truncatedRayChain {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (c : RayIndex I) (x : Fin d → ℕ) :
    x ∈ truncatedRayChain I c ↔ x ∈ rayChain I c ∧ x ∉ overlapLowerSet I := Iff.rfl

/-- Distinct canonical rays become pairwise disjoint after deleting `overlapLowerSet I`. -/
theorem truncatedRayChain_pairwiseDisjoint {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :
    Pairwise (Function.onFun Disjoint (truncatedRayChain I)) := by
  intro c₁ c₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨hc₁, hxO⟩ ⟨hc₂, _⟩
  have hxI : x ∈ I.1 := rayChain_subset_ideal I c₁ hc₁
  exact hne ((existsUnique_rayChain_of_mem_sdiff_overlap I hxI hxO).unique hc₁ hc₂)

/-- The truncated ray chains partition `I.1 \ overlapLowerSet I`. -/
theorem iUnion_truncatedRayChain {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :
    (⋃ c : RayIndex I, truncatedRayChain I c) =
      (I.1 : Set (Fin d → ℕ)) \ (overlapLowerSet I : Set (Fin d → ℕ)) := by
  ext x
  simp only [Set.mem_iUnion, mem_truncatedRayChain, Set.mem_sdiff, SetLike.mem_coe]
  refine ⟨fun ⟨c, hxc, hxO⟩ ↦ ⟨rayChain_subset_ideal I c hxc, hxO⟩, fun ⟨hxI, hxO⟩ ↦ ?_⟩
  obtain ⟨c, hc, _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I hxI hxO
  exact ⟨c, hc, hxO⟩

/-- **Finite-overlap component invariance (`main.tex`, lines 124–129)**: for every numbering
`ψ : IdealNumbering I.1`, removing the finite overlap `overlapLowerSet I` leaves every ray
frequency unchanged. -/
theorem hasChainFreq_truncatedRayChain_iff {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (ψ : IdealNumbering I.1) (c : RayIndex I) (r : ℝ) :
    HasChainFreq ψ.val (rayChain I c) r ↔ HasChainFreq ψ.val (truncatedRayChain I c) r := by
  refine hasChainFreq_congr_symmDiff_finite ψ.val_injective ?_ ?_ r
  · exact (overlapLowerSet I).finite.subset fun x hx ↦ by
      by_contra hnot; exact hx.2 ⟨hx.1, hnot⟩
  · exact Set.finite_empty.subset fun x hx ↦ False.elim (hx.2 hx.1.1)

/-- For any ideal-central probability measure `μ` on `I`, having chain spectrum `lam` along
`rayChain I` is equivalent to having chain spectrum `lam` along the disjoint truncated rays
`truncatedRayChain I`. -/
theorem hasChainSpectrum_truncatedRayChain_iff {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {μ : Measure (ℕ → Fin d → ℕ)} (hcent : IsIdealCentral I.1 μ) (lam : RayIndex I → ℝ) :
    HasChainSpectrum μ (rayChain I) lam ↔ HasChainSpectrum μ (truncatedRayChain I) lam := by
  have hcompl : μ (IdealNumberingSeq I.1)ᶜ = 0 :=
    ((isSetCentral_iff _ μ).mp ((isIdealCentral_iff _ _).mp hcent)).1
  rw [hasChainSpectrum_def, hasChainSpectrum_def]
  refine forall_congr' fun c ↦ ?_
  have hae : IdealNumberingSeq I.1 ∈ ae μ := ae_iff.mpr hcompl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> filter_upwards [hae, h] with x hxI hx
  · obtain ⟨ψ, rfl⟩ := mem_idealNumberingSeq.mp hxI
    exact (hasChainFreq_truncatedRayChain_iff I ψ c (lam c)).mp hx
  · obtain ⟨ψ, rfl⟩ := mem_idealNumberingSeq.mp hxI
    exact (hasChainFreq_truncatedRayChain_iff I ψ c (lam c)).mpr hx

/-- Any tail-ergodic ideal-central probability measure `μ` on `I` has canonical chain spectrum
`idealChainSpectrum I μ` along the disjoint truncated rays `truncatedRayChain I`. -/
theorem hasChainSpectrum_truncatedRayChain_idealChainSpectrum {d : ℕ}
    (I : MinOneIdealPoset (Fin d → ℕ)) {μ : Measure (ℕ → Fin d → ℕ)}
    [IsProbabilityMeasure μ] (hcent : IsIdealCentral I.1 μ) (herg : IsTailErgodic μ) :
    HasChainSpectrum μ (truncatedRayChain I) (idealChainSpectrum I μ) :=
  (hasChainSpectrum_truncatedRayChain_iff I hcent (idealChainSpectrum I μ)).mp
    (hasChainSpectrum_idealChainSpectrum_of_isIdealCentral_isTailErgodic I hcent herg)

end ComponentReduction

/-! ### 3. Planar Young-graph (`d = 2`) specialization (`main.tex`, lines 33, 71–75, 118–120) -/

section PlanarYoungGraph

/-- Canonical order isomorphism identifying `Fin 2 → ℕ` with `ℕ × ℕ`. -/
def finTwoFunOrderIsoNatProd : (Fin 2 → ℕ) ≃o ℕ × ℕ where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext <;> rfl
  map_rel_iff' := by
    intro a b
    simp [Prod.le_def, Pi.le_def, Fin.forall_fin_two]

/-- Forward evaluation of `finTwoFunOrderIsoNatProd`. -/
@[simp] lemma finTwoFunOrderIsoNatProd_apply (x : Fin 2 → ℕ) :
    finTwoFunOrderIsoNatProd x = (x 0, x 1) := by rfl

/-- Inverse evaluation of `finTwoFunOrderIsoNatProd`. -/
@[simp] lemma finTwoFunOrderIsoNatProd_symm_apply (p : ℕ × ℕ) :
    finTwoFunOrderIsoNatProd.symm p = ![p.1, p.2] := by rfl

/-- Lower set in `Fin 2 → ℕ` consisting of the first `t₁` rows and `t₂` columns. -/
def finTwoRectLowerSet (t₁ t₂ : ℕ) : LowerSet (Fin 2 → ℕ) where
  carrier := { x : Fin 2 → ℕ | x 0 < t₁ ∨ x 1 < t₂ }
  lower' _ _ hxy hx := hx.imp (fun h ↦ lt_of_le_of_lt (hxy 0) h) (fun h ↦ lt_of_le_of_lt (hxy 1) h)

/-- Membership in `finTwoRectLowerSet t₁ t₂`. -/
@[simp] lemma mem_finTwoRectLowerSet {t₁ t₂ : ℕ} {x : Fin 2 → ℕ} :
    x ∈ finTwoRectLowerSet t₁ t₂ ↔ x 0 < t₁ ∨ x 1 < t₂ := Iff.rfl

private lemma isOneDimIdeal_finTwoRectLowerSet {t₁ t₂ : ℕ} (ht : (t₁, t₂) ≠ (0, 0)) :
    IsOneDimIdeal (finTwoRectLowerSet t₁ t₂) := by
  let e := finTwoFunOrderIsoNatProd
  have h1 := (isOneDimIdeal_def (rectStripIdeal t₁ t₂)).mp (isOneDimIdeal_rectStripIdeal ht)
  rw [isOneDimIdeal_def]
  refine ⟨?_, ?_⟩
  · rw [isMinimalInfiniteIdeal_iff_nonempty_forall_exists_lt]
    obtain ⟨⟨p₀, hp₀⟩, hstep⟩ := isMinimalInfiniteIdeal_iff_nonempty_forall_exists_lt.mp h1.1
    refine ⟨⟨e.symm p₀, by simpa [e, mem_finTwoRectLowerSet] using hp₀⟩, fun x hx ↦ ?_⟩
    obtain ⟨q, hq, hpq⟩ := hstep (e x) (by simpa [e] using hx)
    exact ⟨e.symm q, by simpa [e, mem_finTwoRectLowerSet] using hq,
      (e.symm_apply_apply x) ▸ (e.symm.lt_iff_lt.mpr hpq)⟩
  · obtain ⟨n, C, hC, hcov⟩ := h1.2
    refine ⟨n, fun i ↦ e.symm '' C i, fun i x₁ hx₁ x₂ hx₂ _ ↦ ?_, ?_⟩
    · rcases hx₁ with ⟨p₁, hp₁, rfl⟩; rcases hx₂ with ⟨p₂, hp₂, rfl⟩
      rcases (hC i).total hp₁ hp₂ with h | h
      · exact Or.inl (e.symm.monotone h)
      · exact Or.inr (e.symm.monotone h)
    · ext x
      simp only [SetLike.mem_coe, mem_finTwoRectLowerSet, Set.mem_iUnion, Set.mem_image]
      have hx_rect : e x ∈ rectStripIdeal t₁ t₂ ↔ x 0 < t₁ ∨ x 1 < t₂ := by
        simp [e, mem_rectStripIdeal]
      rw [← hx_rect, ← SetLike.mem_coe, hcov, Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, e x, hi, e.symm_apply_apply x⟩,
        fun ⟨i, p, hp, hpx⟩ ↦ ⟨i, by simpa [← hpx] using hp⟩⟩

/-- Canonical `MinOneIdealPoset (Fin 2 → ℕ)` corresponding to `rectStripIdeal t₁ t₂` (`t₁` rows
and `t₂` columns) for `(t₁, t₂) ≠ (0, 0)`. -/
def rectStripIdealFin2 (t₁ t₂ : ℕ) (ht : (t₁, t₂) ≠ (0, 0)) : MinOneIdealPoset (Fin 2 → ℕ) :=
  ⟨finTwoRectLowerSet t₁ t₂, isOneDimIdeal_finTwoRectLowerSet ht⟩

private lemma one_mem_irredSupport_rectStripFin2 {m : ℕ} (hm : 0 < m) :
    (1 : Fin 2) ∈ irredSupport (rectStripIdealFin2 m 0 (by simp [hm.ne'])) := by
  rw [mem_irredSupport]
  refine ⟨fun _ ↦ 0, (mem_irredSlice _ 1 _).mpr fun k ↦ ?_⟩
  change insertCoord 1 k (fun _ ↦ 0) ∈ finTwoRectLowerSet m 0
  simp [mem_finTwoRectLowerSet, hm]

private lemma zero_notMem_irredSupport_rectStripFin2 {m : ℕ} (hm : 0 < m) :
    (0 : Fin 2) ∉ irredSupport (rectStripIdealFin2 m 0 (by simp [hm.ne'])) := by
  rw [mem_irredSupport, Set.not_nonempty_iff_eq_empty]
  ext y; simp only [SetLike.mem_coe, Set.mem_empty_iff_false, iff_false]
  intro h
  have hm_lt := (mem_irredSlice _ 0 y).mp h m
  change insertCoord 0 m y ∈ finTwoRectLowerSet m 0 at hm_lt
  simp [mem_finTwoRectLowerSet] at hm_lt

private lemma rayIndex_rectStripFin2_fst_eq_one {m : ℕ} (hm : 0 < m)
    (c : RayIndex (rectStripIdealFin2 m 0 (by simp [hm.ne']))) : c.1.1 = 1 := by
  by_contra hne
  have h0 : c.1.1 = 0 := by
    have hlt := c.1.1.isLt
    have hv : c.1.1.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
    exact Fin.ext (by omega)
  exact zero_notMem_irredSupport_rectStripFin2 hm (h0 ▸ c.1.2)

private lemma rayIndex_rectStripFin2_zero_ne {m : ℕ} (hm : 0 < m)
    (c : RayIndex (rectStripIdealFin2 m 0 (by simp [hm.ne']))) : (0 : Fin 2) ≠ c.1.1 := by
  rw [rayIndex_rectStripFin2_fst_eq_one hm c]
  decide

private lemma rayIndex_rectStripFin2_val_lt {m : ℕ} (hm : 0 < m)
    (c : RayIndex (rectStripIdealFin2 m 0 (by simp [hm.ne']))) :
    c.2.1 ⟨0, rayIndex_rectStripFin2_zero_ne hm c⟩ < m := by
  have hc1 := rayIndex_rectStripFin2_fst_eq_one hm c
  have hm_lt := (mem_irredSlice _ c.1.1 c.2.1).mp c.2.2 0
  change insertCoord c.1.1 0 c.2.1 0 < m ∨ insertCoord c.1.1 0 c.2.1 1 < 0 at hm_lt
  rcases hm_lt with h0 | h1
  · rwa [insertCoord_apply_ne _ _ _ (rayIndex_rectStripFin2_zero_ne hm c)] at h0
  · exact False.elim (Nat.not_lt_zero _ h1)

/-- Order isomorphism identifying the rays of the `m`-row strip `rectStripIdealFin2 m 0` with
`Fin m`. -/
noncomputable def rayIndexOrderIsoFin_rectStripIdealFin2 {m : ℕ} (hm : 0 < m) :
    RayIndex (rectStripIdealFin2 m 0 (by simp [hm.ne'])) ≃o Fin m where
  toFun c := ⟨c.2.1 ⟨0, rayIndex_rectStripFin2_zero_ne hm c⟩, rayIndex_rectStripFin2_val_lt hm c⟩
  invFun j :=
    ⟨⟨1, one_mem_irredSupport_rectStripFin2 hm⟩,
      ⟨fun _ ↦ j.1, (mem_irredSlice _ 1 _).mpr fun k ↦ by
        change insertCoord 1 k (fun _ ↦ j.1) ∈ finTwoRectLowerSet m 0
        simp [mem_finTwoRectLowerSet, j.isLt]⟩⟩
  left_inv c := by
    have hc1 := rayIndex_rectStripFin2_fst_eq_one hm c
    rcases c with ⟨⟨i, hi⟩, ⟨y, hy⟩⟩
    dsimp only at hc1 ⊢; subst hc1
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ⟨k, hk⟩ ↦ ?_)))
    have hk0 : k = 0 := by fin_cases k <;> simp at hk ⊢
    subst hk0; rfl
  right_inv j := Fin.ext rfl
  map_rel_iff' {c₁ c₂} := by
    have h1 := rayIndex_rectStripFin2_fst_eq_one hm c₁
    have h2 := rayIndex_rectStripFin2_fst_eq_one hm c₂
    rcases c₁ with ⟨⟨i₁, hi₁⟩, ⟨y₁, hy₁⟩⟩
    rcases c₂ with ⟨⟨i₂, hi₂⟩, ⟨y₂, hy₂⟩⟩
    dsimp only at h1 h2; subst h1; subst h2
    simp only [Equiv.coe_fn_mk, Fin.mk_le_mk, rayIndex_mk_le_mk_same, Subtype.mk_le_mk]
    refine ⟨fun h ⟨j, hj⟩ ↦ ?_, fun h ↦ h ⟨0, by simp⟩⟩
    have hj0 : j = 0 := by fin_cases j <;> simp at hj ⊢
    subst hj0; exact h

private theorem strictAnti_fin_eq_of_range_eq {t : ℕ} {S : Finset ℝ} (hcard : S.card = t)
    {f g : Fin t → ℝ} (hf_anti : Antitone f) (hf_rng : Set.range f = (S : Set ℝ))
    (hg_anti : Antitone g) (hg_rng : Set.range g = (S : Set ℝ)) : f = g := by
  have hinj_of : ∀ {h : Fin t → ℝ}, Set.range h = (S : Set ℝ) → Function.Injective h := by
    intro h hrng
    have hcard_eq : Fintype.card (Fin t) = Fintype.card ↥S := by
      rw [Fintype.card_fin, Fintype.card_coe, hcard]
    let φ : Fin t → ↥S := fun j ↦ ⟨h j, hrng.subset (Set.mem_range_self j)⟩
    have hsurj : Function.Surjective φ := fun ⟨r, hr⟩ ↦ by
      obtain ⟨j, hj⟩ := hrng.symm.subset hr
      exact ⟨j, Subtype.ext hj⟩
    have hinj := ((Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hcard_eq⟩).1
    exact fun j₁ j₂ heq ↦ hinj (Subtype.ext heq)
  have hf_inj := hinj_of hf_rng
  have hg_inj := hinj_of hg_rng
  have hf_strict : StrictAnti f := fun j₁ j₂ hlt ↦
    lt_of_le_of_ne (hf_anti hlt.le) fun heq ↦ hlt.ne (hf_inj heq.symm)
  have hg_strict : StrictAnti g := fun j₁ j₂ hlt ↦
    lt_of_le_of_ne (hg_anti hlt.le) fun heq ↦ hlt.ne (hg_inj heq.symm)
  funext j
  have hmin : ∀ n : ℕ, ∀ hn : n < t, f ⟨n, hn⟩ = g ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let j₀ : Fin t := ⟨n, hn⟩
      by_contra hne_j
      rcases lt_or_gt_of_ne hne_j with hlt | hgt
      · obtain ⟨k, hk⟩ := hf_rng.symm.subset (hg_rng.subset (Set.mem_range_self j₀))
        have hkj : k < j₀ := by
          by_contra! hjk
          exact hlt.not_ge (hk ▸ hf_strict.antitone hjk)
        have heq_jk := ih k.1 hkj k.isLt
        rw [Fin.eta] at heq_jk
        exact hkj.ne (hg_inj (heq_jk.symm.trans hk))
      · obtain ⟨k, hk⟩ := hg_rng.symm.subset (hf_rng.subset (Set.mem_range_self j₀))
        have hkj : k < j₀ := by
          by_contra! hjk
          exact hgt.not_ge (hk ▸ hg_strict.antitone hjk)
        have heq_jk := ih k.1 hkj k.isLt
        rw [Fin.eta] at heq_jk
        exact hkj.ne (hf_inj (heq_jk.trans hk))
  have heq_j := hmin j.1 j.isLt
  rwa [Fin.eta] at heq_j

/-- **Unordered finite-spectrum uniqueness on `m`-row Young tableaux (`main.tex`, Theorem 1)**:
on the `m`-row strip `rectStripIdealFin2 m 0` (`m ≥ 1`), any finite set `S : Finset ℝ` of `m`
strictly positive frequencies summing to `1` admits a unique ideal-central tail-ergodic probability
measure `μ` whose canonical chain spectrum `idealChainSpectrum I μ` has range `S`. -/
theorem existsUnique_measure_of_finset_spectrum_rectStripIdealFin2 {m : ℕ} (hm : 0 < m)
    {S : Finset ℝ} (hcard : S.card = m) (hpos : ∀ r ∈ S, 0 < r) (hsum : S.sum id = 1) :
    let I := rectStripIdealFin2 m 0 (by simp [hm.ne'])
    ∃! μ : Measure (ℕ → Fin 2 → ℕ),
      IsProbabilityMeasure μ ∧ IsIdealCentral I.1 μ ∧ IsTailErgodic μ ∧
        Set.range (idealChainSpectrum I μ) = (S : Set ℝ) := by
  intro I
  let e := rayIndexOrderIsoFin_rectStripIdealFin2 hm
  let sIso := S.orderIsoOfFin hcard
  let lam₀ : RayIndex I → ℝ := fun c ↦ (sIso (Fin.rev (e c))).1
  have hlam₀_strict : StrictAnti lam₀ := fun c₁ c₂ hlt ↦ by
    have hrev : Fin.rev (e c₂) < Fin.rev (e c₁) := Fin.rev_lt_rev.mpr (e.lt_iff_lt.mpr hlt)
    exact Subtype.coe_lt_coe.mpr (sIso.lt_iff_lt.mpr hrev)
  have hlam₀_anti : Antitone lam₀ := hlam₀_strict.antitone
  have hlam₀_inj : IsNondegenerateSpectrum lam₀ := by
    rw [isNondegenerateSpectrum_iff]
    exact (Subtype.coe_injective.comp (sIso.injective.comp Fin.rev_injective)).comp e.injective
  have hlam₀_rng : Set.range lam₀ = (S : Set ℝ) := by
    ext r
    simp only [Set.mem_range, Finset.mem_coe, lam₀]
    constructor
    · rintro ⟨c, rfl⟩; exact (sIso _).2
    · intro hr
      obtain ⟨j, hj⟩ := sIso.surjective ⟨r, hr⟩
      exact ⟨e.symm (Fin.rev j), by simp [hj]⟩
  have hlam₀_pos : ∀ c : RayIndex I, 0 < lam₀ c := fun c ↦
    hpos _ (Finset.mem_coe.mp (hlam₀_rng ▸ Set.mem_range_self c))
  have hlam₀_sum : ∑ c : RayIndex I, lam₀ c = 1 := by
    have hsum1 : ∑ c : RayIndex I, lam₀ c = ∑ j : Fin m, (sIso j).1 := by
      rw [← (Fin.revPerm.trans e.symm.toEquiv).sum_comp]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [lam₀]
    have hsum2 : ∑ j : Fin m, (sIso j).1 = ∑ x : ↥S, x.1 :=
      Fintype.sum_equiv sIso.toEquiv (fun j ↦ (sIso j).1) (fun x : ↥S ↦ x.1) fun _ ↦ rfl
    rw [hsum1, hsum2]
    exact (Finset.sum_coe_sort S id).trans hsum
  obtain ⟨μ₀, ⟨hprob₀, hcent₀, herg₀, hspec₀⟩, hμ₀_uniq⟩ :=
    existsUnique_idealCentral_of_nondegenerateSpectrum I hlam₀_pos hlam₀_sum hlam₀_anti hlam₀_inj
  refine ⟨μ₀, ⟨hprob₀, hcent₀, herg₀, hspec₀.symm ▸ hlam₀_rng⟩, ?_⟩
  rintro μ ⟨hprob, hcent, herg, hrng⟩
  have hanti : Antitone (idealChainSpectrum I μ) :=
    (isProbabilityVector_and_antitone_idealChainSpectrum_of_isIdealCentral_isTailErgodic
      I hcent herg).2
  have hcomp_rng : ∀ f : RayIndex I → ℝ,
      Set.range f = (S : Set ℝ) → Set.range (fun j : Fin m ↦ f (e.symm j)) = (S : Set ℝ) := by
    intro f hf
    ext r; simp only [Set.mem_range]
    exact ⟨fun ⟨j, hj⟩ ↦ hf ▸ ⟨e.symm j, hj⟩,
      fun hr ↦ let ⟨c, hc⟩ := hf.symm ▸ hr; ⟨e c, by simpa using hc⟩⟩
  have hlam_eq : idealChainSpectrum I μ = lam₀ := by
    have heq := strictAnti_fin_eq_of_range_eq hcard
      (hanti.comp_monotone e.symm.monotone) (hcomp_rng _ hrng)
      (hlam₀_anti.comp_monotone e.symm.monotone) (hcomp_rng _ hlam₀_rng)
    funext c
    simpa using congrFun heq (e c)
  exact hμ₀_uniq μ ⟨hprob, hcent, herg, hlam_eq⟩

private lemma mem_irredSlice_one_rectStripFin2 {t₁ t₂ : ℕ} (ht : (t₁, t₂) ≠ (0, 0))
    (y : { j : Fin 2 // j ≠ 1 } → ℕ) :
    y ∈ irredSlice (rectStripIdealFin2 t₁ t₂ ht) 1 ↔ y ⟨0, by decide⟩ < t₁ := by
  rw [mem_irredSlice]
  refine ⟨fun h ↦ ?_, fun hy k ↦ ?_⟩
  · have hm := h t₂
    change insertCoord 1 t₂ y 0 < t₁ ∨ insertCoord 1 t₂ y 1 < t₂ at hm
    rcases hm with h0 | h1
    · rwa [insertCoord_apply_ne 1 t₂ y (by decide)] at h0
    · rw [insertCoord_apply_self] at h1; exact False.elim (lt_irrefl t₂ h1)
  · change insertCoord 1 k y 0 < t₁ ∨ insertCoord 1 k y 1 < t₂
    left; rwa [insertCoord_apply_ne 1 k y (by decide)]

private lemma mem_irredSlice_zero_rectStripFin2 {t₁ t₂ : ℕ} (ht : (t₁, t₂) ≠ (0, 0))
    (y : { j : Fin 2 // j ≠ 0 } → ℕ) :
    y ∈ irredSlice (rectStripIdealFin2 t₁ t₂ ht) 0 ↔ y ⟨1, by decide⟩ < t₂ := by
  rw [mem_irredSlice]
  refine ⟨fun h ↦ ?_, fun hy k ↦ ?_⟩
  · have hm := h t₁
    change insertCoord 0 t₁ y 0 < t₁ ∨ insertCoord 0 t₁ y 1 < t₂ at hm
    rcases hm with h0 | h1
    · rw [insertCoord_apply_self] at h0; exact False.elim (lt_irrefl t₁ h0)
    · rwa [insertCoord_apply_ne 0 t₁ y (by decide)] at h1
  · change insertCoord 0 k y 0 < t₁ ∨ insertCoord 0 k y 1 < t₂
    right; rwa [insertCoord_apply_ne 0 k y (by decide)]

private lemma one_mem_irredSupport_rectStripFin2_iff {t₁ t₂ : ℕ} (ht : (t₁, t₂) ≠ (0, 0)) :
    (1 : Fin 2) ∈ irredSupport (rectStripIdealFin2 t₁ t₂ ht) ↔ 0 < t₁ := by
  rw [mem_irredSupport]
  refine ⟨fun ⟨y, hy⟩ ↦ lt_of_le_of_lt (Nat.zero_le _)
      ((mem_irredSlice_one_rectStripFin2 ht y).mp hy),
    fun ht1 ↦ ⟨fun _ ↦ 0, (mem_irredSlice_one_rectStripFin2 ht _).mpr ht1⟩⟩

private lemma zero_mem_irredSupport_rectStripFin2_iff {t₁ t₂ : ℕ} (ht : (t₁, t₂) ≠ (0, 0)) :
    (0 : Fin 2) ∈ irredSupport (rectStripIdealFin2 t₁ t₂ ht) ↔ 0 < t₂ := by
  rw [mem_irredSupport]
  refine ⟨fun ⟨y, hy⟩ ↦ lt_of_le_of_lt (Nat.zero_le _)
      ((mem_irredSlice_zero_rectStripFin2 ht y).mp hy),
    fun ht2 ↦ ⟨fun _ ↦ 0, (mem_irredSlice_zero_rectStripFin2 ht _).mpr ht2⟩⟩

private lemma rayIndex_rectStripFin2_one_val_lt {t₁ t₂ : ℕ} {ht : (t₁, t₂) ≠ (0, 0)}
    {c : RayIndex (rectStripIdealFin2 t₁ t₂ ht)} (h : c.1.1 = 1) :
    c.2.1 ⟨0, by rw [h]; decide⟩ < t₁ := by
  have hm := (mem_irredSlice _ c.1.1 c.2.1).mp c.2.2 t₂
  change insertCoord c.1.1 t₂ c.2.1 0 < t₁ ∨ insertCoord c.1.1 t₂ c.2.1 1 < t₂ at hm
  rcases hm with h0 | h1
  · rwa [insertCoord_apply_ne _ _ _ (by rw [h]; decide)] at h0
  · exfalso
    rcases c with ⟨⟨i, hi⟩, ⟨y, hy⟩⟩
    dsimp only at h h1
    subst h
    rw [insertCoord_apply_self] at h1
    exact lt_irrefl t₂ h1

private lemma rayIndex_rectStripFin2_zero_val_lt {t₁ t₂ : ℕ} {ht : (t₁, t₂) ≠ (0, 0)}
    {c : RayIndex (rectStripIdealFin2 t₁ t₂ ht)} (h : c.1.1 = 0) :
    c.2.1 ⟨1, by rw [h]; decide⟩ < t₂ := by
  have hm := (mem_irredSlice _ c.1.1 c.2.1).mp c.2.2 t₁
  change insertCoord c.1.1 t₁ c.2.1 0 < t₁ ∨ insertCoord c.1.1 t₁ c.2.1 1 < t₂ at hm
  rcases hm with h0 | h1
  · exfalso
    rcases c with ⟨⟨i, hi⟩, ⟨y, hy⟩⟩
    dsimp only at h h0
    subst h
    rw [insertCoord_apply_self] at h0
    exact lt_irrefl t₁ h0
  · rwa [insertCoord_apply_ne _ _ _ (by rw [h]; decide)] at h1

private lemma rayIndex_rectStripFin2_eq_zero_of_ne_one {t₁ t₂ : ℕ} {ht : (t₁, t₂) ≠ (0, 0)}
    {c : RayIndex (rectStripIdealFin2 t₁ t₂ ht)} (h : c.1.1 ≠ 1) : c.1.1 = 0 :=
  Fin.ext (by
    have hlt := c.1.1.isLt
    have hne : c.1.1.1 ≠ 1 := fun h1 ↦ h (Fin.ext h1)
    omega)

private noncomputable def rayToSum_rectStripFin2 {t₁ t₂ : ℕ} (ht : (t₁, t₂) ≠ (0, 0))
    (c : RayIndex (rectStripIdealFin2 t₁ t₂ ht)) : Fin t₁ ⊕ Fin t₂ :=
  if h : c.1.1 = 1 then
    Sum.inl ⟨c.2.1 ⟨0, by rw [h]; decide⟩, rayIndex_rectStripFin2_one_val_lt h⟩
  else
    have h0 := rayIndex_rectStripFin2_eq_zero_of_ne_one h
    Sum.inr ⟨c.2.1 ⟨1, by rw [h0]; decide⟩, rayIndex_rectStripFin2_zero_val_lt h0⟩

private lemma rayToSum_rectStripFin2_one {t₁ t₂ : ℕ} {ht : (t₁, t₂) ≠ (0, 0)}
    {c : RayIndex (rectStripIdealFin2 t₁ t₂ ht)} (h : c.1.1 = 1) :
    rayToSum_rectStripFin2 ht c =
      Sum.inl ⟨c.2.1 ⟨0, by rw [h]; decide⟩, rayIndex_rectStripFin2_one_val_lt h⟩ := by
  simp [rayToSum_rectStripFin2, h]

private lemma rayToSum_rectStripFin2_zero {t₁ t₂ : ℕ} {ht : (t₁, t₂) ≠ (0, 0)}
    {c : RayIndex (rectStripIdealFin2 t₁ t₂ ht)} (h : c.1.1 = 0) :
    rayToSum_rectStripFin2 ht c =
      Sum.inr ⟨c.2.1 ⟨1, by rw [h]; decide⟩, rayIndex_rectStripFin2_zero_val_lt h⟩ := by
  have hne : c.1.1 ≠ 1 := by rw [h]; decide
  simp [rayToSum_rectStripFin2, hne]

/-- Canonical order isomorphism identifying the rays of the planar strip `rectStripIdealFin2 t₁ t₂`
(`t₁` rows and `t₂` columns, `(t₁, t₂) ≠ (0, 0)`) with the disjoint sum poset `Fin t₁ ⊕ Fin t₂`. -/
noncomputable def rayIndexOrderIsoSum_rectStripIdealFin2 {t₁ t₂ : ℕ} (ht : (t₁, t₂) ≠ (0, 0)) :
    RayIndex (rectStripIdealFin2 t₁ t₂ ht) ≃o Fin t₁ ⊕ Fin t₂ where
  toFun := rayToSum_rectStripFin2 ht
  invFun
    | Sum.inl j =>
      ⟨⟨1, (one_mem_irredSupport_rectStripFin2_iff ht).mpr
          (lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩,
        ⟨fun _ ↦ j.1, (mem_irredSlice_one_rectStripFin2 ht _).mpr j.isLt⟩⟩
    | Sum.inr j =>
      ⟨⟨0, (zero_mem_irredSupport_rectStripFin2_iff ht).mpr
          (lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩,
        ⟨fun _ ↦ j.1, (mem_irredSlice_zero_rectStripFin2 ht _).mpr j.isLt⟩⟩
  left_inv c := by
    rcases c with ⟨⟨i, hi⟩, ⟨y, hy⟩⟩
    fin_cases i
    · rw [rayToSum_rectStripFin2_zero rfl]
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ⟨k, hk⟩ ↦ ?_)))
      have hk1 : k = 1 := by fin_cases k <;> simp at hk ⊢
      subst hk1; rfl
    · rw [rayToSum_rectStripFin2_one rfl]
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ⟨k, hk⟩ ↦ ?_)))
      have hk0 : k = 0 := by fin_cases k <;> simp at hk ⊢
      subst hk0; rfl
  right_inv s := by
    rcases s with j | j
    · exact rayToSum_rectStripFin2_one rfl
    · exact rayToSum_rectStripFin2_zero rfl
  map_rel_iff' {c₁ c₂} := by
    rcases c₁ with ⟨⟨i₁, hi₁⟩, ⟨y₁, hy₁⟩⟩
    rcases c₂ with ⟨⟨i₂, hi₂⟩, ⟨y₂, hy₂⟩⟩
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [Equiv.coe_fn_mk]
    · rw [rayToSum_rectStripFin2_zero rfl, rayToSum_rectStripFin2_zero rfl,
        Sum.inr_le_inr_iff, Fin.mk_le_mk, rayIndex_mk_le_mk_same, Subtype.mk_le_mk]
      refine ⟨fun h ⟨j, hj⟩ ↦ ?_, fun h ↦ h ⟨1, by dsimp; decide⟩⟩
      have hj1 : j = 1 := by fin_cases j <;> simp at hj ⊢
      subst hj1; exact h
    · rw [rayToSum_rectStripFin2_zero rfl, rayToSum_rectStripFin2_one rfl,
        eq_false Sum.not_inr_le_inl, false_iff]
      intro h
      have h01 := congrArg (fun p : irredSupport (rectStripIdealFin2 t₁ t₂ ht) ↦ p.1.1)
        (rayIndex_fst_eq_of_le h)
      dsimp only at h01
      omega
    · rw [rayToSum_rectStripFin2_one rfl, rayToSum_rectStripFin2_zero rfl,
        eq_false Sum.not_inl_le_inr, false_iff]
      intro h
      have h01 := congrArg (fun p : irredSupport (rectStripIdealFin2 t₁ t₂ ht) ↦ p.1.1)
        (rayIndex_fst_eq_of_le h)
      dsimp only at h01
      omega
    · rw [rayToSum_rectStripFin2_one rfl, rayToSum_rectStripFin2_one rfl,
        Sum.inl_le_inl_iff, Fin.mk_le_mk, rayIndex_mk_le_mk_same, Subtype.mk_le_mk]
      refine ⟨fun h ⟨j, hj⟩ ↦ ?_, fun h ↦ h ⟨0, by dsimp; decide⟩⟩
      have hj0 : j = 0 := by fin_cases j <;> simp at hj ⊢
      subst hj0; exact h

/-- **Unordered row/column finite-spectrum uniqueness on planar Young tableaux (`main.tex`,
lines 33, 71–75, 118–120)**: on any proper `d = 2` strip `rectStripIdealFin2 t₁ t₂ ht` with
`(t₁, t₂) ≠ (0, 0)`, every finite set `S₁` of `t₁` positive row frequencies and finite set `S₂`
of `t₂` positive column frequencies with `S₁.sum id + S₂.sum id = 1` admits a unique
ideal-central tail-ergodic probability measure `μ` whose canonical chain spectrum
`idealChainSpectrum I μ` realizes `(S₁, S₂)` on rows and columns. (When `Disjoint S₁ S₂`, the
spectrum is nondegenerate.) -/
theorem existsUnique_measure_of_finset_spectrum_rectStripIdealFin2_prod (t₁ t₂ : ℕ)
    (ht : (t₁, t₂) ≠ (0, 0)) {S₁ S₂ : Finset ℝ} (hcard₁ : S₁.card = t₁)
    (hcard₂ : S₂.card = t₂) (hpos₁ : ∀ r ∈ S₁, 0 < r) (hpos₂ : ∀ r ∈ S₂, 0 < r)
    (hsum : S₁.sum id + S₂.sum id = 1) :
    let I := rectStripIdealFin2 t₁ t₂ ht
    let e := rayIndexOrderIsoSum_rectStripIdealFin2 ht
    ∃! μ : Measure (ℕ → Fin 2 → ℕ),
      IsProbabilityMeasure μ ∧ IsIdealCentral I.1 μ ∧ IsTailErgodic μ ∧
        Set.range (fun j : Fin t₁ ↦ idealChainSpectrum I μ (e.symm (Sum.inl j))) =
          (S₁ : Set ℝ) ∧
        Set.range (fun j : Fin t₂ ↦ idealChainSpectrum I μ (e.symm (Sum.inr j))) =
          (S₂ : Set ℝ) := by
  intro I e
  let sIso₁ := S₁.orderIsoOfFin hcard₁
  let sIso₂ := S₂.orderIsoOfFin hcard₂
  let lam₀ : RayIndex I → ℝ := fun c ↦
    match e c with
    | Sum.inl j => (sIso₁ (Fin.rev j)).1
    | Sum.inr j => (sIso₂ (Fin.rev j)).1
  have hlam₀_strict_rel : ∀ ⦃c₁ c₂ : RayIndex I⦄, c₁ < c₂ → lam₀ c₂ < lam₀ c₁ := by
    intro c₁ c₂ hlt
    have hlt' : e c₁ < e c₂ := e.lt_iff_lt.mpr hlt
    dsimp only [lam₀]
    rcases h₁ : e c₁ with j₁ | j₁ <;> rcases h₂ : e c₂ with j₂ | j₂
    · rw [h₁, h₂, Sum.inl_lt_inl_iff] at hlt'
      exact Subtype.coe_lt_coe.mpr (sIso₁.lt_iff_lt.mpr (Fin.rev_lt_rev.mpr hlt'))
    · rw [h₁, h₂] at hlt'; exact absurd hlt' Sum.not_inl_lt_inr
    · rw [h₁, h₂] at hlt'; exact absurd hlt' Sum.not_inr_lt_inl
    · rw [h₁, h₂, Sum.inr_lt_inr_iff] at hlt'
      exact Subtype.coe_lt_coe.mpr (sIso₂.lt_iff_lt.mpr (Fin.rev_lt_rev.mpr hlt'))
  have hlam₀_anti : Antitone lam₀ := fun _ _ hle ↦
    hle.eq_or_lt.elim (fun he ↦ he ▸ le_rfl) fun hlt ↦ (hlam₀_strict_rel hlt).le
  have hlam₀_rng₁ : Set.range (fun j : Fin t₁ ↦ lam₀ (e.symm (Sum.inl j))) = (S₁ : Set ℝ) := by
    ext r
    simp only [Set.mem_range, Finset.mem_coe, lam₀, e.apply_symm_apply]
    refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (sIso₁ _).2, fun hr ↦ ?_⟩
    obtain ⟨j, hj⟩ := sIso₁.surjective ⟨r, hr⟩
    exact ⟨Fin.rev j, by simp [hj]⟩
  have hlam₀_rng₂ : Set.range (fun j : Fin t₂ ↦ lam₀ (e.symm (Sum.inr j))) = (S₂ : Set ℝ) := by
    ext r
    simp only [Set.mem_range, Finset.mem_coe, lam₀, e.apply_symm_apply]
    refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (sIso₂ _).2, fun hr ↦ ?_⟩
    obtain ⟨j, hj⟩ := sIso₂.surjective ⟨r, hr⟩
    exact ⟨Fin.rev j, by simp [hj]⟩
  have hlam₀_pos : ∀ c : RayIndex I, 0 < lam₀ c := fun c ↦ by
    dsimp only [lam₀]
    cases e c with
    | inl j => exact hpos₁ _ (sIso₁ _).2
    | inr j => exact hpos₂ _ (sIso₂ _).2
  have hlam₀_sum : ∑ c : RayIndex I, lam₀ c = 1 := by
    rw [← e.symm.toEquiv.sum_comp, Fintype.sum_sum_type]
    have hsum₁ : ∑ j : Fin t₁, lam₀ (e.symm (Sum.inl j)) = S₁.sum id := by
      have hs1 : ∑ j : Fin t₁, lam₀ (e.symm (Sum.inl j)) = ∑ j : Fin t₁, (sIso₁ j).1 := by
        simp only [lam₀, e.apply_symm_apply]
        exact Equiv.sum_comp Fin.revPerm fun j ↦ (sIso₁ j).1
      have hs2 : ∑ j : Fin t₁, (sIso₁ j).1 = ∑ x : ↥S₁, x.1 :=
        Fintype.sum_equiv sIso₁.toEquiv (fun j ↦ (sIso₁ j).1) (fun x : ↥S₁ ↦ x.1) fun _ ↦ rfl
      rw [hs1, hs2]
      simpa using Finset.sum_coe_sort S₁ id
    have hsum₂ : ∑ j : Fin t₂, lam₀ (e.symm (Sum.inr j)) = S₂.sum id := by
      have hs1 : ∑ j : Fin t₂, lam₀ (e.symm (Sum.inr j)) = ∑ j : Fin t₂, (sIso₂ j).1 := by
        simp only [lam₀, e.apply_symm_apply]
        exact Equiv.sum_comp Fin.revPerm fun j ↦ (sIso₂ j).1
      have hs2 : ∑ j : Fin t₂, (sIso₂ j).1 = ∑ x : ↥S₂, x.1 :=
        Fintype.sum_equiv sIso₂.toEquiv (fun j ↦ (sIso₂ j).1) (fun x : ↥S₂ ↦ x.1) fun _ ↦ rfl
      rw [hs1, hs2]
      simpa using Finset.sum_coe_sort S₂ id
    change ∑ j : Fin t₁, lam₀ (e.symm (Sum.inl j)) +
        ∑ j : Fin t₂, lam₀ (e.symm (Sum.inr j)) = 1
    rw [hsum₁, hsum₂, hsum]
  let Λ₀ : (RayIndex I)ᵒᵈ → ℝ := fun d' ↦ lam₀ (OrderDual.ofDual d')
  have hΛ₀ : IsProbabilityVector Λ₀ :=
    (isProbabilityVector_iff Λ₀).mpr ⟨fun d' ↦ (hlam₀_pos _).le,
      (Equiv.sum_comp OrderDual.ofDual lam₀).trans hlam₀_sum⟩
  have hΛ₀_pos : ∀ d' : (RayIndex I)ᵒᵈ, 0 < Λ₀ d' := fun d' ↦ hlam₀_pos _
  have hΛ₀_ord : AgreesWithOrder Λ₀ := by
    rw [agreesWithOrder_iff]
    intro a b hba
    exact hlam₀_strict_rel hba
  obtain ⟨μ₀, ⟨hprob₀, hcent₀, herg₀, hspec₀⟩, hμ₀_uniq⟩ :=
    existsUnique_idealCentral_of_agreesWithOrder I hΛ₀ hΛ₀_pos hΛ₀_ord
  refine ⟨μ₀, ⟨hprob₀, hcent₀, herg₀, by rw [hspec₀]; exact hlam₀_rng₁,
    by rw [hspec₀]; exact hlam₀_rng₂⟩, ?_⟩
  rintro μ ⟨hprob, hcent, herg, hrng₁, hrng₂⟩
  have hanti : Antitone (idealChainSpectrum I μ) :=
    (isProbabilityVector_and_antitone_idealChainSpectrum_of_isIdealCentral_isTailErgodic
      I hcent herg).2
  have hinl_eq : (fun j : Fin t₁ ↦ idealChainSpectrum I μ (e.symm (Sum.inl j))) =
      fun j : Fin t₁ ↦ lam₀ (e.symm (Sum.inl j)) :=
    strictAnti_fin_eq_of_range_eq hcard₁
      (hanti.comp_monotone (e.symm.monotone.comp Sum.inl_mono)) hrng₁
      (hlam₀_anti.comp_monotone (e.symm.monotone.comp Sum.inl_mono)) hlam₀_rng₁
  have hinr_eq : (fun j : Fin t₂ ↦ idealChainSpectrum I μ (e.symm (Sum.inr j))) =
      fun j : Fin t₂ ↦ lam₀ (e.symm (Sum.inr j)) :=
    strictAnti_fin_eq_of_range_eq hcard₂
      (hanti.comp_monotone (e.symm.monotone.comp Sum.inr_mono)) hrng₂
      (hlam₀_anti.comp_monotone (e.symm.monotone.comp Sum.inr_mono)) hlam₀_rng₂
  have hlam_eq : idealChainSpectrum I μ = lam₀ := by
    funext c
    rcases h : e c with j | j
    · have hc : c = e.symm (Sum.inl j) := by rw [← h, e.symm_apply_apply]
      rw [hc]
      exact congrFun hinl_eq j
    · have hc : c = e.symm (Sum.inr j) := by rw [← h, e.symm_apply_apply]
      rw [hc]
      exact congrFun hinr_eq j
  exact hμ₀_uniq μ ⟨hprob, hcent, herg, hlam_eq⟩

/-- **Literal Theorem 1 unordered-spectrum non-uniqueness (`main.tex`, lines 118–120)**: even on
the single fixed strip `I := rectStripIdealFin2 1 1 (by decide)`, assigning `{1 / 3, 2 / 3}` as
`(row, col) = (1 / 3, 2 / 3)` versus `(2 / 3, 1 / 3)` yields two distinct ideal-central
tail-ergodic probability measures `μ₁ ≠ μ₂` with the same unordered set of canonical chain
spectrum frequencies `{1 / 3, 2 / 3}`. -/
theorem exists_two_idealCentral_of_unordered_spectrum_rectStrip11 :
    let I := rectStripIdealFin2 1 1 (by decide)
    ∃ μ₁ μ₂ : Measure (ℕ → Fin 2 → ℕ),
      IsProbabilityMeasure μ₁ ∧ IsIdealCentral I.1 μ₁ ∧ IsTailErgodic μ₁ ∧
        IsNondegenerateSpectrum (idealChainSpectrum I μ₁) ∧
        Set.range (idealChainSpectrum I μ₁) = ({1 / 3, 2 / 3} : Set ℝ) ∧
      IsProbabilityMeasure μ₂ ∧ IsIdealCentral I.1 μ₂ ∧ IsTailErgodic μ₂ ∧
        IsNondegenerateSpectrum (idealChainSpectrum I μ₂) ∧
        Set.range (idealChainSpectrum I μ₂) = ({1 / 3, 2 / 3} : Set ℝ) ∧
      μ₁ ≠ μ₂ := by
  intro I
  let e := rayIndexOrderIsoSum_rectStripIdealFin2 (t₁ := 1) (t₂ := 1) (by decide)
  obtain ⟨μ₁, ⟨hp1, hc1, he1, hr1a, hr1b⟩, _⟩ :=
    existsUnique_measure_of_finset_spectrum_rectStripIdealFin2_prod 1 1 (by decide)
      (S₁ := {1 / 3}) (S₂ := {2 / 3}) (Finset.card_singleton _) (Finset.card_singleton _)
      (by simp) (by simp) (by norm_num)
  obtain ⟨μ₂, ⟨hp2, hc2, he2, hr2a, hr2b⟩, _⟩ :=
    existsUnique_measure_of_finset_spectrum_rectStripIdealFin2_prod 1 1 (by decide)
      (S₁ := {2 / 3}) (S₂ := {1 / 3}) (Finset.card_singleton _) (Finset.card_singleton _)
      (by simp) (by simp) (by norm_num)
  have h1a : idealChainSpectrum I μ₁ (e.symm (Sum.inl 0)) = 1 / 3 := by
    have : idealChainSpectrum I μ₁ (e.symm (Sum.inl 0)) ∈ (({1 / 3} : Finset ℝ) : Set ℝ) := by
      rw [← hr1a]; exact Set.mem_range_self (0 : Fin 1)
    simpa using this
  have h1b : idealChainSpectrum I μ₁ (e.symm (Sum.inr 0)) = 2 / 3 := by
    have : idealChainSpectrum I μ₁ (e.symm (Sum.inr 0)) ∈ (({2 / 3} : Finset ℝ) : Set ℝ) := by
      rw [← hr1b]; exact Set.mem_range_self (0 : Fin 1)
    simpa using this
  have h2a : idealChainSpectrum I μ₂ (e.symm (Sum.inl 0)) = 2 / 3 := by
    have : idealChainSpectrum I μ₂ (e.symm (Sum.inl 0)) ∈ (({2 / 3} : Finset ℝ) : Set ℝ) := by
      rw [← hr2a]; exact Set.mem_range_self (0 : Fin 1)
    simpa using this
  have h2b : idealChainSpectrum I μ₂ (e.symm (Sum.inr 0)) = 1 / 3 := by
    have : idealChainSpectrum I μ₂ (e.symm (Sum.inr 0)) ∈ (({1 / 3} : Finset ℝ) : Set ℝ) := by
      rw [← hr2b]; exact Set.mem_range_self (0 : Fin 1)
    simpa using this
  have hray_cases : ∀ c : RayIndex I,
      c = e.symm (Sum.inl 0) ∨ c = e.symm (Sum.inr 0) := fun c ↦ by
    rcases h : e c with j | j <;> rw [Fin.eq_zero j] at h
    · left; rw [← h, e.symm_apply_apply]
    · right; rw [← h, e.symm_apply_apply]
  have hrng1 : Set.range (idealChainSpectrum I μ₁) = ({1 / 3, 2 / 3} : Set ℝ) := by
    ext r; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hr ↦ ?_⟩
    · rcases hray_cases c with rfl | rfl
      · left; rw [← hc, h1a]
      · right; rw [← hc, h1b]
    · rcases hr with rfl | rfl
      · exact ⟨e.symm (Sum.inl 0), h1a⟩
      · exact ⟨e.symm (Sum.inr 0), h1b⟩
  have hrng2 : Set.range (idealChainSpectrum I μ₂) = ({1 / 3, 2 / 3} : Set ℝ) := by
    ext r; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hr ↦ ?_⟩
    · rcases hray_cases c with rfl | rfl
      · right; rw [← hc, h2a]
      · left; rw [← hc, h2b]
    · rcases hr with rfl | rfl
      · exact ⟨e.symm (Sum.inr 0), h2b⟩
      · exact ⟨e.symm (Sum.inl 0), h2a⟩
  have hinj1 : IsNondegenerateSpectrum (idealChainSpectrum I μ₁) := by
    rw [isNondegenerateSpectrum_iff]
    intro c₁ c₂ heq
    rcases hray_cases c₁ with rfl | rfl <;> rcases hray_cases c₂ with rfl | rfl
    · rfl
    · rw [h1a, h1b] at heq; norm_num at heq
    · rw [h1b, h1a] at heq; norm_num at heq
    · rfl
  have hinj2 : IsNondegenerateSpectrum (idealChainSpectrum I μ₂) := by
    rw [isNondegenerateSpectrum_iff]
    intro c₁ c₂ heq
    rcases hray_cases c₁ with rfl | rfl <;> rcases hray_cases c₂ with rfl | rfl
    · rfl
    · rw [h2a, h2b] at heq; norm_num at heq
    · rw [h2b, h2a] at heq; norm_num at heq
    · rfl
  have hne : μ₁ ≠ μ₂ := fun hμ ↦ by
    have heq : (1 / 3 : ℝ) = 2 / 3 := by
      rw [← h1a, ← h2a, hμ]
    norm_num at heq
  exact ⟨μ₁, μ₂, hp1, hc1, he1, hinj1, hrng1, hp2, hc2, he2, hinj2, hrng2, hne⟩

/-- **Literal Theorem 1 zero-frequency failure (`main.tex`, lines 118–120)**: no tail-ergodic
ideal-central probability measure on the 2-row strip `rectStripIdealFin2 2 0 (by decide)` can
realize the nondegenerate frequency set `{0, 1}`. -/
theorem not_exists_idealCentral_finset_zero_one_rectStrip20 :
    let I := rectStripIdealFin2 2 0 (by decide)
    ¬ ∃ μ : Measure (ℕ → Fin 2 → ℕ),
      IsProbabilityMeasure μ ∧ IsIdealCentral I.1 μ ∧ IsTailErgodic μ ∧
        Set.range (idealChainSpectrum I μ) = ({0, 1} : Set ℝ) := by
  intro I
  rintro ⟨μ, hprob, hcent, herg, hrng⟩
  let e := rayIndexOrderIsoFin_rectStripIdealFin2 (m := 2) (by decide)
  let c₀ : RayIndex I := e.symm 0
  let c₁ : RayIndex I := e.symm 1
  have hanti : Antitone (idealChainSpectrum I μ) :=
    (isProbabilityVector_and_antitone_idealChainSpectrum_of_isIdealCentral_isTailErgodic
      I hcent herg).2
  have hc_lt : c₀ < c₁ := e.symm.lt_iff_lt.mpr (by decide : (0 : Fin 2) < 1)
  have hle : idealChainSpectrum I μ c₁ ≤ idealChainSpectrum I μ c₀ := hanti hc_lt.le
  have hcases : ∀ c : RayIndex I, c = c₀ ∨ c = c₁ := fun c ↦ by
    rcases h : e c with ⟨k, hk⟩
    have hc : c = e.symm ⟨k, hk⟩ := by rw [← h, e.symm_apply_apply]
    interval_cases k
    · exact Or.inl hc
    · exact Or.inr hc
  have hmem0 : idealChainSpectrum I μ c₀ = 0 ∨ idealChainSpectrum I μ c₁ = 0 := by
    have h0 : (0 : ℝ) ∈ Set.range (idealChainSpectrum I μ) := hrng ▸ Set.mem_insert 0 {1}
    obtain ⟨c, hc⟩ := h0
    rcases hcases c with rfl | rfl <;> simp [hc]
  have hmem1 : idealChainSpectrum I μ c₀ = 1 ∨ idealChainSpectrum I μ c₁ = 1 := by
    have h1 : (1 : ℝ) ∈ Set.range (idealChainSpectrum I μ) :=
      hrng ▸ Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
    obtain ⟨c, hc⟩ := h1
    rcases hcases c with rfl | rfl <;> simp [hc]
  have hc0_one : idealChainSpectrum I μ c₀ = 1 := by
    rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1 <;> linarith
  have hc1_zero : idealChainSpectrum I μ c₁ = 0 := by
    rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1 <;> linarith
  have hord : AgreesWithOrder fun d' : (RayIndex I)ᵒᵈ ↦
      idealChainSpectrum I μ (OrderDual.ofDual d') := by
    rw [agreesWithOrder_iff]
    intro a b hab
    have hlt : OrderDual.ofDual a < OrderDual.ofDual b := hab
    have hel : e (OrderDual.ofDual a) < e (OrderDual.ofDual b) := e.lt_iff_lt.mpr hlt
    have heqa : OrderDual.ofDual a = c₀ := by
      rcases ha : e (OrderDual.ofDual a) with ⟨ka, hka⟩
      rcases hb : e (OrderDual.ofDual b) with ⟨kb, hkb⟩
      rw [ha, hb] at hel
      have hlt_nat : ka < kb := hel
      have h0 : e (OrderDual.ofDual a) = 0 := ha.trans (Fin.ext (by dsimp only; omega))
      exact e.injective (h0.trans (e.apply_symm_apply 0).symm)
    have heqb : OrderDual.ofDual b = c₁ := by
      rcases ha : e (OrderDual.ofDual a) with ⟨ka, hka⟩
      rcases hb : e (OrderDual.ofDual b) with ⟨kb, hkb⟩
      rw [ha, hb] at hel
      have hlt_nat : ka < kb := hel
      have h1 : e (OrderDual.ofDual b) = 1 := hb.trans (Fin.ext (by dsimp only; omega))
      exact e.injective (h1.trans (e.apply_symm_apply 1).symm)
    change idealChainSpectrum I μ (OrderDual.ofDual b) <
      idealChainSpectrum I μ (OrderDual.ofDual a)
    rw [heqa, heqb, hc1_zero, hc0_one]
    norm_num
  exact not_exists_idealCentral_of_eq_zero I hord hc1_zero.le ⟨μ, hprob, hcent, herg, rfl⟩

end PlanarYoungGraph

/-! ### 4. Arbitrary poset minimal ideals vs. finite ideals of chains (`main.tex`, lines 87–88) -/

section PosetOfChains

/-- **Section 1.2 Example (c) (`main.tex`, lines 87–88)**: for any partial order `P` and finite
poset of infinite cofinal chains `C : ι → Set P` closed downward along `ι` and having pairwise
finite intersections, nonempty finite ideals in `ι` stand in canonical order isomorphism with the
minimal infinite ideals of `P` contained in `⋃ c, C c`. -/
noncomputable def chainFamilyFinLowerSetOrderIsoSubIdeal {P ι : Type*} [PartialOrder P]
    [PartialOrder ι] [Finite ι] (C : ι → Set P)
    (hchain : ∀ c : ι, IsChain (· ≤ ·) (C c))
    (hcofinal : ∀ c : ι, ∀ S : Set P, S ⊆ C c → S.Infinite → ∀ x ∈ C c, ∃ y ∈ S, x ≤ y)
    (hinf : ∀ c : ι, (C c).Infinite)
    (hdown_elem : ∀ c : ι, ∀ x ∈ C c, ∀ y : P, y ≤ x → ∃ c' ≤ c, y ∈ C c')
    (hdown_chain : ∀ ⦃c' c : ι⦄, c' ≤ c → ∀ z ∈ C c', ∃ w ∈ C c, z ≤ w)
    (hinter_fin : ∀ ⦃c₁ c₂ : ι⦄, c₁ ≠ c₂ → (C c₁ ∩ C c₂).Finite) :
    { K : FinLowerSet ι // K ≠ ⊥ } ≃o
      { J : MinIdealPoset P // (J.1 : Set P) ⊆ ⋃ c : ι, C c } where
  toFun K :=
    let L : LowerSet P :=
      { carrier := ⋃ c ∈ K.1, C c
        lower' := by
          rintro x y hyx hmem
          change x ∈ ⋃ c ∈ K.1, C c at hmem
          change y ∈ ⋃ c ∈ K.1, C c
          rw [Set.mem_iUnion₂] at hmem ⊢
          obtain ⟨c, hcK, hxc⟩ := hmem
          obtain ⟨c', hc'le, hyc'⟩ := hdown_elem c x hxc y hyx
          exact ⟨c', K.1.mem_of_le hc'le hcK, hyc'⟩ }
    have hmin : IsMinimalInfiniteIdeal L := by
      rw [isMinimalInfiniteIdeal_iff_nonempty_forall_exists_lt]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · have hne : (K.1 : Set ι).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          apply K.2; apply SetLike.coe_injective
          simpa using hemp
        obtain ⟨c, hc⟩ := hne
        obtain ⟨x, hx⟩ := (hinf c).nonempty
        exact ⟨x, Set.mem_iUnion₂.mpr ⟨c, hc, hx⟩⟩
      · change x ∈ ⋃ c ∈ K.1, C c at hx
        rw [Set.mem_iUnion₂] at hx
        obtain ⟨c, hcK, hxc⟩ := hx
        have hgt_inf : { y ∈ C c | x < y }.Infinite := by
          have hsub : C c \ {x} ⊆ { y ∈ C c | x < y } ∪ { y ∈ C c | y < x } := by
            intro y ⟨hy, hyx⟩
            rcases (hchain c).total hxc hy with h | h
            · exact Or.inl ⟨hy, lt_of_le_of_ne h (Ne.symm hyx)⟩
            · exact Or.inr ⟨hy, lt_of_le_of_ne h hyx⟩
          by_contra! hgt_fin
          have hlt_inf : { y ∈ C c | y < x }.Infinite := by
            have htot : (C c \ {x}).Infinite := (hinf c).sdiff (Set.finite_singleton x)
            by_contra! hlt_fin
            exact htot ((hgt_fin.union hlt_fin).subset hsub)
          obtain ⟨y, ⟨_, hyx⟩, hxy⟩ := hcofinal c _ (Set.sep_subset _ _) hlt_inf x hxc
          exact hyx.not_ge hxy
        obtain ⟨y, hyc, hxy⟩ := hgt_inf.nonempty
        exact ⟨y, Set.mem_iUnion₂.mpr ⟨c, hcK, hyc⟩, hxy⟩
    ⟨⟨L, hmin⟩, fun _ hx ↦ by
      change _ ∈ ⋃ c ∈ K.1, C c at hx
      rw [Set.mem_iUnion₂] at hx
      obtain ⟨c, _, hxc⟩ := hx
      exact Set.mem_iUnion.mpr ⟨c, hxc⟩⟩
  invFun J :=
    let L : LowerSet ι :=
      { carrier := { c : ι | C c ⊆ (J.1.1 : Set P) }
        lower' := fun c' c hcc' hc z hz ↦ by
          obtain ⟨w, hwc, hzw⟩ := hdown_chain hcc' z hz
          exact J.1.1.lower hzw (hc hwc) }
    have hK_ne : (⟨L, Set.toFinite _⟩ : FinLowerSet ι) ≠ ⊥ := by
      intro hbot
      obtain ⟨x₀, hx₀⟩ := J.1.2.nonempty
      have hstep : ∀ x : P, x ∈ J.1.1 → ∃ y ∈ J.1.1, x < y := fun x hx ↦
        (isMinimalInfiniteIdeal_iff_nonempty_forall_exists_lt.mp J.1.2).2 x hx
      choose next hnext_mem hnext_lt using hstep
      let seq : ℕ → { x : P // x ∈ J.1.1 } :=
        Nat.rec ⟨x₀, hx₀⟩ fun _ cur ↦ ⟨next cur.1 cur.2, hnext_mem cur.1 cur.2⟩
      have hseq_lt : ∀ n, (seq n).1 < (seq (n + 1)).1 := fun n ↦ hnext_lt (seq n).1 (seq n).2
      have hseq_inj : Function.Injective seq := by
        have hsm : StrictMono fun n ↦ (seq n).1 := strictMono_nat_of_lt_succ hseq_lt
        intro m n h; exact hsm.injective (congrArg Subtype.val h)
      have hcov : ∀ n : ℕ, ∃ c : ι, (seq n).1 ∈ C c := fun n ↦
        Set.mem_iUnion.mp (J.2 (seq n).2)
      choose f hf using hcov
      obtain ⟨c₀, hc₀_inf⟩ := Finite.exists_infinite_fiber f
      have hS_sub : (fun n : ↑(f ⁻¹' {c₀}) ↦ (seq n.1).1) '' Set.univ ⊆ C c₀ := by
        rintro _ ⟨⟨n, rfl⟩, _, rfl⟩; exact hf n
      have hS_inf : ((fun n : ↑(f ⁻¹' {c₀}) ↦ (seq n.1).1) '' Set.univ).Infinite := by
        have hinj : Function.Injective (fun n : ↑(f ⁻¹' {c₀}) ↦ (seq n.1).1) :=
          fun a b h ↦ Subtype.ext (hseq_inj (Subtype.ext h))
        let _ : Infinite ↑(f ⁻¹' {c₀}) := hc₀_inf
        exact Set.infinite_univ.image hinj.injOn
      have hc₀_mem : c₀ ∈ L := fun x hx ↦ by
        obtain ⟨y, ⟨⟨n, _⟩, _, rfl⟩, hxy⟩ := hcofinal c₀ _ hS_sub hS_inf x hx
        exact J.1.1.lower hxy (seq n).2
      have hmem_bot : c₀ ∈ (⊥ : FinLowerSet ι) := hbot ▸ hc₀_mem
      exact FinLowerSet.notMem_bot c₀ hmem_bot
    ⟨⟨L, Set.toFinite _⟩, hK_ne⟩
  left_inv K := by
    apply Subtype.ext; apply SetLike.coe_injective; ext c₀
    simp only [SetLike.mem_coe, FinLowerSet.mem_mk]
    constructor
    · intro hsub
      have hfin_ov : (C c₀ ∩ ⋃ c : { c : ι // c ≠ c₀ }, C c).Finite := by
        rw [Set.inter_iUnion]
        exact Set.finite_iUnion fun c ↦ hinter_fin c.2.symm
      obtain ⟨x, hxc₀, hx_not⟩ := ((hinf c₀).sdiff hfin_ov).nonempty
      have hx_in : x ∈ ⋃ c ∈ K.1, C c := hsub hxc₀
      rw [Set.mem_iUnion₂] at hx_in
      obtain ⟨c, hcK, hxc⟩ := hx_in
      by_cases hcc₀ : c = c₀
      · rwa [← hcc₀]
      · exact False.elim (hx_not ⟨hxc₀, Set.mem_iUnion.mpr ⟨⟨c, hcc₀⟩, hxc⟩⟩)
    · intro hc₀ z hzc₀
      exact Set.mem_iUnion₂.mpr ⟨c₀, hc₀, hzc₀⟩
  right_inv J := by
    apply Subtype.ext; apply Subtype.ext; apply SetLike.coe_injective; ext x
    change (x ∈ ⋃ c ∈ ({ c : ι | C c ⊆ (J.1.1 : Set P) } : Set ι), C c) ↔ x ∈ J.1.1
    rw [Set.mem_iUnion₂]
    refine ⟨fun ⟨c, hcJ, hxc⟩ ↦ hcJ hxc, fun hxJ ↦ ?_⟩
    have hstep : ∀ y : P, y ∈ J.1.1 → ∃ z ∈ J.1.1, y < z := fun y hy ↦
      (isMinimalInfiniteIdeal_iff_nonempty_forall_exists_lt.mp J.1.2).2 y hy
    choose next hnext_mem hnext_lt using hstep
    let seq : ℕ → { y : P // y ∈ J.1.1 } :=
      Nat.rec ⟨x, hxJ⟩ fun _ cur ↦ ⟨next cur.1 cur.2, hnext_mem cur.1 cur.2⟩
    have hseq_lt : ∀ n, (seq n).1 < (seq (n + 1)).1 := fun n ↦ hnext_lt (seq n).1 (seq n).2
    have hseq_mono : Monotone fun n ↦ (seq n).1 := monotone_nat_of_le_succ fun n ↦ (hseq_lt n).le
    have hseq_inj : Function.Injective seq := by
      have hsm : StrictMono fun n ↦ (seq n).1 := strictMono_nat_of_lt_succ hseq_lt
      intro m n h; exact hsm.injective (congrArg Subtype.val h)
    choose f hf using fun n : ℕ ↦ Set.mem_iUnion.mp (J.2 (seq n).2)
    obtain ⟨c₀, hc₀_inf⟩ := Finite.exists_infinite_fiber f
    have hS_sub : (fun n : ↑(f ⁻¹' {c₀}) ↦ (seq n.1).1) '' Set.univ ⊆ C c₀ := by
      rintro _ ⟨⟨n, rfl⟩, _, rfl⟩; exact hf n
    have hS_inf : ((fun n : ↑(f ⁻¹' {c₀}) ↦ (seq n.1).1) '' Set.univ).Infinite := by
      have hinj : Function.Injective (fun n : ↑(f ⁻¹' {c₀}) ↦ (seq n.1).1) :=
        fun a b h ↦ Subtype.ext (hseq_inj (Subtype.ext h))
      let _ : Infinite ↑(f ⁻¹' {c₀}) := hc₀_inf
      exact Set.infinite_univ.image hinj.injOn
    have hc₀_mem : C c₀ ⊆ (J.1.1 : Set P) := fun y hy ↦ by
      obtain ⟨z, ⟨⟨n, _⟩, _, rfl⟩, hyz⟩ := hcofinal c₀ _ hS_sub hS_inf y hy
      exact J.1.1.lower hyz (seq n).2
    let _ : Infinite ↑(f ⁻¹' {c₀}) := hc₀_inf
    obtain ⟨⟨n₀, hn₀⟩⟩ := (inferInstance : Nonempty ↑(f ⁻¹' {c₀}))
    have hx_le : x ≤ (seq n₀).1 := hseq_mono (Nat.zero_le n₀)
    have hn₀_eq : f n₀ = c₀ := hn₀
    obtain ⟨c', hc'le, hxc'⟩ := hdown_elem c₀ (seq n₀).1 (hn₀_eq ▸ hf n₀) x hx_le
    refine ⟨c', fun z hz ↦ ?_, hxc'⟩
    obtain ⟨w, hwc₀, hzw⟩ := hdown_chain hc'le z hz
    exact J.1.1.lower hzw (hc₀_mem hwc₀)
  map_rel_iff' {K₁ K₂} := by
    refine ⟨fun hle c₀ hc₀ ↦ ?_, fun hle x hx ↦ ?_⟩
    · have hsub : C c₀ ⊆ ⋃ c ∈ K₂.1, C c := fun z hz ↦ hle (Set.mem_iUnion₂.mpr ⟨c₀, hc₀, hz⟩)
      have hfin_ov : (C c₀ ∩ ⋃ c : { c : ι // c ≠ c₀ }, C c).Finite := by
        rw [Set.inter_iUnion]
        exact Set.finite_iUnion fun c ↦ hinter_fin c.2.symm
      obtain ⟨x, hxc₀, hx_not⟩ := ((hinf c₀).sdiff hfin_ov).nonempty
      obtain ⟨c, hcK₂, hxc⟩ := Set.mem_iUnion₂.mp (hsub hxc₀)
      by_cases hcc₀ : c = c₀
      · rwa [← hcc₀]
      · exact False.elim (hx_not ⟨hxc₀, Set.mem_iUnion.mpr ⟨⟨c, hcc₀⟩, hxc⟩⟩)
    · change x ∈ ⋃ c ∈ K₁.1, C c at hx
      change x ∈ ⋃ c ∈ K₂.1, C c
      rw [Set.mem_iUnion₂] at hx ⊢
      obtain ⟨c, hcK₁, hxc⟩ := hx
      exact ⟨c, hle hcK₁, hxc⟩

/-- Every one-dimensional minimal ideal `I` in `Fin d → ℕ` is the union of its canonical ray
chains `rayChain I c`. -/
theorem iUnion_rayChain {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :
    (⋃ c : RayIndex I, rayChain I c) = (I.1 : Set (Fin d → ℕ)) := by
  ext x
  simp only [Set.mem_iUnion, mem_rayChain, SetLike.mem_coe]
  constructor
  · rintro ⟨c, k, rfl⟩
    exact (mem_irredSlice I c.1.1 c.2.1).mp c.2.2 k
  · intro hxI
    obtain ⟨i, hi, hdrop⟩ := (mem_iff_exists_irredSlice I x).mp hxI
    exact ⟨⟨⟨i, hi⟩, ⟨dropCoord i x, hdrop⟩⟩, x i, (insertCoord_dropCoord i x).symm⟩

/-- Canonical instantiation of Section 1.2 Example (c) on any one-dimensional minimal ideal
`I : MinOneIdealPoset (Fin d → ℕ)`: nonempty finite lower sets in `RayIndex I` are order
isomorphic to minimal infinite ideals contained in `I.1`. -/
noncomputable def rayIdealOrderIsoSubIdeal {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :
    { K : FinLowerSet (RayIndex I) // K ≠ ⊥ } ≃o
      { J : MinIdealPoset (Fin d → ℕ) // J.1 ≤ I.1 } :=
  (chainFamilyFinLowerSetOrderIsoSubIdeal (rayChain I)
    (fun c ↦ isChain_rayChain I c)
    (fun c S hS hS_inf x hx ↦ by
      obtain ⟨k, rfl⟩ := mem_rayChain.mp hx
      have hdiff : (S \ (fun j : ℕ ↦ insertCoord c.1.1 j c.2.1) '' { j | j ≤ k }).Infinite :=
        hS_inf.sdiff ((Set.finite_le_nat k).image _)
      obtain ⟨y, hyS, hy_not⟩ := hdiff.nonempty
      obtain ⟨j, hj⟩ := mem_rayChain.mp (hS hyS)
      have hkj : k ≤ j := by
        by_contra! hlt
        exact hy_not ⟨j, hlt.le, hj.symm⟩
      exact ⟨y, hyS, hj ▸ insertCoord_monotone c.1.1 hkj le_rfl⟩)
    (fun c ↦ by
      rw [rayChain_def, show { x | ∃ k : ℕ, x = insertCoord c.1.1 k c.2.1 } =
          (fun k : ℕ ↦ insertCoord c.1.1 k c.2.1) '' Set.univ from by ext x; simp [eq_comm]]
      exact Set.infinite_univ.image (insertCoord_strictMono_left c.1.1 c.2.1).injective.injOn)
    (fun c x hx y hyx ↦ by
      obtain ⟨k, rfl⟩ := mem_rayChain.mp hx
      have hdrop : dropCoord c.1.1 y ≤ c.2.1 := by
        simpa using dropCoord_monotone c.1.1 hyx
      let c' : RayIndex I := ⟨c.1, ⟨dropCoord c.1.1 y, (irredSlice I c.1.1).mem_of_le hdrop c.2.2⟩⟩
      exact ⟨c', rayIndex_mk_le_mk_same.mpr hdrop,
        mem_rayChain.mpr ⟨y c.1.1, (insertCoord_dropCoord c.1.1 y).symm⟩⟩)
    (fun c' c hcc' z hz ↦ by
      obtain ⟨hfst, hy⟩ := rayIndex_le_iff.mp hcc'
      rcases c' with ⟨i', y'⟩; rcases c with ⟨i, y⟩
      dsimp only at hfst hy; subst hfst
      obtain ⟨k, rfl⟩ := mem_rayChain.mp hz
      exact ⟨insertCoord _ k y.1, insertCoord_mem_rayChain I _ k,
        insertCoord_monotone _ le_rfl hy⟩)
    (fun c₁ c₂ hne ↦ by
      by_cases hfst : c₁.1 = c₂.1
      · rcases c₁ with ⟨i₁, y₁⟩; rcases c₂ with ⟨i₂, y₂⟩
        dsimp only at hfst; subst hfst
        have hemp : rayChain I ⟨i₁, y₁⟩ ∩ rayChain I ⟨i₁, y₂⟩ = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, mem_rayChain, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨k₁, rfl⟩, ⟨k₂, h2⟩⟩
          have hd := congrArg (dropCoord i₁.1) h2
          rw [dropCoord_insertCoord, dropCoord_insertCoord] at hd
          exact hne (Sigma.ext rfl (heq_of_eq (Subtype.ext hd)))
        rw [hemp]; exact Set.finite_empty
      · refine (finite_inter_irredOneDimIdeal (Subtype.coe_ne_coe.mpr hfst)
          (irredSlice I c₁.1.1) (irredSlice I c₂.1.1)).subset ?_
        rintro x ⟨hx₁, hx₂⟩
        obtain ⟨k₁, rfl⟩ := mem_rayChain.mp hx₁
        obtain ⟨k₂, hx₂'⟩ := mem_rayChain.mp hx₂
        refine ⟨by simp [c₁.2.2], ?_⟩
        rw [hx₂']; simp [c₂.2.2])).trans
    { toFun := fun J ↦ ⟨J.1, fun _ hx ↦ (iUnion_rayChain I) ▸ J.2 hx⟩
      invFun := fun J ↦ ⟨J.1, fun _ hx ↦ (iUnion_rayChain I).symm ▸ J.2 hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

end PosetOfChains

end Papers.arxiv_2210_08543
