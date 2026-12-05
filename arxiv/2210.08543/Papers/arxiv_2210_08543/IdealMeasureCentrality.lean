module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.OneDimIdealMeasure
public import Papers.arxiv_2210_08543.ValidIdealPrefixes

/-!
# Centrality of `idealCentralMeasure` and Valid-Prefix Positivity (`arXiv:2210.08543`)

Lean 4 proof that `idealCentralMeasure I hΛ` is an ideal-central measure on `IdealNumberingSeq I`
(`isIdealCentral_idealCentralMeasure`) and assigns positive probability to every valid ideal prefix
covering `overlapLowerSet I` (`idealCentralMeasure_prefixCyl_valid_pos`), supporting Section 1.3
of A. M. Vershik, *One-dimensional central measures on numberings of ordered sets*
(`arXiv:2210.08543v1`, `main.tex`, lines 118–129, before
`\end{document}`), under standard Lean axioms.

## Main declarations
- `idealCentralMeasure_prefixCyl_valid_pos`: positivity on valid ideal-prefix cylinders covering
  `overlapLowerSet I`.
- `isIdealCentral_idealCentralMeasure`: centrality
  `IsIdealCentral I.1 (idealCentralMeasure I hΛ)` verified both above `overlapLowerSet I` (via
  First-Hit factorization) and below `overlapLowerSet I` (via prefix-swapping involutions on
  `FirstHitCode I`).

## Formalization notes
Uses the non-strict `offsetLatticeSequences` repair documented in `LatticeSequences.lean`
(`main.tex`, line 137).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### Centrality of `idealCentralMeasure` and valid-prefix positivity -/

section IdealCentralProof

private lemma valid_mem_iff {d M : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {W : Fin M → Fin d → ℕ} {K : FinLowerSet (Fin d → ℕ)}
    (hW : IsValidIdealPrefix I W K) {z : Fin d → ℕ} :
    z ∈ K ↔ ∃ i : Fin M, W i = z :=
  (Set.ext_iff.mp ((isValidIdealPrefix_iff I W K).mp hW).2.1 z).symm

private lemma valid_apply_mem {d M : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {W : Fin M → Fin d → ℕ} {K : FinLowerSet (Fin d → ℕ)}
    (hW : IsValidIdealPrefix I W K) (i : Fin M) : W i ∈ K :=
  (valid_mem_iff hW).mpr ⟨i, rfl⟩

private lemma prefixCount_prependPrefix_add {α : Type*} {m : ℕ} (u : Fin m → α)
    (t : ℕ → α) (k : ℕ) (a : α) :
    prefixCount (prependPrefix u t) (m + k) a = wordCount u a + prefixCount t k a := by
  classical
  induction k with
  | zero =>
    rw [Nat.add_zero, prefixCount_zero, Nat.add_zero, prefixCount_def, wordCount_def,
      count_prefixMultiset]
    refine Finset.card_bij
      (fun i hi ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [prependPrefix_of_lt u _
          (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)] using
          (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h) fun j hj ↦
      ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, by
        simpa [prependPrefix_fin] using (Finset.mem_filter.mp hj).2⟩, Fin.eta _ _⟩
  | succ k ih =>
    rw [← Nat.add_assoc, prefixCount_succ, ih, prependPrefix_add, prefixCount_succ, Nat.add_assoc]

private theorem idealUnnorm_valid_of_overlap_le {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) {M : ℕ} {W : Fin M → Fin d → ℕ}
    {K : FinLowerSet (Fin d → ℕ)} (hW : IsValidIdealPrefix I W K)
    (hOK : overlapLowerSet I ≤ K) {A : Set (ℕ → Fin d → ℕ)} (hA : MeasurableSet A) :
    let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
    let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
      ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
    Measure.sum (idealComponentMeasure I hΛ) (prefixCyl W ∩ shiftTail M ⁻¹' A) =
      (∏ z ∈ K.toFinset \ (overlapLowerSet I).toFinset,
          ENNReal.ofReal (Λ (tailRayProj I z))) *
        bernoulliSeqMeasure hΛ
          (offsetLatticeSequences (RayIndex I)ᵒᵈ
              (fun d' ↦ rayPrefixLen I K (OrderDual.ofDual d')) ∩
            (encodeTailFromIdeal I K) ⁻¹' A) := by
  classical
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨hW_inj, _, hW_le, _⟩ := (isValidIdealPrefix_iff I W K).mp hW
  obtain ⟨p, hpM, u, hp_eq, hu_lat, hwc, hW_enc⟩ := validIdealPrefix_firstHit_of_overlap_le hW hOK
  have hpK : firstHitIdeal p ≤ K := fun z hz ↦ by
    obtain ⟨i, rfl⟩ := mem_firstHitIdeal.mp hz
    exact (hp_eq i) ▸ valid_apply_mem hW ⟨i.1, i.isLt.trans_le hpM⟩
  have hsub_cyl : prefixCyl W ∩ IdealNumberingSeq I ⊆ prefixCyl p.1.2 := fun x ⟨hxW, _⟩ ↦
    mem_prefixCyl.mpr fun i ↦ (mem_prefixCyl.mp hxW ⟨i.1, i.isLt.trans_le hpM⟩).trans (hp_eq i)
  have hzero_ne : ∀ q : FirstHitCode I, q ≠ p →
      idealComponentMeasure I hΛ q (prefixCyl W ∩ shiftTail M ⁻¹' A) = 0 := fun q hne ↦ by
    refine le_antisymm ?_ zero_le
    have hsub : prefixCyl W ∩ shiftTail M ⁻¹' A ⊆
        (prefixCyl p.1.2 ∩ IdealNumberingSeq I) ∪ (IdealNumberingSeq I)ᶜ := fun x hx ↦ by
      by_cases hxI : x ∈ IdealNumberingSeq I
      · exact Or.inl ⟨hsub_cyl ⟨hx.1, hxI⟩, hxI⟩
      · exact Or.inr hxI
    calc idealComponentMeasure I hΛ q (prefixCyl W ∩ shiftTail M ⁻¹' A)
        ≤ idealComponentMeasure I hΛ q
            ((prefixCyl p.1.2 ∩ IdealNumberingSeq I) ∪ (IdealNumberingSeq I)ᶜ) :=
          measure_mono hsub
      _ ≤ idealComponentMeasure I hΛ q (prefixCyl p.1.2 ∩ IdealNumberingSeq I) +
            idealComponentMeasure I hΛ q (IdealNumberingSeq I)ᶜ := measure_union_le _ _
      _ = 0 + 0 := by
          rw [idealComponentMeasure_compl_idealNumberingSeq I hΛ hpos q]
          congr 1
          have hdisj := firstHitCode_pairwiseDisjoint I (Set.mem_univ q) (Set.mem_univ p) hne
          have hemp : encodeSeq I q ⁻¹' (prefixCyl p.1.2 ∩ IdealNumberingSeq I) = ∅ := by
            ext r; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro hr; exact Set.disjoint_left.mp hdisj ⟨encodeSeq_mem_prefixCyl I q r, hr.2⟩ hr
          rw [idealComponentMeasure_def]; dsimp only
          rw [smul_apply, smul_eq_mul,
            Measure.map_apply (measurable_encodeSeq I q)
              ((measurableSet_prefixCyl p.1.2).inter (measurableSet_idealNumberingSeq _)),
            hemp, measure_empty, mul_zero]
      _ = 0 := add_zero 0
  rw [Measure.sum_apply _ ((measurableSet_prefixCyl W).inter ((measurable_shiftTail M) hA)),
    tsum_eq_single p hzero_ne, idealComponentMeasure_def]; dsimp only
  rw [smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_encodeSeq I p)
      ((measurableSet_prefixCyl W).inter ((measurable_shiftTail M) hA)),
    Measure.restrict_apply ((measurable_encodeSeq I p)
      ((measurableSet_prefixCyl W).inter ((measurable_shiftTail M) hA)))]
  let m := M - p.1.1
  have hm_add : p.1.1 + m = M := Nat.add_sub_of_le hpM
  have hpre_W : ∀ r : ℕ → (RayIndex I)ᵒᵈ, encodeSeq I p r ∈ prefixCyl W ↔ r ∈ prefixCyl u := by
    intro r; constructor
    · intro hr; rw [mem_prefixCyl]; intro j
      have hrj := mem_prefixCyl.mp hr ⟨p.1.1 + j.1, by omega⟩
      have hWj := hW_enc ⟨p.1.1 + j.1, by omega⟩
      have hnotO : W ⟨p.1.1 + j.1, by omega⟩ ∉ overlapLowerSet I := fun hO ↦ by
        obtain ⟨i, hi⟩ := ((isFirstHitPrefix_iff I p.1.2).mp p.2).2.2.2.2.1 _ hO
        have hval := congrArg (Fin.val : Fin M → ℕ) (hW_inj ((hp_eq i).trans hi |>.symm))
        dsimp only at hval
        have hilt := i.isLt; omega
      rw [hWj, encodePrefix_add] at hnotO
      have htr := tailRayProj_insertCoord_of_notMem_overlap I (OrderDual.ofDual (u j)) hnotO
      have hdec := congrFun (decodeTail_encodeSeq_eq (I := I) (p := p) (r := r)) j.1
      rw [decodeTail_apply, hrj, hWj, encodePrefix_add] at hdec
      exact hdec.symm.trans (htr.trans (OrderDual.toDual_ofDual _))
    · intro hr; rw [mem_prefixCyl]; intro i
      rcases lt_or_ge i.1 p.1.1 with hi | hi
      · rw [encodeSeq_lt I p r hi, ← hp_eq ⟨i.1, hi⟩]
      · have hi' : i.1 = p.1.1 + (i.1 - p.1.1) := by omega
        let j : Fin m := ⟨i.1 - p.1.1, by omega⟩
        have hcnt : prefixCount r j.1 (r j.1) =
            (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j.1 ∧ u k = u j).card := by
          rw [prefixCount_def]
          refine Finset.card_bij
            (fun k hk ↦ ⟨k, (Finset.mem_range.mp (Finset.mem_filter.mp hk).1).trans j.isLt⟩)
            (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_range.mp (Finset.mem_filter.mp hk).1, by
              have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
              have heq := (Finset.mem_filter.mp hk).2
              rw [← mem_prefixCyl.mp hr ⟨k, hlt.trans j.isLt⟩, ← mem_prefixCyl.mp hr j]
              exact heq⟩)
            (fun _ _ _ _ h ↦ congrArg Fin.val h)
            (fun k hk ↦ ⟨k.1, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hk).2.1,
                by rw [mem_prefixCyl.mp hr k, mem_prefixCyl.mp hr j]
                   exact (Finset.mem_filter.mp hk).2.2⟩, Fin.eta _ _⟩)
        conv_lhs => rw [hi']
        rw [encodeSeq_add, hW_enc i]
        have hij : (⟨i.1, by omega⟩ : Fin (p.1.1 + m)) = ⟨p.1.1 + j.1, by omega⟩ :=
          Fin.ext (by dsimp only [j]; omega)
        rw [hij, encodePrefix_add]
        have hrj : r j.1 = u j := mem_prefixCyl.mp hr j
        have hdec : (let _ := Classical.decEq (RayIndex I)ᵒᵈ
            (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j.1 ∧ u k = u j).card) =
            prefixCount r j.1 (r j.1) := by
          convert hcnt.symm
        dsimp only
        rw [hdec, ← hrj]
  have hshift_eq : ∀ r : ℕ → (RayIndex I)ᵒᵈ, r ∈ prefixCyl u →
      shiftTail M (encodeSeq I p r) = encodeTailFromIdeal I K (shiftTail m r) := by
    intro r hr; funext k
    rw [shiftTail_apply, show M + k = p.1.1 + (m + k) by omega, encodeSeq_add,
      encodeTailFromIdeal_apply, shiftTail_apply]
    have hpre_r : prependPrefix u (shiftTail m r) = r := prependPrefix_shiftTail_eq hr
    have hcnt : prefixCount r (m + k) (shiftTail m r k) =
        wordCount u (shiftTail m r k) + prefixCount (shiftTail m r) k (shiftTail m r k) := by
      have h' := prefixCount_prependPrefix_add u (shiftTail m r) k (shiftTail m r k)
      conv_lhs at h' => rw [hpre_r]
      exact h'
    have hlen : firstHitOffset I p (shiftTail m r k) + wordCount u (shiftTail m r k) =
        rayPrefixLen I K (OrderDual.ofDual (shiftTail m r k)) := by
      rw [hwc]
      have hmono := rayPrefixLen_mono I hpK (OrderDual.ofDual (shiftTail m r k))
      rw [firstHitOffset_def]; omega
    rw [shiftTail_apply] at hcnt hlen
    dsimp only; rw [hcnt, ← Nat.add_assoc, hlen]
  have hlat_iff : ∀ r : ℕ → (RayIndex I)ᵒᵈ, r ∈ prefixCyl u →
      (r ∈ offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p) ↔
        shiftTail m r ∈ offsetLatticeSequences (RayIndex I)ᵒᵈ
          (fun d' ↦ rayPrefixLen I K (OrderDual.ofDual d'))) := by
    intro r hr
    have hpre_r : prependPrefix u (shiftTail m r) = r := prependPrefix_shiftTail_eq hr
    simp only [mem_offsetLatticeSequences, isOffsetLatticeSeq_iff]
    constructor
    · intro hl a b hba k
      have h := hl hba (m + k)
      have hcnt : ∀ q : (RayIndex I)ᵒᵈ,
          prefixCount r (m + k) q = wordCount u q + prefixCount (shiftTail m r) k q := fun q ↦ by
        have h' := prefixCount_prependPrefix_add u (shiftTail m r) k q
        conv_lhs at h' => rw [hpre_r]
        exact h'
      have hlen : ∀ q, firstHitOffset I p q + wordCount u q =
          rayPrefixLen I K (OrderDual.ofDual q) := fun q ↦ by
        rw [hwc]
        have hmono := rayPrefixLen_mono I hpK (OrderDual.ofDual q)
        rw [firstHitOffset_def]; omega
      rw [hcnt b, hcnt a] at h
      have := hlen b; have := hlen a; omega
    · intro hl a b hba n
      rcases le_or_gt n m with hn | hn
      · have hcnt : ∀ q : (RayIndex I)ᵒᵈ,
            prefixCount r n q =
              (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < n ∧ u i = q).card := fun q ↦ by
          rw [prefixCount_def]
          refine Finset.card_bij
            (fun k hk ↦ ⟨k, (Finset.mem_range.mp (Finset.mem_filter.mp hk).1).trans_le hn⟩)
            (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_range.mp (Finset.mem_filter.mp hk).1, by
              have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
              have heq := (Finset.mem_filter.mp hk).2
              rwa [← mem_prefixCyl.mp hr ⟨k, hlt.trans_le hn⟩]⟩)
            (fun _ _ _ _ h ↦ congrArg Fin.val h)
            (fun i hi ↦ ⟨i.1, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.1,
                by rw [mem_prefixCyl.mp hr i]; exact (Finset.mem_filter.mp hi).2.2⟩, Fin.eta _ _⟩)
        rw [hcnt b, hcnt a]
        exact (isOffsetLatticePrefix_iff (firstHitOffset I p) u).mp hu_lat hba n hn
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.le
        have hcnt : ∀ q : (RayIndex I)ᵒᵈ,
            prefixCount r (m + k) q = wordCount u q + prefixCount (shiftTail m r) k q := fun q ↦ by
          have h' := prefixCount_prependPrefix_add u (shiftTail m r) k q
          conv_lhs at h' => rw [hpre_r]
          exact h'
        have hlen : ∀ q, firstHitOffset I p q + wordCount u q =
            rayPrefixLen I K (OrderDual.ofDual q) := fun q ↦ by
          rw [hwc]
          have hmono := rayPrefixLen_mono I hpK (OrderDual.ofDual q)
          rw [firstHitOffset_def]; omega
        have := hl hba k; have := hlen b; have := hlen a
        rw [hcnt b, hcnt a]; omega
  have hset_eq : (encodeSeq I p ⁻¹' (prefixCyl W ∩ shiftTail M ⁻¹' A)) ∩
      offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p) =
      prefixCyl u ∩ shiftTail m ⁻¹'
        (offsetLatticeSequences (RayIndex I)ᵒᵈ
            (fun d' ↦ rayPrefixLen I K (OrderDual.ofDual d')) ∩
          (encodeTailFromIdeal I K) ⁻¹' A) := by
    ext r; simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨⟨hrW, hrA⟩, hrlat⟩
      have hru := (hpre_W r).mp hrW
      refine ⟨hru, (hlat_iff r hru).mp hrlat, ?_⟩
      rwa [← hshift_eq r hru]
    · rintro ⟨hru, hrlat, hrA⟩
      refine ⟨⟨(hpre_W r).mpr hru, ?_⟩, (hlat_iff r hru).mpr hrlat⟩
      rwa [hshift_eq r hru]
  have hmeas_E : MeasurableSet
      (offsetLatticeSequences (RayIndex I)ᵒᵈ (fun d' ↦ rayPrefixLen I K (OrderDual.ofDual d')) ∩
        (encodeTailFromIdeal I K) ⁻¹' A) :=
    (measurableSet_offsetLatticeSequences _).inter ((measurable_encodeTailFromIdeal I K) hA)
  rw [hset_eq, bernoulliSeqMeasure_prefixCyl_inter_shiftTail hΛ u hmeas_E, ← mul_assoc]
  congr 1
  have hdisj : Disjoint ((firstHitIdeal p).toFinset \ (overlapLowerSet I).toFinset)
      (Finset.univ.image fun j : Fin m ↦ W ⟨p.1.1 + j.1, by omega⟩) := by
    rw [Finset.disjoint_left]
    rintro z hzG hzimg
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzimg
    obtain ⟨i, hi⟩ := mem_firstHitIdeal.mp (FinLowerSet.mem_toFinset.mp (Finset.mem_sdiff.mp hzG).1)
    have hval := congrArg (Fin.val : Fin M → ℕ) (hW_inj ((hp_eq i).trans hi))
    dsimp only at hval
    have hilt := i.isLt; omega
  have hunion : ((firstHitIdeal p).toFinset \ (overlapLowerSet I).toFinset) ∪
      (Finset.univ.image fun j : Fin m ↦ W ⟨p.1.1 + j.1, by omega⟩) =
      K.toFinset \ (overlapLowerSet I).toFinset := by
    ext z
    simp only [Finset.mem_union, Finset.mem_sdiff, FinLowerSet.mem_toFinset, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hzG, hzO⟩ | ⟨j, hj⟩)
      · exact ⟨hpK hzG, hzO⟩
      · refine ⟨hj ▸ valid_apply_mem hW _, fun hO ↦ ?_⟩
        obtain ⟨i, hi⟩ := ((isFirstHitPrefix_iff I p.1.2).mp p.2).2.2.2.2.1 _ hO
        have hval := congrArg (Fin.val : Fin M → ℕ) (hW_inj ((hp_eq i).trans (hi.trans hj.symm)))
        dsimp only at hval
        have hilt := i.isLt; omega
    · rintro ⟨hzK, hzO⟩
      obtain ⟨i, hi⟩ := (valid_mem_iff hW).mp hzK
      rcases lt_or_ge i.1 p.1.1 with hilt | hge
      · exact Or.inl ⟨mem_firstHitIdeal.mpr ⟨⟨i.1, hilt⟩, (hp_eq ⟨i.1, hilt⟩).symm.trans hi⟩, hzO⟩
      · refine Or.inr ⟨⟨i.1 - p.1.1, by omega⟩, ?_⟩
        have heq : (⟨p.1.1 + (i.1 - p.1.1), by omega⟩ : Fin M) = i :=
          Fin.ext (by dsimp only; omega)
        rw [heq]; exact hi
  rw [← hunion, Finset.prod_union hdisj,
    Finset.prod_image (fun j₁ _ j₂ _ heq ↦ Fin.ext (by
      have hval := congrArg (Fin.val : Fin M → ℕ) (hW_inj heq)
      dsimp only at hval; omega))]
  congr 2
  ext j
  congr 2
  have hWj := hW_enc ⟨p.1.1 + j.1, by omega⟩
  have hnotO : W ⟨p.1.1 + j.1, by omega⟩ ∉ overlapLowerSet I := fun hO ↦ by
    obtain ⟨i, hi⟩ := ((isFirstHitPrefix_iff I p.1.2).mp p.2).2.2.2.2.1 _ hO
    have hval := congrArg (Fin.val : Fin M → ℕ) (hW_inj ((hp_eq i).trans hi |>.symm))
    dsimp only at hval
    have hilt := i.isLt; omega
  rw [hWj, encodePrefix_add] at hnotO ⊢
  dsimp only at hnotO ⊢
  rw [tailRayProj_insertCoord_of_notMem_overlap I _ hnotO, OrderDual.toDual_ofDual]

/-- Positivity of any valid prefix cylinder covering `overlapLowerSet I` under
`idealCentralMeasure I hΛ`. -/
theorem idealCentralMeasure_prefixCyl_valid_pos {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) (hord : AgreesWithOrder Λ)
    {M : ℕ} {W : Fin M → Fin d → ℕ} {K : FinLowerSet (Fin d → ℕ)}
    (hW : IsValidIdealPrefix I W K) (hOK : overlapLowerSet I ≤ K) :
    0 < idealCentralMeasure I hΛ (prefixCyl W) := by
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  rw [idealCentralMeasure_def, smul_apply, smul_eq_mul,
    show prefixCyl W = prefixCyl W ∩ shiftTail M ⁻¹' Set.univ by simp,
    idealUnnorm_valid_of_overlap_le I hΛ hpos hW hOK MeasurableSet.univ,
    Set.preimage_univ, Set.inter_univ]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (firstHitTotalWeight_ne_top I hΛ hpos))
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun z _ ↦
      (ENNReal.ofReal_pos.mpr (hpos _)).ne')
      (measure_offsetLatticeSequences_pos hΛ hord fun a b hba ↦
        rayPrefixLen_antitone I K (show OrderDual.ofDual a ≤ OrderDual.ofDual b from hba.le)).ne')

private def MatchPrefix {d M : ℕ} (U : Fin M → Fin d → ℕ)
    {I : MinOneIdealPoset (Fin d → ℕ)} (p : FirstHitCode I) : Prop :=
  ∃ hp : M < p.1.1, ∀ i : Fin M, p.1.2 ⟨i.1, i.isLt.trans hp⟩ = U i

private def swapFirstHit {d M : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {K : FinLowerSet (Fin d → ℕ)} {U V : Fin M → Fin d → ℕ}
    (hU : IsValidIdealPrefix I U K) (hV : IsValidIdealPrefix I V K)
    (p : FirstHitCode I) (hp : MatchPrefix U p) : FirstHitCode I :=
  ⟨⟨p.1.1, fun j ↦ if hj : j.1 < M then V ⟨j.1, hj⟩ else p.1.2 j⟩, by
    obtain ⟨hV_inj, _, hV_le, hV_mono⟩ := (isValidIdealPrefix_iff I V K).mp hV
    let w' : Fin p.1.1 → Fin d → ℕ :=
      fun j ↦ if hj : j.1 < M then V ⟨j.1, hj⟩ else p.1.2 j
    have hw'_range : Set.range w' = Set.range p.1.2 := by
      ext z; simp only [Set.mem_range, w']; constructor
      · rintro ⟨j, rfl⟩; split_ifs with hj
        · obtain ⟨i, hi⟩ := (valid_mem_iff hU).mp (valid_apply_mem hV ⟨j.1, hj⟩)
          exact ⟨⟨i.1, i.isLt.trans hp.1⟩, (hp.2 i).trans hi⟩
        · exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        rcases lt_or_ge j.1 M with hj | hj
        · have hzK : p.1.2 j ∈ K := (hp.2 ⟨j.1, hj⟩) ▸ valid_apply_mem hU ⟨j.1, hj⟩
          obtain ⟨i, hi⟩ := (valid_mem_iff hV).mp hzK
          exact ⟨⟨i.1, i.isLt.trans hp.1⟩, by simp [i.isLt, hi]⟩
        · exact ⟨j, by simp [Nat.not_lt.mpr hj]⟩
    refine (isFirstHitPrefix_iff I w').mpr ⟨fun j ↦ ?_, fun j₁ j₂ heq ↦ ?_,
      fun j₁ j₂ hlt ↦ ?_, fun j y hlt ↦ ?_, fun z hz ↦ ?_, ?_⟩
    · dsimp only [w']; split_ifs with hj
      · exact hV_le (valid_apply_mem hV _)
      · exact ((isFirstHitPrefix_iff I p.1.2).mp p.2).1 j
    · dsimp only [w'] at heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) (hV_inj heq))
      · obtain ⟨i, hi⟩ := (valid_mem_iff hU).mp (heq ▸ valid_apply_mem hV ⟨j₁.1, h1⟩)
        have hval := congrArg (Fin.val : Fin p.1.1 → ℕ)
          (((isFirstHitPrefix_iff I p.1.2).mp p.2).2.1 ((hp.2 i).trans hi))
        dsimp only at hval; omega
      · obtain ⟨i, hi⟩ := (valid_mem_iff hU).mp (heq.symm ▸ valid_apply_mem hV ⟨j₂.1, h2⟩)
        have hval := congrArg (Fin.val : Fin p.1.1 → ℕ)
          (((isFirstHitPrefix_iff I p.1.2).mp p.2).2.1 ((hp.2 i).trans hi))
        dsimp only at hval; omega
      · exact ((isFirstHitPrefix_iff I p.1.2).mp p.2).2.1 heq
    · dsimp only [w'] at hlt
      split_ifs at hlt with h1 h2 h2
      · exact Fin.lt_def.mpr (Fin.lt_def.mp (hV_mono hlt))
      · exact Fin.lt_def.mpr (by omega)
      · have hzK : p.1.2 j₁ ∈ K := K.mem_of_le hlt.le (valid_apply_mem hV ⟨j₂.1, h2⟩)
        obtain ⟨i, hi⟩ := (valid_mem_iff hU).mp hzK
        have hval := congrArg (Fin.val : Fin p.1.1 → ℕ)
          (((isFirstHitPrefix_iff I p.1.2).mp p.2).2.1 ((hp.2 i).trans hi))
        dsimp only at hval; omega
      · exact ((isFirstHitPrefix_iff I p.1.2).mp p.2).2.2.1 hlt
    · dsimp only [w'] at hlt ⊢
      split_ifs at hlt with hj
      · have hyK : y ∈ K := K.mem_of_le hlt.le (valid_apply_mem hV ⟨j.1, hj⟩)
        obtain ⟨k, hk⟩ := (valid_mem_iff hV).mp hyK
        have hkj := hV_mono (hk.symm ▸ hlt)
        exact ⟨⟨k.1, k.isLt.trans hp.1⟩, Fin.lt_def.mp hkj, by simp [k.isLt, hk]⟩
      · obtain ⟨k, hk, hky⟩ := ((isFirstHitPrefix_iff I p.1.2).mp p.2).2.2.2.1 j y hlt
        rcases lt_or_ge k.1 M with hkm | hkm
        · have hyK : y ∈ K := hky ▸ (hp.2 ⟨k.1, hkm⟩) ▸ valid_apply_mem hU ⟨k.1, hkm⟩
          obtain ⟨k', hk'⟩ := (valid_mem_iff hV).mp hyK
          have hk'_lt : k'.1 < M := k'.isLt
          exact ⟨⟨k'.1, k'.isLt.trans hp.1⟩, Fin.lt_def.mpr (by dsimp only; omega),
            by simp [k'.isLt, hk']⟩
        · exact ⟨k, hk, by simp [Nat.not_lt.mpr hkm, hky]⟩
    · obtain ⟨j, hj⟩ := ((isFirstHitPrefix_iff I p.1.2).mp p.2).2.2.2.2.1 z hz
      rw [← Set.mem_range, hw'_range]
      exact ⟨j, hj⟩
    · rcases ((isFirstHitPrefix_iff I p.1.2).mp p.2).2.2.2.2.2 with h0 | ⟨hm, hl⟩
      · have := hp.1; omega
      · right; refine ⟨hm, ?_⟩
        dsimp only [w']; simp [show ¬ p.1.1 - 1 < M by have := hp.1; omega, hl]⟩

private lemma matchPrefix_swapFirstHit {d M : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {K : FinLowerSet (Fin d → ℕ)} {U V : Fin M → Fin d → ℕ}
    (hU : IsValidIdealPrefix I U K) (hV : IsValidIdealPrefix I V K)
    (p : FirstHitCode I) (hp : MatchPrefix U p) :
    MatchPrefix V (swapFirstHit hU hV p hp) := by
  refine ⟨hp.1, fun i ↦ ?_⟩
  change (if hj : i.1 < M then V ⟨i.1, hj⟩ else p.1.2 ⟨i.1, i.isLt.trans hp.1⟩) = V i
  simp [i.isLt]

private lemma swapFirstHit_swapFirstHit {d M : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {K : FinLowerSet (Fin d → ℕ)} {U V : Fin M → Fin d → ℕ}
    (hU : IsValidIdealPrefix I U K) (hV : IsValidIdealPrefix I V K)
    (p : FirstHitCode I) (hp : MatchPrefix U p) :
    swapFirstHit hV hU (swapFirstHit hU hV p hp) (matchPrefix_swapFirstHit hU hV p hp) = p := by
  rcases p with ⟨⟨n, w⟩, hw⟩
  apply Subtype.ext
  refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
  change (if hj : j.1 < M then U ⟨j.1, hj⟩ else
    if hj' : j.1 < M then V ⟨j.1, hj'⟩ else w j) = w j
  split_ifs with hj
  · exact (hp.2 ⟨j.1, hj⟩).symm
  · rfl

private lemma firstHitIdeal_swapFirstHit {d M : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {K : FinLowerSet (Fin d → ℕ)} {U V : Fin M → Fin d → ℕ}
    (hU : IsValidIdealPrefix I U K) (hV : IsValidIdealPrefix I V K)
    (p : FirstHitCode I) (hp : MatchPrefix U p) :
    firstHitIdeal (swapFirstHit hU hV p hp) = firstHitIdeal p := by
  apply SetLike.coe_injective
  ext z
  simp only [SetLike.mem_coe, mem_firstHitIdeal]
  constructor
  · rintro ⟨j, rfl⟩
    change ∃ i, p.1.2 i = if hj : j.1 < M then V ⟨j.1, hj⟩ else p.1.2 j
    split_ifs with hj
    · obtain ⟨i, hi⟩ := (valid_mem_iff hU).mp (valid_apply_mem hV ⟨j.1, hj⟩)
      exact ⟨⟨i.1, i.isLt.trans hp.1⟩, (hp.2 i).trans hi⟩
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    rcases lt_or_ge j.1 M with hj | hj
    · obtain ⟨i, hi⟩ := (valid_mem_iff hV).mp ((hp.2 ⟨j.1, hj⟩) ▸ valid_apply_mem hU ⟨j.1, hj⟩)
      refine ⟨⟨i.1, i.isLt.trans hp.1⟩, ?_⟩
      change (if hi' : i.1 < M then V ⟨i.1, hi'⟩ else p.1.2 ⟨i.1, i.isLt.trans hp.1⟩) = p.1.2 j
      simp [i.isLt, hi]
    · refine ⟨j, ?_⟩
      change (if hj' : j.1 < M then V ⟨j.1, hj'⟩ else p.1.2 j) = p.1.2 j
      simp [Nat.not_lt.mpr hj]

private lemma firstHitOffset_swapFirstHit {d M : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {K : FinLowerSet (Fin d → ℕ)} {U V : Fin M → Fin d → ℕ}
    (hU : IsValidIdealPrefix I U K) (hV : IsValidIdealPrefix I V K)
    (p : FirstHitCode I) (hp : MatchPrefix U p) :
    firstHitOffset I (swapFirstHit hU hV p hp) = firstHitOffset I p := by
  funext c
  rw [firstHitOffset_def, firstHitOffset_def, firstHitIdeal_swapFirstHit]

private lemma shiftTail_encodeSeq_swapFirstHit {d M : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {K : FinLowerSet (Fin d → ℕ)} {U V : Fin M → Fin d → ℕ}
    (hU : IsValidIdealPrefix I U K) (hV : IsValidIdealPrefix I V K)
    (p : FirstHitCode I) (hp : MatchPrefix U p) (r : ℕ → (RayIndex I)ᵒᵈ) :
    shiftTail M (encodeSeq I (swapFirstHit hU hV p hp) r) = shiftTail M (encodeSeq I p r) := by
  funext k
  rw [shiftTail_apply, shiftTail_apply]
  rcases lt_or_ge (M + k) p.1.1 with hlt | hge
  · rw [encodeSeq_lt I (swapFirstHit hU hV p hp) r hlt, encodeSeq_lt I p r hlt]
    change (if hj : M + k < M then V ⟨M + k, hj⟩ else p.1.2 ⟨M + k, hlt⟩) =
      p.1.2 ⟨M + k, hlt⟩
    simp [show ¬ M + k < M by omega]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge
    have hp_len : (swapFirstHit hU hV p hp).1.1 = p.1.1 := rfl
    rw [hm, encodeSeq_add, ← hp_len, encodeSeq_add, firstHitOffset_swapFirstHit]

private lemma idealComponentMeasure_prefixCyl_swapFirstHit {d M : ℕ}
    (I : MinOneIdealPoset (Fin d → ℕ)) {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    {K : FinLowerSet (Fin d → ℕ)} {U V : Fin M → Fin d → ℕ}
    (hU : IsValidIdealPrefix I U K) (hV : IsValidIdealPrefix I V K)
    (p : FirstHitCode I) (hp : MatchPrefix U p) {A : Set (ℕ → Fin d → ℕ)}
    (hA : MeasurableSet A) :
    idealComponentMeasure I hΛ p (prefixCyl U ∩ shiftTail M ⁻¹' A) =
      idealComponentMeasure I hΛ (swapFirstHit hU hV p hp) (prefixCyl V ∩ shiftTail M ⁻¹' A) := by
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  let p' := swapFirstHit hU hV p hp
  have hp' : MatchPrefix V p' := matchPrefix_swapFirstHit hU hV p hp
  have hmeasU : MeasurableSet (prefixCyl U ∩ shiftTail M ⁻¹' A) :=
    (measurableSet_prefixCyl U).inter ((measurable_shiftTail M) hA)
  have hmeasV : MeasurableSet (prefixCyl V ∩ shiftTail M ⁻¹' A) :=
    (measurableSet_prefixCyl V).inter ((measurable_shiftTail M) hA)
  have hpre : encodeSeq I p ⁻¹' (prefixCyl U ∩ shiftTail M ⁻¹' A) =
      encodeSeq I p' ⁻¹' (prefixCyl V ∩ shiftTail M ⁻¹' A) := by
    ext r
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    have h1 : encodeSeq I p r ∈ prefixCyl U := mem_prefixCyl.mpr fun i ↦ by
      rw [encodeSeq_lt I p r (i.isLt.trans hp.1), hp.2 i]
    have h2 : encodeSeq I p' r ∈ prefixCyl V := mem_prefixCyl.mpr fun i ↦ by
      rw [encodeSeq_lt I p' r (i.isLt.trans hp'.1), hp'.2 i]
    simp only [h1, h2, true_and]
    rw [shiftTail_encodeSeq_swapFirstHit hU hV p hp r]
  rw [idealComponentMeasure_def, idealComponentMeasure_def]; dsimp only
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply (measurable_encodeSeq I p) hmeasU,
    Measure.map_apply (measurable_encodeSeq I p') hmeasV,
    firstHitIdeal_swapFirstHit, firstHitOffset_swapFirstHit, hpre]

private lemma idealComponentMeasure_prefixCyl_eq_zero_of_not_matchPrefix {d M : ℕ}
    (I : MinOneIdealPoset (Fin d → ℕ)) {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    {K : FinLowerSet (Fin d → ℕ)} {U : Fin M → Fin d → ℕ}
    (hU : IsValidIdealPrefix I U K) (hnotO : ¬ overlapLowerSet I ≤ K)
    (p : FirstHitCode I) (hnot : ¬ MatchPrefix U p)
    {A : Set (ℕ → Fin d → ℕ)} (hA : MeasurableSet A) :
    idealComponentMeasure I hΛ p (prefixCyl U ∩ shiftTail M ⁻¹' A) = 0 := by
  let _ : MeasurableSpace (RayIndex I)ᵒᵈ := ⊤
  let _ : DiscreteMeasurableSpace (RayIndex I)ᵒᵈ :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hmeasU : MeasurableSet (prefixCyl U ∩ shiftTail M ⁻¹' A) :=
    (measurableSet_prefixCyl U).inter ((measurable_shiftTail M) hA)
  have hemp : encodeSeq I p ⁻¹' (prefixCyl U ∩ shiftTail M ⁻¹' A) = ∅ := by
    ext r
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hrU _
    by_cases hp : M < p.1.1
    · apply hnot
      refine ⟨hp, fun i ↦ ?_⟩
      exact (encodeSeq_lt I p r (i.isLt.trans hp)).symm.trans (mem_prefixCyl.mp hrU i)
    · apply hnotO
      intro z hz
      obtain ⟨j, rfl⟩ := mem_firstHitIdeal.mp (overlapLowerSet_le_firstHitIdeal p hz)
      have hjM : j.1 < M := by omega
      have h1 := encodeSeq_lt I p r j.isLt
      have h2 := mem_prefixCyl.mp hrU ⟨j.1, hjM⟩
      exact h1 ▸ h2 ▸ valid_apply_mem hU ⟨j.1, hjM⟩
  rw [idealComponentMeasure_def]; dsimp only
  rw [smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_encodeSeq I p) hmeasU, hemp, measure_empty, mul_zero]

private theorem idealUnnorm_valid_eq_of_not_overlap_le {d : ℕ}
    (I : MinOneIdealPoset (Fin d → ℕ)) {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    {M : ℕ} {W₁ W₂ : Fin M → Fin d → ℕ}
    {K : FinLowerSet (Fin d → ℕ)} (hW₁ : IsValidIdealPrefix I W₁ K)
    (hW₂ : IsValidIdealPrefix I W₂ K) (hnotO : ¬ overlapLowerSet I ≤ K)
    {A : Set (ℕ → Fin d → ℕ)} (hA : MeasurableSet A) :
    Measure.sum (idealComponentMeasure I hΛ) (prefixCyl W₁ ∩ shiftTail M ⁻¹' A) =
      Measure.sum (idealComponentMeasure I hΛ) (prefixCyl W₂ ∩ shiftTail M ⁻¹' A) := by
  classical
  by_cases hW_eq : W₁ = W₂
  · subst hW_eq; rfl
  · have hdisj : ∀ p : FirstHitCode I, ¬ (MatchPrefix W₁ p ∧ MatchPrefix W₂ p) := by
      rintro p ⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
      exact hW_eq (funext fun i ↦ (h1 i).symm.trans (h2 i))
    let σ : FirstHitCode I → FirstHitCode I := fun p ↦
      if hp1 : MatchPrefix W₁ p then swapFirstHit hW₁ hW₂ p hp1
      else if hp2 : MatchPrefix W₂ p then swapFirstHit hW₂ hW₁ p hp2
      else p
    have hσ_inv : Function.Involutive σ := by
      intro p
      dsimp only [σ]
      by_cases hp1 : MatchPrefix W₁ p
      · simp only [hp1, ↓reduceDIte]
        have hp2' : MatchPrefix W₂ (swapFirstHit hW₁ hW₂ p hp1) :=
          matchPrefix_swapFirstHit hW₁ hW₂ p hp1
        have hnot1 : ¬ MatchPrefix W₁ (swapFirstHit hW₁ hW₂ p hp1) := fun h1' ↦
          hdisj _ ⟨h1', hp2'⟩
        simp only [hnot1, ↓reduceDIte, hp2']
        exact swapFirstHit_swapFirstHit hW₁ hW₂ p hp1
      · simp only [hp1, ↓reduceDIte]
        by_cases hp2 : MatchPrefix W₂ p
        · simp only [hp2, ↓reduceDIte]
          have hp1' : MatchPrefix W₁ (swapFirstHit hW₂ hW₁ p hp2) :=
            matchPrefix_swapFirstHit hW₂ hW₁ p hp2
          simp only [hp1', ↓reduceDIte]
          exact swapFirstHit_swapFirstHit hW₂ hW₁ p hp2
        · simp only [hp2, ↓reduceDIte, hp1]
    let e : Equiv.Perm (FirstHitCode I) := hσ_inv.toPerm σ
    have hterm : ∀ p : FirstHitCode I,
        idealComponentMeasure I hΛ p (prefixCyl W₁ ∩ shiftTail M ⁻¹' A) =
          idealComponentMeasure I hΛ (e p) (prefixCyl W₂ ∩ shiftTail M ⁻¹' A) := by
      intro p
      change idealComponentMeasure I hΛ p (prefixCyl W₁ ∩ shiftTail M ⁻¹' A) =
        idealComponentMeasure I hΛ (σ p) (prefixCyl W₂ ∩ shiftTail M ⁻¹' A)
      dsimp only [σ]
      by_cases hp1 : MatchPrefix W₁ p
      · simp only [hp1, ↓reduceDIte]
        exact idealComponentMeasure_prefixCyl_swapFirstHit I hΛ hW₁ hW₂ p hp1 hA
      · simp only [hp1, ↓reduceDIte]
        rw [idealComponentMeasure_prefixCyl_eq_zero_of_not_matchPrefix I hΛ hW₁ hnotO p hp1 hA]
        by_cases hp2 : MatchPrefix W₂ p
        · simp only [hp2, ↓reduceDIte]
          have hp1' : MatchPrefix W₁ (swapFirstHit hW₂ hW₁ p hp2) :=
            matchPrefix_swapFirstHit hW₂ hW₁ p hp2
          have hnot2 : ¬ MatchPrefix W₂ (swapFirstHit hW₂ hW₁ p hp2) := fun h2' ↦
            hdisj _ ⟨hp1', h2'⟩
          exact (idealComponentMeasure_prefixCyl_eq_zero_of_not_matchPrefix I hΛ hW₂ hnotO _
            hnot2 hA).symm
        · simp only [hp2, ↓reduceDIte]
          exact (idealComponentMeasure_prefixCyl_eq_zero_of_not_matchPrefix I hΛ hW₂ hnotO p
            hp2 hA).symm
    have hmeas1 : MeasurableSet (prefixCyl W₁ ∩ shiftTail M ⁻¹' A) :=
      (measurableSet_prefixCyl W₁).inter ((measurable_shiftTail M) hA)
    have hmeas2 : MeasurableSet (prefixCyl W₂ ∩ shiftTail M ⁻¹' A) :=
      (measurableSet_prefixCyl W₂).inter ((measurable_shiftTail M) hA)
    rw [Measure.sum_apply _ hmeas1, Measure.sum_apply _ hmeas2]
    simp_rw [hterm]
    exact e.tsum_eq fun q ↦ idealComponentMeasure I hΛ q (prefixCyl W₂ ∩ shiftTail M ⁻¹' A)

/-- `idealCentralMeasure I hΛ` is central on `IdealNumberingSeq I`. -/
theorem isIdealCentral_idealCentralMeasure {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {Λ : (RayIndex I)ᵒᵈ → ℝ} (hΛ : IsProbabilityVector Λ)
    (hpos : ∀ c : (RayIndex I)ᵒᵈ, 0 < Λ c) (hord : AgreesWithOrder Λ) :
    IsIdealCentral I.1 (idealCentralMeasure I hΛ) := by
  rw [isIdealCentral_iff, isSetCentral_iff]
  refine ⟨(idealCentralMeasure_idealNumberingSeq_eq_one I hΛ hpos hord).2, ?_⟩
  intro M W₁ W₂ hm B hB
  let A := B ∩ { t | prependPrefix W₁ t ∈ IdealNumberingSeq I.1 ∧
    prependPrefix W₂ t ∈ IdealNumberingSeq I.1 }
  have hA : MeasurableSet A := hB.inter
    (((measurable_prependPrefix W₁) (measurableSet_idealNumberingSeq _)).inter
      ((measurable_prependPrefix W₂) (measurableSet_idealNumberingSeq _)))
  by_cases hne : (prefixCyl W₁ ∩ shiftTail M ⁻¹' A).Nonempty
  · obtain ⟨_, _, _, ht₁, ht₂⟩ := hne
    obtain ⟨K, hW₁, _⟩ := isValidIdealPrefix_of_prependPrefix_mem ht₁
    obtain ⟨K₂, hW₂, _⟩ := isValidIdealPrefix_of_prependPrefix_mem ht₂
    have hK_eq : K = K₂ := by
      apply SetLike.coe_injective
      rw [← ((isValidIdealPrefix_iff I W₁ K).mp hW₁).2.1,
        ← ((isValidIdealPrefix_iff I W₂ K₂).mp hW₂).2.1]
      obtain ⟨σ, rfl⟩ := (prefixMultiset_eq_iff_exists_perm W₁ W₂).mp hm
      rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
    subst hK_eq
    rw [idealCentralMeasure_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    by_cases hOK : overlapLowerSet I ≤ K
    · rw [idealUnnorm_valid_of_overlap_le I hΛ hpos hW₁ hOK hA,
        idealUnnorm_valid_of_overlap_le I hΛ hpos hW₂ hOK hA]
    · exact idealUnnorm_valid_eq_of_not_overlap_le I hΛ hW₁ hW₂ hOK hA
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hne₂ : prefixCyl W₂ ∩ shiftTail M ⁻¹' A = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hyW₂, hyA⟩
      have hx_in : prependPrefix W₁ (shiftTail M y) ∈ prefixCyl W₁ ∩ shiftTail M ⁻¹' A :=
        ⟨prependPrefix_mem_prefixCyl W₁ _, by simpa using hyA⟩
      rw [hne] at hx_in; exact hx_in
    rw [hne, hne₂]

end IdealCentralProof

end Papers.arxiv_2210_08543
