module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/


public import Papers.arxiv_2210_08543.IdealTailTransfer

/-!
# Valid Ideal Prefixes and First-Hit Factorization (`arXiv:2210.08543`)

Lean 4 formalization of valid order-compatible prefixes `IsValidIdealPrefix`, tail encoding
`encodeTailFromIdeal`, and factorization through `FirstHitCode I` whenever `overlapLowerSet I ≤ K`
(`validIdealPrefix_firstHit_of_overlap_le`), supporting the centrality proof of
`idealCentralMeasure` (`arXiv:2210.08543v1`, Section 1.3), under standard Lean axioms.

## Main declarations
- `IsValidIdealPrefix`, `isValidIdealPrefix_iff`
- `encodeTailFromIdeal`, `measurable_encodeTailFromIdeal`
- `isValidIdealPrefix_of_prependPrefix_mem`, `isValidIdealPrefix_card`
- `validIdealPrefix_firstHit_of_overlap_le`

## Formalization notes
Uses the non-strict `offsetLatticeSequences` repair documented in `LatticeSequences.lean`
(`main.tex`, line 137).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### Valid ideal prefixes and First-Hit factorization -/

section ValidIdealPrefixes

/-- Predicate stating that a finite prefix `W : Fin M → Fin d → ℕ` injectively and
order-compatibly enumerates the finite lower set `K ≤ I.1`. -/
def IsValidIdealPrefix {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) {M : ℕ}
    (W : Fin M → Fin d → ℕ) (K : FinLowerSet (Fin d → ℕ)) : Prop :=
  Function.Injective W ∧ Set.range W = (K : Set (Fin d → ℕ)) ∧ K.toLowerSet ≤ I.1 ∧
    ∀ ⦃i₁ i₂ : Fin M⦄, W i₁ < W i₂ → i₁ < i₂

/-- Unfolding characterization of `IsValidIdealPrefix`. -/
theorem isValidIdealPrefix_iff {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) {M : ℕ}
    (W : Fin M → Fin d → ℕ) (K : FinLowerSet (Fin d → ℕ)) :
    IsValidIdealPrefix I W K ↔
      Function.Injective W ∧ Set.range W = (K : Set (Fin d → ℕ)) ∧ K.toLowerSet ≤ I.1 ∧
        ∀ ⦃i₁ i₂ : Fin M⦄, W i₁ < W i₂ → i₁ < i₂ := Iff.rfl

private lemma isValidIdealPrefix_mem_iff {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)} {M : ℕ}
    {W : Fin M → Fin d → ℕ} {K : FinLowerSet (Fin d → ℕ)}
    (hW : IsValidIdealPrefix I W K) {z : Fin d → ℕ} :
    z ∈ K ↔ ∃ i : Fin M, W i = z :=
  (Set.ext_iff.mp hW.2.1 z).symm

private lemma isValidIdealPrefix_apply_mem {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)} {M : ℕ}
    {W : Fin M → Fin d → ℕ} {K : FinLowerSet (Fin d → ℕ)}
    (hW : IsValidIdealPrefix I W K) (i : Fin M) : W i ∈ K :=
  (isValidIdealPrefix_mem_iff hW).mpr ⟨i, rfl⟩

/-- Encode an infinite ray sequence `r'` past a finite lower set `K` inside `I.1`. -/
def encodeTailFromIdeal {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (K : FinLowerSet (Fin d → ℕ)) (r' : ℕ → (RayIndex I)ᵒᵈ) : ℕ → Fin d → ℕ :=
  fun k ↦
    let c := OrderDual.ofDual (r' k)
    insertCoord c.1.1 (rayPrefixLen I K c + prefixCount r' k (r' k)) c.2.1

/-- Pointwise evaluation of `encodeTailFromIdeal`. -/
@[simp]
theorem encodeTailFromIdeal_apply {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (K : FinLowerSet (Fin d → ℕ)) (r' : ℕ → (RayIndex I)ᵒᵈ) (k : ℕ) :
    encodeTailFromIdeal I K r' k =
      let c := OrderDual.ofDual (r' k)
      insertCoord c.1.1 (rayPrefixLen I K c + prefixCount r' k (r' k)) c.2.1 := by rfl

/-- `encodeTailFromIdeal I K` is measurable. -/
theorem measurable_encodeTailFromIdeal {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (K : FinLowerSet (Fin d → ℕ)) [MeasurableSpace (RayIndex I)ᵒᵈ]
    [DiscreteMeasurableSpace (RayIndex I)ᵒᵈ] :
    Measurable (encodeTailFromIdeal I K) := by
  classical
  refine Measurable.of_eval fun k ↦ ?_
  let g : (Fin (k + 1) → (RayIndex I)ᵒᵈ) → Fin d → ℕ := fun u ↦
    let c := OrderDual.ofDual (u (Fin.last k))
    let cnt := ((Finset.univ : Finset (Fin k)).filter fun j ↦
      u j.castSucc = u (Fin.last k)).card
    insertCoord c.1.1 (rayPrefixLen I K c + cnt) c.2.1
  have hcomp : (fun r' : ℕ → (RayIndex I)ᵒᵈ ↦ encodeTailFromIdeal I K r' k) =
      fun r' ↦ g (fun i : Fin (k + 1) ↦ r' i) := by
    funext r'; dsimp only [encodeTailFromIdeal, g]
    have hcnt : prefixCount r' k (r' k) =
        ((Finset.univ : Finset (Fin k)).filter fun j : Fin k ↦ r' (j : ℕ) = r' k).card := by
      rw [prefixCount_def]
      exact Finset.card_bij (fun a ha ↦ ⟨a, Finset.mem_range.mp (Finset.mem_filter.mp ha).1⟩)
        (fun _ ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h ↦ congrArg Fin.val h) fun j hj ↦
        ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt,
          (Finset.mem_filter.mp hj).2⟩, Fin.eta _ _⟩
    simp [hcnt]
  rw [hcomp]
  have hg : Measurable g := Measurable.of_discrete
  have hproj : Measurable (fun (r' : ℕ → (RayIndex I)ᵒᵈ) (i : Fin (k + 1)) ↦ r' i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  exact hg.comp hproj

/-- Any sequence in `IdealNumberingSeq I` starting with `W` makes `W` a valid prefix of
some `K` of cardinality `M`. -/
theorem isValidIdealPrefix_of_prependPrefix_mem {d : ℕ}
    {I : MinOneIdealPoset (Fin d → ℕ)} {M : ℕ} {W : Fin M → Fin d → ℕ} {t : ℕ → Fin d → ℕ}
    (ht : prependPrefix W t ∈ IdealNumberingSeq I) :
    ∃ K : FinLowerSet (Fin d → ℕ), IsValidIdealPrefix I W K ∧ K.card = M := by
  classical
  obtain ⟨ψ, hψ⟩ := mem_idealNumberingSeq.mp ht
  let K := ψ.prefixFinLowerSet M
  refine ⟨K, ⟨?_, ?_, ψ.prefixFinLowerSet_le_ideal M, ?_⟩, ψ.card_prefixFinLowerSet M⟩
  · intro i₁ i₂ heq
    have h1 : ψ.val i₁.1 = W i₁ := by rw [hψ, prependPrefix_fin]
    have h2 : ψ.val i₂.1 = W i₂ := by rw [hψ, prependPrefix_fin]
    exact Fin.ext (ψ.val_injective (h1.trans (heq.trans h2.symm)))
  · ext z; simp only [Set.mem_range, SetLike.mem_coe, K, IdealNumbering.mem_prefixFinLowerSet]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.isLt, by rw [hψ, prependPrefix_fin, hi]⟩,
      fun ⟨k, hk, hzk⟩ ↦ ⟨⟨k, hk⟩, by rw [← prependPrefix_fin W t ⟨k, hk⟩, ← hψ, hzk]⟩⟩
  · intro i₁ i₂ hlt
    have h1 : ψ.val i₁.1 = W i₁ := by rw [hψ, prependPrefix_fin]
    have h2 : ψ.val i₂.1 = W i₂ := by rw [hψ, prependPrefix_fin]
    have hlt' : ψ i₁.1 < ψ i₂.1 :=
      Subtype.coe_lt_coe.mp (show (ψ i₁.1 : Fin d → ℕ) < (ψ i₂.1 : Fin d → ℕ) by
        rw [← IdealNumbering.val_def, ← IdealNumbering.val_def, h1, h2]; exact hlt)
    exact Fin.lt_def.mpr (by simpa only [IdealNumbering.symm_apply] using ψ.strictMono_symm hlt')

/-- A finite lower set `K` enumerated by a length-`M` valid prefix `W` has cardinality `M`. -/
lemma isValidIdealPrefix_card {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)} {M : ℕ}
    {W : Fin M → Fin d → ℕ} {K : FinLowerSet (Fin d → ℕ)} (hW : IsValidIdealPrefix I W K) :
    K.card = M := by
  classical
  have hfin : K.toFinset = Finset.univ.image W := by
    ext z; simp only [FinLowerSet.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact (Set.ext_iff.mp hW.2.1 z).symm
  rw [FinLowerSet.card_def, hfin, Finset.card_image_of_injective _ hW.1, Finset.card_univ,
    Fintype.card_fin]

/-- Every valid prefix `W` whose ideal `K` covers `overlapLowerSet I` factors through a
First-Hit code `p` followed by a `firstHitOffset I p`-offset lattice word `u`. -/
lemma validIdealPrefix_firstHit_of_overlap_le {d : ℕ}
    {I : MinOneIdealPoset (Fin d → ℕ)} {M : ℕ} {W : Fin M → Fin d → ℕ}
    {K : FinLowerSet (Fin d → ℕ)} (hW : IsValidIdealPrefix I W K)
    (hOK : overlapLowerSet I ≤ K) :
    ∃ (p : FirstHitCode I) (hle : p.1.1 ≤ M) (u : Fin (M - p.1.1) → (RayIndex I)ᵒᵈ),
      (∀ i : Fin p.1.1, W ⟨i.1, i.isLt.trans_le hle⟩ = p.1.2 i) ∧
      IsOffsetLatticePrefix (firstHitOffset I p) u ∧
      (∀ d' : (RayIndex I)ᵒᵈ,
        wordCount u d' = rayPrefixLen I K (OrderDual.ofDual d') - firstHitOffset I p d') ∧
      (∀ i : Fin M, W i = encodePrefix I p u ⟨i.1, by omega⟩) := by
  classical
  by_cases hObot : overlapLowerSet I = ⊥
  · obtain ⟨p⟩ := instNonemptyFirstHitCode I
    have hp0 : p.1.1 = 0 := (firstHitCode_len_eq_zero_iff p).mpr hObot
    have hpG : firstHitIdeal p = ⊥ := by
      apply SetLike.coe_injective; ext z
      simp only [FinLowerSet.coe_bot, Set.mem_empty_iff_false, iff_false, SetLike.mem_coe,
        mem_firstHitIdeal]
      rintro ⟨i, _⟩; have hi := i.isLt; omega
    have hm_eq : M - p.1.1 = M := by omega
    let u : Fin (M - p.1.1) → (RayIndex I)ᵒᵈ :=
      fun j ↦ tailRayProj I (W ⟨j.1, by omega⟩)
    have hW_mem : ∀ j : Fin (M - p.1.1), W ⟨j.1, by omega⟩ ∈ I.1 := fun j ↦
      hW.2.2.1 (isValidIdealPrefix_apply_mem hW _)
    have hW_notO : ∀ j : Fin (M - p.1.1), W ⟨j.1, by omega⟩ ∉ overlapLowerSet I := fun j hO ↦
      FinLowerSet.notMem_bot _ (hObot ▸ hO)
    have hu_ray : ∀ (j : Fin (M - p.1.1)) (c : RayIndex I),
        u j = OrderDual.toDual c ↔ W ⟨j.1, by omega⟩ ∈ rayChain I c := by
      intro j c
      obtain ⟨c', hc', _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I (hW_mem j) (hW_notO j)
      have hrp := (rayProj_eq_some_iff I _ c').mpr ⟨hW_mem j, hW_notO j, hc'⟩
      rw [show u j = OrderDual.toDual c' from tailRayProj_eq_of_rayProj hrp, OrderDual.toDual_inj]
      exact ⟨fun h ↦ h ▸ hc', fun hc ↦
        (existsUnique_rayChain_of_mem_sdiff_overlap I (hW_mem j) (hW_notO j)).unique hc' hc⟩
    have hcnt_K : ∀ {k : ℕ} (hk : k ≤ M - p.1.1) (d' : (RayIndex I)ᵒᵈ),
        (Finset.univ.filter fun j : Fin (M - p.1.1) ↦ (j : ℕ) < k ∧ u j = d').card =
          (K.toFinset.filter fun z ↦
            z ∈ { z | ∃ j : Fin (M - p.1.1), (j : ℕ) < k ∧ W ⟨j.1, by omega⟩ = z } ∩
              rayChain I (OrderDual.ofDual d')).card := by
      intro k hk d'
      refine Finset.card_bij (fun j _ ↦ W ⟨j.1, by omega⟩)
        (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ Fin.ext (by
          have := congrArg (Fin.val : Fin M → ℕ) (hW.1 heq)
          dsimp only at this; omega))
        (fun z hz ↦ ?_)
      · obtain ⟨_, hjk, huj⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨FinLowerSet.mem_toFinset.mpr
          (isValidIdealPrefix_apply_mem hW _), ⟨j, hjk, rfl⟩,
          (hu_ray j _).mp (huj.trans (OrderDual.toDual_ofDual d').symm)⟩
      · obtain ⟨_, ⟨j, hjk, rfl⟩, hzc⟩ := Finset.mem_filter.mp hz
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk,
          ((hu_ray j _).mpr hzc).trans (OrderDual.toDual_ofDual d')⟩, rfl⟩
    have hlat : IsOffsetLatticePrefix (firstHitOffset I p) u := by
      rw [isOffsetLatticePrefix_iff]
      intro a b hba k hk
      have h0 : ∀ d' : (RayIndex I)ᵒᵈ, firstHitOffset I p d' = 0 := fun d' ↦ by
        rw [firstHitOffset_def, hpG, rayPrefixLen_bot]
      rw [h0 b, h0 a, add_zero, add_zero, hcnt_K hk b, hcnt_K hk a]
      let Gk : Set (Fin d → ℕ) := { z | ∃ j : Fin (M - p.1.1), (j : ℕ) < k ∧
        W ⟨j.1, by omega⟩ = z }
      have hGk_low : IsLowerSet Gk := fun z y hyz ⟨j, hj, hzj⟩ ↦ by
        have hyK : y ∈ K := K.mem_of_le hyz (hzj ▸ isValidIdealPrefix_apply_mem hW _)
        obtain ⟨j', hj'⟩ := (isValidIdealPrefix_mem_iff hW).mp hyK
        rcases eq_or_lt_of_le hyz with rfl | hlt
        · exact ⟨j, hj, hzj⟩
        · have hj'_lt := hW.2.2.2 (hj'.symm ▸ hzj ▸ hlt)
          exact ⟨⟨j'.1, by omega⟩, (Fin.lt_def.mp hj'_lt).trans hj, hj'⟩
      have hGk_fin : Gk.Finite := ((Set.finite_range W).subset fun _ ⟨j, _, hj⟩ ↦
        ⟨⟨j.1, by omega⟩, hj⟩)
      let GkFin : FinLowerSet (Fin d → ℕ) := ⟨⟨Gk, hGk_low⟩, hGk_fin⟩
      have hlen : ∀ d' : (RayIndex I)ᵒᵈ,
          (K.toFinset.filter fun z ↦ z ∈ Gk ∩ rayChain I (OrderDual.ofDual d')).card =
            rayPrefixLen I GkFin (OrderDual.ofDual d') := fun d' ↦ by
        rw [rayPrefixLen_def]
        refine Finset.card_bij (fun z _ ↦ z (OrderDual.ofDual d').1.1)
          (fun z hz ↦ by
            obtain ⟨_, hzG, hzc⟩ := Finset.mem_filter.mp hz
            obtain ⟨t, rfl⟩ := mem_rayChain.mp hzc
            rw [insertCoord_apply_self, Set.Finite.mem_toFinset]; exact hzG)
          (fun z₁ hz₁ z₂ hz₂ heq ↦ by
            obtain ⟨_, _, hzc₁⟩ := Finset.mem_filter.mp hz₁
            obtain ⟨_, _, hzc₂⟩ := Finset.mem_filter.mp hz₂
            obtain ⟨t₁, rfl⟩ := mem_rayChain.mp hzc₁
            obtain ⟨t₂, rfl⟩ := mem_rayChain.mp hzc₂
            simp only [insertCoord_apply_self] at heq; subst heq; rfl)
          (fun t ht ↦ by
            rw [Set.Finite.mem_toFinset] at ht
            obtain ⟨j, hj, hjt⟩ := ht
            exact ⟨insertCoord (OrderDual.ofDual d').1.1 t (OrderDual.ofDual d').2.1,
              Finset.mem_filter.mpr ⟨FinLowerSet.mem_toFinset.mpr
                (hjt ▸ isValidIdealPrefix_apply_mem hW _), ⟨j, hj, hjt⟩,
                insertCoord_mem_rayChain I _ t⟩, by simp⟩)
      rw [hlen b, hlen a]
      exact rayPrefixLen_antitone I GkFin (show OrderDual.ofDual a ≤ OrderDual.ofDual b from hba.le)
    have hwc : ∀ d' : (RayIndex I)ᵒᵈ,
        wordCount u d' = rayPrefixLen I K (OrderDual.ofDual d') - firstHitOffset I p d' := by
      intro d'
      rw [show firstHitOffset I p d' = 0 from by rw [firstHitOffset_def, hpG, rayPrefixLen_bot],
        Nat.sub_zero, wordCount_def, count_prefixMultiset,
        show (Finset.univ.filter fun j : Fin (M - p.1.1) ↦ u j = d') =
          Finset.univ.filter fun j : Fin (M - p.1.1) ↦ (j : ℕ) < M - p.1.1 ∧ u j = d' from by
          ext j; simp,
        hcnt_K le_rfl d', rayPrefixLen_def]
      refine Finset.card_bij (fun z _ ↦ z (OrderDual.ofDual d').1.1)
        (fun z hz ↦ by
          obtain ⟨hzK, _, hzc⟩ := Finset.mem_filter.mp hz
          obtain ⟨t, rfl⟩ := mem_rayChain.mp hzc
          rw [insertCoord_apply_self, Set.Finite.mem_toFinset]
          exact FinLowerSet.mem_toFinset.mp hzK)
        (fun z₁ hz₁ z₂ hz₂ heq ↦ by
          obtain ⟨_, _, hzc₁⟩ := Finset.mem_filter.mp hz₁
          obtain ⟨_, _, hzc₂⟩ := Finset.mem_filter.mp hz₂
          obtain ⟨t₁, rfl⟩ := mem_rayChain.mp hzc₁
          obtain ⟨t₂, rfl⟩ := mem_rayChain.mp hzc₂
          simp only [insertCoord_apply_self] at heq; subst heq; rfl)
        (fun t ht ↦ by
          rw [Set.Finite.mem_toFinset] at ht
          obtain ⟨j, hj⟩ := (isValidIdealPrefix_mem_iff hW).mp ht
          exact ⟨insertCoord (OrderDual.ofDual d').1.1 t (OrderDual.ofDual d').2.1,
            Finset.mem_filter.mpr ⟨FinLowerSet.mem_toFinset.mpr ht,
              ⟨⟨j.1, by omega⟩, by omega, hj⟩, insertCoord_mem_rayChain I _ t⟩, by simp⟩)
    refine ⟨p, (hp0 ▸ Nat.zero_le M), u, fun i ↦ absurd i.isLt (by omega), hlat, hwc, fun i ↦ ?_⟩
    let j₀ : Fin (M - p.1.1) := ⟨i.1, by omega⟩
    have hj_eq : (⟨i.1, by omega⟩ : Fin (p.1.1 + (M - p.1.1))) = ⟨p.1.1 + j₀.1, by omega⟩ :=
      Fin.ext (by dsimp only [j₀]; omega)
    rw [hj_eq, encodePrefix_add]
    have hnotO := hW_notO j₀
    have hmem := hW_mem j₀
    obtain ⟨c, hc_ray, _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I hmem hnotO
    have hrp := (rayProj_eq_some_iff I _ c).mpr ⟨hmem, hnotO, hc_ray⟩
    have hu_eq : u j₀ = OrderDual.toDual c := tailRayProj_eq_of_rayProj hrp
    obtain ⟨t, ht⟩ := mem_rayChain.mp hc_ray
    have ht_cnt : t = (Finset.univ.filter fun k : Fin (M - p.1.1) ↦
        (k : ℕ) < j₀.1 ∧ u k = u j₀).card := by
      rw [← Finset.card_range t]
      refine (Finset.card_bij (fun (k : Fin (M - p.1.1)) _ ↦ (W ⟨k.1, by omega⟩) c.1.1)
        (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun s hs ↦ ?_)).symm
      · obtain ⟨_, hki, huk⟩ := Finset.mem_filter.mp hk
        have hkc := (hu_ray k c).mp (huk.trans hu_eq)
        obtain ⟨s, hs⟩ := mem_rayChain.mp hkc
        rw [hs, insertCoord_apply_self, Finset.mem_range]
        by_contra! hts
        rcases eq_or_lt_of_le hts with rfl | hlt
        · have hidx := congrArg (Fin.val : Fin M → ℕ) (hW.1 (hs.trans ht.symm))
          dsimp only [j₀] at *; omega
        · have hlt_pt : W ⟨j₀.1, by omega⟩ < W ⟨k.1, by omega⟩ := by
            rw [ht, hs]; exact insertCoord_strictMono_left c.1.1 c.2.1 hlt
          have hidx := Fin.lt_def.mp (hW.2.2.2 hlt_pt)
          dsimp only [j₀] at *; omega
      · have h1 := (hu_ray k₁ c).mp ((Finset.mem_filter.mp hk₁).2.2.trans hu_eq)
        have h2 := (hu_ray k₂ c).mp ((Finset.mem_filter.mp hk₂).2.2.trans hu_eq)
        obtain ⟨s₁, hs₁⟩ := mem_rayChain.mp h1; obtain ⟨s₂, hs₂⟩ := mem_rayChain.mp h2
        rw [hs₁, hs₂, insertCoord_apply_self, insertCoord_apply_self] at heq; subst heq
        have hidx := congrArg (Fin.val : Fin M → ℕ) (hW.1 (hs₁.trans hs₂.symm))
        dsimp only at hidx; exact Fin.ext (by omega)
      · have hst := Finset.mem_range.mp hs
        have hlt_pt : insertCoord c.1.1 s c.2.1 < W ⟨j₀.1, by omega⟩ := by
          rw [ht]; exact insertCoord_strictMono_left c.1.1 c.2.1 hst
        have hmemK : insertCoord c.1.1 s c.2.1 ∈ K :=
          K.mem_of_le hlt_pt.le (isValidIdealPrefix_apply_mem hW _)
        obtain ⟨k, hk⟩ := (isValidIdealPrefix_mem_iff hW).mp hmemK
        have hki : k.1 < j₀.1 := by
          have := Fin.lt_def.mp (hW.2.2.2 (hk.symm ▸ hlt_pt))
          dsimp only [j₀] at *; exact this
        have hk_eq : W ⟨k.1, by omega⟩ = insertCoord c.1.1 s c.2.1 := by simpa using hk
        refine ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, ?_⟩, ?_⟩
        · rw [hu_eq, hu_ray]; exact mem_rayChain.mpr ⟨s, hk_eq⟩
        · rw [hk_eq, insertCoord_apply_self]
    have h0 : firstHitOffset I p (u j₀) = 0 := by
      rw [firstHitOffset_def, hpG, rayPrefixLen_bot]
    have hdec : (let _ := Classical.decEq (RayIndex I)ᵒᵈ
        (Finset.univ.filter fun k : Fin (M - p.1.1) ↦
          (k : ℕ) < j₀.1 ∧ u k = u j₀).card) = t := by
      convert ht_cnt.symm
    dsimp only
    rw [h0, zero_add, hdec, hu_eq, OrderDual.ofDual_toDual, ← ht]
  · have hOne : ((overlapLowerSet I).toFinset).Nonempty := by
      by_contra! hemp
      apply hObot; apply SetLike.coe_injective; ext z
      simp only [FinLowerSet.coe_bot, Set.mem_empty_iff_false, iff_false, SetLike.mem_coe]
      rw [← FinLowerSet.mem_toFinset, hemp]; exact Finset.notMem_empty z
    let idxs : Finset ℕ := (overlapLowerSet I).toFinset.attach.image fun z ↦
      (Classical.choose ((isValidIdealPrefix_mem_iff hW).mp
        (hOK (FinLowerSet.mem_toFinset.mp z.2)))).1
    have hidxs_ne : idxs.Nonempty := hOne.attach.image _
    let N₀ := idxs.max' hidxs_ne
    let N := N₀ + 1
    have hN₀_lt : N₀ < M := by
      rcases Finset.mem_image.mp (Finset.max'_mem idxs hidxs_ne) with ⟨⟨z, hz⟩, _, hzk⟩
      dsimp only [N₀]; rw [← hzk]; exact Fin.isLt _
    have hN_le : N ≤ M := hN₀_lt
    let w : Fin N → Fin d → ℕ := fun i ↦ W ⟨i.1, i.isLt.trans_le hN_le⟩
    have hw_cov : ∀ z ∈ overlapLowerSet I, ∃ i : Fin N, w i = z := fun z hz ↦ by
      have hzK : z ∈ K := hOK hz
      let i₀ := Classical.choose ((isValidIdealPrefix_mem_iff hW).mp hzK)
      have hi₀_le : i₀.1 ≤ N₀ := Finset.le_max' idxs i₀.1 (Finset.mem_image.mpr
        ⟨⟨z, FinLowerSet.mem_toFinset.mpr hz⟩, Finset.mem_attach _ _, rfl⟩)
      exact ⟨⟨i₀.1, Nat.lt_succ_of_le hi₀_le⟩,
        Classical.choose_spec ((isValidIdealPrefix_mem_iff hW).mp hzK)⟩
    have hmax_mem : w ⟨N₀, Nat.lt_succ_self N₀⟩ ∈ overlapLowerSet I := by
      rcases Finset.mem_image.mp (Finset.max'_mem idxs hidxs_ne) with ⟨⟨z, hz⟩, _, hzk⟩
      have hzO : z ∈ overlapLowerSet I := FinLowerSet.mem_toFinset.mp hz
      have hi_eq : (Classical.choose ((isValidIdealPrefix_mem_iff hW).mp (hOK hzO))).1 = N₀ := hzk
      have hspec := Classical.choose_spec ((isValidIdealPrefix_mem_iff hW).mp (hOK hzO))
      have hfin : (⟨N₀, hN₀_lt⟩ : Fin M) =
          Classical.choose ((isValidIdealPrefix_mem_iff hW).mp (hOK hzO)) := Fin.ext hi_eq.symm
      have hval : w ⟨N₀, Nat.lt_succ_self N₀⟩ = z := by dsimp only [w]; rw [hfin]; exact hspec
      rw [hval]; exact hzO
    have hw : IsFirstHitPrefix I w := by
      refine (isFirstHitPrefix_iff I w).mpr
        ⟨fun i ↦ hW.2.2.1 (isValidIdealPrefix_apply_mem hW _),
        fun _ _ h ↦ Fin.ext (by have := congrArg (Fin.val : Fin M → ℕ) (hW.1 h); dsimp only at this
                                exact this),
        fun i₁ i₂ hlt ↦ Fin.lt_def.mpr (Fin.lt_def.mp (hW.2.2.2 hlt)),
        fun i y hy ↦ ?_, hw_cov, Or.inr ⟨Nat.succ_pos N₀, hmax_mem⟩⟩
      have hyK : y ∈ K := K.mem_of_le hy.le (isValidIdealPrefix_apply_mem hW _)
      obtain ⟨j, hj⟩ := (isValidIdealPrefix_mem_iff hW).mp hyK
      have hji := hW.2.2.2 (hj.symm ▸ hy)
      exact ⟨⟨j.1, (Fin.lt_def.mp hji).trans i.isLt⟩, Fin.lt_def.mp hji, hj⟩
    let p : FirstHitCode I := ⟨⟨N, w⟩, hw⟩
    let u : Fin (M - p.1.1) → (RayIndex I)ᵒᵈ :=
      fun j ↦ tailRayProj I (W ⟨p.1.1 + j.1, by omega⟩)
    have hW_notG : ∀ j : Fin (M - p.1.1), W ⟨p.1.1 + j.1, by omega⟩ ∉ firstHitIdeal p :=
      fun j hmem ↦ by
        obtain ⟨i, hi⟩ := mem_firstHitIdeal.mp hmem
        have hfeq := congrArg (Fin.val : Fin M → ℕ) (hW.1 hi.symm)
        dsimp only [p] at hfeq
        have hilt := i.isLt; dsimp only [p] at hilt; omega
    have hW_notO : ∀ j : Fin (M - p.1.1), W ⟨p.1.1 + j.1, by omega⟩ ∉ overlapLowerSet I :=
      fun j hO ↦ hW_notG j (overlapLowerSet_le_firstHitIdeal p hO)
    have hW_mem : ∀ j : Fin (M - p.1.1), W ⟨p.1.1 + j.1, by omega⟩ ∈ I.1 := fun j ↦
      hW.2.2.1 (isValidIdealPrefix_apply_mem hW _)
    have hu_ray : ∀ (j : Fin (M - p.1.1)) (c : RayIndex I),
        u j = OrderDual.toDual c ↔ W ⟨p.1.1 + j.1, by omega⟩ ∈ rayChain I c := by
      intro j c
      obtain ⟨c', hc', _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I (hW_mem j) (hW_notO j)
      have hrp := (rayProj_eq_some_iff I _ c').mpr ⟨hW_mem j, hW_notO j, hc'⟩
      rw [show u j = OrderDual.toDual c' from tailRayProj_eq_of_rayProj hrp, OrderDual.toDual_inj]
      exact ⟨fun h ↦ h ▸ hc', fun hc ↦
        (existsUnique_rayChain_of_mem_sdiff_overlap I (hW_mem j) (hW_notO j)).unique hc' hc⟩
    have hprefix_sub : ∀ {k : ℕ} (hk : k ≤ M - p.1.1) (d' : (RayIndex I)ᵒᵈ),
        (Finset.univ.filter fun j : Fin (M - p.1.1) ↦ (j : ℕ) < k ∧ u j = d').card +
          firstHitOffset I p d' =
        (K.toFinset.filter fun z ↦
          z ∈ ((firstHitIdeal p : Set (Fin d → ℕ)) ∪
            { z | ∃ j : Fin (M - p.1.1), (j : ℕ) < k ∧ W ⟨p.1.1 + j.1, by omega⟩ = z }) ∩
            rayChain I (OrderDual.ofDual d')).card := by
      intro k hk d'
      let c := OrderDual.ofDual d'
      have hdisj : Disjoint
          (K.toFinset.filter fun z ↦ z ∈ (firstHitIdeal p : Set _) ∩ rayChain I c)
          (K.toFinset.filter fun z ↦ z ∈ { z | ∃ j : Fin (M - p.1.1),
            (j : ℕ) < k ∧ W ⟨p.1.1 + j.1, by omega⟩ = z } ∩ rayChain I c) := by
        rw [Finset.disjoint_filter]
        intro z _ h1 h2; obtain ⟨j, _, rfl⟩ := h2.1; exact hW_notG j h1.1
      have hunion : (K.toFinset.filter fun z ↦
            z ∈ ((firstHitIdeal p : Set _) ∪ { z | ∃ j : Fin (M - p.1.1),
              (j : ℕ) < k ∧ W ⟨p.1.1 + j.1, by omega⟩ = z }) ∩ rayChain I c) =
          (K.toFinset.filter fun z ↦ z ∈ (firstHitIdeal p : Set _) ∩ rayChain I c) ∪
            (K.toFinset.filter fun z ↦ z ∈ { z | ∃ j : Fin (M - p.1.1),
              (j : ℕ) < k ∧ W ⟨p.1.1 + j.1, by omega⟩ = z } ∩ rayChain I c) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_union, Set.mem_inter_iff, Set.mem_union,
          Set.mem_ofPred_eq]; tauto
      have hpK : firstHitIdeal p ≤ K := fun z hz ↦ by
        obtain ⟨i, rfl⟩ := mem_firstHitIdeal.mp hz
        exact isValidIdealPrefix_apply_mem hW _
      have hc1 : (K.toFinset.filter fun z ↦ z ∈ (firstHitIdeal p : Set _) ∩ rayChain I c).card =
          firstHitOffset I p d' := by
        rw [firstHitOffset_def, rayPrefixLen_def]
        refine Finset.card_bij (fun z _ ↦ z c.1.1)
          (fun z hz ↦ by
            obtain ⟨_, hzG, hzc⟩ := Finset.mem_filter.mp hz
            obtain ⟨t, rfl⟩ := mem_rayChain.mp hzc
            rw [insertCoord_apply_self, Set.Finite.mem_toFinset]; exact hzG)
          (fun z₁ hz₁ z₂ hz₂ heq ↦ by
            obtain ⟨_, _, hzc₁⟩ := Finset.mem_filter.mp hz₁
            obtain ⟨_, _, hzc₂⟩ := Finset.mem_filter.mp hz₂
            obtain ⟨t₁, rfl⟩ := mem_rayChain.mp hzc₁; obtain ⟨t₂, rfl⟩ := mem_rayChain.mp hzc₂
            simp only [insertCoord_apply_self] at heq; subst heq; rfl)
          (fun t ht ↦ by
            rw [Set.Finite.mem_toFinset] at ht
            exact ⟨insertCoord c.1.1 t c.2.1, Finset.mem_filter.mpr
              ⟨FinLowerSet.mem_toFinset.mpr (hpK ht), ht, insertCoord_mem_rayChain I c t⟩,
              by simp⟩)
      have hc2 : (K.toFinset.filter fun z ↦ z ∈ { z | ∃ j : Fin (M - p.1.1),
            (j : ℕ) < k ∧ W ⟨p.1.1 + j.1, by omega⟩ = z } ∩ rayChain I c).card =
          (Finset.univ.filter fun j : Fin (M - p.1.1) ↦ (j : ℕ) < k ∧ u j = d').card := by
        refine (Finset.card_bij (fun j _ ↦ W ⟨p.1.1 + j.1, by omega⟩)
          (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ Fin.ext (by
            have := congrArg (Fin.val : Fin M → ℕ) (hW.1 heq)
            dsimp only at this; omega))
          (fun z hz ↦ ?_)).symm
        · obtain ⟨_, hjk, huj⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨FinLowerSet.mem_toFinset.mpr
            (isValidIdealPrefix_apply_mem hW _), ⟨j, hjk, rfl⟩,
            (hu_ray j c).mp (huj.trans (OrderDual.toDual_ofDual d').symm)⟩
        · obtain ⟨_, ⟨j, hjk, rfl⟩, hzc⟩ := Finset.mem_filter.mp hz
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk,
            ((hu_ray j c).mpr hzc).trans (OrderDual.toDual_ofDual d')⟩, rfl⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2, Nat.add_comm]
    have hlat : IsOffsetLatticePrefix (firstHitOffset I p) u := by
      rw [isOffsetLatticePrefix_iff]
      intro a b hba k hk
      let Gk : Set (Fin d → ℕ) := (firstHitIdeal p : Set (Fin d → ℕ)) ∪
        { z | ∃ j : Fin (M - p.1.1), (j : ℕ) < k ∧ W ⟨p.1.1 + j.1, by omega⟩ = z }
      have hGk_low : IsLowerSet Gk := fun z y hyz hz ↦ by
        rcases hz with hzG | ⟨j, hj, hzj⟩
        · exact Or.inl ((firstHitIdeal p).mem_of_le hyz hzG)
        · by_cases hyG : y ∈ firstHitIdeal p
          · exact Or.inl hyG
          · right
            have hyK : y ∈ K := K.mem_of_le hyz (hzj ▸ isValidIdealPrefix_apply_mem hW _)
            obtain ⟨j', hj'⟩ := (isValidIdealPrefix_mem_iff hW).mp hyK
            have hj'_ge : p.1.1 ≤ j'.1 := by
              by_contra! hlt
              exact hyG (mem_firstHitIdeal.mpr ⟨⟨j'.1, hlt⟩, hj'⟩)
            rcases eq_or_lt_of_le hyz with rfl | hlt
            · exact ⟨j, hj, hzj⟩
            · have hord' := Fin.lt_def.mp (hW.2.2.2 (hj'.symm ▸ hzj ▸ hlt))
              dsimp only at hord'
              exact ⟨⟨j'.1 - p.1.1, by omega⟩, by dsimp only; omega, by
                convert hj' using 2; exact Fin.ext (by dsimp only; omega)⟩
      have hGk_fin : Gk.Finite := (firstHitIdeal p).finite.union
        ((Set.finite_range W).subset fun _ ⟨j, _, hj⟩ ↦ ⟨⟨p.1.1 + j.1, by omega⟩, hj⟩)
      let GkFin : FinLowerSet (Fin d → ℕ) := ⟨⟨Gk, hGk_low⟩, hGk_fin⟩
      have hlen : ∀ d' : (RayIndex I)ᵒᵈ,
          (Finset.univ.filter fun j : Fin (M - p.1.1) ↦ (j : ℕ) < k ∧ u j = d').card +
            firstHitOffset I p d' = rayPrefixLen I GkFin (OrderDual.ofDual d') := fun d' ↦ by
        rw [hprefix_sub hk d', rayPrefixLen_def]
        refine Finset.card_bij (fun z _ ↦ z (OrderDual.ofDual d').1.1)
          (fun z hz ↦ by
            obtain ⟨_, hzG, hzc⟩ := Finset.mem_filter.mp hz
            obtain ⟨t, rfl⟩ := mem_rayChain.mp hzc
            rw [insertCoord_apply_self, Set.Finite.mem_toFinset]; exact hzG)
          (fun z₁ hz₁ z₂ hz₂ heq ↦ by
            obtain ⟨_, _, hzc₁⟩ := Finset.mem_filter.mp hz₁
            obtain ⟨_, _, hzc₂⟩ := Finset.mem_filter.mp hz₂
            obtain ⟨t₁, rfl⟩ := mem_rayChain.mp hzc₁; obtain ⟨t₂, rfl⟩ := mem_rayChain.mp hzc₂
            simp only [insertCoord_apply_self] at heq; subst heq; rfl)
          (fun t ht ↦ by
            rw [Set.Finite.mem_toFinset] at ht
            have hmemK : insertCoord (OrderDual.ofDual d').1.1 t (OrderDual.ofDual d').2.1 ∈ K := by
              rcases ht with h1 | ⟨j, _, hj⟩
              · obtain ⟨i, hi⟩ := mem_firstHitIdeal.mp h1
                exact hi ▸ isValidIdealPrefix_apply_mem hW _
              · exact hj ▸ isValidIdealPrefix_apply_mem hW _
            exact ⟨insertCoord (OrderDual.ofDual d').1.1 t (OrderDual.ofDual d').2.1,
              Finset.mem_filter.mpr ⟨FinLowerSet.mem_toFinset.mpr hmemK, ht,
                insertCoord_mem_rayChain I _ t⟩, by simp⟩)
      rw [hlen b, hlen a]
      exact rayPrefixLen_antitone I GkFin (show OrderDual.ofDual a ≤ OrderDual.ofDual b from hba.le)
    have hwc : ∀ d' : (RayIndex I)ᵒᵈ,
        wordCount u d' = rayPrefixLen I K (OrderDual.ofDual d') - firstHitOffset I p d' := by
      intro d'
      have hpre := hprefix_sub le_rfl d'
      have hwc_eq : (Finset.univ.filter fun j : Fin (M - p.1.1) ↦
          (j : ℕ) < M - p.1.1 ∧ u j = d').card = wordCount u d' := by
        rw [wordCount_def, count_prefixMultiset]; congr 1; ext j; simp
      have hK_eq : (K.toFinset.filter fun z ↦
            z ∈ ((firstHitIdeal p : Set _) ∪
              { z | ∃ j : Fin (M - p.1.1), (j : ℕ) < M - p.1.1 ∧
                W ⟨p.1.1 + j.1, by omega⟩ = z }) ∩
              rayChain I (OrderDual.ofDual d')).card =
          rayPrefixLen I K (OrderDual.ofDual d') := by
        rw [rayPrefixLen_def]
        refine Finset.card_bij (fun z _ ↦ z (OrderDual.ofDual d').1.1)
          (fun z hz ↦ by
            obtain ⟨hzK, _, hzc⟩ := Finset.mem_filter.mp hz
            obtain ⟨t, rfl⟩ := mem_rayChain.mp hzc
            rw [insertCoord_apply_self, Set.Finite.mem_toFinset]
            exact FinLowerSet.mem_toFinset.mp hzK)
          (fun z₁ hz₁ z₂ hz₂ heq ↦ by
            obtain ⟨_, _, hzc₁⟩ := Finset.mem_filter.mp hz₁
            obtain ⟨_, _, hzc₂⟩ := Finset.mem_filter.mp hz₂
            obtain ⟨t₁, rfl⟩ := mem_rayChain.mp hzc₁; obtain ⟨t₂, rfl⟩ := mem_rayChain.mp hzc₂
            simp only [insertCoord_apply_self] at heq; subst heq; rfl)
          (fun t ht ↦ by
            rw [Set.Finite.mem_toFinset] at ht
            let z := insertCoord (OrderDual.ofDual d').1.1 t (OrderDual.ofDual d').2.1
            have hz_un : z ∈ (firstHitIdeal p : Set _) ∪
                { z | ∃ j : Fin (M - p.1.1), (j : ℕ) < M - p.1.1 ∧
                  W ⟨p.1.1 + j.1, by omega⟩ = z } := by
              by_cases hzG : z ∈ firstHitIdeal p
              · exact Or.inl hzG
              · obtain ⟨j, hj⟩ := (isValidIdealPrefix_mem_iff hW).mp ht
                have hj_ge : p.1.1 ≤ j.1 := by
                  by_contra! hlt
                  exact hzG (mem_firstHitIdeal.mpr ⟨⟨j.1, hlt⟩, hj⟩)
                refine Or.inr ⟨⟨j.1 - p.1.1, by omega⟩, by dsimp only; omega, ?_⟩
                convert hj using 2; exact Fin.ext (by dsimp only; omega)
            exact ⟨z, Finset.mem_filter.mpr ⟨FinLowerSet.mem_toFinset.mpr ht, hz_un,
              insertCoord_mem_rayChain I _ t⟩, by simp [z]⟩)
      rw [hwc_eq, hK_eq] at hpre; omega
    refine ⟨p, hN_le, u, fun _ ↦ rfl, hlat, hwc, fun i ↦ ?_⟩
    rcases lt_or_ge i.1 p.1.1 with hi | hi
    · have hj_eq : (⟨i.1, by omega⟩ : Fin (p.1.1 + (M - p.1.1))) =
          ⟨i.1, Nat.lt_add_right _ hi⟩ := Fin.ext rfl
      rw [hj_eq, encodePrefix_lt I p u hi]
    · let j : Fin (M - p.1.1) := ⟨i.1 - p.1.1, by omega⟩
      have hij : (⟨i.1, by omega⟩ : Fin (p.1.1 + (M - p.1.1))) =
          ⟨p.1.1 + j.1, by omega⟩ := Fin.ext (by dsimp only [j]; omega)
      rw [hij, encodePrefix_add]
      have hnotO := hW_notO j
      have hmem := hW_mem j
      obtain ⟨c, hc_ray, _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I hmem hnotO
      have hrp := (rayProj_eq_some_iff I _ c).mpr ⟨hmem, hnotO, hc_ray⟩
      have hu_eq : u j = OrderDual.toDual c := tailRayProj_eq_of_rayProj hrp
      obtain ⟨t, ht⟩ := mem_rayChain.mp hc_ray
      have ht_cnt : t = firstHitOffset I p (u j) +
          (Finset.univ.filter fun k : Fin (M - p.1.1) ↦ (k : ℕ) < j.1 ∧ u k = u j).card := by
        have hL_le : firstHitOffset I p (OrderDual.toDual c) ≤ t := by
          by_contra! hlt
          rw [firstHitOffset_def, OrderDual.ofDual_toDual] at hlt
          exact hW_notG j (ht ▸
            (insertCoord_mem_iff_lt_rayPrefixLen I (firstHitIdeal p) c t).mpr hlt)
        have hcnt_diff :
            (Finset.univ.filter fun k : Fin (M - p.1.1) ↦ (k : ℕ) < j.1 ∧ u k = u j).card =
              t - firstHitOffset I p (u j) := by
          rw [hu_eq, ← Nat.card_Ico (firstHitOffset I p (OrderDual.toDual c)) t]
          refine Finset.card_bij (fun k _ ↦ (W ⟨p.1.1 + k.1, by omega⟩) c.1.1)
            (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun s hs ↦ ?_)
          · obtain ⟨_, hkj, huk⟩ := Finset.mem_filter.mp hk
            have hkc := (hu_ray k c).mp huk
            obtain ⟨s, hs⟩ := mem_rayChain.mp hkc
            rw [hs, insertCoord_apply_self, Finset.mem_Ico]
            refine ⟨?_, ?_⟩
            · by_contra! hlt
              rw [firstHitOffset_def, OrderDual.ofDual_toDual] at hlt
              exact hW_notG k (hs ▸ (insertCoord_mem_iff_lt_rayPrefixLen I
                (firstHitIdeal p) c s).mpr hlt)
            · by_contra! hts
              rcases eq_or_lt_of_le hts with rfl | hlt
              · have hidx := congrArg (Fin.val : Fin M → ℕ) (hW.1 (hs.trans ht.symm))
                dsimp only at hidx; omega
              · have hlt_pt : W ⟨p.1.1 + j.1, by omega⟩ < W ⟨p.1.1 + k.1, by omega⟩ := by
                  rw [ht, hs]; exact insertCoord_strictMono_left c.1.1 c.2.1 hlt
                have hidx := Fin.lt_def.mp (hW.2.2.2 hlt_pt)
                dsimp only at hidx; omega
          · have h1 := (hu_ray k₁ c).mp (Finset.mem_filter.mp hk₁).2.2
            have h2 := (hu_ray k₂ c).mp (Finset.mem_filter.mp hk₂).2.2
            obtain ⟨s₁, hs₁⟩ := mem_rayChain.mp h1; obtain ⟨s₂, hs₂⟩ := mem_rayChain.mp h2
            rw [hs₁, hs₂, insertCoord_apply_self, insertCoord_apply_self] at heq; subst heq
            have hidx := congrArg (Fin.val : Fin M → ℕ) (hW.1 (hs₁.trans hs₂.symm))
            dsimp only at hidx; exact Fin.ext (by omega)
          · obtain ⟨hLs, hst⟩ := Finset.mem_Ico.mp hs
            have hlt_pt : insertCoord c.1.1 s c.2.1 < W ⟨p.1.1 + j.1, by omega⟩ := by
              rw [ht]; exact insertCoord_strictMono_left c.1.1 c.2.1 hst
            have hmemK : insertCoord c.1.1 s c.2.1 ∈ K :=
              K.mem_of_le hlt_pt.le (isValidIdealPrefix_apply_mem hW _)
            have hnotG : insertCoord c.1.1 s c.2.1 ∉ firstHitIdeal p := fun hmem ↦ by
              rw [firstHitOffset_def, OrderDual.ofDual_toDual] at hLs
              exact hLs.not_gt ((insertCoord_mem_iff_lt_rayPrefixLen I
                (firstHitIdeal p) c s).mp hmem)
            obtain ⟨q, hq⟩ := (isValidIdealPrefix_mem_iff hW).mp hmemK
            have hq_ge : p.1.1 ≤ q.1 := by
              by_contra! hlt
              exact hnotG (mem_firstHitIdeal.mpr ⟨⟨q.1, hlt⟩, hq⟩)
            have hqj := Fin.lt_def.mp (hW.2.2.2 (hq.symm ▸ hlt_pt))
            dsimp only at hqj
            have hq_mem : W ⟨p.1.1 + (q.1 - p.1.1), by omega⟩ = insertCoord c.1.1 s c.2.1 := by
              convert hq using 2; exact Fin.ext (by dsimp only; omega)
            refine ⟨⟨q.1 - p.1.1, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩, ?_⟩
            · rw [hu_ray]; exact mem_rayChain.mpr ⟨s, hq_mem⟩
            · rw [hq_mem, insertCoord_apply_self]
        rw [hcnt_diff, hu_eq]; exact (Nat.add_sub_of_le hL_le).symm
      have hdec : firstHitOffset I p (u j) + (let _ := Classical.decEq (RayIndex I)ᵒᵈ
          (Finset.univ.filter fun k : Fin (M - p.1.1) ↦ (k : ℕ) < j.1 ∧ u k = u j).card) = t := by
        convert ht_cnt.symm
      dsimp only
      rw [hdec, hu_eq, OrderDual.ofDual_toDual, ← ht]
      exact congrArg W (Fin.ext (by dsimp only [j]; omega))


end ValidIdealPrefixes

end Papers.arxiv_2210_08543
