module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Il'inskaya, "Description of the class
   of probability measures on the group ${\mathbb Z}_2^3$ that have a trivial equivalence
   class", arXiv:2212.05325, https://arxiv.org/abs/2212.05325. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05325.Defs

/-!
# Translation and Automorphism Invariance on $\mathbb{Z}_2^3$

This module establishes translation and group-automorphism invariance of the trivial equivalence
class property $TEC(\mathbb{Z}_2^l)$ and of the characterizing conditions
`SatisfiesMainConditions` on $\mathbb{Z}_2^3$, justifying the without-loss-of-generality
reduction $a_{\max} = a_0$ in Section 2 of `arXiv:2212.05325`.

## Main declarations

* `hasTrivialEquivalenceClass_shiftMeasure`: translation invariance of $TEC(\mathbb{Z}_2^l)$.
* `exists_shiftMeasure_maxMass_eq_mass_zero`: existence of a translate achieving
  $a_{\max} = a_0$.
* `hasTrivialEquivalenceClass_map_addEquiv`: automorphism invariance of $TEC(\mathbb{Z}_2^l)$.
* `satisfiesMainConditions_map_addEquiv`: automorphism invariance of `SatisfiesMainConditions`.

## Source correspondence

* `main.tex`, Section 2 (line 460, WLOG $a_{\max} = a_0$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

open MeasureTheory

section SymmetryInvariance

private lemma x₀_eq_zero : x₀ = 0 := by decide

private lemma neg_z2Pow {l : ℕ} (x : Z2Pow l) : -x = x := by
  ext i
  simp only [Pi.neg_apply]
  generalize x i = b
  fin_cases b
  · rfl
  · exact neg_eq_iff_add_eq_zero.mpr rfl

private lemma isProbabilityMeasure_map_of_countable {l : ℕ} (μ : Measure (Z2Pow l))
    [IsProbabilityMeasure μ] (f : Z2Pow l → Z2Pow l) :
    IsProbabilityMeasure (μ.map f) where
  measure_univ := by
    rw [Measure.map_apply (measurable_of_countable f) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]

private lemma negMeasure_z2Pow {l : ℕ} (ρ : Measure (Z2Pow l)) : negMeasure ρ = ρ := by
  have hid : (Neg.neg : Z2Pow l → Z2Pow l) = id := funext neg_z2Pow
  rw [negMeasure_def, hid, Measure.map_id]

private lemma shiftMeasure_shiftMeasure {l : ℕ} (μ : Measure (Z2Pow l)) (a b : Z2Pow l) :
    shiftMeasure (shiftMeasure μ a) b = shiftMeasure μ (a + b) := by
  rw [shiftMeasure_def, shiftMeasure_def, shiftMeasure_def,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  ext z
  simp [sub_sub]

private lemma shiftMeasure_zero {l : ℕ} (μ : Measure (Z2Pow l)) : shiftMeasure μ 0 = μ := by
  simp [shiftMeasure_def]

private lemma isProbabilityMeasure_shiftMeasure_iff {l : ℕ} (μ : Measure (Z2Pow l))
    (x₀ : Z2Pow l) :
    IsProbabilityMeasure (shiftMeasure μ x₀) ↔ IsProbabilityMeasure μ :=
  ⟨fun _ ↦ by
    have h0 : shiftMeasure (shiftMeasure μ x₀) (-x₀) = μ := by
      rw [shiftMeasure_shiftMeasure, add_neg_cancel, shiftMeasure_zero]
    rw [← h0, shiftMeasure_def]
    exact isProbabilityMeasure_map_of_countable _ _,
   fun _ ↦ by rw [shiftMeasure_def]; exact isProbabilityMeasure_map_of_countable _ _⟩

/-- Translation invariance of $TEC(\mathbb{Z}_2^l)$ (in particular for $l = 3$): a measure $\mu$
on $\mathbb{Z}_2^l$ has a trivial equivalence class if and only if its shift $\mu_{x_0}$ does. -/
theorem hasTrivialEquivalenceClass_shiftMeasure {l : ℕ} [TopologicalSpace (Z2Pow l)]
    [DiscreteTopology (Z2Pow l)] (μ : Measure (Z2Pow l)) (x₀ : Z2Pow l) :
    HasTrivialEquivalenceClass (shiftMeasure μ x₀) ↔ HasTrivialEquivalenceClass μ := by
  have hshift_eq : AreEquivalent μ (shiftMeasure μ x₀) := areEquivalent_shiftMeasure μ x₀
  rw [hasTrivialEquivalenceClass_iff, hasTrivialEquivalenceClass_iff,
    isProbabilityMeasure_shiftMeasure_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h ν hν heq
    obtain ⟨y, hy⟩ := h ν hν (hshift_eq.symm.trans heq)
    rw [negMeasure_z2Pow, or_self, shiftMeasure_shiftMeasure] at hy
    exact ⟨x₀ + y, Or.inl hy⟩
  · intro h ν hν heq
    obtain ⟨y, hy⟩ := h ν hν (hshift_eq.trans heq)
    rw [negMeasure_z2Pow, or_self] at hy
    refine ⟨y - x₀, Or.inl ?_⟩
    rwa [shiftMeasure_shiftMeasure, add_sub_cancel]

private lemma cubeElem_surjective : Function.Surjective cubeElem := by
  intro x
  fin_cases x <;> first
    | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩
    | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩ | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩

/-- Every measure $\mu$ on $\mathbb{Z}_2^3$ admits a translate $\mu_{x_0}$ whose maximum point
mass is attained at $x_0 = 0$ ($a_{\max} = a_0$). -/
theorem exists_shiftMeasure_maxMass_eq_mass_zero (μ : Measure Z2Cube) :
    ∃ x₀ : Z2Cube, maxMass (shiftMeasure μ x₀) = mass (shiftMeasure μ x₀) 0 := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin 8 ↦ mass μ i)
  let x_max := cubeElem i₀
  have hreal_shift : ∀ z : Z2Cube, (shiftMeasure μ x_max).real {z} = μ.real {z + x_max} := by
    intro z
    have hpre : (fun w : Z2Cube ↦ w - x_max) ⁻¹' ({z} : Set Z2Cube) = {z + x_max} := by
      ext w; simp [sub_eq_iff_eq_add]
    rw [Measure.real_def, shiftMeasure_def,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z), hpre,
      Measure.real_def]
  have hmass0 : mass (shiftMeasure μ x_max) 0 = maxMass μ := by
    rw [mass_def, cubeElem_def 0, x₀_eq_zero, hreal_shift, zero_add]
    dsimp only [x_max]
    rw [← mass_def, maxMass_def]
    exact hi₀.symm
  refine ⟨x_max, ?_⟩
  rw [maxMass_def]
  apply le_antisymm
  · rw [hmass0, maxMass_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [mass_def, hreal_shift]
    obtain ⟨j, hj⟩ := cubeElem_surjective (cubeElem i + x_max)
    rw [← hj, ← mass_def]
    exact Finset.le_sup' (fun k : Fin 8 ↦ mass μ k) (Finset.mem_univ j)
  · exact Finset.le_sup' (fun k : Fin 8 ↦ mass (shiftMeasure μ x_max) k) (Finset.mem_univ 0)

private def compAddChar {l : ℕ} (y : AddChar (Z2Pow l) Circle) (f : Z2Pow l →+ Z2Pow l) :
    AddChar (Z2Pow l) Circle where
  toFun x := y (f x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [AddChar.map_add_eq_mul]

private lemma map_addEquiv_symm {l : ℕ} (e : Z2Pow l ≃+ Z2Pow l) (μ : Measure (Z2Pow l)) :
    (μ.map e).map e.symm = μ := by
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have hid : (⇑e.symm ∘ ⇑e : Z2Pow l → Z2Pow l) = id := funext fun x ↦ e.symm_apply_apply x
  rw [hid, Measure.map_id]

private lemma isProbabilityMeasure_map_addEquiv_iff {l : ℕ} (e : Z2Pow l ≃+ Z2Pow l)
    (μ : Measure (Z2Pow l)) :
    IsProbabilityMeasure (μ.map e) ↔ IsProbabilityMeasure μ :=
  ⟨fun _ ↦ by rw [← map_addEquiv_symm e μ]; exact isProbabilityMeasure_map_of_countable _ _,
   fun _ ↦ isProbabilityMeasure_map_of_countable _ _⟩

private lemma charFun_map_addEquiv {l : ℕ} (e : Z2Pow l ≃+ Z2Pow l) (μ : Measure (Z2Pow l))
    (y : AddChar (Z2Pow l) Circle) :
    charFun (μ.map e) y = charFun μ (compAddChar y e.toAddMonoidHom) := by
  rw [charFun_def, charFun_def,
    integral_map (measurable_of_countable _).aemeasurable
      (Measurable.aestronglyMeasurable (measurable_of_countable _))]
  rfl

private lemma areEquivalent_map_addEquiv_iff {l : ℕ} [TopologicalSpace (Z2Pow l)]
    [DiscreteTopology (Z2Pow l)] (e : Z2Pow l ≃+ Z2Pow l) (μ ν : Measure (Z2Pow l)) :
    AreEquivalent (μ.map e) (ν.map e) ↔ AreEquivalent μ ν := by
  rw [areEquivalent_iff, areEquivalent_iff]
  constructor
  · intro h y _
    have hy : y = compAddChar (compAddChar y e.symm.toAddMonoidHom) e.toAddMonoidHom := by
      ext x
      simp [compAddChar]
    have h1 := h (compAddChar y e.symm.toAddMonoidHom) continuous_of_discreteTopology
    rw [charFun_map_addEquiv, charFun_map_addEquiv, ← hy] at h1
    exact h1
  · intro h y _
    rw [charFun_map_addEquiv, charFun_map_addEquiv]
    exact h (compAddChar y e.toAddMonoidHom) continuous_of_discreteTopology

private lemma shiftMeasure_map_addEquiv {l : ℕ} (e : Z2Pow l ≃+ Z2Pow l)
    (μ : Measure (Z2Pow l)) (x : Z2Pow l) :
    shiftMeasure (μ.map e) (e x) = (shiftMeasure μ x).map e := by
  rw [shiftMeasure_def, shiftMeasure_def,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  ext z
  simp

/-- Automorphism invariance of $TEC(\mathbb{Z}_2^l)$ (in particular for $l = 3$): for any
group automorphism $e : \mathbb{Z}_2^l \simeq+ \mathbb{Z}_2^l$, $\mu \circ e^{-1}$ has a trivial
equivalence class if and only if $\mu$ does. -/
theorem hasTrivialEquivalenceClass_map_addEquiv {l : ℕ} [TopologicalSpace (Z2Pow l)]
    [DiscreteTopology (Z2Pow l)] (e : Z2Pow l ≃+ Z2Pow l) (μ : Measure (Z2Pow l)) :
    HasTrivialEquivalenceClass (μ.map e) ↔ HasTrivialEquivalenceClass μ := by
  rw [hasTrivialEquivalenceClass_iff, hasTrivialEquivalenceClass_iff,
    isProbabilityMeasure_map_addEquiv_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h ν hν heq
    have hνe : IsProbabilityMeasure (ν.map e) := isProbabilityMeasure_map_of_countable _ _
    obtain ⟨y, hy⟩ := h (ν.map e) hνe ((areEquivalent_map_addEquiv_iff e μ ν).mpr heq)
    rw [negMeasure_z2Pow, or_self, ← e.apply_symm_apply y, shiftMeasure_map_addEquiv] at hy
    refine ⟨e.symm y, Or.inl ?_⟩
    have := congrArg (fun ρ : Measure (Z2Pow l) ↦ ρ.map e.symm) hy
    simpa [map_addEquiv_symm] using this
  · intro h ν hν heq
    let ν' := ν.map e.symm
    have hν' : IsProbabilityMeasure ν' := isProbabilityMeasure_map_of_countable _ _
    have hν'_map : ν'.map e = ν := map_addEquiv_symm e.symm ν
    have heq' : AreEquivalent μ ν' :=
      (areEquivalent_map_addEquiv_iff e μ ν').mp (hν'_map.symm ▸ heq)
    obtain ⟨x, hx⟩ := h ν' hν' heq'
    rw [negMeasure_z2Pow, or_self] at hx
    refine ⟨e x, Or.inl ?_⟩
    rw [← hν'_map, hx, shiftMeasure_map_addEquiv]

private def imageFinset (e : Z2Cube ≃+ Z2Cube) (E : Finset Z2Cube) : Finset Z2Cube :=
  E.map e.toEquiv.toEmbedding

private lemma real_map_addEquiv_preimage (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (S : Set Z2Cube) :
    (μ.map e).real S = μ.real (e ⁻¹' S) := by
  rw [Measure.real_def, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete),
    Measure.real_def]

private lemma real_map_addEquiv_imageFinset (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (E : Finset Z2Cube) :
    (μ.map e).real (imageFinset e E : Set Z2Cube) = μ.real (E : Set Z2Cube) := by
  rw [real_map_addEquiv_preimage]; congr 1; ext x; simp [imageFinset]

private lemma real_map_addEquiv_singleton (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube) (x : Z2Cube) :
    (μ.map e).real {e x} = μ.real {x} := by
  rw [real_map_addEquiv_preimage]; congr 1; ext z; simp

private lemma setMaxMass_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (E : Finset Z2Cube) :
    setMaxMass (μ.map e) (imageFinset e E) = setMaxMass μ E := by
  by_cases hE : E.Nonempty
  · simp only [setMaxMass_def, imageFinset, Finset.map_nonempty, hE, ↓reduceDIte, Finset.sup'_map,
      Function.comp_apply, Equiv.coe_toEmbedding]
    exact Finset.sup'_congr hE rfl fun x _ ↦ real_map_addEquiv_singleton e μ x
  · simp only [setMaxMass_def, imageFinset, Finset.map_nonempty, hE, ↓reduceDIte]

private lemma setMinMass_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (E : Finset Z2Cube) :
    setMinMass (μ.map e) (imageFinset e E) = setMinMass μ E := by
  by_cases hE : E.Nonempty
  · simp only [setMinMass_def, imageFinset, Finset.map_nonempty, hE, ↓reduceDIte, Finset.inf'_map,
      Function.comp_apply, Equiv.coe_toEmbedding]
    exact Finset.inf'_congr hE rfl fun x _ ↦ real_map_addEquiv_singleton e μ x
  · simp only [setMinMass_def, imageFinset, Finset.map_nonempty, hE, ↓reduceDIte]

private lemma subgroupCarrier_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (H : AddSubgroup Z2Cube) :
    subgroupCarrier (H.map e.toAddMonoidHom) = imageFinset e (subgroupCarrier H) := by
  ext x
  simp only [mem_subgroupCarrier_iff, imageFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
    AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  rfl

private lemma cosetCompl_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (K : AddSubgroup Z2Cube) :
    cosetCompl (K.map e.toAddMonoidHom) = imageFinset e (cosetCompl K) := by
  ext x
  simp only [mem_cosetCompl_iff, imageFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
    AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  constructor
  · intro hx
    refine ⟨e.symm x, fun h ↦ hx ⟨e.symm x, h, e.apply_symm_apply x⟩, e.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    exact hy (e.injective hzy ▸ hz)

private lemma subgroupCarrier_sdiff_imageFinset (e : Z2Cube ≃+ Z2Cube) (X : AddSubgroup Z2Cube)
    (E : Finset Z2Cube) :
    subgroupCarrier (X.map e.toAddMonoidHom) \ imageFinset e E =
      imageFinset e (subgroupCarrier X \ E) := by
  rw [subgroupCarrier_map_addEquiv]
  ext z
  simp only [imageFinset, Finset.mem_sdiff, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
    exact ⟨a, ⟨ha, fun haE ↦ hnot ⟨a, haE, rfl⟩⟩, rfl⟩
  · rintro ⟨a, ⟨ha, haE⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, fun ⟨b, hbE, hba⟩ ↦ haE (e.injective hba ▸ hbE)⟩

private lemma image_add_imageFinset (e : Z2Cube ≃+ Z2Cube) (g : Z2Cube) (S : Finset Z2Cube) :
    (imageFinset e S).image (fun x ↦ e g + x) = imageFinset e (S.image (fun x ↦ g + x)) := by
  ext z
  simp only [imageFinset, Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨g + y, ⟨y, hy, rfl⟩, map_add e g y⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨e y, ⟨y, hy, rfl⟩, (map_add e g y).symm⟩

private lemma preimage_coset_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (y : Z2Cube)
    (K : AddSubgroup Z2Cube) :
    (⇑e : Z2Cube → Z2Cube) ⁻¹'
        ((fun x ↦ e y + x) '' ((K.map e.toAddMonoidHom : AddSubgroup Z2Cube) : Set Z2Cube)) =
      (fun x ↦ y + x) '' (K : Set Z2Cube) := by
  ext z
  simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe, AddSubgroup.mem_map,
    AddEquiv.coe_toAddMonoidHom]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hzx⟩
    refine ⟨x, hx, e.injective ?_⟩
    rw [map_add, hzx]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, ⟨x, hx, rfl⟩, (map_add e y x).symm⟩

private lemma disjoint_map_addEquiv (e : Z2Cube ≃+ Z2Cube) {A B : AddSubgroup Z2Cube}
    (h : Disjoint A B) :
    Disjoint (A.map e.toAddMonoidHom) (B.map e.toAddMonoidHom) := by
  rw [disjoint_iff] at h ⊢
  ext x
  simp only [AddSubgroup.mem_inf, AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom,
    AddSubgroup.mem_bot]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    have hmem : a ∈ A ⊓ B := ⟨ha, e.injective hba.symm ▸ hb⟩
    rw [h] at hmem
    rw [show a = 0 from hmem, map_zero]
  · rintro rfl
    exact ⟨⟨0, A.zero_mem, map_zero e⟩, ⟨0, B.zero_mem, map_zero e⟩⟩

private lemma map_addEquiv_mem_A1 (e : Z2Cube ≃+ Z2Cube) {H : AddSubgroup Z2Cube} (hH : H ∈ A1) :
    H.map e.toAddMonoidHom ∈ A1 := by
  simp only [mem_A1_iff_card] at hH ⊢
  rw [subgroupCarrier_map_addEquiv, imageFinset, Finset.card_map, hH]

private lemma map_addEquiv_mem_A2 (e : Z2Cube ≃+ Z2Cube) {K : AddSubgroup Z2Cube} (hK : K ∈ A2) :
    K.map e.toAddMonoidHom ∈ A2 := by
  simp only [mem_A2_iff_card] at hK ⊢
  rw [subgroupCarrier_map_addEquiv, imageFinset, Finset.card_map, hK]

private lemma map_addEquiv_symm_subgroup (e : Z2Cube ≃+ Z2Cube) (K : AddSubgroup Z2Cube) :
    (K.map e.toAddMonoidHom).map e.symm.toAddMonoidHom = K := by
  ext x
  simp

private lemma maxMass_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube) :
    maxMass (μ.map e) = maxMass μ := by
  rw [maxMass_def, maxMass_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [mass_def, real_map_addEquiv_preimage]
    have hpre : (⇑e : Z2Cube → Z2Cube) ⁻¹' {cubeElem i} = {e.symm (cubeElem i)} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
    rw [hpre]
    obtain ⟨j, hj⟩ := cubeElem_surjective (e.symm (cubeElem i))
    rw [← hj, ← mass_def]
    exact Finset.le_sup' (fun k : Fin 8 ↦ mass μ k) (Finset.mem_univ j)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [mass_def, ← real_map_addEquiv_singleton e μ (cubeElem i)]
    obtain ⟨j, hj⟩ := cubeElem_surjective (e (cubeElem i))
    rw [← hj, ← mass_def]
    exact Finset.le_sup' (fun k : Fin 8 ↦ mass (μ.map e) k) (Finset.mem_univ j)

private lemma satisfiesMainConditions_map_addEquiv_mp (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (h : SatisfiesMainConditions μ) :
    SatisfiesMainConditions (μ.map e) := by
  obtain ⟨X₁, hX₁, X₂, hX₂, hdisj, hbranch⟩ := (satisfiesMainConditions_iff μ).mp h
  refine (satisfiesMainConditions_iff (μ.map e)).mpr
    ⟨X₁.map e.toAddMonoidHom, map_addEquiv_mem_A1 e hX₁,
     X₂.map e.toAddMonoidHom, map_addEquiv_mem_A2 e hX₂, disjoint_map_addEquiv e hdisj, ?_⟩
  have hInU_K : ∀ K : AddSubgroup Z2Cube,
      InU (μ.map e) (subgroupCarrier (K.map e.toAddMonoidHom)) ↔ InU μ (subgroupCarrier K) := by
    intro K
    rw [inU_iff, inU_iff, subgroupCarrier_map_addEquiv, setMaxMass_map_addEquiv,
      real_map_addEquiv_imageFinset]
  have hInU_c : ∀ K : AddSubgroup Z2Cube,
      InU (μ.map e) (cosetCompl (K.map e.toAddMonoidHom)) ↔ InU μ (cosetCompl K) := by
    intro K
    rw [inU_iff, inU_iff, cosetCompl_map_addEquiv, setMaxMass_map_addEquiv,
      real_map_addEquiv_imageFinset]
  have hInV_K : ∀ K : AddSubgroup Z2Cube,
      InV (μ.map e) (subgroupCarrier (K.map e.toAddMonoidHom)) ↔ InV μ (subgroupCarrier K) := by
    intro K
    rw [inV_iff, inV_iff, subgroupCarrier_map_addEquiv, setMinMass_map_addEquiv,
      real_map_addEquiv_imageFinset]
  have hInV_c : ∀ K : AddSubgroup Z2Cube,
      InV (μ.map e) (cosetCompl (K.map e.toAddMonoidHom)) ↔ InV μ (cosetCompl K) := by
    intro K
    rw [inV_iff, inV_iff, cosetCompl_map_addEquiv, setMinMass_map_addEquiv,
      real_map_addEquiv_imageFinset]
  have hProj : CondProjX1Haar μ X₁ X₂ →
      CondProjX1Haar (μ.map e) (X₁.map e.toAddMonoidHom) (X₂.map e.toAddMonoidHom) := by
    rw [condProjX1Haar_iff, condProjX1Haar_iff]
    rintro hp _ ⟨g, hg, rfl⟩
    dsimp only [AddEquiv.coe_toAddMonoidHom]
    rw [real_map_addEquiv_preimage, preimage_coset_map_addEquiv]
    exact hp g hg
  rcases hbranch with ⟨hmax, hI1, hI2⟩ | ⟨hmax, hII⟩
  · left
    refine ⟨by rwa [maxMass_map_addEquiv], ?_, ?_⟩
    · rw [condI1_iff] at hI1 ⊢
      rintro _ ⟨y, hy, rfl⟩
      dsimp only [AddEquiv.coe_toAddMonoidHom]
      rw [real_map_addEquiv_preimage, preimage_coset_map_addEquiv]
      exact hI1 y hy
    · rcases hI2 with hI2a | hI2b | hI2c
      · exact Or.inl (hProj hI2a)
      · right; left
        rw [condI2b_iff] at hI2b ⊢
        obtain ⟨E, hEX₂, hEcard, hEmass⟩ := hI2b
        refine ⟨imageFinset e E, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
          exact ⟨y, hEX₂ y hy, rfl⟩
        · rw [imageFinset, Finset.card_map, hEcard]
        · rw [← Finset.coe_sdiff, subgroupCarrier_sdiff_imageFinset,
            real_map_addEquiv_imageFinset, real_map_addEquiv_imageFinset, Finset.coe_sdiff, hEmass]
      · right; right
        rw [condI2c_iff] at hI2c ⊢
        obtain ⟨K₀, hK₀, hdisj₀, hU₀, hrest⟩ := hI2c
        refine ⟨K₀.map e.toAddMonoidHom, map_addEquiv_mem_A2 e hK₀,
          disjoint_map_addEquiv e hdisj₀, (hInU_K K₀).mpr hU₀, ?_⟩
        intro K' hK' hdisj' hne'
        let K := K'.map e.symm.toAddMonoidHom
        have hK : K ∈ A2 := map_addEquiv_mem_A2 e.symm hK'
        have hK_map : K.map e.toAddMonoidHom = K' := map_addEquiv_symm_subgroup e.symm K'
        have hdisjK : Disjoint X₁ K := by
          have hd := disjoint_map_addEquiv e.symm hdisj'
          rwa [map_addEquiv_symm_subgroup] at hd
        have hneK : K ≠ K₀ := fun h ↦ hne' (by rw [← hK_map, h])
        obtain ⟨z, hzcoset, hzX₁, hzK₀, hmaxz⟩ := hrest K hK hdisjK hneK
        refine ⟨e z, ?_, ?_, ?_, ?_⟩
        · rw [← hK_map, cosetCompl_map_addEquiv]
          exact Finset.mem_map.mpr ⟨z, hzcoset, rfl⟩
        · rintro ⟨w, hw, hwz⟩
          exact hzX₁ (e.injective hwz ▸ hw)
        · rintro ⟨w, hw, hwz⟩
          exact hzK₀ (e.injective hwz ▸ hw)
        · rw [← hK_map, cosetCompl_map_addEquiv, setMaxMass_map_addEquiv,
            real_map_addEquiv_singleton, hmaxz]
  · right
    refine ⟨by rwa [maxMass_map_addEquiv], ?_⟩
    rcases hII with hII1 | hII2 | hII3 | hII4
    · left
      rw [condII1_iff] at hII1 ⊢
      intro K' hK'
      let K := K'.map e.symm.toAddMonoidHom
      obtain ⟨hU, hV⟩ := hII1 K (map_addEquiv_mem_A2 e.symm hK')
      rw [← map_addEquiv_symm_subgroup e.symm K']
      exact ⟨hU.imp (hInU_K K).mpr (hInU_c K).mpr, hV.imp (hInV_K K).mpr (hInV_c K).mpr⟩
    · right; left
      rw [condII2_iff] at hII2 ⊢
      obtain ⟨⟨K, hK, hnle, hW⟩, hall⟩ := hII2
      refine ⟨⟨K.map e.toAddMonoidHom, map_addEquiv_mem_A2 e hK, ?_, ?_⟩, ?_⟩
      · intro hle
        apply hnle
        intro x hx
        obtain ⟨y, hy, hyx⟩ := hle ⟨x, hx, rfl⟩
        exact e.injective hyx ▸ hy
      · rw [inW_iff] at hW ⊢
        obtain ⟨g, hgX₁, hg0, hs⟩ := hW
        refine ⟨e g, ⟨g, hgX₁, rfl⟩, fun h ↦ hg0 (e.injective (h.trans (map_zero e).symm)), ?_⟩
        rintro _ ⟨s, hsK, rfl⟩ hs0
        dsimp only [AddEquiv.coe_toAddMonoidHom]
        have hs0' : s ≠ 0 := fun h ↦ hs0 (by rw [h, map_zero])
        have hpre1 : (⇑e : Z2Cube → Z2Cube) ⁻¹' ({0, e g + e s} : Set Z2Cube) = {0, g + s} := by
          ext z; simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, ← map_add,
            map_eq_zero_iff e e.injective, e.injective.eq_iff]
        have hpre2 : (⇑e : Z2Cube → Z2Cube) ⁻¹' ({e g, e s} : Set Z2Cube) = {g, s} := by
          ext z; simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff,
            e.injective.eq_iff]
        rw [real_map_addEquiv_preimage, real_map_addEquiv_preimage, hpre1, hpre2]
        exact hs s hsK hs0'
      · intro K' hK' hnle'
        let K := K'.map e.symm.toAddMonoidHom
        have hK_map : K.map e.toAddMonoidHom = K' := map_addEquiv_symm_subgroup e.symm K'
        have hnleK : ¬(X₁ ≤ K) := fun hle ↦ hnle' fun _ ⟨x, hx, hxe⟩ ↦ by
          rw [← hK_map, ← hxe]; exact ⟨x, hle hx, rfl⟩
        rw [← hK_map]
        exact (hall K (map_addEquiv_mem_A2 e.symm hK') hnleK).imp (hInU_K K).mpr (hInU_c K).mpr
    · right; right; left
      rw [condII3_iff] at hII3 ⊢
      obtain ⟨⟨E, hEX₂, hEcard, hEeq⟩, hall⟩ := hII3
      refine ⟨⟨imageFinset e E, fun x hx ↦ ?_,
        by rw [imageFinset, Finset.card_map, hEcard], ?_⟩, ?_⟩
      · rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩; exact ⟨y, hEX₂ y hy, rfl⟩
      · rintro _ ⟨g, hg, rfl⟩
        dsimp only [AddEquiv.coe_toAddMonoidHom]
        rw [image_add_imageFinset, subgroupCarrier_sdiff_imageFinset, image_add_imageFinset,
          real_map_addEquiv_imageFinset, real_map_addEquiv_imageFinset, hEeq g hg]
      · intro K' hK' hne'
        let K := K'.map e.symm.toAddMonoidHom
        have hneK : K ≠ X₂ := fun h ↦ hne' (by
          rw [← map_addEquiv_symm_subgroup e.symm K']; exact congrArg _ h)
        rw [← map_addEquiv_symm_subgroup e.symm K']
        exact (hall K (map_addEquiv_mem_A2 e.symm hK') hneK).imp (hInU_K K).mpr (hInU_c K).mpr
    · right; right; right
      rw [condII4_iff] at hII4 ⊢
      obtain ⟨h4a, h4b, h4c⟩ := hII4
      refine ⟨hProj h4a, fun K' hK' hne' ↦ ?_, fun K' hK' ↦ ?_⟩
      · let K := K'.map e.symm.toAddMonoidHom
        have hneK : K ≠ X₂ := fun h ↦ hne' (by
          rw [← map_addEquiv_symm_subgroup e.symm K']; exact congrArg _ h)
        rw [← map_addEquiv_symm_subgroup e.symm K']
        exact (h4b K (map_addEquiv_mem_A2 e.symm hK') hneK).imp (hInV_K K).mpr (hInV_c K).mpr
      · let K := K'.map e.symm.toAddMonoidHom
        rw [← map_addEquiv_symm_subgroup e.symm K']
        exact (h4c K (map_addEquiv_mem_A2 e.symm hK')).imp (hInU_K K).mpr (hInU_c K).mpr

/-- Automorphism invariance of the characterizing conditions: for any group automorphism
$e : \mathbb{Z}_2^3 \simeq+ \mathbb{Z}_2^3$, $\mu \circ e^{-1}$ satisfies
`SatisfiesMainConditions` if and only if $\mu$ does. -/
theorem satisfiesMainConditions_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube) :
    SatisfiesMainConditions (μ.map e) ↔ SatisfiesMainConditions μ := by
  constructor
  · intro h
    rw [← map_addEquiv_symm e μ]
    exact satisfiesMainConditions_map_addEquiv_mp e.symm (μ.map e) h
  · exact satisfiesMainConditions_map_addEquiv_mp e μ

end SymmetryInvariance

end Papers.arxiv_2212_05325
