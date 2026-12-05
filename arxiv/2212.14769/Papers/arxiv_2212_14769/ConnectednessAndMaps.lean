module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Is\'{e}ki spaces of
   semirings", arXiv:2212.14769, https://arxiv.org/abs/2212.14769. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14769.Preliminaries
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Connectedness and Continuous Maps of Iséki Spaces

This module develops connectedness criteria and functoriality for Iséki spaces of commutative
semirings (`arXiv:2212.14769`, Section 3) on top of `Papers.arxiv_2212_14769.Preliminaries`
under standard Lean axioms (range density (3) /  is formalized in
`Papers.arxiv_2212_14769.RangeDensity`):

1. **Strong disconnectivity and idempotents**: relates `StronglyDisconnects` by
   closed sets to disconnectedness and shows that strong disconnectivity of `closedSubbasis σ`
   under zero Jacobson radical and `maximalSpectrumSet S ⊆ σ` yields a nontrivial idempotent.
2. **Irreducibility, connectedness, and preconnectedness**: proves
   `IrreducibleSpace` and `ConnectedSpace` whenever `(⊥ : Ideal S) ∈ σ`, specializing to
   `ConnectedSpace` (for `[Nontrivial S]`) and unconditional `PreconnectedSpace` on the proper,
   finitely generated proper, and principal proper spectra.
3. **Contraction property and continuity** ((1)): establishes identity and
   composition laws for `IsContractingHom` and `comap`, contraction for `maximalSpectrumSet`
   along surjective ring homomorphisms, `preimage_comap_upCone`, and `continuous_comap`.
4. **Surjective homomorphisms and ring quotient homeomorphisms** ((2) and final
   corollary): proves `isEmbedding_comap_of_surjective` for surjective semiring homomorphisms;
   for surjective ring homomorphisms preserving `σ`-membership of pushforwards above
   `RingHom.ker φ`, proves `range_comap_of_surjective`, closed embeddings,
   `homeomorphUpConeKerOfSurjective`, `quotientHomeomorphUpCone`, pushforward lemmas, and concrete
   quotient homeomorphisms for the five standard spectra.

## Source correspondence

- Section 3: `not_connectedSpace_of_stronglyDisconnects_closed`,
  `stronglyDisconnects_isClosed_of_not_connectedSpace`,
  `exists_nontrivial_idempotent_of_stronglyDisconnects`.
- Section 3 (, , and corollary): `irreducibleSpace_of_bot_mem`,
  `connectedSpace_of_bot_mem`, `connectedSpace_properSpectrum`, `connectedSpace_fgProperSpectrum`,
  `connectedSpace_principalProperSpectrum`, `preconnectedSpace_properSpectrum`,
  `preconnectedSpace_fgProperSpectrum`, `preconnectedSpace_principalProperSpectrum`.
- Section 3 ((1)–(2), , and final quotient corollary):
  `preimage_comap_upCone`, `continuous_comap`, `isEmbedding_comap_of_surjective`,
  `range_comap_of_surjective`, `image_comap_upCone_of_surjective`,
  `isClosedEmbedding_comap_of_surjective`, `homeomorphUpConeKerOfSurjective`,
  `quotientHomeomorphUpCone`, and `quotientHomeomorphUpCone_*` for the five standard spectra.
- Formalization notes: see `Papers/arxiv_2212_14769/README.md` (`## Formalization Notes`) for the
  ring and pushforward-preservation hypotheses in (2) and the final quotient
  corollary, and `Papers/arxiv_2212_14769/RangeDensity.lean` for (3).
-/

@[expose] public section

namespace Papers.arxiv_2212_14769

/-! ### 1. Strong Disconnectivity and Nontrivial Idempotents -/

section StrongDisconnectivity

/-- If a collection of closed subsets strongly disconnects `X`, then `X` is not preconnected. -/
theorem not_preconnectedSpace_of_stronglyDisconnects_closed {X : Type*} [TopologicalSpace X]
    {𝒮 : Set (Set X)} (hclosed : ∀ S ∈ 𝒮, IsClosed S) (hdisc : StronglyDisconnects 𝒮) :
    ¬ PreconnectedSpace X := by
  intro _
  obtain ⟨A, hA, B, hB, hAne, hBne, hAB_univ, hAB_inter⟩ := hdisc
  have hne := (isPreconnected_closed_iff.mp isPreconnected_univ) A B (hclosed A hA) (hclosed B hB)
    hAB_univ.ge (by simpa using hAne) (by simpa using hBne)
  rw [Set.univ_inter, hAB_inter] at hne
  exact Set.not_nonempty_empty hne

/-- If a collection of closed subsets strongly disconnects `X`, then `X` is not connected. -/
theorem not_connectedSpace_of_stronglyDisconnects_closed {X : Type*} [TopologicalSpace X]
    {𝒮 : Set (Set X)} (hclosed : ∀ S ∈ 𝒮, IsClosed S) (hdisc : StronglyDisconnects 𝒮) :
    ¬ ConnectedSpace X :=
  fun _ ↦ not_preconnectedSpace_of_stronglyDisconnects_closed hclosed hdisc inferInstance

/-- If `X` is not preconnected, then the collection of all closed subsets of `X` strongly
disconnects `X`. -/
theorem stronglyDisconnects_isClosed_of_not_preconnectedSpace {X : Type*} [TopologicalSpace X]
    (hnot : ¬ PreconnectedSpace X) :
    StronglyDisconnects {S : Set X | IsClosed S} := by
  rw [preconnectedSpace_iff_univ, isPreconnected_closed_iff] at hnot
  push Not at hnot
  obtain ⟨A, B, hA, hB, hcov, hAne, hBne, hinter⟩ := hnot
  rw [Set.univ_inter] at hAne hBne hinter
  exact ⟨A, hA, B, hB, hAne, hBne, Set.eq_univ_of_univ_subset hcov, hinter⟩

/-- If a nonempty topological space `X` is disconnected, then the collection of all closed subsets
of `X` strongly disconnects `X`. -/
theorem stronglyDisconnects_isClosed_of_not_connectedSpace {X : Type*} [TopologicalSpace X]
    [Nonempty X] (hnot : ¬ ConnectedSpace X) :
    StronglyDisconnects {S : Set X | IsClosed S} :=
  stronglyDisconnects_isClosed_of_not_preconnectedSpace fun h ↦
    hnot { toPreconnectedSpace := h, toNonempty := inferInstance }

/-- A topological space `X` fails to be preconnected if and only if its collection of all closed
subsets strongly disconnects `X`. -/
theorem not_preconnectedSpace_iff_stronglyDisconnects_isClosed {X : Type*} [TopologicalSpace X] :
    ¬ PreconnectedSpace X ↔ StronglyDisconnects {S : Set X | IsClosed S} :=
  ⟨stronglyDisconnects_isClosed_of_not_preconnectedSpace,
    not_preconnectedSpace_of_stronglyDisconnects_closed fun _ h ↦ h⟩

/-- A nonempty topological space `X` is disconnected if and only if its collection of all closed
subsets strongly disconnects `X`. -/
theorem not_connectedSpace_iff_stronglyDisconnects_isClosed {X : Type*} [TopologicalSpace X]
    [Nonempty X] :
    ¬ ConnectedSpace X ↔ StronglyDisconnects {S : Set X | IsClosed S} :=
  ⟨stronglyDisconnects_isClosed_of_not_connectedSpace,
    not_connectedSpace_of_stronglyDisconnects_closed fun _ h ↦ h⟩

/-- If `S` is a commutative semiring with zero Jacobson radical, `σ` is a spectrum containing all
maximal ideals of `S`, and `closedSubbasis σ` strongly disconnects `IsekiSpace S σ`, then `S`
possesses a nontrivial idempotent element (`e * e = e`, `e ≠ 0`, `e ≠ 1`). -/
theorem exists_nontrivial_idempotent_of_stronglyDisconnects {S : Type*} [CommSemiring S]
    (hjac : semiringJacobson S = ⊥) {σ : Set (Ideal S)} (hmax : maximalSpectrumSet S ⊆ σ)
    (hdisc : StronglyDisconnects (closedSubbasis σ)) :
    ∃ e : S, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  obtain ⟨A, hA, B, hB, hAne, hBne, hAB_univ, hAB_inter⟩ := hdisc
  obtain ⟨x, rfl⟩ := mem_closedSubbasis_iff.mp hA
  obtain ⟨y, rfl⟩ := mem_closedSubbasis_iff.mp hB
  have htop_notMem : (⊤ : Ideal S) ∉ σ := fun htop ↦ by
    have hmem : (⟨⊤, htop⟩ : IsekiSpace S σ) ∈ upCone σ x ∩ upCone σ y :=
      ⟨mem_upCone_iff.mpr le_top, mem_upCone_iff.mpr le_top⟩
    rw [hAB_inter] at hmem
    exact hmem
  have hx_ne : x ≠ ⊤ := by
    intro hx_top
    obtain ⟨p, hp⟩ := hAne
    have hp_top : p.asIdeal = ⊤ := top_unique (hx_top ▸ mem_upCone_iff.mp hp)
    exact htop_notMem (hp_top ▸ p.mem_spectrum)
  have hy_ne : y ≠ ⊤ := by
    intro hy_top
    obtain ⟨q, hq⟩ := hBne
    have hq_top : q.asIdeal = ⊤ := top_unique (hy_top ▸ mem_upCone_iff.mp hq)
    exact htop_notMem (hq_top ▸ q.mem_spectrum)
  have hsup_top : x ⊔ y = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := exists_le_maximal_of_ne_top hne
    have hmσ : m ∈ σ := hmax (mem_maximalSpectrumSet_iff.mpr hm)
    have hmem : (⟨m, hmσ⟩ : IsekiSpace S σ) ∈ upCone σ (x ⊔ y) := mem_upCone_iff.mpr hle
    rw [← upCone_inter_eq_upCone_sup, hAB_inter] at hmem
    exact hmem
  have hmul_bot : x * y = ⊥ := by
    refine eq_bot_iff.mpr fun r hr ↦ ?_
    rw [← hjac, mem_semiringJacobson_iff]
    intro m hm
    have hmσ : m ∈ σ := hmax (mem_maximalSpectrumSet_iff.mpr hm)
    have hmem : (⟨m, hmσ⟩ : IsekiSpace S σ) ∈ upCone σ (x * y) := by
      refine upCone_inf_subset_upCone_mul x y (upCone_union_subset_upCone_inf x y ?_)
      rw [hAB_univ]
      exact Set.mem_univ _
    exact mem_upCone_iff.mp hmem hr
  have h1 : (1 : S) ∈ x ⊔ y := hsup_top.symm ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  have hab_zero : a * b = 0 := by
    have hmul : a * b ∈ x * y := Ideal.mul_mem_mul ha hb
    rwa [hmul_bot, Submodule.mem_bot] at hmul
  have ha_idem : IsIdempotentElem a := by
    calc
      a * a = a * a + a * b := by rw [hab_zero, add_zero]
      _ = a * (a + b) := by rw [mul_add]
      _ = a * 1 := by rw [hab]
      _ = a := mul_one a
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hab
    exact hy_ne ((Ideal.eq_top_iff_one y).mpr (hab ▸ hb))
  have ha1 : a ≠ 1 := by
    intro h1a
    exact hx_ne ((Ideal.eq_top_iff_one x).mpr (h1a ▸ ha))
  exact ⟨a, ha_idem, ha0, ha1⟩

end StrongDisconnectivity

/-! ### 2. Irreducibility and Connectedness of Iséki Spaces -/

section Connectedness

variable {S : Type*} [CommSemiring S]

/-- If `(⊥ : Ideal S) ∈ σ`, then `IsekiSpace S σ` is an irreducible topological space. -/
theorem irreducibleSpace_of_bot_mem {σ : Set (Ideal S)} (hbot : (⊥ : Ideal S) ∈ σ) :
    IrreducibleSpace (IsekiSpace S σ) where
  isPreirreducible_univ := by
    rw [← upCone_bot (σ := σ)]
    exact (isIrreducible_upCone_of_mem hbot).isPreirreducible
  toNonempty := ⟨⟨⊥, hbot⟩⟩

/-- If `(⊥ : Ideal S) ∈ σ`, then `IsekiSpace S σ` is connected. -/
theorem connectedSpace_of_bot_mem {σ : Set (Ideal S)} (hbot : (⊥ : Ideal S) ∈ σ) :
    ConnectedSpace (IsekiSpace S σ) :=
  let _ := irreducibleSpace_of_bot_mem hbot
  inferInstance

/-- For a nontrivial commutative semiring `S`, the Iséki space of all proper ideals is connected. -/
theorem connectedSpace_properSpectrum [Nontrivial S] :
    ConnectedSpace (IsekiSpace S (properSpectrumSet S)) :=
  connectedSpace_of_bot_mem bot_mem_properSpectrumSet

/-- For a nontrivial commutative semiring `S`, the Iséki space of all finitely generated proper
ideals is connected. -/
theorem connectedSpace_fgProperSpectrum [Nontrivial S] :
    ConnectedSpace (IsekiSpace S (fgProperSpectrumSet S)) :=
  connectedSpace_of_bot_mem bot_mem_fgProperSpectrumSet

/-- For a nontrivial commutative semiring `S`, the Iséki space of all principal proper ideals is
connected. -/
theorem connectedSpace_principalProperSpectrum [Nontrivial S] :
    ConnectedSpace (IsekiSpace S (principalProperSpectrumSet S)) :=
  connectedSpace_of_bot_mem bot_mem_principalProperSpectrumSet

private theorem preconnectedSpace_of_top_notMem_of_bot_mem
    {σ : Set (Ideal S)} (htop : (⊤ : Ideal S) ∉ σ)
    (hbot : [Nontrivial S] → (⊥ : Ideal S) ∈ σ) :
    PreconnectedSpace (IsekiSpace S σ) := by
  rcases subsingleton_or_nontrivial S with _ | _
  · have : IsEmpty (IsekiSpace S σ) :=
      ⟨fun x ↦ htop ((Ideal.eq_top_iff_one x.asIdeal).mpr
        (Subsingleton.elim (1 : S) 0 ▸ x.asIdeal.zero_mem) ▸ x.mem_spectrum)⟩
    infer_instance
  · exact (connectedSpace_of_bot_mem hbot).toPreconnectedSpace

end Connectedness

section Preconnectedness

/-- For any commutative semiring `S`, the Iséki space of all proper ideals is preconnected. -/
theorem preconnectedSpace_properSpectrum (S : Type*) [CommSemiring S] :
    PreconnectedSpace (IsekiSpace S (properSpectrumSet S)) :=
  preconnectedSpace_of_top_notMem_of_bot_mem top_notMem_properSpectrumSet
    fun [_] ↦ bot_mem_properSpectrumSet

/-- For any commutative semiring `S`, the Iséki space of all finitely generated proper ideals is
preconnected. -/
theorem preconnectedSpace_fgProperSpectrum (S : Type*) [CommSemiring S] :
    PreconnectedSpace (IsekiSpace S (fgProperSpectrumSet S)) :=
  preconnectedSpace_of_top_notMem_of_bot_mem top_notMem_fgProperSpectrumSet
    fun [_] ↦ bot_mem_fgProperSpectrumSet

/-- For any commutative semiring `S`, the Iséki space of all principal proper ideals is
preconnected. -/
theorem preconnectedSpace_principalProperSpectrum (S : Type*) [CommSemiring S] :
    PreconnectedSpace (IsekiSpace S (principalProperSpectrumSet S)) :=
  preconnectedSpace_of_top_notMem_of_bot_mem top_notMem_principalProperSpectrumSet
    fun [_] ↦ bot_mem_principalProperSpectrumSet

end Preconnectedness

/-! ### 3. Contraction Property, Induced Maps, and Continuity -/

section ContractionAndContinuity

variable {S S' S'' : Type*} [CommSemiring S] [CommSemiring S'] [CommSemiring S'']

/-- The identity homomorphism satisfies `IsContractingHom σ σ (RingHom.id S)`. -/
theorem isContractingHom_id (σ : Set (Ideal S)) : IsContractingHom σ σ (RingHom.id S) :=
  fun _ hI ↦ by rwa [Ideal.comap_id]

/-- Contraction is preserved under composition of semiring homomorphisms. -/
theorem IsContractingHom.comp {σ : Set (Ideal S)} {σ' : Set (Ideal S')} {σ'' : Set (Ideal S'')}
    {φ : S →+* S'} {ψ : S' →+* S''} (hφ : IsContractingHom σ σ' φ)
    (hψ : IsContractingHom σ' σ'' ψ) :
    IsContractingHom σ σ'' (ψ.comp φ) :=
  fun _ hI'' ↦ Ideal.comap_comap (f := φ) (g := ψ) ▸ hφ (hψ hI'')

/-- Every surjective homomorphism between commutative rings satisfies contraction for the spectrum
of maximal ideals. -/
theorem isContractingHom_maximalSpectrumSet_of_surjective {R R' : Type*} [CommRing R] [CommRing R']
    {φ : R →+* R'} (hf : Function.Surjective φ) :
    IsContractingHom (maximalSpectrumSet R) (maximalSpectrumSet R') φ :=
  fun I' hI' ↦ by
    rw [mem_maximalSpectrumSet_iff] at hI' ⊢
    exact Ideal.comap_isMaximal_of_surjective φ hf

/-- Contravariant identity law for `comap`. -/
@[simp]
theorem comap_id (σ : Set (Ideal S)) :
    comap (RingHom.id S) (isContractingHom_id σ) = id := by
  ext x : 1
  exact IsekiSpace.ext (Ideal.comap_id x.asIdeal)

/-- Contravariant composition law for `comap`. -/
theorem comap_comp {σ : Set (Ideal S)} {σ' : Set (Ideal S')} {σ'' : Set (Ideal S'')}
    {φ : S →+* S'} {ψ : S' →+* S''} (hφ : IsContractingHom σ σ' φ)
    (hψ : IsContractingHom σ' σ'' ψ) :
    comap (ψ.comp φ) (hφ.comp hψ) = comap φ hφ ∘ comap ψ hψ := by
  ext x'' : 1
  exact IsekiSpace.ext (Ideal.comap_comap (f := φ) (g := ψ))

/-- The preimage of a subbasic closed upper cone `upCone σ a` under `comap φ hφ` is
`upCone σ' (a.map φ)`. -/
@[simp]
theorem preimage_comap_upCone {σ : Set (Ideal S)} {σ' : Set (Ideal S')} (φ : S →+* S')
    (hφ : IsContractingHom σ σ' φ) (a : Ideal S) :
    comap φ hφ ⁻¹' upCone σ a = upCone σ' (a.map φ) := by
  ext x'
  simp only [Set.mem_preimage, mem_upCone_iff, comap_asIdeal, Ideal.map_le_iff_le_comap]

/-- The induced pullback map `comap φ hφ : IsekiSpace S' σ' → IsekiSpace S σ` is continuous. -/
@[fun_prop]
theorem continuous_comap {σ : Set (Ideal S)} {σ' : Set (Ideal S')} (φ : S →+* S')
    (hφ : IsContractingHom σ σ' φ) :
    Continuous (comap φ hφ) := by
  rw [show instTopologicalSpaceIsekiSpace σ = _ from topologicalSpace_eq_generateFrom σ,
    continuous_generateFrom_iff]
  rintro _ ⟨a, rfl⟩
  rw [Set.preimage_compl, preimage_comap_upCone]
  exact (isClosed_upCone (a.map φ)).isOpen_compl

end ContractionAndContinuity

/-! ### 4. Surjective Homomorphisms and Closed Quotient Subspaces -/

section SurjectiveAndQuotient

section Semiring

variable {S S' : Type*} [CommSemiring S] [CommSemiring S']
variable {σ : Set (Ideal S)} {σ' : Set (Ideal S')}

/-- If `φ : S →+* S'` is surjective, then `comap φ hφ` is injective. -/
theorem comap_injective_of_surjective (φ : S →+* S') (hf : Function.Surjective φ)
    (hφ : IsContractingHom σ σ' φ) :
    Function.Injective (comap φ hφ) := fun _ _ hxy ↦
  IsekiSpace.ext (Ideal.comap_injective_of_surjective φ hf (congrArg IsekiSpace.asIdeal hxy))

/-- The range of `comap φ hφ` is always contained in `upCone σ (RingHom.ker φ)`. -/
theorem range_comap_subset_upCone_ker (φ : S →+* S') (hφ : IsContractingHom σ σ' φ) :
    Set.range (comap φ hφ) ⊆ upCone σ (RingHom.ker φ) := by
  rintro _ ⟨x', rfl⟩
  rw [mem_upCone_iff, comap_asIdeal, RingHom.ker_eq_comap_bot]
  exact Ideal.comap_mono bot_le

/-- If `φ : S →+* S'` is surjective, then `comap φ hφ` is a topological inducing map. -/
theorem isInducing_comap_of_surjective (φ : S →+* S') (hf : Function.Surjective φ)
    (hφ : IsContractingHom σ σ' φ) :
    Topology.IsInducing (comap φ hφ) := by
  refine ⟨le_antisymm (continuous_comap φ hφ).le_induced ?_⟩
  rw [show instTopologicalSpaceIsekiSpace σ' = _ from topologicalSpace_eq_generateFrom σ']
  refine le_generateFrom ?_
  rintro _ ⟨a', rfl⟩
  refine isOpen_induced_iff.mpr ⟨(upCone σ (a'.comap φ))ᶜ, (isClosed_upCone _).isOpen_compl, ?_⟩
  rw [Set.preimage_compl, preimage_comap_upCone, Ideal.map_comap_of_surjective φ hf]

/-- If `φ : S →+* S'` is surjective, then `comap φ hφ` is a topological embedding. -/
theorem isEmbedding_comap_of_surjective (φ : S →+* S') (hf : Function.Surjective φ)
    (hφ : IsContractingHom σ σ' φ) :
    Topology.IsEmbedding (comap φ hφ) :=
  ⟨isInducing_comap_of_surjective φ hf hφ, comap_injective_of_surjective φ hf hφ⟩

end Semiring

section RingPushforward

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- For a surjective ring homomorphism `φ : R →+* R'`, the pushforward of a proper ideal
containing `RingHom.ker φ` is proper. -/
theorem map_mem_properSpectrumSet_of_surjective (φ : R →+* R') (hf : Function.Surjective φ)
    {I : Ideal R} (hker : RingHom.ker φ ≤ I) (hI : I ∈ properSpectrumSet R) :
    I.map φ ∈ properSpectrumSet R' := by
  intro htop
  apply hI
  have hcomap := congrArg (Ideal.comap φ) htop
  rw [Ideal.comap_map_of_surjective φ hf, Ideal.comap_top, ← RingHom.ker_eq_comap_bot,
    sup_of_le_left hker] at hcomap
  exact hcomap

/-- For a surjective ring homomorphism `φ : R →+* R'`, the pushforward of a prime ideal
containing `RingHom.ker φ` is prime. -/
theorem map_mem_primeSpectrumSet_of_surjective (φ : R →+* R') (hf : Function.Surjective φ)
    {I : Ideal R} (hker : RingHom.ker φ ≤ I) (hI : I ∈ primeSpectrumSet R) :
    I.map φ ∈ primeSpectrumSet R' := by
  rw [mem_primeSpectrumSet_iff] at hI ⊢
  exact Ideal.map_isPrime_of_surjective hf hker

/-- For a surjective ring homomorphism `φ : R →+* R'`, the pushforward of a maximal ideal
containing `RingHom.ker φ` is maximal. -/
theorem map_mem_maximalSpectrumSet_of_surjective (φ : R →+* R') (hf : Function.Surjective φ)
    {I : Ideal R} (hker : RingHom.ker φ ≤ I) (hI : I ∈ maximalSpectrumSet R) :
    I.map φ ∈ maximalSpectrumSet R' := by
  rw [mem_maximalSpectrumSet_iff] at hI ⊢
  exact Ideal.IsMaximal.map_of_surjective_of_ker_le hf hker

/-- For a surjective ring homomorphism `φ : R →+* R'`, the pushforward of a primary ideal
containing `RingHom.ker φ` is primary. -/
theorem map_mem_primarySpectrumSet_of_surjective (φ : R →+* R') (hf : Function.Surjective φ)
    {I : Ideal R} (hker : RingHom.ker φ ≤ I) (hI : I ∈ primarySpectrumSet R) :
    I.map φ ∈ primarySpectrumSet R' := by
  rw [mem_primarySpectrumSet_iff, Ideal.isPrimary_iff] at hI ⊢
  have hcomap : (I.map φ).comap φ = I := by
    rw [Ideal.comap_map_of_surjective φ hf, ← RingHom.ker_eq_comap_bot, sup_of_le_left hker]
  refine ⟨map_mem_properSpectrumSet_of_surjective φ hf hker hI.1, fun {x' y'} hxy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf x'
  obtain ⟨y, rfl⟩ := hf y'
  rw [← map_mul, ← Ideal.mem_comap, hcomap] at hxy
  rcases hI.2 hxy with hx | ⟨n, hy⟩
  · exact Or.inl (Ideal.mem_map_of_mem φ hx)
  · exact Or.inr ⟨n, map_pow φ y n ▸ Ideal.mem_map_of_mem φ hy⟩

/-- For a surjective ring homomorphism `φ : R →+* R'`, the pushforward of a proper radical ideal
containing `RingHom.ker φ` is a proper radical ideal. -/
theorem map_mem_radicalSpectrumSet_of_surjective (φ : R →+* R') (hf : Function.Surjective φ)
    {I : Ideal R} (hker : RingHom.ker φ ≤ I) (hI : I ∈ radicalSpectrumSet R) :
    I.map φ ∈ radicalSpectrumSet R' := by
  refine ⟨?_, map_mem_properSpectrumSet_of_surjective φ hf hker hI.2⟩
  have hcomap : (I.map φ).comap φ = I := by
    rw [Ideal.comap_map_of_surjective φ hf, ← RingHom.ker_eq_comap_bot, sup_of_le_left hker]
  intro x' ⟨n, hxn⟩
  obtain ⟨x, rfl⟩ := hf x'
  rw [← map_pow, ← Ideal.mem_comap, hcomap] at hxn
  exact Ideal.mem_map_of_mem φ (hI.1 ⟨n, hxn⟩)

end RingPushforward

section RingSurjective

variable {R R' : Type*} [CommRing R] [CommRing R']
variable {σ : Set (Ideal R)} {σ' : Set (Ideal R')}

/-- For a surjective homomorphism `φ : R →+* R'` between commutative rings, if pushforwards along
`φ` of ideals in `σ` containing `RingHom.ker φ` belong to `σ'`, then
`Set.range (comap φ hφ) = upCone σ (RingHom.ker φ)`. -/
theorem range_comap_of_surjective (φ : R →+* R') (hf : Function.Surjective φ)
    (hφ : IsContractingHom σ σ' φ)
    (hpush : ∀ ⦃I : Ideal R⦄, RingHom.ker φ ≤ I → I ∈ σ → I.map φ ∈ σ') :
    Set.range (comap φ hφ) = upCone σ (RingHom.ker φ) := by
  refine Set.Subset.antisymm (range_comap_subset_upCone_ker φ hφ) fun x hx ↦ ?_
  have hker : RingHom.ker φ ≤ x.asIdeal := mem_upCone_iff.mp hx
  refine ⟨⟨x.asIdeal.map φ, hpush hker x.mem_spectrum⟩, IsekiSpace.ext ?_⟩
  rw [comap_asIdeal, Ideal.comap_map_of_surjective φ hf, ← RingHom.ker_eq_comap_bot,
    sup_of_le_left hker]

/-- Under the hypotheses of `range_comap_of_surjective`, the direct image of `upCone σ' a'` under
`comap φ hφ` equals `upCone σ (a'.comap φ)`. -/
theorem image_comap_upCone_of_surjective (φ : R →+* R') (hf : Function.Surjective φ)
    (hφ : IsContractingHom σ σ' φ)
    (hpush : ∀ ⦃I : Ideal R⦄, RingHom.ker φ ≤ I → I ∈ σ → I.map φ ∈ σ') (a' : Ideal R') :
    comap φ hφ '' upCone σ' a' = upCone σ (a'.comap φ) := by
  ext x
  simp only [Set.mem_image, mem_upCone_iff]
  refine ⟨fun ⟨x', hx', hxx'⟩ ↦ hxx' ▸ Ideal.comap_mono hx', fun hx ↦ ?_⟩
  have hker : RingHom.ker φ ≤ x.asIdeal :=
    (RingHom.ker_eq_comap_bot φ ▸ Ideal.comap_mono (bot_le : (⊥ : Ideal R') ≤ a')).trans hx
  refine ⟨⟨x.asIdeal.map φ, hpush hker x.mem_spectrum⟩, ?_, IsekiSpace.ext ?_⟩
  · exact Ideal.le_map_of_comap_le_of_surjective φ hf hx
  · rw [comap_asIdeal, Ideal.comap_map_of_surjective φ hf, ← RingHom.ker_eq_comap_bot,
      sup_of_le_left hker]

/-- Under the hypotheses of `range_comap_of_surjective`, `comap φ hφ` is a closed topological
embedding. -/
theorem isClosedEmbedding_comap_of_surjective (φ : R →+* R') (hf : Function.Surjective φ)
    (hφ : IsContractingHom σ σ' φ)
    (hpush : ∀ ⦃I : Ideal R⦄, RingHom.ker φ ≤ I → I ∈ σ → I.map φ ∈ σ') :
    Topology.IsClosedEmbedding (comap φ hφ) where
  toIsEmbedding := isEmbedding_comap_of_surjective φ hf hφ
  isClosed_range := by
    rw [range_comap_of_surjective φ hf hφ hpush]
    exact isClosed_upCone (RingHom.ker φ)

/-- Under the hypotheses of `range_comap_of_surjective`, `comap φ hφ` is a closed map. -/
theorem isClosedMap_comap_of_surjective (φ : R →+* R') (hf : Function.Surjective φ)
    (hφ : IsContractingHom σ σ' φ)
    (hpush : ∀ ⦃I : Ideal R⦄, RingHom.ker φ ≤ I → I ∈ σ → I.map φ ∈ σ') :
    IsClosedMap (comap φ hφ) :=
  (isClosedEmbedding_comap_of_surjective φ hf hφ hpush).isClosedMap

/-- Canonical homeomorphism `IsekiSpace R' σ' ≃ₜ upCone σ (RingHom.ker φ)` induced by a surjective
homomorphism `φ : R →+* R'` between commutative rings. -/
noncomputable def homeomorphUpConeKerOfSurjective (φ : R →+* R') (hf : Function.Surjective φ)
    (hφ : IsContractingHom σ σ' φ)
    (hpush : ∀ ⦃I : Ideal R⦄, RingHom.ker φ ≤ I → I ∈ σ → I.map φ ∈ σ') :
    IsekiSpace R' σ' ≃ₜ upCone σ (RingHom.ker φ) :=
  (isClosedEmbedding_comap_of_surjective φ hf hφ hpush).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_comap_of_surjective φ hf hφ hpush))

/-- Underlying point of `homeomorphUpConeKerOfSurjective` is given by `comap φ hφ`. -/
@[simp, grind =]
theorem homeomorphUpConeKerOfSurjective_apply_coe (φ : R →+* R') (hf : Function.Surjective φ)
    (hφ : IsContractingHom σ σ' φ)
    (hpush : ∀ ⦃I : Ideal R⦄, RingHom.ker φ ≤ I → I ∈ σ → I.map φ ∈ σ')
    (x' : IsekiSpace R' σ') :
    (homeomorphUpConeKerOfSurjective φ hf hφ hpush x' : IsekiSpace R σ) = comap φ hφ x' :=
  rfl

/-- Canonical homeomorphism `IsekiSpace (R ⧸ a) σ' ≃ₜ upCone σ a` induced by the quotient
homomorphism `Ideal.Quotient.mk a` when `σ` and `σ'` respect contraction and pushforward above
`a`. -/
noncomputable def quotientHomeomorphUpCone (a : Ideal R) {σ : Set (Ideal R)}
    {σ' : Set (Ideal (R ⧸ a))} (hφ : IsContractingHom σ σ' (Ideal.Quotient.mk a))
    (hpush : ∀ ⦃I : Ideal R⦄, a ≤ I → I ∈ σ → I.map (Ideal.Quotient.mk a) ∈ σ') :
    IsekiSpace (R ⧸ a) σ' ≃ₜ upCone σ a :=
  let hpush' : ∀ ⦃I : Ideal R⦄, RingHom.ker (Ideal.Quotient.mk a) ≤ I → I ∈ σ →
      I.map (Ideal.Quotient.mk a) ∈ σ' := fun _ hle hI ↦
    hpush (Ideal.mk_ker.ge.trans hle) hI
  (homeomorphUpConeKerOfSurjective
      (Ideal.Quotient.mk a) Ideal.Quotient.mk_surjective hφ hpush').trans
    (Homeomorph.setCongr (by rw [Ideal.mk_ker]))

/-- Underlying point of `quotientHomeomorphUpCone` is given by
`comap (Ideal.Quotient.mk a) hφ`. -/
@[simp, grind =]
theorem quotientHomeomorphUpCone_apply_coe (a : Ideal R) {σ : Set (Ideal R)}
    {σ' : Set (Ideal (R ⧸ a))} (hφ : IsContractingHom σ σ' (Ideal.Quotient.mk a))
    (hpush : ∀ ⦃I : Ideal R⦄, a ≤ I → I ∈ σ → I.map (Ideal.Quotient.mk a) ∈ σ')
    (x' : IsekiSpace (R ⧸ a) σ') :
    (quotientHomeomorphUpCone a hφ hpush x' : IsekiSpace R σ) = comap (Ideal.Quotient.mk a) hφ x' :=
  rfl

end RingSurjective

section ConcreteQuotientHomeomorphs

/-- Canonical quotient homeomorphism for the spectrum of all proper ideals of a commutative ring. -/
noncomputable def quotientHomeomorphUpCone_properSpectrum (R : Type*) [CommRing R] (a : Ideal R) :
    IsekiSpace (R ⧸ a) (properSpectrumSet (R ⧸ a)) ≃ₜ upCone (properSpectrumSet R) a :=
  quotientHomeomorphUpCone a (isContractingHom_properSpectrumSet (Ideal.Quotient.mk a))
    fun _ hle hI ↦ map_mem_properSpectrumSet_of_surjective (Ideal.Quotient.mk a)
      Ideal.Quotient.mk_surjective (Ideal.mk_ker.le.trans hle) hI

/-- Canonical quotient homeomorphism for the prime spectrum of a commutative ring. -/
noncomputable def quotientHomeomorphUpCone_primeSpectrum (R : Type*) [CommRing R] (a : Ideal R) :
    IsekiSpace (R ⧸ a) (primeSpectrumSet (R ⧸ a)) ≃ₜ upCone (primeSpectrumSet R) a :=
  quotientHomeomorphUpCone a (isContractingHom_primeSpectrumSet (Ideal.Quotient.mk a))
    fun _ hle hI ↦ map_mem_primeSpectrumSet_of_surjective (Ideal.Quotient.mk a)
      Ideal.Quotient.mk_surjective (Ideal.mk_ker.le.trans hle) hI

/-- Canonical quotient homeomorphism for the maximal spectrum of a commutative ring. -/
noncomputable def quotientHomeomorphUpCone_maximalSpectrum (R : Type*) [CommRing R] (a : Ideal R) :
    IsekiSpace (R ⧸ a) (maximalSpectrumSet (R ⧸ a)) ≃ₜ upCone (maximalSpectrumSet R) a :=
  quotientHomeomorphUpCone a
    (isContractingHom_maximalSpectrumSet_of_surjective
      (φ := Ideal.Quotient.mk a) Ideal.Quotient.mk_surjective)
    fun _ hle hI ↦ map_mem_maximalSpectrumSet_of_surjective (Ideal.Quotient.mk a)
      Ideal.Quotient.mk_surjective (Ideal.mk_ker.le.trans hle) hI

/-- Canonical quotient homeomorphism for the primary spectrum of a commutative ring. -/
noncomputable def quotientHomeomorphUpCone_primarySpectrum (R : Type*) [CommRing R] (a : Ideal R) :
    IsekiSpace (R ⧸ a) (primarySpectrumSet (R ⧸ a)) ≃ₜ upCone (primarySpectrumSet R) a :=
  quotientHomeomorphUpCone a (isContractingHom_primarySpectrumSet (Ideal.Quotient.mk a))
    fun _ hle hI ↦ map_mem_primarySpectrumSet_of_surjective (Ideal.Quotient.mk a)
      Ideal.Quotient.mk_surjective (Ideal.mk_ker.le.trans hle) hI

/-- Canonical quotient homeomorphism for the radical spectrum of a commutative ring. -/
noncomputable def quotientHomeomorphUpCone_radicalSpectrum (R : Type*) [CommRing R] (a : Ideal R) :
    IsekiSpace (R ⧸ a) (radicalSpectrumSet (R ⧸ a)) ≃ₜ upCone (radicalSpectrumSet R) a :=
  quotientHomeomorphUpCone a (isContractingHom_radicalSpectrumSet (Ideal.Quotient.mk a))
    fun _ hle hI ↦ map_mem_radicalSpectrumSet_of_surjective (Ideal.Quotient.mk a)
      Ideal.Quotient.mk_surjective (Ideal.mk_ker.le.trans hle) hI

end ConcreteQuotientHomeomorphs

end SurjectiveAndQuotient

end Papers.arxiv_2212_14769
