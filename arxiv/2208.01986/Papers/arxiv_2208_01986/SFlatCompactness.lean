module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Aqalmoun, "The $S$-flat topology",
   arXiv:2208.01986 (v1), https://arxiv.org/abs/2208.01986. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.WithTopology
public import Papers.arxiv_2208_01986.SZariski

/-!
# The $S$-Flat Topology and Quasi-Compactness of $S$-Varieties

This file formalizes Section 3 and the quasi-compactness theorems of Section 4 of
`arXiv:2208.01986v1`:

* the flat topology on $\mathrm{Spec} R$ and the $S$-flat topology on $\mathrm{Spec}_S R$, their
  bases $\{V(I) \mid I\text{ finitely generated}\}$ and
  $\{V_S(I) \mid I\text{ finitely generated}\}$, and their equivalence when $S \subseteq u(R)$;
* continuity of the canonical colon-prime map $\mathrm{Spec}_S R \to \mathrm{Spec} R$,
  $P \mapsto (P : s_P)$, from the $S$-flat topology to the flat topology;
* functoriality and continuity of $\varphi_S : \mathrm{Spec}_{\varphi(S)} R' \to \mathrm{Spec}_S R$
  for any ring homomorphism $\varphi : R \to R'$;
* quasi-compactness of every $S$-Zariski closed subset $V_S(I)$ with respect to the $S$-flat
  topology, and the characterization of quasi-compact open subsets and $S$-flat open $S$-varieties.

## Main declarations

* `Papers.arxiv_2208_01986.flatTopology` and `Papers.arxiv_2208_01986.WithFlatTopology`: the
  flat topology on $\mathrm{Spec} R$.
* `Papers.arxiv_2208_01986.sFlatTopology` and `Papers.arxiv_2208_01986.WithSFlatTopology`: the
  $S$-flat topology on $\mathrm{Spec}_S R$.
* `Papers.arxiv_2208_01986.withSFlatHomeomorphWithFlat`: homeomorphism between
  $\mathrm{Spec}_S R$ ($S$-flat) and $\mathrm{Spec} R$ (flat) when $S \subseteq u(R)$.
* `Papers.arxiv_2208_01986.continuous_toPrimeSpectrum_sFlat`: continuity of
  $\mathrm{Spec}_S R \to \mathrm{Spec} R$ with respect to the $S$-flat and flat topologies.
* `Papers.arxiv_2208_01986.comapS` and `Papers.arxiv_2208_01986.continuous_comapS_sFlat`:
  functorial map $\mathrm{Spec}_{\varphi(S)} R' \to \mathrm{Spec}_S R$ and its $S$-flat continuity.
* `Papers.arxiv_2208_01986.isCompact_sFlat_sZeroLocus`: $V_S(I)$ is quasi-compact in the $S$-flat
  topology.
* `Papers.arxiv_2208_01986.isCompact_and_isOpen_withSFlatTopology_iff`,
  `Papers.arxiv_2208_01986.instCompactSpaceWithSFlatTopology`, and
  `Papers.arxiv_2208_01986.isOpen_sFlat_sZeroLocus_iff`: the three-part corollary.

## Source correspondence

* `main.tex`, Section 1 (line 76) and Section 3 (lines 154–169):
  definition of flat and $S$-flat topologies, unit-submonoid specialization, colon-prime continuity
  proposition (lines 158–160), and induced morphism continuity proposition (lines 164–166).
* `main.tex`, Section 4 (lines 182–203):
  (lines 182–184) and  (lines 190–196).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01986

open Set TopologicalSpace
open scoped Topology

/-- The flat topology on `Spec R`, generated as a subbasis by `{V(f) | f ∈ R}`. -/
@[instance_reducible]
def flatTopology (R : Type*) [CommRing R] : TopologicalSpace (PrimeSpectrum R) :=
  TopologicalSpace.generateFrom
    {U : Set (PrimeSpectrum R) | ∃ f : R, U = PrimeSpectrum.zeroLocus {f}}

/-- Type synonym for `PrimeSpectrum R` equipped with the flat topology. -/
abbrev WithFlatTopology (R : Type*) [CommRing R] : Type _ :=
  WithTopology (PrimeSpectrum R) (flatTopology R)

/-- The `S`-flat topology on `Spec_S R`, generated as a subbasis by `{V_S(f) | f ∈ R}` (equivalently
the coarsest topology in which `{D_S(f) | f ∈ R}` are closed). -/
@[instance_reducible]
def sFlatTopology (R : Type*) [CommRing R] (S : Submonoid R) :
    TopologicalSpace (SPrimeSpectrum R S) :=
  TopologicalSpace.generateFrom {U : Set (SPrimeSpectrum R S) | ∃ f : R, U = sZeroLocus S {f}}

/-- Type synonym for `SPrimeSpectrum R S` equipped with the `S`-flat topology. -/
abbrev WithSFlatTopology (R : Type*) [CommRing R] (S : Submonoid R) : Type _ :=
  WithTopology (SPrimeSpectrum R S) (sFlatTopology R S)

section Topologies

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- Coercion of a subset of `Spec_S R` into `WithSFlatTopology R S`. -/
def toSFlatSet {S : Submonoid R} (A : Set (SPrimeSpectrum R S)) : Set (WithSFlatTopology R S) :=
  WithTopology.ofTopology ⁻¹' A

@[simp]
theorem mem_toSFlatSet {S : Submonoid R} {A : Set (SPrimeSpectrum R S)}
    {x : WithSFlatTopology R S} :
    x ∈ toSFlatSet A ↔ x.ofTopology ∈ A := by
  rfl

theorem toSFlatSet_eq_image {S : Submonoid R} (A : Set (SPrimeSpectrum R S)) :
    toSFlatSet A = WithTopology.toTopology (sFlatTopology R S) '' A :=
  WithTopology.preimage_ofTopology (sFlatTopology R S) A

theorem preimage_toTopology_toSFlatSet {S : Submonoid R} (A : Set (SPrimeSpectrum R S)) :
    WithTopology.toTopology (sFlatTopology R S) ⁻¹' toSFlatSet A = A := by
  rfl

@[simp]
theorem toSFlatSet_univ (S : Submonoid R) :
    toSFlatSet (Set.univ : Set (SPrimeSpectrum R S)) = Set.univ := by
  rfl

@[simp]
theorem toSFlatSet_empty (S : Submonoid R) :
    toSFlatSet (∅ : Set (SPrimeSpectrum R S)) = ∅ := by
  rfl

theorem toSFlatSet_union {S : Submonoid R} (A B : Set (SPrimeSpectrum R S)) :
    toSFlatSet (A ∪ B) = toSFlatSet A ∪ toSFlatSet B := by
  rfl

theorem toSFlatSet_inter {S : Submonoid R} (A B : Set (SPrimeSpectrum R S)) :
    toSFlatSet (A ∩ B) = toSFlatSet A ∩ toSFlatSet B := by
  rfl

theorem toSFlatSet_compl {S : Submonoid R} (A : Set (SPrimeSpectrum R S)) :
    toSFlatSet Aᶜ = (toSFlatSet A)ᶜ := by
  rfl

theorem toSFlatSet_iUnion {ι : Sort*} {S : Submonoid R} (A : ι → Set (SPrimeSpectrum R S)) :
    toSFlatSet (⋃ i, A i) = ⋃ i, toSFlatSet (A i) :=
  Set.preimage_iUnion

theorem toSFlatSet_iInter {ι : Sort*} {S : Submonoid R} (A : ι → Set (SPrimeSpectrum R S)) :
    toSFlatSet (⋂ i, A i) = ⋂ i, toSFlatSet (A i) :=
  Set.preimage_iInter

theorem toSFlatSet_subset_iff {S : Submonoid R} {A B : Set (SPrimeSpectrum R S)} :
    toSFlatSet A ⊆ toSFlatSet B ↔ A ⊆ B := by
  constructor
  · intro h P hP
    exact h (show WithTopology.toTopology (sFlatTopology R S) P ∈ toSFlatSet A from hP)
  · intro h _ hx
    exact h hx

theorem toSFlatSet_injective (S : Submonoid R) :
    Function.Injective (toSFlatSet (R := R) (S := S)) := fun _ _ h ↦
  Subset.antisymm (toSFlatSet_subset_iff.mp h.le) (toSFlatSet_subset_iff.mp h.ge)

theorem isOpen_toSFlatSet_iff {S : Submonoid R} {A : Set (SPrimeSpectrum R S)} :
    IsOpen (toSFlatSet A) ↔ IsOpen[sFlatTopology R S] A :=
  WithTopology.isOpen_iff (sFlatTopology R S)

theorem isClosed_toSFlatSet_iff {S : Submonoid R} {A : Set (SPrimeSpectrum R S)} :
    IsClosed (toSFlatSet A) ↔ IsClosed[sFlatTopology R S] A :=
  WithTopology.isClosed_iff (sFlatTopology R S)

theorem flatTopology_isOpen_zeroLocus_singleton (f : R) :
    IsOpen[flatTopology R] (PrimeSpectrum.zeroLocus ({f} : Set R)) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, rfl⟩

theorem sFlatTopology_isOpen_sZeroLocus_singleton (S : Submonoid R) (f : R) :
    IsOpen[sFlatTopology R S] (sZeroLocus S ({f} : Set R)) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, rfl⟩

theorem sFlatTopology_isClosed_sBasicOpen (S : Submonoid R) (f : R) :
    IsClosed[sFlatTopology R S] (sBasicOpen S f) := by
  rw [← @isOpen_compl_iff _ _ (sFlatTopology R S), compl_sBasicOpen]
  exact sFlatTopology_isOpen_sZeroLocus_singleton S f

/-- The `S`-flat topology is the coarsest topology on `Spec_S R` in which every `D_S(f)` (`f ∈ R`)
is closed (in Lean's topological lattice order `t₁ ≤ t₂` means `t₁` is finer than `t₂`, so the
coarsest such topology is characterized by `t ≤ sFlatTopology R S`). -/
theorem le_sFlatTopology_iff_forall_isClosed_sBasicOpen (S : Submonoid R)
    (t : TopologicalSpace (SPrimeSpectrum R S)) :
    t ≤ sFlatTopology R S ↔ ∀ f : R, IsClosed[t] (sBasicOpen S f) := by
  change t ≤ TopologicalSpace.generateFrom _ ↔ _
  rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
  constructor
  · intro h f
    rw [← @isOpen_compl_iff _ _ t, compl_sBasicOpen]
    exact h ⟨f, rfl⟩
  · rintro h _ ⟨f, rfl⟩
    rw [Set.mem_ofPred_eq, ← compl_sBasicOpen S f, @isOpen_compl_iff _ _ t]
    exact h f

theorem isOpen_toSFlatSet_sZeroLocus_singleton (S : Submonoid R) (f : R) :
    IsOpen (toSFlatSet (sZeroLocus S ({f} : Set R))) :=
  isOpen_toSFlatSet_iff.mpr (sFlatTopology_isOpen_sZeroLocus_singleton S f)

theorem isClosed_toSFlatSet_sBasicOpen (S : Submonoid R) (f : R) :
    IsClosed (toSFlatSet (sBasicOpen S f)) :=
  isClosed_toSFlatSet_iff.mpr (sFlatTopology_isClosed_sBasicOpen S f)

/-- If `I` is a finitely generated ideal of `R`, then `V_S(I)` is open in the `S`-flat topology. -/
theorem sFlatTopology_isOpen_sZeroLocus_of_fg {S : Submonoid R} {I : Ideal R} (hI : I.FG) :
    IsOpen[sFlatTopology R S] (sZeroLocus S (I : Set R)) := by
  rw [← isOpen_toSFlatSet_iff]
  obtain ⟨F, hF⟩ := hI
  have heq : toSFlatSet (sZeroLocus S (I : Set R)) =
      ⋂ f ∈ F, toSFlatSet (sZeroLocus S ({f} : Set R)) := by
    ext x
    simp only [mem_toSFlatSet, ← hF, sZeroLocus_span, mem_sZeroLocus_iff_subset_toPrimeSpectrum,
      Set.mem_iInter, Set.singleton_subset_iff]
    rfl
  rw [heq]
  exact isOpen_biInter_finset fun f _ ↦ isOpen_toSFlatSet_sZeroLocus_singleton S f

theorem isOpen_toSFlatSet_sZeroLocus_of_fg {S : Submonoid R} {I : Ideal R} (hI : I.FG) :
    IsOpen (toSFlatSet (sZeroLocus S (I : Set R))) :=
  isOpen_toSFlatSet_iff.mpr (sFlatTopology_isOpen_sZeroLocus_of_fg hI)

/-- If `I` is a finitely generated ideal of `R`, then `V(I)` is open in the flat topology on
`Spec R`. -/
theorem flatTopology_isOpen_zeroLocus_of_fg {I : Ideal R} (hI : I.FG) :
    IsOpen[flatTopology R] (PrimeSpectrum.zeroLocus (I : Set R)) := by
  obtain ⟨F, hF⟩ := hI
  have hopen : IsOpen (WithTopology.ofTopology ⁻¹' PrimeSpectrum.zeroLocus (I : Set R) :
      Set (WithFlatTopology R)) := by
    have heq : (WithTopology.ofTopology ⁻¹' PrimeSpectrum.zeroLocus (I : Set R) :
        Set (WithFlatTopology R)) =
        ⋂ f ∈ F, (WithTopology.ofTopology ⁻¹' PrimeSpectrum.zeroLocus ({f} : Set R)) := by
      ext x
      rw [← hF, PrimeSpectrum.zeroLocus_span]
      simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.mem_iInter,
        Set.singleton_subset_iff]
      rfl
    rw [heq]
    exact isOpen_biInter_finset fun f _ ↦
      (WithTopology.isOpen_iff (flatTopology R)).mpr (flatTopology_isOpen_zeroLocus_singleton f)
  exact (WithTopology.isOpen_iff (flatTopology R)).mp hopen

/-- The family `{V(I) | I finitely generated ideal of R}` forms a topological basis of the flat
topology on `WithFlatTopology R`. -/
theorem isTopologicalBasis_withFlatTopology :
    IsTopologicalBasis {U : Set (WithFlatTopology R) |
      ∃ I : Ideal R, I.FG ∧
        U = WithTopology.ofTopology ⁻¹' PrimeSpectrum.zeroLocus (I : Set R)} := by
  let B : Set (Set (WithFlatTopology R)) :=
    {U | ∃ I : Ideal R, I.FG ∧
      U = WithTopology.ofTopology ⁻¹' PrimeSpectrum.zeroLocus (I : Set R)}
  have hgen : (inferInstance : TopologicalSpace (WithFlatTopology R)) =
      TopologicalSpace.generateFrom B := by
    refine le_antisymm ?_ ?_
    · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨I, hIfg, rfl⟩
      exact (WithTopology.isOpen_iff (flatTopology R)).mpr
        (flatTopology_isOpen_zeroLocus_of_fg hIfg)
    · intro U hU
      rw [WithTopology.isOpen_iff] at hU
      have hsuff : ∀ W : Set (PrimeSpectrum R), IsOpen[flatTopology R] W →
          IsOpen[TopologicalSpace.generateFrom B]
            (WithTopology.ofTopology ⁻¹' W : Set (WithFlatTopology R)) := by
        intro W hW
        induction hW with
        | basic V hV =>
          obtain ⟨f, rfl⟩ := hV
          exact TopologicalSpace.isOpen_generateFrom_of_mem
            ⟨Ideal.span {f}, Submodule.fg_span_singleton f, by simp⟩
        | univ =>
          exact @isOpen_univ _ (TopologicalSpace.generateFrom B)
        | inter _ _ _ _ ih₁ ih₂ =>
          exact @IsOpen.inter _ (TopologicalSpace.generateFrom B) _ _ ih₁ ih₂
        | sUnion 𝒮 _ ih =>
          have heq : (WithTopology.ofTopology ⁻¹' ⋃₀ 𝒮 : Set (WithFlatTopology R)) =
              ⋃ V ∈ 𝒮, (WithTopology.ofTopology ⁻¹' V) := by
            ext x
            simp
          rw [heq]
          exact @isOpen_biUnion _ _ (TopologicalSpace.generateFrom B) _ _ fun V hV ↦ ih V hV
      exact hsuff _ hU
  have hinter : ∀ ⦃U₁⦄, U₁ ∈ B → ∀ ⦃U₂⦄, U₂ ∈ B → U₁ ∩ U₂ ∈ B := by
    rintro _ ⟨I₁, h₁, rfl⟩ _ ⟨I₂, h₂, rfl⟩
    refine ⟨I₁ ⊔ I₂, Submodule.FG.sup h₁ h₂, ?_⟩
    rw [PrimeSpectrum.zeroLocus_sup]
    rfl
  have huniv : Set.univ ∈ B := ⟨⊥, Submodule.fg_bot, by simp⟩
  have hbasis := isTopologicalBasis_of_subbasis_of_inter hgen hinter
  rwa [Set.insert_eq_of_mem huniv] at hbasis

/-- The family `{V_S(I) | I finitely generated ideal of R}` forms a topological basis of the
`S`-flat topology on `WithSFlatTopology R S`. -/
theorem isTopologicalBasis_withSFlatTopology (S : Submonoid R) :
    IsTopologicalBasis {U : Set (WithSFlatTopology R S) |
      ∃ I : Ideal R, I.FG ∧ U = toSFlatSet (sZeroLocus S (I : Set R))} := by
  let B : Set (Set (WithSFlatTopology R S)) :=
    {U | ∃ I : Ideal R, I.FG ∧ U = toSFlatSet (sZeroLocus S (I : Set R))}
  have hgen : (inferInstance : TopologicalSpace (WithSFlatTopology R S)) =
      TopologicalSpace.generateFrom B := by
    refine le_antisymm ?_ ?_
    · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨I, hIfg, rfl⟩
      exact isOpen_toSFlatSet_sZeroLocus_of_fg hIfg
    · intro U hU
      rw [WithTopology.isOpen_iff] at hU
      have hsuff : ∀ W : Set (SPrimeSpectrum R S), IsOpen[sFlatTopology R S] W →
          IsOpen[TopologicalSpace.generateFrom B] (toSFlatSet W) := by
        intro W hW
        induction hW with
        | basic V hV =>
          obtain ⟨f, rfl⟩ := hV
          exact TopologicalSpace.isOpen_generateFrom_of_mem
            ⟨Ideal.span {f}, Submodule.fg_span_singleton f, by rw [sZeroLocus_span]⟩
        | univ =>
          exact @isOpen_univ _ (TopologicalSpace.generateFrom B)
        | inter _ _ _ _ ih₁ ih₂ =>
          exact @IsOpen.inter _ (TopologicalSpace.generateFrom B) _ _ ih₁ ih₂
        | sUnion 𝒮 _ ih =>
          have heq : toSFlatSet (⋃₀ 𝒮) = ⋃ V ∈ 𝒮, toSFlatSet V := by
            ext x
            simp [toSFlatSet]
          rw [heq]
          exact @isOpen_biUnion _ _ (TopologicalSpace.generateFrom B) _ _ fun V hV ↦ ih V hV
      exact hsuff _ hU
  have hinter : ∀ ⦃U₁⦄, U₁ ∈ B → ∀ ⦃U₂⦄, U₂ ∈ B → U₁ ∩ U₂ ∈ B := by
    rintro _ ⟨I₁, h₁, rfl⟩ _ ⟨I₂, h₂, rfl⟩
    refine ⟨I₁ ⊔ I₂, Submodule.FG.sup h₁ h₂, ?_⟩
    rw [sZeroLocus_sup, toSFlatSet_inter]
  have huniv : Set.univ ∈ B := ⟨⊥, Submodule.fg_bot, by rw [sZeroLocus_bot, toSFlatSet_univ]⟩
  have hbasis := isTopologicalBasis_of_subbasis_of_inter hgen hinter
  rwa [Set.insert_eq_of_mem huniv] at hbasis

/-- Every open subset in the `S`-flat topology is a union of basic opens `V_S(I)` over finitely
generated ideals `I` of `R`. -/
theorem isOpen_sFlat_iff_exists_iUnion_fg {S : Submonoid R} {U : Set (SPrimeSpectrum R S)} :
    IsOpen[sFlatTopology R S] U ↔
      ∃ K : Set (Ideal R), (∀ J ∈ K, J.FG) ∧ U = ⋃ J ∈ K, sZeroLocus S (J : Set R) := by
  rw [← isOpen_toSFlatSet_iff]
  constructor
  · intro hU
    let K : Set (Ideal R) := {J : Ideal R | J.FG ∧ sZeroLocus S (J : Set R) ⊆ U}
    refine ⟨K, fun J hJ ↦ hJ.1, ?_⟩
    refine Subset.antisymm ?_ (Set.iUnion₂_subset fun J hJ ↦ hJ.2)
    intro P hPU
    obtain ⟨V, ⟨J, hJfg, rfl⟩, hPV, hVU⟩ :=
      (isTopologicalBasis_withSFlatTopology S).isOpen_iff.mp hU
        (WithTopology.toTopology (sFlatTopology R S) P) hPU
    exact Set.mem_biUnion ⟨hJfg, toSFlatSet_subset_iff.mp hVU⟩ hPV
  · rintro ⟨K, hKfg, rfl⟩
    rw [toSFlatSet_iUnion]
    refine isOpen_iUnion fun J ↦ ?_
    rw [toSFlatSet_iUnion]
    exact isOpen_iUnion fun hJK ↦ isOpen_toSFlatSet_sZeroLocus_of_fg (hKfg J hJK)

/-! ### Unit-submonoid equivalence, colon-prime continuity, and functoriality -/

/-- When `S ⊆ u(R)` consists of units of `R`, `Spec_S R` equipped with the `S`-flat topology is
homeomorphic to `Spec R` equipped with the flat topology. -/
def withSFlatHomeomorphWithFlat {S : Submonoid R} (hS : ∀ s ∈ S, IsUnit s) :
    WithSFlatTopology R S ≃ₜ WithFlatTopology R where
  toFun x := WithTopology.toTopology (flatTopology R) x.ofTopology.toPrimeSpectrum
  invFun y := WithTopology.toTopology (sFlatTopology R S)
    ⟨y.ofTopology.asIdeal, (isSPrime_iff_isPrime_of_isUnit hS y.ofTopology.asIdeal).mpr
      y.ofTopology.isPrime⟩
  left_inv x := by
    apply WithTopology.ofTopology_injective (sFlatTopology R S)
    ext1
    exact SPrimeSpectrum.toPrimeSpectrum_asIdeal_of_isPrime
      ((isSPrime_iff_isPrime_of_isUnit hS x.ofTopology.asIdeal).mp x.ofTopology.isSPrime)
  right_inv y := by
    apply WithTopology.ofTopology_injective (flatTopology R)
    ext1
    exact SPrimeSpectrum.toPrimeSpectrum_asIdeal_of_isPrime y.ofTopology.isPrime
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    rw [WithTopology.isOpen_iff] at hU ⊢
    have hcont : Continuous[sFlatTopology R S, flatTopology R]
        (SPrimeSpectrum.toPrimeSpectrum (R := R) (S := S)) := by
      refine continuous_generateFrom_iff.mpr ?_
      rintro _ ⟨a, rfl⟩
      rw [← sZeroLocus_eq_preimage_zeroLocus]
      exact sFlatTopology_isOpen_sZeroLocus_singleton S a
    exact (@continuous_def _ _ (sFlatTopology R S) (flatTopology R) _).mp hcont _ hU
  continuous_invFun := by
    rw [continuous_def]
    intro U hU
    rw [WithTopology.isOpen_iff] at hU ⊢
    let g : PrimeSpectrum R → SPrimeSpectrum R S := fun p ↦
      ⟨p.asIdeal, (isSPrime_iff_isPrime_of_isUnit hS p.asIdeal).mpr p.isPrime⟩
    have hcont : Continuous[flatTopology R, sFlatTopology R S] g := by
      refine continuous_generateFrom_iff.mpr ?_
      rintro _ ⟨f, rfl⟩
      have hgpre : g ⁻¹' sZeroLocus S {f} = PrimeSpectrum.zeroLocus {f} := by
        ext p
        rw [Set.mem_preimage, mem_sZeroLocus_iff_subset_toPrimeSpectrum]
        have hgp : (g p).toPrimeSpectrum = p := by
          ext1
          exact SPrimeSpectrum.toPrimeSpectrum_asIdeal_of_isPrime p.isPrime
        rw [hgp]
        rfl
      rw [hgpre]
      exact flatTopology_isOpen_zeroLocus_singleton f
    exact (@continuous_def _ _ (flatTopology R) (sFlatTopology R S) _).mp hcont _ hU

/-- The canonical colon-prime map `Spec_S R → Spec R`, `P ↦ (P : s_P)`, is continuous with respect
to the `S`-flat topology and the flat topology. -/
theorem continuous_toPrimeSpectrum_sFlat (S : Submonoid R) :
    Continuous[sFlatTopology R S, flatTopology R]
      (SPrimeSpectrum.toPrimeSpectrum (R := R) (S := S)) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨a, rfl⟩
  rw [← sZeroLocus_eq_preimage_zeroLocus]
  exact sFlatTopology_isOpen_sZeroLocus_singleton S a

/-- Map between `WithSFlatTopology R S` and `WithFlatTopology R` induced by `P ↦ (P : s_P)`. -/
def toWithFlatTopology (S : Submonoid R) (x : WithSFlatTopology R S) : WithFlatTopology R :=
  WithTopology.toTopology (flatTopology R) x.ofTopology.toPrimeSpectrum

/-- Continuity of `toWithFlatTopology : WithSFlatTopology R S → WithFlatTopology R`. -/
theorem continuous_toWithFlatTopology (S : Submonoid R) :
    Continuous (toWithFlatTopology (R := R) S) := by
  rw [continuous_def]
  intro U hU
  rw [WithTopology.isOpen_iff] at hU ⊢
  exact (@continuous_def _ _ (sFlatTopology R S) (flatTopology R) _).mp
    (continuous_toPrimeSpectrum_sFlat S) _ hU

/-- Given a ring homomorphism `φ : R →+* R'`, pulling back along `φ` induces a map
`φ_S : Spec_{φ(S)} R' → Spec_S R`. -/
def comapS (φ : R →+* R') (S : Submonoid R) (Q : SPrimeSpectrum R' (S.map φ)) :
    SPrimeSpectrum R S where
  asIdeal := Q.asIdeal.comap φ
  isSPrime := by
    rw [isSPrime_def]
    refine ⟨?_, ?_⟩
    · refine Set.disjoint_left.mpr fun s hsQ hsS ↦ ?_
      exact Q.isSPrime.notMem_of_mem (Submonoid.mem_map_of_mem φ hsS) hsQ
    · obtain ⟨t, ht, hmul⟩ := Q.isSPrime.exists_mem
      obtain ⟨s, hsS, rfl⟩ := Submonoid.mem_map.mp ht
      refine ⟨s, hsS, fun a b hab ↦ ?_⟩
      have hab' : φ a * φ b ∈ Q.asIdeal := by
        simpa [Ideal.mem_comap, map_mul] using hab
      rcases hmul hab' with hsa | hsb
      · left
        simpa [Ideal.mem_comap, map_mul] using hsa
      · right
        simpa [Ideal.mem_comap, map_mul] using hsb

@[simp]
theorem comapS_asIdeal (φ : R →+* R') (S : Submonoid R) (Q : SPrimeSpectrum R' (S.map φ)) :
    (comapS φ S Q).asIdeal = Q.asIdeal.comap φ := by
  rfl

/-- Preimage of an `S`-variety under `φ_S`: `φ_S ⁻¹' V_S(I) = V_{φ(S)}(φ(I) R')`. -/
theorem preimage_comapS_sZeroLocus (φ : R →+* R') (S : Submonoid R) (I : Ideal R) :
    comapS φ S ⁻¹' sZeroLocus S (I : Set R) =
      sZeroLocus (S.map φ) ((Ideal.map φ I : Ideal R') : Set R') := by
  rw [Ideal.map, sZeroLocus_span]
  ext Q
  simp only [Set.mem_preimage, mem_sZeroLocus, comapS_asIdeal, Ideal.mem_comap,
    Submonoid.mem_map, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨s, hsS, hI⟩
    exact ⟨φ s, ⟨s, hsS, rfl⟩, fun x hx ↦ by simpa [map_mul] using hI x hx⟩
  · rintro ⟨_, ⟨s, hsS, rfl⟩, hI⟩
    exact ⟨s, hsS, fun x hx ↦ by simpa [map_mul] using hI x hx⟩

/-- Let `φ : R →+* R'` be a ring homomorphism (including in particular the non-vacuous case
`0 ∉ φ(S)`). Then the induced map `φ_S : Spec_{φ(S)} R' → Spec_S R` is continuous with respect to
the `φ(S)`-flat and `S`-flat topologies. -/
theorem continuous_comapS_sFlat (φ : R →+* R') (S : Submonoid R) :
    Continuous[sFlatTopology R' (S.map φ), sFlatTopology R S] (comapS φ S) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨f, rfl⟩
  have hspan : sZeroLocus S ({f} : Set R) = sZeroLocus S (Ideal.span ({f} : Set R) : Set R) :=
    (sZeroLocus_span S {f}).symm
  rw [hspan, preimage_comapS_sZeroLocus, Ideal.map_span, Set.image_singleton]
  exact sFlatTopology_isOpen_sZeroLocus_of_fg (Submodule.fg_span_singleton (φ f))

/-- Induced continuous map on `WithSFlatTopology` synonyms for `φ : R →+* R'`. -/
def comapWithSFlat (φ : R →+* R') (S : Submonoid R) (x : WithSFlatTopology R' (S.map φ)) :
    WithSFlatTopology R S :=
  WithTopology.toTopology (sFlatTopology R S) (comapS φ S x.ofTopology)

/-- Continuity of `comapWithSFlat : WithSFlatTopology R' (S.map φ) → WithSFlatTopology R S`. -/
theorem continuous_comapWithSFlat (φ : R →+* R') (S : Submonoid R) :
    Continuous (comapWithSFlat φ S) := by
  rw [continuous_def]
  intro U hU
  rw [WithTopology.isOpen_iff] at hU ⊢
  exact (@continuous_def _ _ (sFlatTopology R' (S.map φ)) (sFlatTopology R S) _).mp
    (continuous_comapS_sFlat φ S) _ hU

/-! ### Quasi-compactness in the $S$-flat topology (Section 4, Part 1) -/

private theorem sZeroLocus_listProd (S : Submonoid R) :
    ∀ L : List (Ideal R),
      sZeroLocus S ((L.prod : Ideal R) : Set R) = ⋃ J ∈ L, sZeroLocus S (J : Set R)
  | [] => by simp
  | J :: L => by
    rw [List.prod_cons, sZeroLocus_mul, sZeroLocus_listProd S L]
    ext P
    simp

private theorem fg_listProd : ∀ L : List (Ideal R), (∀ J ∈ L, J.FG) → L.prod.FG
  | [], _ => ⟨{1}, by simp⟩
  | J :: L, hL => by
    rw [List.prod_cons]
    exact Submodule.FG.mul (hL J List.mem_cons_self)
      (fg_listProd L fun K hK ↦ hL K (List.mem_cons_of_mem J hK))

/-- Every `S`-variety `V_S(I)` is quasi-compact as a subset of `WithSFlatTopology R S` (i.e., with
respect to the `S`-flat topology). -/
theorem isCompact_sFlat_sZeroLocus (S : Submonoid R) (I : Ideal R) :
    IsCompact (toSFlatSet (sZeroLocus S (I : Set R))) := by
  classical
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hsub ↦ ?_
  let K : Set (Ideal R) :=
    {J : Ideal R | J.FG ∧ ∃ i : ι, toSFlatSet (sZeroLocus S (J : Set R)) ⊆ U i}
  have hcovK : sZeroLocus S (I : Set R) ⊆ ⋃ J ∈ K, sZeroLocus S (J : Set R) := by
    intro P hPI
    have hPU : WithTopology.toTopology (sFlatTopology R S) P ∈ ⋃ i, U i := hsub hPI
    obtain ⟨i, hPUi⟩ := Set.mem_iUnion.mp hPU
    obtain ⟨V, ⟨J, hJfg, rfl⟩, hPV, hVU⟩ :=
      (isTopologicalBasis_withSFlatTopology S).isOpen_iff.mp (hUo i)
        (WithTopology.toTopology (sFlatTopology R S) P) hPUi
    exact Set.mem_biUnion ⟨hJfg, i, hVU⟩ hPV
  have hexL : ∃ L : List (Ideal R), (∀ J ∈ L, J ∈ K) ∧
      sZeroLocus S (I : Set R) ⊆ sZeroLocus S ((L.prod : Ideal R) : Set R) := by
    by_contra! hno
    let Γ : Set (Ideal R) := {M : Ideal R | ∀ L : List (Ideal R), (∀ J ∈ L, J ∈ K) →
      ¬ (L.prod ≤ sRadical S M)}
    have hIΓ : I ∈ Γ := by
      intro L hLK hle
      have hsubL : sZeroLocus S (I : Set R) ⊆ sZeroLocus S ((L.prod : Ideal R) : Set R) :=
        sZeroLocus_subset_iff.mpr (sRadical_le_iff.mpr hle)
      exact hno L hLK hsubL
    have hchain : ∀ c ⊆ Γ, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ Γ, ∀ z ∈ c, z ≤ ub := by
      intro c hcΓ hc y hy
      refine ⟨sSup c, ?_, fun z hz ↦ le_sSup hz⟩
      intro L hLK hle
      have hLfg : L.prod.FG := fg_listProd L fun J hJL ↦ (hLK J hJL).1
      obtain ⟨F, hF⟩ := hLfg
      have hmem : ∀ a ∈ F, ∃ s ∈ S, ∃ n : ℕ, s * a ^ n ∈ sSup c := fun a ha ↦
        mem_sRadical.mp (hle (hF ▸ Ideal.subset_span ha))
      choose s hs n hsn using fun a : F ↦ hmem a.1 a.2
      let G : Finset R := Finset.univ.image fun a : F ↦ s a * (a : R) ^ n a
      have hGsub : (G : Set R) ⊆ ⋃ z ∈ c, (z : Set R) := by
        intro x hxG
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hxG
        obtain ⟨z, hzc, hxz⟩ :=
          (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn).mp (hsn a)
        exact Set.mem_biUnion hzc hxz
      obtain ⟨z₀, hz₀c, hGz₀⟩ :=
        hc.directedOn.exists_mem_subset_of_finset_subset_biUnion ⟨y, hy⟩ hGsub
      have hLz₀ : L.prod ≤ sRadical S z₀ := by
        rw [← hF, Ideal.span_le]
        intro a ha
        have hmemG : s ⟨a, ha⟩ * a ^ n ⟨a, ha⟩ ∈ (G : Set R) :=
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩)
        exact mem_sRadical.mpr ⟨s ⟨a, ha⟩, hs ⟨a, ha⟩, n ⟨a, ha⟩, hGz₀ hmemG⟩
      exact hcΓ hz₀c L hLK hLz₀
    obtain ⟨P, hIP, hPmax⟩ := zorn_le_nonempty₀ Γ hchain I hIΓ
    have hPdisj : Disjoint (P : Set R) (S : Set R) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hinter
      have hne : ((P : Set R) ∩ (S : Set R)).Nonempty := Set.nonempty_iff_ne_empty.mpr hinter
      have htop : sRadical S P = ⊤ := sRadical_eq_top_iff.mpr hne
      exact hPmax.prop [] (by simp) (htop ▸ le_top)
    have hPprime : P.IsPrime := by
      refine ⟨?_, fun {a b} hab ↦ ?_⟩
      · intro hPtop
        exact Set.disjoint_left.mp hPdisj (hPtop ▸ Submodule.mem_top) S.one_mem
      · by_contra! hnor
        obtain ⟨haP, hbP⟩ := hnor
        have hPa_not : P ⊔ Ideal.span {a} ∉ Γ := fun hmem ↦
          haP ((hPmax.le_of_ge hmem le_sup_left) (Ideal.mem_sup_right (Ideal.subset_span rfl)))
        have hPb_not : P ⊔ Ideal.span {b} ∉ Γ := fun hmem ↦
          hbP ((hPmax.le_of_ge hmem le_sup_left) (Ideal.mem_sup_right (Ideal.subset_span rfl)))
        have hex₁ : ∃ L₁ : List (Ideal R), (∀ J ∈ L₁, J ∈ K) ∧
            L₁.prod ≤ sRadical S (P ⊔ Ideal.span {a}) := by
          simpa [Γ] using hPa_not
        have hex₂ : ∃ L₂ : List (Ideal R), (∀ J ∈ L₂, J ∈ K) ∧
            L₂.prod ≤ sRadical S (P ⊔ Ideal.span {b}) := by
          simpa [Γ] using hPb_not
        obtain ⟨L₁, hL₁K, hL₁le⟩ := hex₁
        obtain ⟨L₂, hL₂K, hL₂le⟩ := hex₂
        have hprod_le : (P ⊔ Ideal.span {a}) * (P ⊔ Ideal.span {b}) ≤ P := by
          rw [Ideal.mul_le]
          intro x hx y hy
          obtain ⟨p₁, hp₁, r₁, hr₁, rfl⟩ := Submodule.mem_sup.mp hx
          obtain ⟨p₂, hp₂, r₂, hr₂, rfl⟩ := Submodule.mem_sup.mp hy
          obtain ⟨c₁, rfl⟩ := Ideal.mem_span_singleton'.mp hr₁
          obtain ⟨c₂, rfl⟩ := Ideal.mem_span_singleton'.mp hr₂
          have hring : (p₁ + c₁ * a) * (p₂ + c₂ * b) =
              p₁ * (p₂ + c₂ * b) + c₁ * a * p₂ + (c₁ * c₂) * (a * b) := by ring
          rw [hring]
          exact P.add_mem (P.add_mem (P.mul_mem_right _ hp₁) (P.mul_mem_left _ hp₂))
            (P.mul_mem_left _ hab)
        have hL₁₂ : (L₁ ++ L₂).prod ≤ sRadical S P := by
          rw [List.prod_append]
          calc
            L₁.prod * L₂.prod ≤ sRadical S (P ⊔ Ideal.span {a}) *
                sRadical S (P ⊔ Ideal.span {b}) := Ideal.mul_mono hL₁le hL₂le
            _ ≤ sRadical S (sRadical S (P ⊔ Ideal.span {a}) *
                sRadical S (P ⊔ Ideal.span {b})) := le_sRadical S _
            _ = sRadical S ((P ⊔ Ideal.span {a}) * (P ⊔ Ideal.span {b})) :=
              sRadical_sRadical_mul S _ _
            _ ≤ sRadical S P := sRadical_mono hprod_le
        have hL₁₂K : ∀ J ∈ L₁ ++ L₂, J ∈ K := by
          intro J hJ
          rcases List.mem_append.mp hJ with hJ₁ | hJ₂
          · exact hL₁K J hJ₁
          · exact hL₂K J hJ₂
        exact hPmax.prop (L₁ ++ L₂) hL₁₂K hL₁₂
    let pS : SPrimeSpectrum R S := SPrimeSpectrum.ofPrimeDisjoint P hPprime hPdisj
    have hpSI : pS ∈ sZeroLocus S (I : Set R) := by
      rw [mem_sZeroLocus_iff_subset_toPrimeSpectrum, SPrimeSpectrum.toPrimeSpectrum_ofPrimeDisjoint]
      exact hIP
    obtain ⟨J₀, hJ₀K, hpSJ₀⟩ := Set.mem_iUnion₂.mp (hcovK hpSI)
    rw [mem_sZeroLocus_iff_subset_toPrimeSpectrum,
      SPrimeSpectrum.toPrimeSpectrum_ofPrimeDisjoint] at hpSJ₀
    have hJ₀le : ([J₀] : List (Ideal R)).prod ≤ sRadical S P := by
      simpa using hpSJ₀.trans (le_sRadical S P)
    exact hPmax.prop [J₀] (by simpa using hJ₀K) hJ₀le
  obtain ⟨L, hLK, hsubL⟩ := hexL
  choose idx hidx using fun J : {J : Ideal R // J ∈ L} ↦ (hLK J.1 J.2).2
  refine ⟨Finset.univ.image idx, fun x hx ↦ ?_⟩
  have hxL : x.ofTopology ∈ ⋃ J ∈ L, sZeroLocus S (J : Set R) := by
    rw [← sZeroLocus_listProd]
    exact hsubL hx
  obtain ⟨J, hJL, hxJ⟩ := Set.mem_iUnion₂.mp hxL
  have hxU : x ∈ U (idx ⟨J, hJL⟩) := hidx ⟨J, hJL⟩ hxJ
  exact Set.mem_biUnion (Finset.mem_image.mpr ⟨⟨J, hJL⟩, Finset.mem_univ _, rfl⟩) hxU

/-- Every closed subset of `Spec_S R` with respect to the `S`-Zariski topology is quasi-compact with
respect to the `S`-flat topology. -/
theorem isCompact_sFlat_of_isClosed_sZariski {S : Submonoid R} {C : Set (SPrimeSpectrum R S)}
    (hC : IsClosed C) : IsCompact (toSFlatSet C) := by
  obtain ⟨I, rfl⟩ := isClosed_iff_exists_sZeroLocus_ideal.mp hC
  exact isCompact_sFlat_sZeroLocus S I

/-- The quasi-compact open subsets of `Spec_S R` with respect to the `S`-flat topology are
precisely the sets `V_S(I)` where `I` is a finitely generated ideal of `R`. -/
theorem isCompact_and_isOpen_withSFlatTopology_iff {S : Submonoid R}
    {U : Set (WithSFlatTopology R S)} :
    (IsCompact U ∧ IsOpen U) ↔
      ∃ I : Ideal R, I.FG ∧ U = toSFlatSet (sZeroLocus S (I : Set R)) := by
  constructor
  · rintro ⟨hcomp, hopen⟩
    classical
    have hopen' : IsOpen[sFlatTopology R S] (WithTopology.toTopology (sFlatTopology R S) ⁻¹' U) :=
      (WithTopology.isOpen_iff (sFlatTopology R S)).mp hopen
    obtain ⟨K, hKfg, hUeq⟩ := isOpen_sFlat_iff_exists_iUnion_fg.mp hopen'
    have hUcov : U ⊆ ⋃ J : K, toSFlatSet (sZeroLocus S (J.1 : Set R)) := by
      intro x hx
      have hx' : x.ofTopology ∈ ⋃ J ∈ K, sZeroLocus S (J : Set R) := by
        rw [← hUeq]
        exact hx
      obtain ⟨J, hJK, hxJ⟩ := Set.mem_iUnion₂.mp hx'
      exact Set.mem_iUnion.mpr ⟨⟨J, hJK⟩, hxJ⟩
    obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover
      (fun J : K ↦ toSFlatSet (sZeroLocus S (J.1 : Set R)))
      (fun J ↦ isOpen_toSFlatSet_sZeroLocus_of_fg (hKfg J.1 J.2)) hUcov
    let L : List (Ideal R) := F.toList.map Subtype.val
    have hLfg : L.prod.FG := by
      refine fg_listProd L fun J hJL ↦ ?_
      obtain ⟨J', -, rfl⟩ := List.mem_map.mp hJL
      exact hKfg J'.1 J'.2
    refine ⟨L.prod, hLfg, ?_⟩
    refine Subset.antisymm ?_ ?_
    · refine hF.trans fun x hx ↦ ?_
      obtain ⟨J, hJF, hxJ⟩ := Set.mem_iUnion₂.mp hx
      change x.ofTopology ∈ sZeroLocus S ((L.prod : Ideal R) : Set R)
      rw [sZeroLocus_listProd]
      exact Set.mem_iUnion₂.mpr ⟨J.1, List.mem_map.mpr ⟨J, Finset.mem_toList.mpr hJF, rfl⟩, hxJ⟩
    · intro x hx
      change x.ofTopology ∈ sZeroLocus S ((L.prod : Ideal R) : Set R) at hx
      rw [sZeroLocus_listProd] at hx
      obtain ⟨J, hJL, hxJ⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨J', _, rfl⟩ := List.mem_map.mp hJL
      have hx' : x.ofTopology ∈ ⋃ M ∈ K, sZeroLocus S (M : Set R) :=
        Set.mem_biUnion J'.2 hxJ
      rw [← hUeq] at hx'
      exact hx'
  · rintro ⟨I, hIfg, rfl⟩
    exact ⟨isCompact_sFlat_sZeroLocus S I, isOpen_toSFlatSet_sZeroLocus_of_fg hIfg⟩

/-- `Spec_S R` is quasi-compact with respect to the `S`-flat topology. -/
instance instCompactSpaceWithSFlatTopology (S : Submonoid R) :
    CompactSpace (WithSFlatTopology R S) where
  isCompact_univ := by
    rw [← toSFlatSet_univ, ← sZeroLocus_bot S]
    exact isCompact_sFlat_sZeroLocus S ⊥

/-- For any ideal `I` of `R`, `V_S(I)` is open with respect to the `S`-flat topology if and only if
`√_S(I) = √_S(J)` for some finitely generated ideal `J` of `R` (i.e., `I` is `S`-radically
finite). -/
theorem isOpen_sFlat_sZeroLocus_iff {S : Submonoid R} {I : Ideal R} :
    IsOpen[sFlatTopology R S] (sZeroLocus S (I : Set R)) ↔
      ∃ J : Ideal R, J.FG ∧ sRadical S I = sRadical S J := by
  rw [← isOpen_toSFlatSet_iff]
  constructor
  · intro hopen
    obtain ⟨J, hJfg, heq⟩ :=
      isCompact_and_isOpen_withSFlatTopology_iff.mp ⟨isCompact_sFlat_sZeroLocus S I, hopen⟩
    have hzero : sZeroLocus S (I : Set R) = sZeroLocus S (J : Set R) :=
      toSFlatSet_injective S heq
    exact ⟨J, hJfg, sZeroLocus_eq_iff.mp hzero⟩
  · rintro ⟨J, hJfg, hrad⟩
    rw [sZeroLocus_eq_iff.mpr hrad]
    exact isOpen_toSFlatSet_sZeroLocus_of_fg hJfg

theorem isOpen_sFlat_sZeroLocus_iff_isSRadicallyFinite {S : Submonoid R} {I : Ideal R} :
    IsOpen[sFlatTopology R S] (sZeroLocus S (I : Set R)) ↔ IsSRadicallyFinite S I :=
  isOpen_sFlat_sZeroLocus_iff.trans (isSRadicallyFinite_def S I).symm

end Topologies

end Papers.arxiv_2208_01986
