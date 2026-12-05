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
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Topology.NoetherianSpace

import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Quasi-Compactness, Noetherianity, Sobriety, and $T_1$ Separation for Iséki Spaces

This module formalizes the compactness, Noetherianity, sobriety, and $T_1$ separation results
for Iséki spaces of commutative semirings (`arXiv:2212.14769`, Section 3) under standard Lean
axioms (see `Papers/arxiv_2212_14769/README.md`, `## Formalization Notes`):

1. **Quasi-compactness and Noetherian Iséki spaces**: proves via Alexander's subbase theorem
   that any Iséki space whose spectrum contains all maximal ideals is quasi-compact (recovering
   quasi-compactness for maximal, prime, strongly irreducible, primary, irreducible, radical, and
   proper spectra), establishes the converse for the spectrum of finitely generated proper ideals,
   and proves that every Iséki space of a Noetherian semiring is quasi-compact and Noetherian.
2. **Sobriety**: proves that the literal upper-cone inclusion `(\ref{soc})` holds unconditionally
   for every nonempty upper cone, establishes the sobriety characterization requiring the infimum
   `sInf {x ∈ σ | a ≤ x}` to lie in `σ` for every nonempty irreducible subbasic closed cone
   `upCone σ a`, and deduces quasi-sobriety and unique generic points for the proper, prime, and
   strongly irreducible spectra.
3. **$T_1$ separation and Artinian rings**: characterizes $T_1$ Iséki spaces unconditionally as
   antichains under ideal inclusion, proves that `maximalSpectrumSet S` is $T_1$ and equals any
   $T_1$ spectrum containing all maximal ideals and excluding `⊤`, and proves the Artinian
   corollary for Noetherian commutative rings whose spectrum is discrete and contains all prime
   ideals.

## Main declarations

- `Papers.arxiv_2212_14769.compactSpace_of_maximalSpectrumSet_subset`,
  `Papers.arxiv_2212_14769.compactSpace_maximalSpectrum`,
  `Papers.arxiv_2212_14769.compactSpace_primeSpectrum`,
  `Papers.arxiv_2212_14769.compactSpace_stronglyIrreducibleSpectrum`,
  `Papers.arxiv_2212_14769.compactSpace_primarySpectrum`,
  `Papers.arxiv_2212_14769.compactSpace_irreducibleSpectrum`,
  `Papers.arxiv_2212_14769.compactSpace_radicalSpectrum`,
  `Papers.arxiv_2212_14769.compactSpace_properSpectrum`.
- `Papers.arxiv_2212_14769.maximalSpectrumSet_subset_of_compactSpace_fgProperSpectrum`,
  `Papers.arxiv_2212_14769.compactSpace_fgProperSpectrum_iff`.
- `Papers.arxiv_2212_14769.isCompact_of_isNoetherianRing`,
  `Papers.arxiv_2212_14769.compactSpace_of_isNoetherianRing`,
  `Papers.arxiv_2212_14769.noetherianSpace_of_isNoetherianRing`.
- `Papers.arxiv_2212_14769.sInter_upCone_subset_upCone`,
  `Papers.arxiv_2212_14769.upCone_sInf_eq_upCone`,
  `Papers.arxiv_2212_14769.quasiSober_iff_sInf_mem_of_isIrreducible_upCone`,
  `Papers.arxiv_2212_14769.existsUnique_isGenericPoint_iff_sInf_mem_of_isIrreducible_upCone`,
  `Papers.arxiv_2212_14769.quasiSober_properSpectrum`,
  `Papers.arxiv_2212_14769.existsUnique_isGenericPoint_properSpectrum`,
  `Papers.arxiv_2212_14769.quasiSober_primeSpectrum`,
  `Papers.arxiv_2212_14769.existsUnique_isGenericPoint_primeSpectrum`,
  `Papers.arxiv_2212_14769.quasiSober_stronglyIrreducibleSpectrum`,
  `Papers.arxiv_2212_14769.existsUnique_isGenericPoint_stronglyIrreducibleSpectrum`.
- `Papers.arxiv_2212_14769.t1Space_iff_antichain`,
  `Papers.arxiv_2212_14769.t1Space_maximalSpectrum`,
  `Papers.arxiv_2212_14769.t1Space_iff_eq_maximalSpectrumSet_of_subset`,
  `Papers.arxiv_2212_14769.subset_maximalSpectrumSet_of_t1Space_of_subset`,
  `Papers.arxiv_2212_14769.isArtinianRing_of_t1Space_of_primeSpectrumSet_subset`,
  `Papers.arxiv_2212_14769.isArtinianRing_of_discreteTopology_of_primeSpectrumSet_subset`.

## Source correspondence

- Section 3 ( and following corollary):
  `compactSpace_of_maximalSpectrumSet_subset`, `compactSpace_maximalSpectrum`,
  `compactSpace_primeSpectrum`, `compactSpace_stronglyIrreducibleSpectrum`,
  `compactSpace_primarySpectrum`, `compactSpace_irreducibleSpectrum`,
  `compactSpace_radicalSpectrum`, `compactSpace_properSpectrum`.
- Section 3 (proposition on finitely generated proper ideals):
  `maximalSpectrumSet_subset_of_compactSpace_fgProperSpectrum`, `compactSpace_fgProperSpectrum_iff`.
- Section 3 (Noetherian theorem and corollary):
  `isCompact_of_isNoetherianRing`, `compactSpace_of_isNoetherianRing`,
  `noetherianSpace_of_isNoetherianRing`.
- Section 3 (, `(\ref{soc})`, and following corollary):
  `sInter_upCone_subset_upCone`, `upCone_sInf_eq_upCone`,
  `quasiSober_iff_sInf_mem_of_isIrreducible_upCone`,
  `existsUnique_isGenericPoint_iff_sInf_mem_of_isIrreducible_upCone`,
  `quasiSober_properSpectrum`, `existsUnique_isGenericPoint_properSpectrum`,
  `quasiSober_primeSpectrum`, `existsUnique_isGenericPoint_primeSpectrum`,
  `quasiSober_stronglyIrreducibleSpectrum`,
  `existsUnique_isGenericPoint_stronglyIrreducibleSpectrum`.
- Section 3 ($T_1$ characterization and Artinian corollary):
  `t1Space_iff_antichain`, `t1Space_maximalSpectrum`,
  `t1Space_iff_eq_maximalSpectrumSet_of_subset`,
  `subset_maximalSpectrumSet_of_t1Space_of_subset`,
  `isArtinianRing_of_t1Space_of_primeSpectrumSet_subset`,
  `isArtinianRing_of_discreteTopology_of_primeSpectrumSet_subset`.

## Formalization notes

See `Papers/arxiv_2212_14769/README.md` (`## Formalization Notes`) for detailed remarks on
 (`(\ref{soc})` vs. `sInf {x : Ideal S | x ∈ σ ∧ a ≤ x} ∈ σ`), the $T_1$
characterization (`t1Space_iff_antichain` and `t1Space_iff_eq_maximalSpectrumSet_of_subset`), and
the Artinian corollary (`isArtinianRing_of_discreteTopology_of_primeSpectrumSet_subset`).
-/

@[expose] public section

namespace Papers.arxiv_2212_14769

/-! ### 1. Quasi-Compactness and Noetherian Iséki Spaces -/

section Compactness

variable {S : Type*} [CommSemiring S]

/-- If a spectrum `σ` of a commutative semiring `S` contains all maximal ideals of `S`, then the
Iséki space `IsekiSpace S σ` is quasi-compact. -/
theorem compactSpace_of_maximalSpectrumSet_subset {σ : Set (Ideal S)}
    (hmax : maximalSpectrumSet S ⊆ σ) : CompactSpace (IsekiSpace S σ) := by
  refine compactSpace_generateFrom (topologicalSpace_eq_generateFrom σ) fun P hP hcov ↦ ?_
  let A : Set (Ideal S) := {a : Ideal S | (upCone σ a)ᶜ ∈ P}
  have hempty : upCone σ (sSup A) = ∅ := by
    rw [← sInter_upCone_eq_upCone_sSup A]
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨U, hUP, hxU⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ x)
    obtain ⟨a, rfl⟩ := hP hUP
    exact hxU (Set.mem_iInter₂.mp hx a hUP)
  have htop : (⊤ : Ideal S) ≤ sSup A := by
    by_contra hnot
    obtain ⟨m, hm_max, hm_le⟩ := exists_le_maximal_of_ne_top fun h ↦ hnot (h ▸ le_rfl)
    have hm_mem : m ∈ σ := hmax (mem_maximalSpectrumSet_iff.mpr hm_max)
    have hmem : (⟨m, hm_mem⟩ : IsekiSpace S σ) ∈ upCone σ (sSup A) := mem_upCone_iff.mpr hm_le
    rw [hempty] at hmem
    exact hmem
  obtain ⟨F, hFA, hFtop⟩ :=
    (isCompactElement_iff_exists_le_sSup_of_le_sSup (⊤ : Ideal S)).mp
      Ideal.isCompactElement_top A htop
  refine ⟨(fun a : Ideal S ↦ (upCone σ a)ᶜ) '' (↑F : Set (Ideal S)), ?_,
    F.finite_toSet.image _, Set.eq_univ_of_forall fun x ↦ ?_⟩
  · rintro _ ⟨a, haF, rfl⟩
    exact hFA haF
  · by_contra hxQ
    have hFx : F.sup id ≤ x.asIdeal := Finset.sup_le fun a haF ↦ by
      by_contra hnot_le
      exact hxQ (Set.mem_sUnion_of_mem hnot_le (Set.mem_image_of_mem _ haF))
    obtain ⟨U, hUP, hxU⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ x)
    obtain ⟨a, rfl⟩ := hP hUP
    exact hxU (mem_upCone_iff.mpr (le_top.trans (hFtop.trans hFx)))

end Compactness

section NamedSpectraCompactness

/-- The Iséki space of all maximal ideals of a commutative semiring is quasi-compact. -/
theorem compactSpace_maximalSpectrum (S : Type*) [CommSemiring S] :
    CompactSpace (IsekiSpace S (maximalSpectrumSet S)) :=
  compactSpace_of_maximalSpectrumSet_subset Set.Subset.rfl

/-- The Iséki space of all prime ideals of a commutative semiring is quasi-compact. -/
theorem compactSpace_primeSpectrum (S : Type*) [CommSemiring S] :
    CompactSpace (IsekiSpace S (primeSpectrumSet S)) :=
  compactSpace_of_maximalSpectrumSet_subset maximalSpectrumSet_subset_primeSpectrumSet

/-- The Iséki space of all strongly irreducible ideals of a commutative semiring is
quasi-compact. -/
theorem compactSpace_stronglyIrreducibleSpectrum (S : Type*) [CommSemiring S] :
    CompactSpace (IsekiSpace S (stronglyIrreducibleSpectrumSet S)) :=
  compactSpace_of_maximalSpectrumSet_subset maximalSpectrumSet_subset_stronglyIrreducibleSpectrumSet

/-- The Iséki space of all primary ideals of a commutative semiring is quasi-compact. -/
theorem compactSpace_primarySpectrum (S : Type*) [CommSemiring S] :
    CompactSpace (IsekiSpace S (primarySpectrumSet S)) :=
  compactSpace_of_maximalSpectrumSet_subset maximalSpectrumSet_subset_primarySpectrumSet

/-- The Iséki space of all irreducible ideals of a commutative semiring is quasi-compact. -/
theorem compactSpace_irreducibleSpectrum (S : Type*) [CommSemiring S] :
    CompactSpace (IsekiSpace S (irreducibleSpectrumSet S)) :=
  compactSpace_of_maximalSpectrumSet_subset maximalSpectrumSet_subset_irreducibleSpectrumSet

/-- The Iséki space of all proper radical ideals of a commutative semiring is quasi-compact. -/
theorem compactSpace_radicalSpectrum (S : Type*) [CommSemiring S] :
    CompactSpace (IsekiSpace S (radicalSpectrumSet S)) :=
  compactSpace_of_maximalSpectrumSet_subset maximalSpectrumSet_subset_radicalSpectrumSet

/-- The Iséki space of all proper ideals of a commutative semiring is quasi-compact. -/
theorem compactSpace_properSpectrum (S : Type*) [CommSemiring S] :
    CompactSpace (IsekiSpace S (properSpectrumSet S)) :=
  compactSpace_of_maximalSpectrumSet_subset maximalSpectrumSet_subset_properSpectrumSet

end NamedSpectraCompactness

section FGAndNoetherianCompactness

variable {S : Type*} [CommSemiring S]

/-- If the Iséki space of finitely generated proper ideals of a commutative semiring `S` is
quasi-compact, then every maximal ideal of `S` is finitely generated (and hence belongs to
`fgProperSpectrumSet S`). -/
theorem maximalSpectrumSet_subset_of_compactSpace_fgProperSpectrum
    (hcomp : CompactSpace (IsekiSpace S (fgProperSpectrumSet S))) :
    maximalSpectrumSet S ⊆ fgProperSpectrumSet S := by
  intro m hm
  rw [mem_maximalSpectrumSet_iff] at hm
  refine mem_fgProperSpectrumSet_iff.mpr ⟨?_, hm.ne_top⟩
  by_contra hm_not_fg
  let t : m → Set (IsekiSpace S (fgProperSpectrumSet S)) :=
    fun x ↦ upCone (fgProperSpectrumSet S) (Ideal.span {x.1})
  have hne : (⋂ x : m, t x).Nonempty := by
    refine @CompactSpace.iInter_nonempty _ _ _ hcomp _ (fun _ ↦ isClosed_upCone _) fun s ↦ ?_
    let I : Ideal S := Ideal.span (Subtype.val '' (s : Set m))
    have hIFG : I.FG := Submodule.fg_span (s.finite_toSet.image Subtype.val)
    have hIm : I ≤ m := Ideal.span_le.mpr fun _ ⟨x, _, hxy⟩ ↦ hxy ▸ x.2
    have hIne : I ≠ ⊤ := fun htop ↦ hm.ne_top (top_unique (htop ▸ hIm))
    refine ⟨⟨I, mem_fgProperSpectrumSet_iff.mpr ⟨hIFG, hIne⟩⟩, Set.mem_iInter₂.mpr fun x hxs ↦ ?_⟩
    exact mem_upCone_iff.mpr ((Ideal.span_singleton_le_iff_mem I).mpr
      (Ideal.subset_span (Set.mem_image_of_mem Subtype.val hxs)))
  obtain ⟨y, hy⟩ := hne
  have hmy : m ≤ y.asIdeal := fun x hxm ↦
    (Ideal.span_singleton_le_iff_mem y.asIdeal).mp
      (mem_upCone_iff.mp (Set.mem_iInter.mp hy ⟨x, hxm⟩))
  obtain ⟨hyFG, hyne⟩ := mem_fgProperSpectrumSet_iff.mp y.mem_spectrum
  exact hm_not_fg ((hm.eq_of_le hyne hmy).symm ▸ hyFG)

/-- The Iséki space of finitely generated proper ideals of a commutative semiring `S` is
quasi-compact if and only if every maximal ideal of `S` is finitely generated. -/
theorem compactSpace_fgProperSpectrum_iff :
    CompactSpace (IsekiSpace S (fgProperSpectrumSet S)) ↔
      maximalSpectrumSet S ⊆ fgProperSpectrumSet S :=
  ⟨maximalSpectrumSet_subset_of_compactSpace_fgProperSpectrum,
    compactSpace_of_maximalSpectrumSet_subset⟩

/-- Every subset of an Iséki space of a Noetherian commutative semiring is quasi-compact. -/
theorem isCompact_of_isNoetherianRing [IsNoetherianRing S] (σ : Set (Ideal S))
    (s : Set (IsekiSpace S σ)) : IsCompact s := by
  refine isCompact_generateFrom (topologicalSpace_eq_generateFrom σ) fun P hP hsP ↦ ?_
  let A : Set (Ideal S) := {a : Ideal S | (upCone σ a)ᶜ ∈ P}
  obtain ⟨F, hFA, hJF⟩ :=
    (isCompactElement_iff_exists_le_sSup_of_le_sSup (sSup A)).mp
      (IsCompactElement.of_wellFoundedGT (sSup A)) A le_rfl
  refine ⟨(fun a : Ideal S ↦ (upCone σ a)ᶜ) '' (↑F : Set (Ideal S)), ?_,
    F.finite_toSet.image _, fun x hxs ↦ ?_⟩
  · rintro _ ⟨a, haF, rfl⟩
    exact hFA haF
  · by_contra hxQ
    have hFx : F.sup id ≤ x.asIdeal := Finset.sup_le fun a haF ↦ by
      by_contra hnot_le
      exact hxQ (Set.mem_sUnion_of_mem hnot_le (Set.mem_image_of_mem _ haF))
    obtain ⟨U, hUP, hxU⟩ := Set.mem_sUnion.mp (hsP hxs)
    obtain ⟨a, rfl⟩ := hP hUP
    have haA : a ∈ A := hUP
    exact hxU (mem_upCone_iff.mpr ((le_sSup haA).trans (hJF.trans hFx)))

/-- Every Iséki space of a Noetherian commutative semiring is quasi-compact. -/
theorem compactSpace_of_isNoetherianRing [IsNoetherianRing S] (σ : Set (Ideal S)) :
    CompactSpace (IsekiSpace S σ) :=
  ⟨isCompact_of_isNoetherianRing σ Set.univ⟩

/-- Every Iséki space of a Noetherian commutative semiring is a Noetherian topological space. -/
theorem noetherianSpace_of_isNoetherianRing [IsNoetherianRing S] (σ : Set (Ideal S)) :
    TopologicalSpace.NoetherianSpace (IsekiSpace S σ) :=
  TopologicalSpace.noetherianSpace_iff_isCompact.mpr (isCompact_of_isNoetherianRing σ)

end FGAndNoetherianCompactness

/-! ### 2. Sobriety of Iséki Spaces -/

section Sobriety

variable {S : Type*} [CommSemiring S]

/-- For every ideal `a` whose upper cone `upCone σ a` is nonempty, `upCone σ a` contains the
intersection of all upper cones `upCone σ x` with `x ∈ σ` and `a ≤ x`. -/
theorem sInter_upCone_subset_upCone {σ : Set (Ideal S)} {a : Ideal S}
    (hne : (upCone σ a).Nonempty) :
    (⋂ x ∈ {x : Ideal S | x ∈ σ ∧ a ≤ x}, upCone σ x) ⊆ upCone σ a := by
  obtain ⟨x₀, hx₀⟩ := hne
  intro y hy
  have hyx₀ : x₀.asIdeal ≤ y.asIdeal :=
    mem_upCone_iff.mp (Set.mem_iInter₂.mp hy x₀.asIdeal ⟨x₀.mem_spectrum, mem_upCone_iff.mp hx₀⟩)
  exact mem_upCone_iff.mpr ((mem_upCone_iff.mp hx₀).trans hyx₀)

/-- The upper cone of `sInf {x : Ideal S | x ∈ σ ∧ a ≤ x}` always coincides with `upCone σ a`. -/
theorem upCone_sInf_eq_upCone (σ : Set (Ideal S)) (a : Ideal S) :
    upCone σ (sInf {x : Ideal S | x ∈ σ ∧ a ≤ x}) = upCone σ a := by
  refine Set.Subset.antisymm (upCone_antitone (le_sInf fun _ hx ↦ hx.2)) fun y hy ↦ ?_
  exact mem_upCone_iff.mpr (sInf_le ⟨y.mem_spectrum, mem_upCone_iff.mp hy⟩)

/-- An Iséki space `IsekiSpace S σ` is quasi-sober if and only if for every ideal `a` whose upper
cone `upCone σ a` is nonempty and irreducible, the ideal `sInf {x : Ideal S | x ∈ σ ∧ a ≤ x}`
belongs to `σ`. -/
theorem quasiSober_iff_sInf_mem_of_isIrreducible_upCone (σ : Set (Ideal S)) :
    QuasiSober (IsekiSpace S σ) ↔
      ∀ a : Ideal S, (upCone σ a).Nonempty → IsIrreducible (upCone σ a) →
        sInf {x : Ideal S | x ∈ σ ∧ a ≤ x} ∈ σ := by
  refine ⟨fun hqs a _ hirr ↦ ?_, fun hσ ↦ ⟨fun {C} hC_irr hC_closed ↦ ?_⟩⟩
  · obtain ⟨b, hb⟩ := hqs.sober hirr (isClosed_upCone a)
    have hcone : upCone σ b.asIdeal = upCone σ a := by
      rw [← closure_singleton_eq_upCone b, hb.def]
    have hsInf : sInf {x : Ideal S | x ∈ σ ∧ a ≤ x} = b.asIdeal := by
      refine le_antisymm ?_ (le_sInf fun x ⟨hxσ, hax⟩ ↦ ?_)
      · refine sInf_le ⟨b.mem_spectrum, mem_upCone_iff.mp ?_⟩
        rw [← hcone]
        exact mem_upCone_iff.mpr le_rfl
      · have hmem : (⟨x, hxσ⟩ : IsekiSpace S σ) ∈ upCone σ a := mem_upCone_iff.mpr hax
        rw [← hcone] at hmem
        exact mem_upCone_iff.mp hmem
    exact hsInf ▸ b.mem_spectrum
  · have hC_sInter : C = ⋂₀ {B ∈ closedSubbasis σ | C ⊆ B} :=
      hC_irr.eq_sInter_of_closedSubbasis (topologicalSpace_eq_generateFrom_closedSubbasis σ)
        hC_closed
    let A : Set (Ideal S) := {a : Ideal S | C ⊆ upCone σ a}
    have hC_cone : C = upCone σ (sSup A) := by
      rw [← sInter_upCone_eq_upCone_sSup A]
      nth_rw 1 [hC_sInter]
      ext x
      simp only [Set.mem_sInter, Set.mem_ofPred_eq, mem_closedSubbasis_iff,
        forall_exists_index, and_imp, Set.mem_iInter, A]
      refine ⟨fun hx a ha ↦ hx (upCone σ a) a rfl ha, fun hx B a haB hCB ↦ ?_⟩
      subst haB
      exact hx a hCB
    have hne_cone : (upCone σ (sSup A)).Nonempty := hC_cone ▸ hC_irr.nonempty
    have hirr_cone : IsIrreducible (upCone σ (sSup A)) := hC_cone ▸ hC_irr
    let s : Ideal S := sInf {x : Ideal S | x ∈ σ ∧ sSup A ≤ x}
    have hs : s ∈ σ := hσ (sSup A) hne_cone hirr_cone
    refine ⟨⟨s, hs⟩, ?_⟩
    rw [isGenericPoint_def, closure_singleton_eq_upCone]
    exact (upCone_sInf_eq_upCone σ (sSup A)).trans hC_cone.symm

/-- An Iséki space `IsekiSpace S σ` is sober (every nonempty irreducible closed subset has a
unique generic point) if and only if `sInf {x : Ideal S | x ∈ σ ∧ a ≤ x} ∈ σ` for every ideal `a`
with `upCone σ a` nonempty and irreducible. -/
theorem existsUnique_isGenericPoint_iff_sInf_mem_of_isIrreducible_upCone (σ : Set (Ideal S)) :
    (∀ C : Set (IsekiSpace S σ), IsIrreducible C → IsClosed C →
        ∃! x : IsekiSpace S σ, IsGenericPoint x C) ↔
      ∀ a : Ideal S, (upCone σ a).Nonempty → IsIrreducible (upCone σ a) →
        sInf {x : Ideal S | x ∈ σ ∧ a ≤ x} ∈ σ := by
  rw [← quasiSober_iff_sInf_mem_of_isIrreducible_upCone σ]
  refine ⟨fun h ↦ ⟨fun hirr hcl ↦ (h _ hirr hcl).exists⟩, fun hqs C hirr hcl ↦ ?_⟩
  obtain ⟨x, hx⟩ := hqs.sober hirr hcl
  exact ⟨x, hx, fun _ hy ↦ hy.eq hx⟩

end Sobriety

section NamedSpectraSobriety

/-- The Iséki space of all proper ideals of a commutative semiring is quasi-sober (and hence
sober). -/
theorem quasiSober_properSpectrum (S : Type*) [CommSemiring S] :
    QuasiSober (IsekiSpace S (properSpectrumSet S)) := by
  refine (quasiSober_iff_sInf_mem_of_isIrreducible_upCone (properSpectrumSet S)).mpr ?_
  rintro a ⟨x, hx⟩ _
  exact mem_properSpectrumSet_iff.mpr
    (ne_top_of_le_ne_top (mem_properSpectrumSet_iff.mp x.mem_spectrum)
      (sInf_le ⟨x.mem_spectrum, mem_upCone_iff.mp hx⟩))

/-- The Iséki space of all prime ideals of a commutative semiring is quasi-sober (and hence
sober). -/
theorem quasiSober_primeSpectrum (S : Type*) [CommSemiring S] :
    QuasiSober (IsekiSpace S (primeSpectrumSet S)) := by
  refine (quasiSober_iff_sInf_mem_of_isIrreducible_upCone (primeSpectrumSet S)).mpr ?_
  rintro a ⟨x₀, hx₀⟩ hirr
  let p : Ideal S := sInf {q : Ideal S | q ∈ primeSpectrumSet S ∧ a ≤ q}
  refine mem_primeSpectrumSet_iff.mpr ⟨?_, fun {r s} hrs ↦ ?_⟩
  · exact ne_top_of_le_ne_top (mem_primeSpectrumSet_iff.mp x₀.mem_spectrum).ne_top
      (sInf_le ⟨x₀.mem_spectrum, mem_upCone_iff.mp hx₀⟩)
  · by_contra! hnot
    rcases hnot with ⟨hrp, hsp⟩
    have hU : (upCone (primeSpectrumSet S) a ∩
        (upCone (primeSpectrumSet S) (Ideal.span {r}))ᶜ).Nonempty := by
      simp only [Submodule.mem_sInf, Set.mem_ofPred_eq, not_forall] at hrp
      obtain ⟨q₁, ⟨hq₁σ, haq₁⟩, hrq₁⟩ := hrp
      exact ⟨⟨q₁, hq₁σ⟩, mem_upCone_iff.mpr haq₁,
        fun hmem ↦ hrq₁ ((Ideal.span_singleton_le_iff_mem q₁).mp (mem_upCone_iff.mp hmem))⟩
    have hV : (upCone (primeSpectrumSet S) a ∩
        (upCone (primeSpectrumSet S) (Ideal.span {s}))ᶜ).Nonempty := by
      simp only [Submodule.mem_sInf, Set.mem_ofPred_eq, not_forall] at hsp
      obtain ⟨q₂, ⟨hq₂σ, haq₂⟩, hsq₂⟩ := hsp
      exact ⟨⟨q₂, hq₂σ⟩, mem_upCone_iff.mpr haq₂,
        fun hmem ↦ hsq₂ ((Ideal.span_singleton_le_iff_mem q₂).mp (mem_upCone_iff.mp hmem))⟩
    obtain ⟨q, hqa, hqr, hqs⟩ := hirr.isPreirreducible
      (upCone (primeSpectrumSet S) (Ideal.span {r}))ᶜ
      (upCone (primeSpectrumSet S) (Ideal.span {s}))ᶜ
      (isClosed_upCone _).isOpen_compl (isClosed_upCone _).isOpen_compl hU hV
    have hpq : p ≤ q.asIdeal := sInf_le ⟨q.mem_spectrum, mem_upCone_iff.mp hqa⟩
    rcases (mem_primeSpectrumSet_iff.mp q.mem_spectrum).mem_or_mem (hpq hrs) with hr | hs
    · exact hqr (mem_upCone_iff.mpr ((Ideal.span_singleton_le_iff_mem q.asIdeal).mpr hr))
    · exact hqs (mem_upCone_iff.mpr ((Ideal.span_singleton_le_iff_mem q.asIdeal).mpr hs))

/-- The Iséki space of all strongly irreducible ideals of a commutative semiring is quasi-sober
(and hence sober). -/
theorem quasiSober_stronglyIrreducibleSpectrum (S : Type*) [CommSemiring S] :
    QuasiSober (IsekiSpace S (stronglyIrreducibleSpectrumSet S)) := by
  refine (quasiSober_iff_sInf_mem_of_isIrreducible_upCone
    (stronglyIrreducibleSpectrumSet S)).mpr ?_
  rintro a ⟨x₀, hx₀⟩ hirr
  let s₀ : Ideal S := sInf {q : Ideal S | q ∈ stronglyIrreducibleSpectrumSet S ∧ a ≤ q}
  refine mem_stronglyIrreducibleSpectrumSet_iff.mpr ⟨?_, fun I J hIJ ↦ ?_⟩
  · exact ne_top_of_le_ne_top
      (mem_stronglyIrreducibleSpectrumSet_iff.mp x₀.mem_spectrum).ne_top
      (sInf_le ⟨x₀.mem_spectrum, mem_upCone_iff.mp hx₀⟩)
  · by_contra! hnot
    rcases hnot with ⟨hI, hJ⟩
    have hU : (upCone (stronglyIrreducibleSpectrumSet S) a ∩
        (upCone (stronglyIrreducibleSpectrumSet S) I)ᶜ).Nonempty := by
      simp only [le_sInf_iff, Set.mem_ofPred_eq, not_forall] at hI
      obtain ⟨q₁, ⟨hq₁σ, haq₁⟩, hIq₁⟩ := hI
      exact ⟨⟨q₁, hq₁σ⟩, mem_upCone_iff.mpr haq₁, fun hmem ↦ hIq₁ (mem_upCone_iff.mp hmem)⟩
    have hV : (upCone (stronglyIrreducibleSpectrumSet S) a ∩
        (upCone (stronglyIrreducibleSpectrumSet S) J)ᶜ).Nonempty := by
      simp only [le_sInf_iff, Set.mem_ofPred_eq, not_forall] at hJ
      obtain ⟨q₂, ⟨hq₂σ, haq₂⟩, hJq₂⟩ := hJ
      exact ⟨⟨q₂, hq₂σ⟩, mem_upCone_iff.mpr haq₂, fun hmem ↦ hJq₂ (mem_upCone_iff.mp hmem)⟩
    obtain ⟨q, hqa, hqI, hqJ⟩ := hirr.isPreirreducible
      (upCone (stronglyIrreducibleSpectrumSet S) I)ᶜ
      (upCone (stronglyIrreducibleSpectrumSet S) J)ᶜ
      (isClosed_upCone _).isOpen_compl (isClosed_upCone _).isOpen_compl hU hV
    have hs₀q : s₀ ≤ q.asIdeal := sInf_le ⟨q.mem_spectrum, mem_upCone_iff.mp hqa⟩
    rcases (mem_stronglyIrreducibleSpectrumSet_iff.mp q.mem_spectrum).inf_le
        (hIJ.trans hs₀q) with hIq | hJq
    · exact hqI (mem_upCone_iff.mpr hIq)
    · exact hqJ (mem_upCone_iff.mpr hJq)

/-- Every nonempty irreducible closed subset of `IsekiSpace S (properSpectrumSet S)` has a unique
generic point. -/
theorem existsUnique_isGenericPoint_properSpectrum (S : Type*) [CommSemiring S] :
    ∀ C : Set (IsekiSpace S (properSpectrumSet S)), IsIrreducible C → IsClosed C →
      ∃! x : IsekiSpace S (properSpectrumSet S), IsGenericPoint x C := fun _ hirr hcl ↦ by
  obtain ⟨x, hx⟩ := (quasiSober_properSpectrum S).sober hirr hcl
  exact ⟨x, hx, fun _ hy ↦ hy.eq hx⟩

/-- Every nonempty irreducible closed subset of `IsekiSpace S (primeSpectrumSet S)` has a unique
generic point. -/
theorem existsUnique_isGenericPoint_primeSpectrum (S : Type*) [CommSemiring S] :
    ∀ C : Set (IsekiSpace S (primeSpectrumSet S)), IsIrreducible C → IsClosed C →
      ∃! x : IsekiSpace S (primeSpectrumSet S), IsGenericPoint x C := fun _ hirr hcl ↦ by
  obtain ⟨x, hx⟩ := (quasiSober_primeSpectrum S).sober hirr hcl
  exact ⟨x, hx, fun _ hy ↦ hy.eq hx⟩

/-- Every nonempty irreducible closed subset of `IsekiSpace S (stronglyIrreducibleSpectrumSet S)`
has a unique generic point. -/
theorem existsUnique_isGenericPoint_stronglyIrreducibleSpectrum (S : Type*) [CommSemiring S] :
    ∀ C : Set (IsekiSpace S (stronglyIrreducibleSpectrumSet S)), IsIrreducible C → IsClosed C →
      ∃! x : IsekiSpace S (stronglyIrreducibleSpectrumSet S), IsGenericPoint x C :=
  fun _ hirr hcl ↦ by
    obtain ⟨x, hx⟩ := (quasiSober_stronglyIrreducibleSpectrum S).sober hirr hcl
    exact ⟨x, hx, fun _ hy ↦ hy.eq hx⟩

end NamedSpectraSobriety

/-! ### 3. $T_1$ Separation and Discrete Noetherian Rings -/

section T1Separation

/-- An Iséki space `IsekiSpace S σ` is a $T_1$-space if and only if `σ` is an antichain under ideal
inclusion. -/
theorem t1Space_iff_antichain {S : Type*} [CommSemiring S] {σ : Set (Ideal S)} :
    T1Space (IsekiSpace S σ) ↔ ∀ ⦃x y : Ideal S⦄, x ∈ σ → y ∈ σ → x ≤ y → x = y := by
  rw [t1Space_iff_specializes_imp_eq]
  refine ⟨fun h x y hx hy hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · exact congrArg IsekiSpace.asIdeal
      (h (specializes_iff_le.mpr hxy : (⟨x, hx⟩ : IsekiSpace S σ) ⤳ ⟨y, hy⟩))
  · exact IsekiSpace.ext (h x.mem_spectrum y.mem_spectrum (specializes_iff_le.mp hxy))

/-- The Iséki space of all maximal ideals of a commutative semiring is a $T_1$-space. -/
theorem t1Space_maximalSpectrum (S : Type*) [CommSemiring S] :
    T1Space (IsekiSpace S (maximalSpectrumSet S)) :=
  t1Space_iff_antichain.mpr fun _ _ hx hy hxy ↦
    (mem_maximalSpectrumSet_iff.mp hx).eq_of_le (mem_maximalSpectrumSet_iff.mp hy).ne_top hxy

/-- If a spectrum `σ` contains all maximal ideals of `S` and excludes `⊤`, then `IsekiSpace S σ`
is $T_1$ if and only if `σ = maximalSpectrumSet S`. -/
theorem t1Space_iff_eq_maximalSpectrumSet_of_subset {S : Type*} [CommSemiring S]
    {σ : Set (Ideal S)} (hmax : maximalSpectrumSet S ⊆ σ) (htop : (⊤ : Ideal S) ∉ σ) :
    T1Space (IsekiSpace S σ) ↔ σ = maximalSpectrumSet S := by
  refine ⟨fun hT1 ↦ Set.Subset.antisymm (fun x hx ↦ ?_) hmax, fun heq ↦ ?_⟩
  · have hx_ne : x ≠ ⊤ := fun h ↦ htop (h ▸ hx)
    obtain ⟨m, hm_max, hxm⟩ := exists_le_maximal_of_ne_top hx_ne
    have hxm_eq : x = m :=
      t1Space_iff_antichain.mp hT1 hx (hmax (mem_maximalSpectrumSet_iff.mpr hm_max)) hxm
    exact hxm_eq ▸ mem_maximalSpectrumSet_iff.mpr hm_max
  · rw [heq]
    exact t1Space_maximalSpectrum S

/-- If a spectrum `σ` contains all maximal ideals of `S`, excludes `⊤`, and `IsekiSpace S σ` is a
$T_1$-space, then every ideal in `σ` is maximal. -/
theorem subset_maximalSpectrumSet_of_t1Space_of_subset {S : Type*} [CommSemiring S]
    {σ : Set (Ideal S)} (hmax : maximalSpectrumSet S ⊆ σ) (htop : (⊤ : Ideal S) ∉ σ)
    [hT1 : T1Space (IsekiSpace S σ)] : σ ⊆ maximalSpectrumSet S :=
  ((t1Space_iff_eq_maximalSpectrumSet_of_subset hmax htop).mp hT1).subset

end T1Separation

section ArtinianCorollary

/-- If `S` is a Noetherian commutative ring and `σ` is a spectrum containing all prime ideals of
`S` such that `IsekiSpace S σ` is a $T_1$-space, then `S` is Artinian. -/
theorem isArtinianRing_of_t1Space_of_primeSpectrumSet_subset {S : Type*} [CommRing S]
    [IsNoetherianRing S] {σ : Set (Ideal S)} (hprime : primeSpectrumSet S ⊆ σ)
    [hT1 : T1Space (IsekiSpace S σ)] : IsArtinianRing S := by
  have hdim : Ring.KrullDimLE 0 S := Ring.KrullDimLE.mk₀ fun P hP ↦ by
    obtain ⟨M, hM_max, hPM⟩ := exists_le_maximal_of_ne_top hP.ne_top
    have hP_mem : P ∈ σ := hprime (mem_primeSpectrumSet_iff.mpr hP)
    have hM_mem : M ∈ σ := hprime (mem_primeSpectrumSet_iff.mpr (isPrime_of_isMaximal hM_max))
    have hPM_eq : P = M := t1Space_iff_antichain.mp hT1 hP_mem hM_mem hPM
    exact hPM_eq ▸ hM_max
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

/-- If `S` is a Noetherian commutative ring and `σ` is a spectrum containing all prime ideals of
`S` such that `IsekiSpace S σ` is discrete, then `S` is Artinian. -/
theorem isArtinianRing_of_discreteTopology_of_primeSpectrumSet_subset {S : Type*} [CommRing S]
    [IsNoetherianRing S] {σ : Set (Ideal S)} (hprime : primeSpectrumSet S ⊆ σ)
    [DiscreteTopology (IsekiSpace S σ)] : IsArtinianRing S := by
  have hT1 : T1Space (IsekiSpace S σ) := ⟨fun _ ↦ isClosed_discrete _⟩
  exact isArtinianRing_of_t1Space_of_primeSpectrumSet_subset hprime

end ArtinianCorollary

end Papers.arxiv_2212_14769
