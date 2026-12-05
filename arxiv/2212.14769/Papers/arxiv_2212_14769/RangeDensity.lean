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

/-!
# Density of Pullback Ranges for Iséki Spaces

This module formalizes the range-closure and range-density theorems for pullback maps between
Iséki spaces of commutative semirings (`arXiv:2212.14769`, Section 3, (3) /
) under standard Lean axioms (see `Papers/arxiv_2212_14769/README.md`,
`## Formalization Notes`), expressing homomorphism kernels via Mathlib's `RingHom.ker`:

1. **General closure bound and spectrum infima**: proves that
   `closure (Set.range (comap φ hφ)) ⊆ upCone σ (RingHom.ker φ)` for any contracting homomorphism
   `φ : S →+* S'`, deduces `RingHom.ker φ ≤ sInf σ` whenever `DenseRange (comap φ hφ)`, and
   identifies `sInf (primeSpectrumSet S)` and `sInf (radicalSpectrumSet S)` with the nilradical
   `(⊥ : Ideal S).radical` as well as `sInf (properSpectrumSet S) = ⊥` when `[Nontrivial S]`.
2. **Prime spectrum range density**: proves that
   `closure (comap φ _ '' upCone (primeSpectrumSet S') a')` equals
   `upCone (primeSpectrumSet S) (a'.comap φ)` for every ideal `a' : Ideal S'`, deduces
   `closure (Set.range (comap φ _)) = upCone (primeSpectrumSet S) (RingHom.ker φ)`, and
   establishes the equivalence
   `DenseRange (comap φ _) ↔ RingHom.ker φ ≤ sInf (primeSpectrumSet S)` together with the
   nilradical reformulation `DenseRange (comap φ _) ↔ RingHom.ker φ ≤ (⊥ : Ideal S).radical`.
3. **Radical spectrum range density**: proves the corresponding image-closure formula
   `closure (comap φ _ '' upCone (radicalSpectrumSet S') a') =
   upCone (radicalSpectrumSet S) (a'.comap φ)`, range closure, and `DenseRange` equivalences
   `RingHom.ker φ ≤ sInf (radicalSpectrumSet S)` and `RingHom.ker φ ≤ (⊥ : Ideal S).radical`.
4. **Proper spectrum range density**: proves the image-closure formula
   `closure (comap φ _ '' upCone (properSpectrumSet S') a') =
   upCone (properSpectrumSet S) (a'.comap φ)`, range closure, and `DenseRange` equivalences
   `RingHom.ker φ ≤ sInf (properSpectrumSet S)` and `RingHom.ker φ = ⊥` (for `[Nontrivial S]`).

## Main declarations

- `Papers.arxiv_2212_14769.closure_range_comap_subset_upCone_ker`,
  `Papers.arxiv_2212_14769.ker_le_sInf_of_denseRange`.
- `Papers.arxiv_2212_14769.sInf_primeSpectrumSet_eq_nilradical`,
  `Papers.arxiv_2212_14769.sInf_radicalSpectrumSet_eq_nilradical`,
  `Papers.arxiv_2212_14769.sInf_properSpectrumSet`.
- `Papers.arxiv_2212_14769.closure_image_comap_upCone_primeSpectrum`,
  `Papers.arxiv_2212_14769.closure_range_comap_primeSpectrum`,
  `Papers.arxiv_2212_14769.denseRange_comap_primeSpectrum_iff`,
  `Papers.arxiv_2212_14769.denseRange_comap_primeSpectrum_iff_le_nilradical`.
- `Papers.arxiv_2212_14769.closure_image_comap_upCone_radicalSpectrum`,
  `Papers.arxiv_2212_14769.closure_range_comap_radicalSpectrum`,
  `Papers.arxiv_2212_14769.denseRange_comap_radicalSpectrum_iff`,
  `Papers.arxiv_2212_14769.denseRange_comap_radicalSpectrum_iff_le_nilradical`.
- `Papers.arxiv_2212_14769.closure_image_comap_upCone_properSpectrum`,
  `Papers.arxiv_2212_14769.closure_range_comap_properSpectrum`,
  `Papers.arxiv_2212_14769.denseRange_comap_properSpectrum_iff`,
  `Papers.arxiv_2212_14769.denseRange_comap_properSpectrum_iff_ker_eq_bot`.

## Source correspondence

- Section 3 ((3) / , `iss.tex` lines 332, 354–358):
  `closure_range_comap_subset_upCone_ker`, `ker_le_sInf_of_denseRange`,
  `sInf_primeSpectrumSet_eq_nilradical`, `sInf_radicalSpectrumSet_eq_nilradical`,
  `sInf_properSpectrumSet`, `closure_image_comap_upCone_primeSpectrum`,
  `closure_range_comap_primeSpectrum`, `denseRange_comap_primeSpectrum_iff`,
  `denseRange_comap_primeSpectrum_iff_le_nilradical`,
  `closure_image_comap_upCone_radicalSpectrum`, `closure_range_comap_radicalSpectrum`,
  `denseRange_comap_radicalSpectrum_iff`,
  `denseRange_comap_radicalSpectrum_iff_le_nilradical`,
  `closure_image_comap_upCone_properSpectrum`, `closure_range_comap_properSpectrum`,
  `denseRange_comap_properSpectrum_iff`, `denseRange_comap_properSpectrum_iff_ker_eq_bot`.

## Formalization notes

See `Papers/arxiv_2212_14769/README.md` (`## Formalization Notes`) for details on :
`ker_le_sInf_of_denseRange` holds for every contracting spectrum `σ`, full equivalences hold for
`primeSpectrumSet`, `radicalSpectrumSet`, and `properSpectrumSet` (while failing for general
contracting spectra such as `primarySpectrumSet`), and for `primeSpectrumSet` the characterization
is `RingHom.ker φ ≤ sInf (primeSpectrumSet S)` rather than equality.
-/

@[expose] public section

namespace Papers.arxiv_2212_14769

section DensityOfRange

variable {S S' : Type*} [CommSemiring S] [CommSemiring S']

private theorem range_comap_subset_upCone_ker {σ : Set (Ideal S)} {σ' : Set (Ideal S')}
    (φ : S →+* S') (hφ : IsContractingHom σ σ' φ) :
    Set.range (comap φ hφ) ⊆ upCone σ (RingHom.ker φ) := by
  rintro _ ⟨x', rfl⟩
  rw [mem_upCone_iff, comap_asIdeal, RingHom.ker_eq_comap_bot]
  exact Ideal.comap_mono bot_le

/-- The closure of the range of `comap φ hφ` is always contained in `upCone σ (RingHom.ker φ)`. -/
theorem closure_range_comap_subset_upCone_ker {σ : Set (Ideal S)} {σ' : Set (Ideal S')}
    (φ : S →+* S') (hφ : IsContractingHom σ σ' φ) :
    closure (Set.range (comap φ hφ)) ⊆ upCone σ (RingHom.ker φ) :=
  (isClosed_upCone (RingHom.ker φ)).closure_subset_iff.mpr
    (range_comap_subset_upCone_ker φ hφ)

/-- If the pullback `comap φ hφ` has dense range in `IsekiSpace S σ`, then `RingHom.ker φ` is
contained in every ideal of `σ` (`RingHom.ker φ ≤ sInf σ`). -/
theorem ker_le_sInf_of_denseRange {σ : Set (Ideal S)} {σ' : Set (Ideal S')}
    {φ : S →+* S'} {hφ : IsContractingHom σ σ' φ} (hdense : DenseRange (comap φ hφ)) :
    RingHom.ker φ ≤ sInf σ := by
  refine le_sInf fun I hI ↦ ?_
  have hmem : (⟨I, hI⟩ : IsekiSpace S σ) ∈ closure (Set.range (comap φ hφ)) := by
    rw [hdense.closure_range]
    exact Set.mem_univ _
  exact mem_upCone_iff.mp (closure_range_comap_subset_upCone_ker φ hφ hmem)

variable (S) in
/-- The intersection of all prime ideals of `S` equals the nilradical `(⊥ : Ideal S).radical`. -/
theorem sInf_primeSpectrumSet_eq_nilradical :
    sInf (primeSpectrumSet S) = (⊥ : Ideal S).radical := by
  rw [radical_eq_sInf_prime]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, bot_le, true_and, mem_primeSpectrumSet_iff]

variable (S) in
/-- The intersection of all proper radical ideals of `S` equals the nilradical
`(⊥ : Ideal S).radical`. -/
theorem sInf_radicalSpectrumSet_eq_nilradical :
    sInf (radicalSpectrumSet S) = (⊥ : Ideal S).radical := by
  refine le_antisymm ?_ (le_sInf fun I hI ↦ hI.1.radical_le_iff.mpr bot_le)
  by_cases htop : (⊥ : Ideal S).radical = ⊤
  · rw [htop]
    exact le_top
  · exact sInf_le ⟨Ideal.radical_isRadical ⊥, htop⟩

variable (S) in
/-- In a nontrivial commutative semiring, the intersection of all proper ideals is `⊥`. -/
theorem sInf_properSpectrumSet [Nontrivial S] :
    sInf (properSpectrumSet S) = ⊥ :=
  bot_unique (sInf_le bot_mem_properSpectrumSet)

/-- For the prime spectrum of commutative semirings, the closure of
`comap φ _ '' upCone (primeSpectrumSet S') a'` equals
`upCone (primeSpectrumSet S) (a'.comap φ)`. -/
theorem closure_image_comap_upCone_primeSpectrum (φ : S →+* S') (a' : Ideal S') :
    closure (comap φ (isContractingHom_primeSpectrumSet φ) '' upCone (primeSpectrumSet S') a') =
      upCone (primeSpectrumSet S) (a'.comap φ) := by
  classical
  refine Set.Subset.antisymm
      ((isClosed_upCone (a'.comap φ)).closure_subset_iff.mpr ?_) fun x hx ↦ ?_
  · rintro _ ⟨x', hx', rfl⟩
    exact mem_upCone_iff.mpr (Ideal.comap_mono (mem_upCone_iff.mp hx'))
  · refine mem_closure_iff.mpr fun U hU hxU ↦ ?_
    obtain ⟨V, ⟨G, ⟨hGfin, hGsub⟩, rfl⟩, hxV, hVU⟩ :=
      (TopologicalSpace.isTopologicalBasis_of_subbasis
        (topologicalSpace_eq_generateFrom (primeSpectrumSet S))).mem_nhds_iff.mp
        (hU.mem_nhds hxU)
    have hG_type : Finite G := hGfin.to_subtype
    let _ : Fintype G := Fintype.ofFinite G
    choose a ha using fun W : G ↦ hGsub W.2
    have hnot_le : ∀ W : G, ∃ r : S, r ∈ a W ∧ r ∉ x.asIdeal := fun W ↦ by
      have hxW : x ∈ W.1 := hxV W.1 W.2
      rw [← ha W, Set.mem_compl_iff, mem_upCone_iff, IsConcreteLE.not_le_iff_exists] at hxW
      exact hxW
    choose r hr_mem hr_notMem using hnot_le
    let y : S := ∏ W : G, r W
    have hy_notMem_x : y ∉ x.asIdeal := by
      have hx_prime : x.asIdeal.IsPrime := x.mem_spectrum
      intro hyx
      obtain ⟨W, _, hW⟩ := hx_prime.prod_mem_iff.mp hyx
      exact hr_notMem W hW
    have hy_notMem_rad : φ y ∉ a'.radical := by
      rintro ⟨n, hyn⟩
      apply hy_notMem_x
      have hx_prime : x.asIdeal.IsPrime := x.mem_spectrum
      have hyn_x : y ^ n ∈ x.asIdeal := by
        refine (mem_upCone_iff.mp hx) ?_
        rw [Ideal.mem_comap, map_pow]
        exact hyn
      exact hx_prime.mem_of_pow_mem n hyn_x
    have hrad : φ y ∉ sInf {p : Ideal S' | a' ≤ p ∧ p.IsPrime} := by
      rwa [← radical_eq_sInf_prime]
    rw [Submodule.mem_sInf] at hrad
    push Not at hrad
    obtain ⟨q', ⟨ha'q', hq'_prime⟩, hφy_notMem⟩ := hrad
    have hq'_mem : q' ∈ primeSpectrumSet S' := hq'_prime
    refine ⟨comap φ (isContractingHom_primeSpectrumSet φ) ⟨q', hq'_mem⟩, hVU ?_,
      Set.mem_image_of_mem _ (mem_upCone_iff.mpr ha'q')⟩
    intro W hWG
    let W' : G := ⟨W, hWG⟩
    change comap φ (isContractingHom_primeSpectrumSet φ) ⟨q', hq'_mem⟩ ∈ W'.1
    rw [← ha W', Set.mem_compl_iff, mem_upCone_iff, comap_asIdeal]
    intro hle
    apply hφy_notMem
    change y ∈ Ideal.comap φ q'
    refine hle ?_
    change (∏ W : G, r W) ∈ a W'
    rw [← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ W')]
    exact (a W').mul_mem_right _ (hr_mem W')

/-- For the prime spectrum of commutative semirings, the closure of the range of `comap φ` equals
`upCone (primeSpectrumSet S) (RingHom.ker φ)`. -/
theorem closure_range_comap_primeSpectrum (φ : S →+* S') :
    closure (Set.range (comap φ (isContractingHom_primeSpectrumSet φ))) =
      upCone (primeSpectrumSet S) (RingHom.ker φ) := by
  rw [← Set.image_univ, ← upCone_bot (σ := primeSpectrumSet S'),
    closure_image_comap_upCone_primeSpectrum, RingHom.ker_eq_comap_bot]

/-- For the prime spectrum of commutative semirings, `comap φ` has dense range if and only if
`RingHom.ker φ ≤ sInf (primeSpectrumSet S)`. -/
theorem denseRange_comap_primeSpectrum_iff (φ : S →+* S') :
    DenseRange (comap φ (isContractingHom_primeSpectrumSet φ)) ↔
      RingHom.ker φ ≤ sInf (primeSpectrumSet S) := by
  rw [denseRange_iff_closure_range, closure_range_comap_primeSpectrum, Set.eq_univ_iff_forall]
  refine ⟨fun h ↦ le_sInf fun p hp ↦ mem_upCone_iff.mp (h ⟨p, hp⟩),
    fun h p ↦ mem_upCone_iff.mpr (h.trans (sInf_le p.mem_spectrum))⟩

/-- For the prime spectrum of commutative semirings, `comap φ` has dense range if and only if
`RingHom.ker φ` is contained in the nilradical `(⊥ : Ideal S).radical`. -/
theorem denseRange_comap_primeSpectrum_iff_le_nilradical (φ : S →+* S') :
    DenseRange (comap φ (isContractingHom_primeSpectrumSet φ)) ↔
      RingHom.ker φ ≤ (⊥ : Ideal S).radical :=
  (denseRange_comap_primeSpectrum_iff φ).trans (by rw [sInf_primeSpectrumSet_eq_nilradical])

/-- For the spectrum of proper radical ideals of commutative semirings, the closure of
`comap φ _ '' upCone (radicalSpectrumSet S') a'` equals
`upCone (radicalSpectrumSet S) (a'.comap φ)`. -/
theorem closure_image_comap_upCone_radicalSpectrum (φ : S →+* S') (a' : Ideal S') :
    closure (comap φ (isContractingHom_radicalSpectrumSet φ) '' upCone (radicalSpectrumSet S') a') =
      upCone (radicalSpectrumSet S) (a'.comap φ) := by
  classical
  refine Set.Subset.antisymm
      ((isClosed_upCone (a'.comap φ)).closure_subset_iff.mpr ?_) fun x hx ↦ ?_
  · rintro _ ⟨x', hx', rfl⟩
    exact mem_upCone_iff.mpr (Ideal.comap_mono (mem_upCone_iff.mp hx'))
  · refine mem_closure_iff.mpr fun U hU hxU ↦ ?_
    obtain ⟨V, ⟨G, ⟨hGfin, hGsub⟩, rfl⟩, hxV, hVU⟩ :=
      (TopologicalSpace.isTopologicalBasis_of_subbasis
        (topologicalSpace_eq_generateFrom (radicalSpectrumSet S))).mem_nhds_iff.mp
        (hU.mem_nhds hxU)
    have ha'_ne_top : a' ≠ ⊤ := by
      intro ha'_top
      apply x.mem_spectrum.2
      exact top_unique (by simpa [ha'_top] using mem_upCone_iff.mp hx)
    obtain ⟨q'₀, hq'₀_max, ha'q'₀⟩ := exists_le_maximal_of_ne_top ha'_ne_top
    have hq'₀_prime : q'₀.IsPrime := isPrime_of_isMaximal hq'₀_max
    have hG_type : Finite G := hGfin.to_subtype
    choose a ha using fun W : G ↦ hGsub W.2
    have hnot_le : ∀ W : G, ∃ r : S, r ∈ a W ∧ r ∉ x.asIdeal := fun W ↦ by
      have hxW : x ∈ W.1 := hxV W.1 W.2
      rw [← ha W, Set.mem_compl_iff, mem_upCone_iff, IsConcreteLE.not_le_iff_exists] at hxW
      exact hxW
    choose r hr_mem hr_notMem using hnot_le
    have hprime_avoid : ∀ W : G, ∃ q' : Ideal S', a' ≤ q' ∧ q'.IsPrime ∧ φ (r W) ∉ q' := by
      intro W
      have hnot_rad : φ (r W) ∉ a'.radical := by
        rintro ⟨n, hyn⟩
        apply hr_notMem W
        have hyn_x : r W ^ n ∈ x.asIdeal := by
          refine (mem_upCone_iff.mp hx) ?_
          rw [Ideal.mem_comap, map_pow]
          exact hyn
        exact x.mem_spectrum.1 ⟨n, hyn_x⟩
      rw [radical_eq_sInf_prime, Submodule.mem_sInf] at hnot_rad
      push Not at hnot_rad
      obtain ⟨q', ⟨ha'q', hq'_prime⟩, hnot⟩ := hnot_rad
      exact ⟨q', ha'q', hq'_prime, hnot⟩
    choose q' hq'_le hq'_prime hq'_notMem using hprime_avoid
    let J' : Ideal S' := q'₀ ⊓ ⨅ W : G, q' W
    have hJ'_rad : J'.IsRadical := by
      rw [← Ideal.radical_eq_iff]
      refine le_antisymm (le_inf ?_ (le_iInf fun W ↦ ?_)) Ideal.le_radical
      · exact (Ideal.radical_mono inf_le_left).trans hq'₀_prime.isRadical.radical.le
      · exact (Ideal.radical_mono (inf_le_right.trans (iInf_le _ W))).trans
          (hq'_prime W).isRadical.radical.le
    have hJ'_ne : J' ≠ ⊤ := ne_top_of_le_ne_top hq'₀_prime.ne_top inf_le_left
    have hJ'_mem : J' ∈ radicalSpectrumSet S' := mem_radicalSpectrumSet_iff.mpr ⟨hJ'_rad, hJ'_ne⟩
    have ha'J' : a' ≤ J' := le_inf ha'q'₀ (le_iInf fun W ↦ hq'_le W)
    refine ⟨comap φ (isContractingHom_radicalSpectrumSet φ) ⟨J', hJ'_mem⟩, hVU ?_,
      Set.mem_image_of_mem _ (mem_upCone_iff.mpr ha'J')⟩
    intro W hWG
    let W' : G := ⟨W, hWG⟩
    change comap φ (isContractingHom_radicalSpectrumSet φ) ⟨J', hJ'_mem⟩ ∈ W'.1
    rw [← ha W', Set.mem_compl_iff, mem_upCone_iff, comap_asIdeal]
    intro hle
    apply hq'_notMem W'
    have hmem : φ (r W') ∈ J' := hle (hr_mem W')
    exact (inf_le_right.trans (iInf_le q' W')) hmem

/-- For the spectrum of proper radical ideals of commutative semirings, the closure of the range
of `comap φ` equals `upCone (radicalSpectrumSet S) (RingHom.ker φ)`. -/
theorem closure_range_comap_radicalSpectrum (φ : S →+* S') :
    closure (Set.range (comap φ (isContractingHom_radicalSpectrumSet φ))) =
      upCone (radicalSpectrumSet S) (RingHom.ker φ) := by
  rw [← Set.image_univ, ← upCone_bot (σ := radicalSpectrumSet S'),
    closure_image_comap_upCone_radicalSpectrum, RingHom.ker_eq_comap_bot]

/-- For the spectrum of proper radical ideals of commutative semirings, `comap φ` has dense
range if and only if `RingHom.ker φ ≤ sInf (radicalSpectrumSet S)`. -/
theorem denseRange_comap_radicalSpectrum_iff (φ : S →+* S') :
    DenseRange (comap φ (isContractingHom_radicalSpectrumSet φ)) ↔
      RingHom.ker φ ≤ sInf (radicalSpectrumSet S) := by
  rw [denseRange_iff_closure_range, closure_range_comap_radicalSpectrum, Set.eq_univ_iff_forall]
  refine ⟨fun h ↦ le_sInf fun I hI ↦ mem_upCone_iff.mp (h ⟨I, hI⟩),
    fun h I ↦ mem_upCone_iff.mpr (h.trans (sInf_le I.mem_spectrum))⟩

/-- For the spectrum of proper radical ideals of commutative semirings, `comap φ` has dense
range if and only if `RingHom.ker φ` is contained in the nilradical `(⊥ : Ideal S).radical`. -/
theorem denseRange_comap_radicalSpectrum_iff_le_nilradical (φ : S →+* S') :
    DenseRange (comap φ (isContractingHom_radicalSpectrumSet φ)) ↔
      RingHom.ker φ ≤ (⊥ : Ideal S).radical :=
  (denseRange_comap_radicalSpectrum_iff φ).trans (by rw [sInf_radicalSpectrumSet_eq_nilradical])

/-- For the spectrum of all proper ideals of commutative semirings, the closure of
`comap φ _ '' upCone (properSpectrumSet S') a'` equals
`upCone (properSpectrumSet S) (a'.comap φ)`. -/
theorem closure_image_comap_upCone_properSpectrum (φ : S →+* S') (a' : Ideal S') :
    closure (comap φ (isContractingHom_properSpectrumSet φ) '' upCone (properSpectrumSet S') a') =
      upCone (properSpectrumSet S) (a'.comap φ) := by
  refine Set.Subset.antisymm ((isClosed_upCone (a'.comap φ)).closure_subset_iff.mpr ?_) ?_
  · rintro _ ⟨x', hx', rfl⟩
    exact mem_upCone_iff.mpr (Ideal.comap_mono (mem_upCone_iff.mp hx'))
  · by_cases ha' : a' = ⊤
    · subst ha'
      rw [Ideal.comap_top, upCone_top top_notMem_properSpectrumSet]
      exact Set.empty_subset _
    · have ha'_mem : a' ∈ properSpectrumSet S' := ha'
      let x₀ : IsekiSpace S (properSpectrumSet S) :=
        comap φ (isContractingHom_properSpectrumSet φ) ⟨a', ha'_mem⟩
      have hx₀_mem : x₀ ∈
          comap φ (isContractingHom_properSpectrumSet φ) '' upCone (properSpectrumSet S') a' :=
        ⟨⟨a', ha'_mem⟩, mem_upCone_iff.mpr le_rfl, rfl⟩
      have hcl : closure ({x₀} : Set (IsekiSpace S (properSpectrumSet S))) =
          upCone (properSpectrumSet S) (a'.comap φ) :=
        closure_singleton_eq_upCone x₀
      rw [← hcl]
      exact closure_mono (Set.singleton_subset_iff.mpr hx₀_mem)

/-- For the spectrum of all proper ideals of commutative semirings, the closure of the range of
`comap φ` equals `upCone (properSpectrumSet S) (RingHom.ker φ)`. -/
theorem closure_range_comap_properSpectrum (φ : S →+* S') :
    closure (Set.range (comap φ (isContractingHom_properSpectrumSet φ))) =
      upCone (properSpectrumSet S) (RingHom.ker φ) := by
  rw [← Set.image_univ, ← upCone_bot (σ := properSpectrumSet S'),
    closure_image_comap_upCone_properSpectrum, RingHom.ker_eq_comap_bot]

/-- For the spectrum of all proper ideals of commutative semirings, `comap φ` has dense range if
and only if `RingHom.ker φ ≤ sInf (properSpectrumSet S)`. -/
theorem denseRange_comap_properSpectrum_iff (φ : S →+* S') :
    DenseRange (comap φ (isContractingHom_properSpectrumSet φ)) ↔
      RingHom.ker φ ≤ sInf (properSpectrumSet S) := by
  rw [denseRange_iff_closure_range, closure_range_comap_properSpectrum, Set.eq_univ_iff_forall]
  refine ⟨fun h ↦ le_sInf fun I hI ↦ mem_upCone_iff.mp (h ⟨I, hI⟩),
    fun h I ↦ mem_upCone_iff.mpr (h.trans (sInf_le I.mem_spectrum))⟩

/-- For the spectrum of proper ideals over a nontrivial semiring `S`, `comap φ` has dense range if
and only if `RingHom.ker φ = ⊥`. -/
theorem denseRange_comap_properSpectrum_iff_ker_eq_bot [Nontrivial S] (φ : S →+* S') :
    DenseRange (comap φ (isContractingHom_properSpectrumSet φ)) ↔ RingHom.ker φ = ⊥ :=
  (denseRange_comap_properSpectrum_iff φ).trans (by rw [sInf_properSpectrumSet, le_bot_iff])

end DensityOfRange

end Papers.arxiv_2212_14769
