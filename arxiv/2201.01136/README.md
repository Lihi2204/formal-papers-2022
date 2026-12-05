# Fibrational Linguistics (`arXiv:2201.01136`)

Formalization in Lean 4 of Fabrizio Genovese, Fosco Loregian, and Caterina Puca, *Fibrational linguistics: First concepts* (`arXiv:2201.01136`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Doctrine-internal comma category $U / \mathcal{L}$ versus slice category $\mathbf{DFib} / U\mathcal{L}$ (`sections/foundations.tex`, Definition 5, lines 25–36, `arXiv:2201.01136`)**:
   - **Source statement**: Lines 25–30 define $\mathbf{Fab}(\mathcal{L})$ as the full subcategory of the comma category $(U \downarrow \lceil \mathcal{L} \rceil)$ (`CostructuredArrow LD.forget (LD.forget.obj L)`) spanned by discrete fibrations $p : \mathcal{E} \to \mathcal{L}$, which requires the total category $\mathcal{E}$ and comparison functors $H : \mathcal{E} \to \mathcal{F}$ to lie in the linguistic doctrine $\mathbf{LD}$. Lines 30–36 ("In simple words...") instead describe $\mathbf{Fab}(\mathcal{L})$ as $\mathbf{DFib} / U\mathcal{L}$ (`DiscreteFibrationOver (LD.forget.obj L)`), allowing arbitrary categories $\mathcal{E}$ and functors $H$ in $\mathbf{Cat}$ over $U\mathcal{L}$.
   - **Discrepancy & formalization**: Both constructions coincide when $\mathbf{LD} = \mathbf{Cat}$ (`doctrineSpeakersOverAllCatEquiv`), but differ for proper doctrines. In `Papers/arxiv_2201_01136/FormalFoundations.lean`, `exists_doctrineSpeakersOver_not_essSurj` shows that for $\mathbf{LD} = \mathbf{MCG}$ (maximally connected groupoids) and $\mathcal{L} = \mathcal{G}(\{*\})$, the trivial discrete fibration $\mathrm{Disc}(\{0, 1\}) \times \mathcal{G}(\{*\}) \to \mathcal{G}(\{*\})$ belongs to `SpeakersOver (U L)` ($\mathbf{DFib}/U\mathcal{L}$) but is not isomorphic to any object in the image of `DoctrineSpeakersOver LD L`, since its total category has two non-isomorphic objects and therefore does not belong to $\mathbf{MCG}$. Both `SpeakersOver` and `DoctrineSpeakersOver` (together with the faithful comparison functor `DoctrineSpeakersOver.toSpeakersOver`) are formalized.

2. **Morphisms in the category of extended languages $\mathbf{ELang}$ (`sections/foundations.tex`, Definition 6 ("The category of extended languages") and Remark 5, lines 47–61, `arXiv:2201.01136`)**:
   - **Source statement**: Line 49 states that in the Grothendieck construction $\Lambda : \mathbf{ELang} \to \mathbf{LD}$ of the pullback functor $\mathcal{L} \mapsto \mathbf{Fab}(\mathcal{L})$, a typical morphism $(\mathcal{L}, p) \to (\mathcal{L}', q)$ "consists of a functor $\mathcal{L} \to \mathcal{L}'$ such that $H \cdot p = q$" (omitting the functor $H$ between total categories and inverting composition order), and line 53 remarks that morphisms exist only when domains coincide.
   - **Formalization**: In the Grothendieck construction of the contravariant pullback pseudofunctor $\mathcal{L} \mapsto \mathbf{DFib}/U\mathcal{L}$ (`ExtendedLanguages LD` in `Papers/arxiv_2201_01136/FormalFoundations.lean`), a morphism $(\mathcal{L}, p : \mathcal{E} \to U\mathcal{L}) \to (\mathcal{L}', q : \mathcal{F} \to U\mathcal{L}')$ consists of a doctrine morphism $F : \mathcal{L} \to \mathcal{L}'$ together with a vertical morphism $H : p \to (UF)^*(q)$ into the categorical pullback `PullbackCat q (UF)`. By the universal property of `PullbackCat` (`SpeakersOver.pullbackHomEquiv`), these morphisms correspond bijectively to functors $\widetilde{H} : \mathcal{E} \to \mathcal{F}$ satisfying $q \circ \widetilde{H} = UF \circ p$, yielding a canonical equivalence of categories `extendedLanguagesEquivSpkArrow : ExtendedLanguages LD ≌ SpkArrow LD` strictly over $\mathbf{LD}$.

## Source & Attribution

- **Title**: *Fibrational linguistics: First concepts*
- **Author(s)**: Fabrizio Genovese, Fosco Loregian, Caterina Puca
- **Copyright**: Copyright © 2022 Fabrizio Genovese, Fosco Loregian, Caterina Puca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.01136 (`arXiv:2201.01136`); arXiv math.CT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, propositions, theorems, concrete linguistic models, and categorical paraphernalia in the compiled LaTeX source (`fiblang0.tex` and its `\input` sections `introduction.tex`, `whatLanguage.tex`, `fibrations.tex`, `gifts.tex`, `foundations.tex`, and `parapher.tex`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations in `Papers/arxiv_2201_01136/` are isolated inside `namespace Papers.arxiv_2201_01136`.

## Module Overview

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2–3 (`whatLanguage.tex`, `fibrations.tex`) & Appendix A (`parapher.tex`) | [`Papers/arxiv_2201_01136/Basic.lean`](Papers/arxiv_2201_01136/Basic.lean) | `Speaker`, `IsFibrationalSpeaker`, `Speaker.meaningFibre`, `Speaker.reindex`, `Speaker.reindex_id`, `Speaker.reindex_comp`, `Speaker.compositionalize`, `Speaker.compositionalizeProj`, `speaker_comprehensive_factorization`, `fibration_chevalley_criterion`, `FibrationOver`, `grothendieck_embedding_fully_faithful`, `comprehensive_opfibration_factorization`, `comprehensive_fibration_factorization`, `comma_projections_fibered_and_opfibered` |
| Section 4 (`gifts.tex`) & Linguistic Doctrines / Examples | [`Papers/arxiv_2201_01136/DoctrinesAndExamples.lean`](Papers/arxiv_2201_01136/DoctrinesAndExamples.lean) | `speakerPresheafEquivalence`, `speaker_presheaf_strict_iso`, `grothendieck_speaker_embedding`, `LinguisticDoctrine` (`allCat`, `thinCategories`, `finiteProductCategories`, `mcg`), `mcg_functor_determined_by_objects`, `mcg_fibers_equicardinal`, `mcg_fibration_trivialization`, `mcg_finite_cardinal_witnesses`, `figFibresPresheaf`, `figFibresProj`, `figFibres_cardinals`, `figFibres_reindex_laws`, `exists_coalgebraic_meaning_decomposition` |
| Section 5 (`foundations.tex`) | [`Papers/arxiv_2201_01136/FormalFoundations.lean`](Papers/arxiv_2201_01136/FormalFoundations.lean) | `SpeakersOver`, `SpeakersOver.fiberMap`, `speakersOver_hom_reindex_naturality`, `DoctrineSpeakersOver`, `DoctrineSpeakersOver.toSpeakersOver`, `doctrineSpeakersOverAllCatEquiv`, `exists_doctrineSpeakersOver_not_essSurj`, `SpeakersOver.pullbackFunctor`, `SpeakersOver.pullbackHomEquiv`, `ExtendedLanguages`, `ExtendedLanguages.proj`, `ExtendedLanguages.instIsFiberedProj`, `ExtendedLanguages.fiberEquiv`, `SpkArrow`, `extendedLanguagesEquivSpkArrow` |
| Root umbrella | [`Papers/arxiv_2201_01136.lean`](Papers/arxiv_2201_01136/) | Re-exports `Basic`, `DoctrinesAndExamples`, and `FormalFoundations` |
