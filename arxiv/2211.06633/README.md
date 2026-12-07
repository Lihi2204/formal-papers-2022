# On the Utility of Robinson--Amitsur Ultrafilters. III

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Pasha Zusmanovich
- **Title**: *On the utility of Robinson--Amitsur ultrafilters. III*
- **Source version**: `arXiv:2211.06633v1` (version dated November 12, 2022; compiled TeX lines 36–472 of `main.tex`, strictly prior to `\end{document}`)
- **Scope**: Every definition, lemma, proposition, and theorem in the compiled source is formalized over arbitrary first-order languages `L` (and algebraic languages `[L.IsAlgebraic]` where equational varieties/free algebras are treated) strictly inside `namespace Papers.arxiv_2211_06633`; bibliographic commentary on category duality and the unification theorem in  (`main.tex:413–428`) is historical context referencing external works `[PP]` and `[DMR]`.

## Source & Attribution

- **Title**: *On the utility of Robinson-Amitsur ultrafilters. III*
- **Author(s)**: Pasha Zusmanovich
- **Copyright**: Copyright © 2022 Pasha Zusmanovich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06633 (`arXiv:2211.06633v1`); DOI: https://doi.org/10.1007/s10998-021-00445-3; arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Signature generality in intermediate proof steps (arbitrary vs. algebraic signatures)** —
   Section 1 (, `main.tex:99–100`), Proof of Lemma
   in Section 2 (, `main.tex:170–172`), and Proof of Theorem in Section 3
   (, `main.tex:392–396`) of `arXiv:2211.06633v1`.
   - **Observation**: Line 99 fixes an arbitrary signature ("All algebraic systems are of the same
     fixed (but arbitrary) signature"), which permits relation symbols as well as operations. The
     statements of the Lemma, Propositions 1–2, and the Main Theorem all hold in full generality
     over arbitrary first-order languages `L`. However, the intermediate proof steps at lines
     170–172 state that $\mathbb{J} \in \mathscr{U}(f)$ is equivalent to
     $\mathrm{Ker}(f \circ p_{\mathbb{I},\mathbb{J}}) = \Delta(A)$ (injectivity), and lines
     392–396 likewise deduce an embedding into $\prod_{\mathscr{U}(f)} B_i$ from
     $\theta \cap (A \times A) = \Delta(A)$ without checking reflection of relation symbols. While
     injectivity characterizes embeddings for algebraic signatures (`[L.IsAlgebraic]`), an injective
     homomorphism in a signature with relation symbols need not reflect relations.
   - **Formal counterexamples (standard Lean axioms)**:
     `Papers.arxiv_2211_06633.not_mem_factoringSets_of_ker_eq_bot_relational` and
     `Papers.arxiv_2211_06633.not_ultraproduct_embedding_of_ker_eq_bot_relational`
     ([`Witnesses.lean`](Papers/arxiv_2211_06633/Witnesses.lean)) construct the minimal binary-relational language
     `Papers.arxiv_2211_06633.relTwoLanguage`, a nontrivial two-element structure on `Bool` with
     empty binary relation `False`, a `Fin 2`-indexed family `Papers.arxiv_2211_06633.relTwoFamily`
     (full binary relation `True` on `Papers.arxiv_2211_06633.RelTwoTrue` at coordinate `0`,
     empty relation `False` on `Bool` at coordinate `1`), and an embedding
     `Papers.arxiv_2211_06633.relTwoEmbedding`. Restricting to `{0}` yields trivial kernel
     congruence `⊥` yet `{0} ∉ factoringSets relTwoEmbedding`; similarly, for `U := pure 0`, the
     induced map into `(U : Filter (Fin 2)).Product relTwoFamily` has kernel congruence `⊥` (and
     pullback congruence `θ ∩ (A × A) = Δ(A)`), yet `Bool` admits no `relTwoLanguage`-embedding
     into that ultraproduct.
   - **Repaired proof steps (all downstream results proved over arbitrary `L`)**:
     `Papers.arxiv_2211_06633.mem_factoringSets_iff_injective_and_reflects`
     ([`ProductProjections.lean`](Papers/arxiv_2211_06633/ProductProjections.lean)) tracks both injectivity and relation
     reflection over arbitrary `L` (recovering the kernel criterion
     `Papers.arxiv_2211_06633.mem_factoringSets_iff_ker_eq_bot` under `[L.IsAlgebraic]`), and
     `Papers.arxiv_2211_06633.reducedProductFactorization` /
     `Papers.arxiv_2211_06633.ultraproductFactorization`
     ([`UltraproductEmbedding.lean`](Papers/arxiv_2211_06633/UltraproductEmbedding.lean)) verify relation reflection
     explicitly on reduced products and ultraproducts over arbitrary `L`.

## Summary of Main Formalized Results

1. **Notation, projections, and factoring sets**:
   Subproduct restriction homomorphisms $p_{\mathbb{I},\mathbb{J}}$ (`Papers.arxiv_2211_06633.projSub`, `Papers.arxiv_2211_06633.projSubLe`), product isomorphisms $d_{\mathbb{I},\mathbb{J}}$ (`Papers.arxiv_2211_06633.prodPiSum`, `Papers.arxiv_2211_06633.prodPiCompl`, `Papers.arxiv_2211_06633.piPartition`, `Papers.arxiv_2211_06633.piSingleton`, `Papers.arxiv_2211_06633.piUniv`), factoring sets $\mathscr{U}(f)$ (`Papers.arxiv_2211_06633.factoringSets`), their exact injectivity-plus-reflection characterization over arbitrary first-order languages (`Papers.arxiv_2211_06633.mem_factoringSets_iff_injective_and_reflects`, specialized to `Ker = ⊥` under `[L.IsAlgebraic]` in `Papers.arxiv_2211_06633.mem_factoringSets_iff_ker_eq_bot`), and upward closure (`Papers.arxiv_2211_06633.isUpperSet_factoringSets`, Lemma in ).
2. **$\kappa$-subdirect irreducibility, indecomposable embeddings, and Propositions 1–2**:
   Formalization of `Papers.arxiv_2211_06633.IsKappaSubdirectlyIrreducible` and `Papers.arxiv_2211_06633.IsFinitelySubdirectlyIrreducible` ($\kappa = \omega$), universe lifting (`Papers.arxiv_2211_06633.exists_singleton_mem_factoringSets`, `Papers.arxiv_2211_06633.isKappaSubdirectlyIrreducible_lift`), comparison with `FirstOrder.Language.IsFinitelySubdirectlyIrreducible` (`Papers.arxiv_2211_06633.isFinitelySubdirectlyIrreducible_iff_paperLib`), the split dichotomy (`Papers.arxiv_2211_06633.mem_or_compl_mem_factoringSets`), `Papers.arxiv_2211_06633.IsDecomposable` and `Papers.arxiv_2211_06633.IsIndecomposable`, the doubling map (`Papers.arxiv_2211_06633.doubleSumEmbedding`, `Papers.arxiv_2211_06633.isDecomposable_doubleSumEmbedding`), diagonal factorization (`Papers.arxiv_2211_06633.exists_comp_diag_of_isDecomposable`, Proposition 1), and thinning to an indecomposable subproduct embedding via Zorn's lemma (`Papers.arxiv_2211_06633.exists_subset_isIndecomposable_projSub`, Proposition 2).
3. **Ultraproduct embedding theorem**:
   Factorization of product embeddings into reduced products and ultraproducts over arbitrary languages `L` (`Papers.arxiv_2211_06633.reducedProductFactorization`, `Papers.arxiv_2211_06633.ultraproductFactorization`), binary intersection closure of $\mathscr{U}(f)$ (`Papers.arxiv_2211_06633.inter_mem_factoringSets`), compatibility `\eqref{eq-eq}` (`Papers.arxiv_2211_06633.factoringSets_inter_hom_eq`), the $\kappa$-complete ultrafilter embedding theorem (`Papers.arxiv_2211_06633.exists_kappaCompleteUltrafilter_embedding` and cross-universe `Papers.arxiv_2211_06633.exists_kappaCompleteUltrafilter_embedding_lift`), the converse `(ii) => (i)` (`Papers.arxiv_2211_06633.isKappaSubdirectlyIrreducible_of_forall_ultraproduct`), and the classical $\kappa = \omega$ embedding theorem and equivalence (`Papers.arxiv_2211_06633.exists_ultrafilter_embedding_of_isFinitelySubdirectlyIrreducible`, `Papers.arxiv_2211_06633.isFinitelySubdirectlyIrreducible_iff_forall_ultraproduct`).
4. **Universal algebraic geometry remark**:
   Equivalence between satisfying no nontrivial finitary identity within a class `K` (`finEquationalTheory {A} = finEquationalTheory K`) and embeddability of every free algebra `FreeAlgebra K α` (and finitely generated `FreeAlgebra K (Fin n)`) into an ultrapower of `A` when free algebras in `K` are finitely subdirectly irreducible (`Papers.arxiv_2211_06633.finEquationalTheory_eq_iff_freeAlgebra_embed_ultrapower`, `Papers.arxiv_2211_06633.finEquationalTheory_eq_iff_freeAlgebra_fin_embed_ultrapower`, `Papers.arxiv_2211_06633.embed_power_of_no_nontrivial_identity`, `Papers.arxiv_2211_06633.finEquationalTheory_eq_of_freeAlgebra_embed_ultrapower`).
5. **Witnesses and counterexamples (`Witnesses.lean`, `UAGWitnesses.lean`)**:
   Binary-relational counterexamples (`Papers.arxiv_2211_06633.not_mem_factoringSets_of_ker_eq_bot_relational`, `Papers.arxiv_2211_06633.not_ultraproduct_embedding_of_ker_eq_bot_relational`), concrete non-simple ring realizations (`ZMod 4`, `ZMod 6`) and integral-domain descending-chain sharpness witnesses (`ℤ`) for Propositions 1–2 and Theorem , and commutative-ring UAG witnesses on `ULift ℤ` and `ZMod 2`.

## Section-to-Module Mapping

| Source section (`main.tex`) | Lean module | Main declarations (`Papers.arxiv_2211_06633.*`) |
| :--- | :--- | :--- |
| Ultrafilter & $\kappa$-completeness tools | [`KappaCompleteFilter.lean`](Papers/arxiv_2211_06633/KappaCompleteFilter.lean) | `ofFactoringSets`, `ofComplNotMem`, `exists_mem_of_partition_of_cardinalInterFilter`, `exists_singleton_mem_of_cardinalInterFilter`, `cardinalInterFilter_iff_exists_mem_of_partition` |
|  (`96–133`),  (`140–212`) | [`Defs.lean`](Papers/arxiv_2211_06633/Defs.lean) | `projSub`, `projSubLe`, `prodPiSum`, `prodPiCompl`, `piPartition`, `factoringSets`, `IsDecomposable`, `IsIndecomposable`, `doubleSumEmbedding`, `IsKappaSubdirectlyIrreducible`, `IsFinitelySubdirectlyIrreducible` |
|  (`96–133`),  Lemma (`137–180`) | [`ProductProjections.lean`](Papers/arxiv_2211_06633/ProductProjections.lean) | `projSubLe_comp_projSub`, `piSingleton`, `piUniv`, `proj_comp_piPartition`, `mem_factoringSets_iff_injective_and_reflects`, `mem_factoringSets_iff_ker_eq_bot`, `isUpperSet_factoringSets` |
|  (`182–279`), Props 1 & 2 | [`Indecomposable.lean`](Papers/arxiv_2211_06633/Indecomposable.lean) | `exists_singleton_mem_factoringSets`, `isKappaSubdirectlyIrreducible_lift`, `isFinitelySubdirectlyIrreducible_iff_paperLib`, `mem_or_compl_mem_factoringSets`, `exists_comp_diag_of_isDecomposable`, `exists_subset_isIndecomposable_projSub` |
|  (`285–397`),  (`402–412`) | [`UltraproductEmbedding.lean`](Papers/arxiv_2211_06633/UltraproductEmbedding.lean) | `ultraproductFactorization`, `factoringUltrafilter`, `exists_kappaCompleteUltrafilter_embedding`, `exists_kappaCompleteUltrafilter_embedding_lift`, `isKappaSubdirectlyIrreducible_of_forall_ultraproduct`, `exists_ultrafilter_embedding_of_isFinitelySubdirectlyIrreducible`, `isFinitelySubdirectlyIrreducible_iff_forall_ultraproduct`, `finEquationalTheory_eq_iff_freeAlgebra_embed_ultrapower`, `finEquationalTheory_eq_iff_freeAlgebra_fin_embed_ultrapower` |
| Relational counterexamples & ring/domain witnesses | [`Witnesses.lean`](Papers/arxiv_2211_06633/Witnesses.lean) | `not_mem_factoringSets_of_ker_eq_bot_relational`, `not_ultraproduct_embedding_of_ker_eq_bot_relational`, `exists_kappaCompleteUltrafilter_embedding_zmod4Nat`, `exists_comp_diag_zmod4Double`, `not_filter_factoringSets_zmod4Double`, `exists_subset_isIndecomposable_projSub_zmod4Double`, `not_zmod6_isFinitelySubdirectlyIrreducible`, `zmod6Bool_no_ultraproduct_embedding`, `isFinitelySubdirectlyIrreducible_of_isDomain`, `intPow2Embedding`, `not_exists_subset_isIndecomposable_intPow2` |
| UAG Remark commutative-ring witnesses | [`UAGWitnesses.lean`](Papers/arxiv_2211_06633/UAGWitnesses.lean) | `freeAlgebraCommRing`, `mvPolynomial_mem_commRingClass`, `freeAlgebraCommRingEquivMvPolynomial`, `freeAlgebra_commRingClass_isFinitelySubdirectlyIrreducible`, `uliftInt_finEquationalTheory_eq_commRingClass`, `exists_ultrapower_embedding_freeAlgebra_commRingClass_uliftInt`, `zmod2Bundled`, `not_exists_ultrapower_embedding_freeAlgebra_commRingClass_zmod2` |
| Umbrella export | [`../arxiv-2211.06633.lean`](Papers/arxiv_2211_06633/) | Publicly exports all seven submodules |
