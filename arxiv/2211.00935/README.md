# Affine Noetherian Algebras, Filtrations and Presentations (`arXiv:2211.00935`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes`. None.

## Source & Attribution

- **Title**: *Affine Noetherian algebras, filtrations and presentations*
- **Author(s)**: Be’eri Greenfeld
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2211.00935 (`arXiv:2211.00935v1`); DOI: https://doi.org/10.1090/proc/16230; Proceedings of the American Mathematical Society (Rank #83)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This repository entry formalizes every compiled definition, construction, lemma, proposition, theorem, and corollary of `arXiv:2211.00935` (`main.tex`, including the invoked external results Stafford 1985 Lemma 1.4, McConnell–Robson Proposition 6.7, and Resco–Small 1993) inside `namespace Papers.arxiv_2211_00935`. All proofs are checked strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

## Module Map

1. **`Papers/arxiv_2211_00935/GradedPresentations.lean`**
   - `finiteType_of_graded_isNoetherianRing` (Lemma 2.3): non-negatively graded left Noetherian algebras with finite-dimensional homogeneous components are affine.
   - `isAssocFinitelyPresented_of_connected_graded` (Theorem 2.1): Lewin's theorem for non-standard connected gradings.
   - `isNoetherianRing_of_finiteDimensional_quotient` (Stafford 1985, Lemma 1.4): finite-codimension Noetherian descent for subalgebras.
   - `isAssocFinitelyPresented_of_module_finite_subalgebra` and `connectedCore`: lifting finite presentation along module-finite extensions and restricting to the connected core $F + \bigoplus_{n \ge 1} \mathcal{S}_n$.
   - `isAssocFinitelyPresented_of_graded_isNoetherianRing` (Theorem 2.2): extended Lewin theorem without the connectedness assumption.

2. **`Papers/arxiv_2211_00935/FilteredPresentations.lean`**
   - `AdmitsNoetherianFiltration`: exhaustive ascending `F`-algebra filtrations with finite-dimensional filtered steps and left Noetherian associated graded algebra, plus isomorphism invariance.
   - `associatedGradedGradedAlgebra` and `finiteDimensional_associatedGraded_grade`: internal $\mathbb{N}$-grading and finite-dimensionality of the homogeneous pieces of `Algebra.Filtration.AssociatedGraded ℱ`.
   - `initialIdeal` and `initialIdeal_injective_of_le` (McConnell–Robson Proposition 6.7): weighted initial two-sided ideals and injectivity on comparable two-sided ideals.
   - `isAssocFinitelyPresented_of_associatedGraded` (Lemma 2.4): associative finite presentation lifts from $\mathrm{gr}_{\mathcal{F}}(R)$ to $R$.
   - `isAssocFinitelyPresented_of_isNoetherianRing_associatedGraded` and `AdmitsNoetherianFiltration.isAssocFinitelyPresented` (Theorem 1.1): algebras admitting a finite-dimensional Noetherian filtration are associatively finitely presented.

3. **`Papers/arxiv_2211_00935/RescoSmallDefs.lean`**
   - Construction of $K = \mathbb{F}_p(t_0, t_1, \dots)$ (`FracField p`), its countable subfield $F = K^p$ (`baseField p`), the $F$-linear derivations $\delta_\lambda(t_k) = t_{k+1} + \lambda_k t_0$ (`fracDeriv`, `sigmaDeriv`), and the differential polynomial rings $R_\lambda = K[x; \delta_\lambda]$ (`DiffAlgebra`, `RescoSmallAlgebra` at $\lambda = 0$) as `TauCeti.OreExtension`s.
   - Left and right Noetherianity (`isNoetherianRing_diffAlgebra`, `isNoetherianRing_mulOpposite_diffAlgebra`), explicit $2$-generator affine presentation $R_\lambda = F\langle t_0, x \rangle$ (`canonicalSurj_surjective`, `finiteType_diffAlgebra`), non-commutativity (`exists_mul_ne_mul_diffAlgebra`), and isomorphism rigidity (`eventually_eq_of_algEquiv`).

4. **`Papers/arxiv_2211_00935/RescoSmallNonFP.lean`**
   - Truncated Ore extensions over $F[T_0, T_1, \dots] / (T_0^p - t_0^p, \dots, T_M^p - t_M^p)$ and $p$-adic exponent uniqueness showing `TwoSidedIdeal.ker (canonicalSurj p lam)` is never finitely generated (`ker_canonicalSurj_ne_span`).
   - `not_isAssocFinitelyPresented_diffAlgebra` and `not_isAssocFinitelyPresented_rescoSmallAlgebra`: Resco–Small non-finite-presentation theorem for all $R_\lambda$ and $R_0$.

5. **`Papers/arxiv_2211_00935/ContinuumAlgebras.lean`**
   - `not_admitsNoetherianFiltration_diffAlgebra` and `not_admitsNoetherianFiltration_rescoSmallAlgebra` (Corollary 1.2): $R_\lambda$ and $R_0$ admit no finite-dimensional Noetherian filtration.
   - `tailEquiv` and `card_quotient_tailEquiv`: tail equivalence on $\mathbb{F}_p^{\mathbb{N}}$ has continuum cardinality `𝔠`.
   - `exists_countable_field_continuum_affine_noetherian` (Theorem 1.3): existence of a countable field with a continuum of pairwise non-isomorphic affine left-and-right Noetherian algebras.
   - `exists_countable_field_continuum_without_and_countable_with_noetherianFiltration` (Corollary 1.4): dichotomy over that countable field between a continuum without Noetherian filtrations and a countable set of representatives (and countable family bound) for those with a Noetherian filtration.
   - `rescoSmall_charTwo_witness`: concrete characteristic-`2` check verifying all defining properties jointly on `RescoSmallAlgebra 2`.

6. **`Papers/arxiv_2211_00935.lean`**
   - Root umbrella re-exporting all five modules of the formalization.
