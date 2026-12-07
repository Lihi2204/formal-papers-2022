# Frames by Orbits of Two Operators That Commute (`arXiv:2206.11660`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. Aguilera, C. Cabrelli, D. Carbajal, and V. Paternostro, *"Frames by orbits of two operators that commute"* (`arXiv:2206.11660`, Applied and Computational Harmonic Analysis, 2023-09-01, DOI `10.1016/j.acha.2023.04.006`).

## Scope

- Formalizes all compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and remarks of `main.tex` (Sections 2, 3, and 4) inside `namespace Papers.arxiv_2206_11660`, together with non-degenerate joint satisfiability witnesses on the canonical Hardy and 2-torus model spaces.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Frames by orbits of two operators that commute*
- **Author(s)**: A. Aguilera, C. Cabrelli, D. Carbajal, V. Paternostro
- **Copyright**: Copyright © 2023 A. Aguilera, C. Cabrelli, D. Carbajal, V. Paternostro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.11660 (`arXiv:2206.11660v2`); DOI: https://doi.org/10.1016/j.acha.2023.04.006; Applied and Computational Harmonic Analysis
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2206_11660.lean`: Root export module re-exporting all 14 modules below.
- `Papers/arxiv_2206_11660/Defs.lean`: Integer powers `zpowCLM`, subspace restrictions/compressions, `seqBasis`, `unilateralOrbit`, `bilateralOrbit`, `AreSimilar`, `AreUnitarilyEquivalent`, and Bessel/frame/Parseval/Riesz predicates.
- `Papers/arxiv_2206_11660/Similarity.lean`: Similarity preservation of frames (Lemma 3.1) and unitary equivalence of similar Parseval-tuples (Lemma 3.2).
- `Papers/arxiv_2206_11660/UnilateralIterations.lean`: Unilateral basic subspaces and basic tuples on $L^2(\mathbb{T}, H^2_{\ell^2(I)})$ (Definitions 3.3 and 3.4), Parseval property (Proposition 3.6), and similarity rigidity (Theorem 3.7).
- `Papers/arxiv_2206_11660/UnilateralCharacterization.lean`: Unilateral synthesis operator `unilateralSynthesisCLM` (Remark 3.8), intertwining, and characterizations of unilateral frame-tuples (Theorem 3.9), Parseval-tuples (Corollary 3.11), and Riesz-tuples (Proposition 3.12).
- `Papers/arxiv_2206_11660/UnilateralScalarModel.lean`: Multiplicity-one model on $L^2(\mathbb{T}, H^2)$, pointwise shift `scalarPointwiseShift`, and canonical isometric identification `scalarHardSeqEquiv`.
- `Papers/arxiv_2206_11660/UnilateralScalarCharacterization.lean`: Single-generator unilateral frame-tuple characterization (Corollary 3.10) and scalar basic-tuple rigidity.
- `Papers/arxiv_2206_11660/BilateralIterations.lean`: Bilateral basic subspaces and basic tuples on $L^2(\mathbb{T}^2, \ell^2(I))$ (Definition 3.5), Parseval property (Proposition 3.6), and similarity rigidity (Theorem 3.7).
- `Papers/arxiv_2206_11660/BilateralCharacterization.lean`: Bilateral synthesis operator `bilateralSynthesisCLM` and characterizations of bilateral frame-tuples (Theorem 3.13), Parseval-tuples (Corollary 3.15), and Riesz-tuples (Proposition 3.16).
- `Papers/arxiv_2206_11660/BilateralScalarModel.lean`: Multiplicity-one bilateral model on $L^2(\mathbb{T}^2)$, canonical identification `scalarTorusEquiv`, and single-generator bilateral frame-tuple characterization (Corollary 3.14).
- `Papers/arxiv_2206_11660/ReducingHardyModel.lean`: Helson range-function theorem (Theorem 4.3), Bownik–Iverson fiberwise operator symbol lemmas (Lemma 4.6), Hardy-multiplier characterization of $U$-reducing $\widehat{S}^*$-invariant subspaces of $L^2(\mathbb{T}, H^2)$ (Theorem 4.4), and model-space fiber remark (Remark 4.5).
- `Papers/arxiv_2206_11660/ScalarBasicRigidity.lean`: Rigidity of intertwined scalar unilateral basic tuples (Theorem 4.2) and single-generator unilateral frame-set characterization (Theorem 4.1).
- `Papers/arxiv_2206_11660/SingleGeneratorOrbits.lean`: Gathage–Mandrekar reducing subspace characterization (Proposition 4.8), scalar bilateral rigidity, and single-generator bilateral frame-set characterization (Theorem 4.7).
- `Papers/arxiv_2206_11660/MultiGeneratorClasses.lean`: Generator tuple sets $\mathcal{V}_I$, similarity quotients, uniqueness for $|I| = 1$, and Remark 4.9 showing infinitely many similarity classes for $|I| \ge 2$.
- `Papers/arxiv_2206_11660/ModelWitnesses.lean`: Non-degenerate intended-domain joint satisfiability witnesses on $L^2(\mathbb{T}, H^2)$, $L^2(\mathbb{T}, H^2_{\ell^2(\mathrm{Fin}\,2)})$, $L^2(\mathbb{T}^2)$, and $L^2(\mathbb{T}^2, \ell^2(\mathrm{Fin}\,2))$.

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2206_11660.*`) |
| :--- | :--- |
| Definition 2.1 & Definition 2.2 | `VectorHardy.bilateralShift`, `VectorHardy.hardyShift` |
| Section 3 (Orbit systems & similarity) | `unilateralOrbit`, `bilateralOrbit`, `AreSimilar`, `AreUnitarilyEquivalent`, `IsUnilateralFrame`, `IsBilateralFrame` |
| Lemma 3.1 | `AreSimilar.isUnilateralFrame_iff`, `AreSimilar.isBilateralFrame_iff` |
| Lemma 3.2 | `AreSimilar.areUnitarilyEquivalent_of_isUnilateralParseval`, `AreSimilar.areUnitarilyEquivalent_of_isBilateralParseval` |
| Definition 3.3 & Definition 3.4 | `VectorHardy.pointwiseShift`, `IsUnilateralBasicSubspace`, `unilateralBasicShift`, `unilateralBasicCompression`, `unilateralBasicGen` |
| Definition 3.5 | `IsBilateralBasicSubspace`, `bilateralBasicShift₀`, `bilateralBasicShift₁`, `bilateralBasicGen` |
| Proposition 3.6 | `IsUnilateralBasicSubspace.isUnilateralParseval`, `IsBilateralBasicSubspace.isBilateralParseval` |
| Theorem 3.7 | `IsUnilateralBasicSubspace.eq_of_areSimilar`, `eq_of_isBilateralBasicSubspace_areSimilar` |
| Remark 3.8 & Theorem 3.9 | `unilateralSynthesisCLM`, `isUnilateralFrame_iff_exists_unilateralBasic`, `isUnilateralFrame_iff_existsUnique_unilateralBasic` |
| Corollary 3.10 | `isUnilateralFrame_single_iff_exists_scalarBasic`, `isUnilateralFrame_single_iff_existsUnique_scalarBasic` |
| Corollary 3.11 & Proposition 3.12 | `isUnilateralParseval_iff_exists_unilateralBasic`, `isUnilateralRiesz_iff_areSimilar_ambient` |
| Theorem 3.13 | `bilateralSynthesisCLM`, `isBilateralFrame_iff_exists_isBilateralBasicSubspace`, `isBilateralFrame_iff_existsUnique_isBilateralBasicSubspace` |
| Corollary 3.14 | `isBilateralFrame_single_iff_exists_isBilateralBasicSubspaceScalar`, `isBilateralFrame_single_iff_existsUnique_isBilateralBasicSubspaceScalar` |
| Corollary 3.15 & Proposition 3.16 | `isBilateralParseval_iff_exists_areUnitarilyEquivalent_bilateralBasic`, `isBilateralRiesz_iff_areSimilar_torusShift` |
| Section 4 ($\mathcal{V}_I$ & $|I| = 1$ uniqueness) | `unilateralFrameTupleSet`, `bilateralFrameTupleSet`, `subsingleton_quotient_unilateralFrameClassSetoid`, `subsingleton_quotient_bilateralFrameClassSetoid` |
| Theorem 4.1 | `unilateralFrameSet`, `mem_unilateralFrameSet_iff_areSimilar`, `mem_unilateralFrameSet_iff_exists_commutingEquiv`, `unilateralFrameSet_eq_commutingEquiv_orbit` |
| Theorem 4.2 | `eq_of_equiv_intertwining_scalarUnilateralBasic` |
| Theorem 4.3 | `reducingBilateralShift_iff_exists_rangeFunction`, `rangeFunction_eq_span_closure_ae`, `starProjection_reducingBilateralShift_ae` |
| Theorem 4.4 & Remark 4.5 | `isUnilateralBasicSubspaceScalar_iff_exists_inner`, `rangeFunction_hardyMulSubmodule_eq_range_hardyInnerMul_ae`, `IsUnilateralBasicSubspaceScalar.rangeFunction_backwardShift_mem` |
| Lemma 4.6 | `opValuedMul_ae_eq_zero_of_eqOn_zero`, `opValuedMul_ae_exists_equiv` |
| Theorem 4.7 | `bilateralFrameSet`, `mem_bilateralFrameSet_iff_areSimilar`, `mem_bilateralFrameSet_iff_exists_commutingEquiv`, `bilateralFrameSet_eq_commutingEquiv_orbit` |
| Proposition 4.8 | `isBilateralBasicSubspaceScalar_iff_exists_indicatorSubmodule` |
| Remark 4.9 | `isUnilateralFrame_snoc_linearComb`, `isBilateralFrame_snoc_linearComb`, `not_areSimilar_snoc_add_sub`, `infinite_quotient_unilateralFrameClassSetoid_finTwo`, `infinite_quotient_bilateralFrameClassSetoid_finTwo`, `infinite_quotient_unilateralFrameClassSetoid_snoc`, `infinite_quotient_bilateralFrameClassSetoid_snoc` |

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2206_11660
```
