# Formalization of *Wold-type decomposition for $\mathcal{U}_n$-twisted contractions* (`arXiv:2207.02115`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Satyabrata Majee and Amit Maji, *Wold-type decomposition for $\mathcal{U}_n$-twisted contractions* (`arXiv:2207.02115`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Satyabrata Majee and Amit Maji, *Wold-type decomposition for $\mathcal{U}_n$-twisted contractions*, `arXiv:2207.02115`, DOI: https://doi.org/10.1016/j.jmaa.2023.127148 (*Journal of Mathematical Analysis and Applications*, 2023).

### Note

None. Every compiled definition, lemma, remark, example, and theorem in `main.tex` (`arXiv:2207.02115`) holds as stated and has been formalized without adding extra hypotheses or modifying conclusions.

### Minor Formalization Conventions

- **Coordinate and exponent indexing**: The finite index set $I_n = \{1, \dots, n\}$ is represented in Lean by `Fin n` (`0`-indexed), subsets $\Lambda \subseteq I_n$ by `Finset (Fin n)`, and non-negative integer exponents $\mathbb{Z}_+$ by `ℕ`. In theorems where the source restricts to non-zero decomposition summands ($\mathcal{H}_\Lambda \neq \{0\}$) solely in conformity with classical convention on non-trivial Hilbert spaces, the Lean statements hold uniformly on all summands `twistedWoldSubspace T Λ` including `{0}`.
- **Counterexample witness for Remark 3.2**: Remark 3.2 (`main.tex`, lines 544–553) proves that for an $n$-tuple of *isometries*, the adjoint twisted relations $T_i^* T_j = U_{ij}^* T_j T_i^*$ together with $T_k U_{ij} = U_{ij} T_k$ automatically imply $T_i T_j = U_{ij} T_j T_i$, and notes that this implication does not extend to general contractions. In `Papers/arxiv-2207.02115/TwistedAlgebra.lean`, we formalize both the isometric sufficiency (`isTwistedIsometryWith_of_adjoint_comm`) and an explicit Hilbert-space counterexample witness for contractions (`exists_contraction_adjoint_twist_not_isTwistedContraction`).

## Source & Attribution

- **Title**: *Wold-type decomposition for Un-twisted contractions*
- **Author(s)**: Satyabrata Majee, Amit Maji
- **Copyright**: Copyright © 2023 Satyabrata Majee, Amit Maji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.02115 (`arXiv:2207.02115v3`); DOI: https://doi.org/10.1016/j.jmaa.2023.127148; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, remark, example, and theorem in `main.tex` (`arXiv:2207.02115`) is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero conditional conjecture hypotheses. See `## Formalization Notes` for formalization conventions.

All paper-specific declarations live inside `namespace Papers.arxiv_2207_02115` and are re-exported by [`Papers/arxiv-2207.02115.lean`](Papers/arxiv_2207_02115/). General single-operator prerequisites from Section 2 (the Sz.-Nagy–Foias canonical contraction decomposition, Halmos–Wallen power partial isometry formulas, and the classical Wold–von Neumann decomposition of an isometry) are formalized in [`PaperLib/Analysis/OperatorDilation/CanonicalDecomposition.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OperatorDilation/CanonicalDecomposition.lean).

## Mathematical & Module Map

| Source Section (`main.tex`) | Module | Key Lean Declarations |
|:--- |:--- |:--- |
| §2 Preparatory Results (lines 303–490): Sz.-Nagy–Foias canonical contraction decomposition, power partial isometries, classical Wold decomposition | `PaperLib/Analysis/OperatorDilation/CanonicalDecomposition.lean` | `ContinuousLinearMap.signedPow`, `ContinuousLinearMap.defectOp`, `ContinuousLinearMap.IsCompletelyNonUnitary`, `ContinuousLinearMap.canonicalUnitarySubspace`, `ContinuousLinearMap.canonicalCnuSubspace`, `ContinuousLinearMap.isHilbertSum_canonicalDecomposition`, `ContinuousLinearMap.canonicalDecomposition_unique`, `ContinuousLinearMap.IsPowerPartialIsometry`, `ContinuousLinearMap.IsWoldShift` |
| §3 Definition 3.1 (lines 519–541): unitary twists, $\mathcal{U}_n$-twisted tuples, contractions, and isometries, doubly commuting specialization | `Papers/arxiv-2207.02115/TwistedTuple.lean` | `IsUnitaryTwist`, `IsTwistedTupleWith`, `IsTwistedTuple`, `IsTwistedContractionWith`, `IsTwistedContraction`, `IsTwistedIsometryWith`, `IsTwistedIsometry`, `IsDoublyTwistedContraction`, `IsDoublyTwistedIsometry`, `isTwistedContraction_of_isDoublyCommuting`, `isTwistedContraction_fin_two_iff` |
| §3 Remark 3.2 & Lemma 3.3 (lines 544–587): isometric sufficiency of adjoint twist relations, contraction counterexample, defect-power commutativity, wandering-kernel reduction | `Papers/arxiv-2207.02115/TwistedAlgebra.lean` | `isTwistedIsometryWith_of_adjoint_comm`, `exists_contraction_adjoint_twist_not_isTwistedContraction`, `twistedContraction_commute_pow_adjoint`, `IsTwistedTuple.isReducing_ker_adjoint` |
| Permanence of $\mathcal{U}_n$-twisted tuples under reindexing, unitary conjugation, reducing restrictions, and orthogonal direct sums | `Papers/arxiv-2207.02115/TwistedPermanence.lean` | `IsTwistedTupleWith.reindex`, `IsTwistedTupleWith.conj`, `IsTwistedTupleWith.restrict`, `IsTwistedTupleWith.withLpProdMap`, `IsTwistedTupleWith.mapCLM` |
| §3 Examples 3.4 & 3.6 (lines 597–690, 773–828): non-commuting doubly twisted contractions and non-doubly-twisted isometric pairs on $H^2(\mathbb{D}^2) \oplus H^2(\mathbb{D}^2)$ | `Papers/arxiv-2207.02115/Examples.lean` | `bidiskHalfDiagFst`, `bidiskHalfDiagSnd`, `bidiskPhaseTwist`, `isDoublyTwistedContraction_bidiskHalfDiag`, `bidiskHalfDiag_not_commute`, `bidiskPhaseIsoDiag_relations`, `not_isDoublyTwistedWith_bidiskPhaseIso` |
| §3 Example 3.5 (lines 693–767): operator-weighted shifts on vector-valued Hardy space $H^2_{\mathcal{E}}(\mathbb{D}^2)$ and concrete $\mathcal{E} = \ell^2(\mathbb{Z})$ bilateral-shift instance | `Papers/arxiv-2207.02115/VectorBidiskExample.lean` | `bidiskWeightedShiftFst`, `twistedBidiskSnd`, `isDoublyTwistedContraction_vectorBidisk`, `isDoublyTwistedIsometry_vectorBidisk`, `isDoublyTwistedContraction_bilateralShiftBidisk`, `bilateralShiftBidisk_not_commute` |
| §1 Słociński's Theorem (lines 246–258), §3 Lemma 3.7 & Theorem 3.8 (lines 835–956): fourfold Wold-type decomposition for doubly twisted contractions | `Papers/arxiv-2207.02115/PairContraction.lean` | `IsDoublyTwisted.isReducing_canonicalUnitarySubspace_fst`, `pairSubspaceUU`, `pairSubspaceUCnu`, `pairSubspaceCnuU`, `pairSubspaceCnuCnu`, `pairWoldSubspace`, `wold_type_pair_contractions`, `wold_type_pair_contractions_unique`, `slocinski_doublyCommuting_pair_contractions` |
| §3 Theorem 3.9 & Remark 3.10 (lines 963–1117): explicit wandering-subspace fourfold Wold-type decomposition for doubly twisted isometries and non-commuting 4-component witness | `Papers/arxiv-2207.02115/PairIsometry.lean` | `pairSubspaceUU_of_isometry`, `pairSubspaceUCnu_of_isometry`, `pairSubspaceCnuU_of_isometry`, `pairSubspaceCnuCnu_of_isometry`, `wold_type_pair_isometries`, `wold_type_pair_isometries_unique`, `slocinski_doublyCommuting_pair_isometries`, `exists_noncommuting_doublyTwistedIsometry_all_four_nontrivial` |
| §4 Remark 4.1 & Theorem 4.2 (lines 1126–1287): recursive $2^n$-summand Wold-type decomposition for $\mathcal{U}_n$-twisted contractions | `Papers/arxiv-2207.02115/MultiContraction.lean` | `twistedWoldSubspace`, `twistedWoldSubspace_eq_inf_iInf`, `generalized_canonical_decomposition_step`, `generalized_canonical_decomposition_twistedWoldSubspace`, `wold_type_multi_contractions`, `wold_type_multi_contractions_unique` |
| §4 Theorem 4.3 (lines 1293–1464): explicit wandering-core $2^n$-summand Wold-type decomposition for $\mathcal{U}_n$-twisted isometries and non-commuting $2^n$-component witness | `Papers/arxiv-2207.02115/MultiIsometry.lean` | `tuplePow`, `wanderingSingle`, `wanderingDefectProd`, `wanderingDefectProd_eq_iInf_ker_adjoint`, `wanderingUnitaryCore`, `wanderingUnitaryCore_eq`, `wanderingUnitaryCore_orthogonalFamily_tuplePow`, `twistedWoldSubspace_of_isometry`, `wold_type_multi_isometries`, `wold_type_multi_isometries_unique`, `exists_noncommuting_twistedIsometry_all_subspaces_nontrivial` |

## Canonical Carriers Reused

- **Hilbert spaces, bounded operators & decompositions (`Mathlib` & `TauCeti`)**: `ContinuousLinearMap` (`H →L[ℂ] H`), `ContinuousLinearMap.adjoint`, `unitary (H →L[ℂ] H)`, `Isometry`, `Submodule ℂ H`, `Submodule.starProjection`, `IsHilbertSum`, `OrthogonalFamily`, `Submodule.IsReducing`, `ContinuousLinearMap.IsPartialIsometry`, `WithLp 2 (H₁ × H₂)`, and `lp E 2`.
- **Operator dilation & multivariable Hardy spaces (`PaperLib`)**: `InnerProductSpace.lpRightShift`, `ContinuousLinearMap.posSqrt`, `OperatorDilation.IsDoublyCommuting`, `HardyMultidisk.HardySpace`, `HardyMultidisk.coordShift`, and `HardyMultidisk.mapCoeffCLM`.

## Verification

```bash
lake build --no-ansi -q PaperLib.Analysis.OperatorDilation.CanonicalDecomposition 'Papers.arxiv_2207_02115'
lake exe runLinter --no-build PaperLib.Analysis.OperatorDilation.CanonicalDecomposition 'Papers.arxiv_2207_02115'
lake exe module-system PaperLib.Analysis.OperatorDilation.CanonicalDecomposition 'Papers.arxiv_2207_02115'
lake exe axioms --module PaperLib.Analysis.OperatorDilation.CanonicalDecomposition
lake exe axioms --module 'Papers.arxiv_2207_02115'
```
