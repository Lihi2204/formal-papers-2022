# Orbital Semilattices (`arXiv:2206.07790v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jens Kötters and Stefan E. Schmidt**, *Orbital Semilattices*,
`arXiv:2206.07790v1` (2022), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

**Paper**: Jens Kötters and Stefan E. Schmidt, *Orbital Semilattices*, `arXiv:2206.07790v1`
(https://arxiv.org/abs/2206.07790).

None.

## Source & Attribution

- **Title**: *Orbital Semilattices*
- **Author(s)**: Jens Kötters, Stefan E. Schmidt
- **Copyright**: Copyright © 2022 Jens Kötters, Stefan E. Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.07790 (`arXiv:2206.07790v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled definitions, lemmas, propositions, and theorems of
`arXiv:2206.07790v1` under standard Lean axioms, with no external megatheorems or conditional
conjecture hypotheses:

- **Section 2.1 (`PartialTrans.lean`, `Foldings.lean`)**: Countably infinite variable set `ℕ`,
  named tuples `NamedTuple G` over partial functions `ℕ →. G` with finite domain, finite partial
  transformations `NamedTuple ℕ`, partial identities `partialId`, relational composition `comp`,
  restriction `restrict`, astriction `astrict`, canonical right inverses `rightInv` /
  `rightInvComp` / `rightInvTrans`, foldings `IsFolding` and their characterization
  (`NamedTuple.isFolding_iff_comp_partialId_ran`), and the Decomposition Lemma
  (`NamedTuple.decomposition_lemma`).
- **Section 3.1 (`Defs.lean`)**: Axiomatic definition of `OrbitalSemilattice` extending Mathlib's
  `SemilatticeInf` and `BoundedOrder` with right multiplication `rmul`, diagonals `diag`, and
  domain operator `dom` satisfying axioms (A1)–(A13), together with structure-preserving
  homomorphisms `OrbitalHom` and `InfHom`/`BoundedOrderHom` bridges.
- **Section 3.2 (`Table.lean`)**: Table algebra `Table G`, schema `Table.schema`, natural join
  `Table.natJoin` as the semilattice infimum, order characterization via restriction
  (`Table.le_iff_restrict_subset`), right multiplication `Table.rmul`, diagonal tables
  `Table.diag`, proof that `Table G` is an orbital semilattice whenever `[Nonempty G]`
  (`Table.instOrbitalSemilattice`), and concrete separation checks in `Table Bool`
  (`table_bool_nontrivial_diag`).
- **Section 4 (`Derived.lean`)**: Antitonicity and finiteness of `dom`, top/bottom and nontriviality
  identities, astriction and partial-identity laws, domain of nonzero meets (`dom_inf`,
  `dom_finset_inf`), distributivity of injective transformations over finite meets
  (`finset_inf_rmul`, `fin_inf_rmul`), diagonal renaming and symmetry (`diag_self_rmul_single`,
  `diag_rmul_pair`, `diag_symm`), $\delta$-diagonals `foldingDiag`, and folding duplication and
  absorption laws (`rmul_le_foldingDiag`, `eq_rmul_ran_inf_foldingDiag`,
  `eq_rmul_of_le_foldingDiag`).
- **Section 5 (`Labelings.lean`)**: Quasi-labelings `QuasiLabeling` and tuple labelings
  `TupleLabeling`, the $\alpha$-extent map `TupleLabeling.extent` and proof that a tuple labeling
  onto `V \ {⊥}` induces an injective homomorphism `TupleLabeling.extentHom`
  (`TupleLabeling.extentHom_injective`), and the congruence `QuasiLabeling.setoid` and quotient
  tuple labeling `QuasiLabeling.quotientLabeling` induced by any quasi-labeling.
- **Sections 6.1–6.2 (`GroundTerms.lean`, `ValidTerms.lean`, `Representation.lean`)**: Ground terms
  `GroundTerm V` over the signature $S^V$, subterm closure `subtermClosure`, base tuples
  `IsBaseTuple`, structural tuples `etaTuple`, valuation `tildeKappa`, pre-labeling `tildeAlpha`,
  inductive valid term stages `validTermStage` and union `validTermSet` (`mem_validTermSet_iff`),
  restricted subtype `ValidTerm V`, the Core Lemma (`tildeKappa_rmul_partialId_etaTuple`,
  `tildeKappa_rmul_partialId_args`), recovery `validAlpha_etaTuple`, projection reduction
  `validKappa_rmul_partialId_of_le`, relaxed evaluation `validAlpha_eq_of_ran_subset`, nonzeroness
  `validKappa_ne_bot`, strong extension `validAlpha_extend_eq`, the canonical quasi-labeling
  `validQuasiLabeling V` with range `V \ {⊥}` (`range_validQuasiLabeling`), and the Representation
  Theorem (`OrbitalSemilattice.representationHom`,
  `OrbitalSemilattice.representationHom_injective`, `OrbitalSemilattice.exists_table_embedding`).

## Module Organization

| File | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2206_07790/PartialTrans.lean` | §2.1 | `NamedTuple`, `partialId`, `comp`, `restrict`, `astrict`, `map`, extension order, `IsOplus` |
| `Papers/arxiv_2206_07790/Foldings.lean` | §2.1 | `Injective`, `rightInv`, `IsFolding`, `isFolding_iff_comp_partialId_ran`, `decomposition_lemma` |
| `Papers/arxiv_2206_07790/Defs.lean` | §3.1 | `OrbitalSemilattice` (axioms A1–A13), `OrbitalHom` |
| `Papers/arxiv_2206_07790/Table.lean` | §3.2 | `Table`, `schema`, `natJoin`, `le_iff_restrict_subset`, `instOrbitalSemilattice` |
| `Papers/arxiv_2206_07790/Derived.lean` | §4 | Basic properties (i)–(x), `finset_inf_rmul`, `diag_symm`, `foldingDiag`, folding duplication laws |
| `Papers/arxiv_2206_07790/Labelings.lean` | §5.1–5.2 | `QuasiLabeling`, `TupleLabeling`, `extentHom`, `setoid`, `quotientLabeling` |
| `Papers/arxiv_2206_07790/GroundTerms.lean` | §6.1 | `GroundTerm`, `subtermClosure`, `IsBaseTuple`, `tildeKappa`, `tildeAlpha`, `validTermSet` |
| `Papers/arxiv_2206_07790/ValidTerms.lean` | §6.1 | `ValidTerm`, Core Lemma, `validAlpha_etaTuple`, `validKappa_rmul_partialId_of_le`, `validKappa_ne_bot` |
| `Papers/arxiv_2206_07790/Representation.lean` | §6.1–6.2 | `validAlpha_extend_eq`, `validQuasiLabeling`, `representationHom`, `exists_table_embedding` |
| `Papers/arxiv_2206_07790.lean` | All | Public umbrella module re-exporting all formalization modules |
