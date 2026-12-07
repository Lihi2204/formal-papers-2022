# On the Dependence of Conditions in the Linear Mapping Definition

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aslanbek Naziev's paper *On the dependence of conditions in the linear
mapping definition* (`arXiv` metadata title: *On the independence of conditions in the linear
mapping definition (revised)*, `arXiv:2208.12648v3`).

## Source & Attribution

- **Title**: *On the independence of conditions in the linear mapping definition (revised)*
  (compiled title in `main.tex`: *On the dependence of conditions in the linear mapping definition*)
- **Author(s)**: Aslanbek Naziev
- **Copyright**: Copyright © 2022 Aslanbek Naziev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.12648 (`arXiv:2208.12648v3`); arXiv math.RA (submitted 2022-08-22, updated 2023-01-18)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Overview

This formalization covers all definitions, theorems, and proofs in compiled
`main.tex` (`arXiv:2208.12648v3`), verified unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Additivity, Homogeneity, and Prime Fields (`Defs.lean`)**:
   - Formalizes condition `(A)` (`IsAdditive`), degree-`1` homogeneity `(H)` (`IsHomogeneousMap`),
     linearity (`isLinearMap_iff_isAdditive_and_isHomogeneous`), the prime subfield
     `primeSubfield F = ⊥`, prime fields (`IsPrimeField F`), and the ring-isomorphism classification
     identifying prime fields with `ℚ` or `ZMod p` for prime `p` (`isPrimeField_iff_iso_rat_or_zmod`).
   - Defines theory-level implication and independence predicates `ImpliesAddToHom F`,
     `ImpliesHomToAdd F`, and `ConditionsIndependent F` over vector spaces over `F`.

2. **From Additivity to Homogeneity (`FromAddToHom.lean`)**:
   - Proves that every additive map between vector spaces over a field `F` commutes with scalar
     multiplication by elements of `primeSubfield F` (`map_smul_of_mem_primeSubfield`), hence is
     `F`-homogeneous and `F`-linear whenever `F` is a prime field
     (`additive_isHomogeneous_of_isPrimeField`, `additive_isLinear_of_isPrimeField`).
   - For any non-prime field `F`, chooses `f ∉ primeSubfield F`, proves `{1, f}` is linearly
     independent over `primeSubfield F`, extends it to a Hamel basis of `F` over `primeSubfield F`,
     and constructs a `(primeSubfield F)`-linear map `F → F` sending every basis vector to `f`,
     which is additive but not `F`-homogeneous
     (`exists_self_additive_not_isHomogeneous_of_not_isPrimeField`).
   - Concludes `ImpliesAddToHom F ↔ IsPrimeField F` (`impliesAddToHom_iff_isPrimeField`).

3. **From Homogeneity to Additivity (`FromHomToAdd.lean`)**:
   - Formalizes the coordinate-axes union `axesUnion F` (`F • {(1, 0), (0, 1)}` inside `F × F`)
     and the projection map `axesProjectionMap F : F × F → F × F` (bundled as
     `axesHomogeneousMap F`) acting as the identity on `axesUnion F` and `0` elsewhere.
   - Proves over every field `F` (uniformly across all characteristics) that
     `axesProjectionMap F` is `F`-homogeneous (`axesProjectionMap_isHomogeneous`) yet fails to be
     additive at `(1, 0) + (0, 1) = (1, 1)` (`axesProjectionMap_not_additive`), establishing
     `exists_homogeneous_not_additive` and `not_impliesHomToAdd`.

4. **Independence Classification and Witnesses (`Independence.lean`)**:
   - Establishes `not_conditionsIndependent_of_isPrimeField`,
     `conditionsIndependent_of_not_isPrimeField`, `conditionsIndependent_iff_not_isPrimeField`, and
     the joint consistency witness `exists_additive_and_isHomogeneous`.
   - Provides concrete non-degenerate witnesses across every regime: `ℚ`, `ZMod 3`, `ZMod 2`,
     `GaloisField 3 2` (`𝔽_9`), `GaloisField 2 2` (`𝔽_4`), and `RatFunc ℚ` (`ℚ(X)`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers.arxiv_2208_12648`](Papers/arxiv_2208_12648/) | Top-level re-export umbrella and scope summary |
| [`Papers.arxiv_2208_12648.Defs`](Papers/arxiv_2208_12648/Defs.lean) | Additivity, prime subfields, `ℚ`/`ZMod p` isomorphism classification, independence predicates |
| [`Papers.arxiv_2208_12648.FromAddToHom`](Papers/arxiv_2208_12648/FromAddToHom.lean) | Prime-subfield linearity and Hamel-basis counterexamples (`(A) → (H)`) |
| [`Papers.arxiv_2208_12648.FromHomToAdd`](Papers/arxiv_2208_12648/FromHomToAdd.lean) | Coordinate-axes homogeneous non-additive counterexample for arbitrary fields (`(H) → (A)`) |
| [`Papers.arxiv_2208_12648.Independence`](Papers/arxiv_2208_12648/Independence.lean) | Combined independence theorems, joint consistency, and concrete field witnesses |
