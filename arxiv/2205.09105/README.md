# Schmidt Subspaces of Hankel Operators (`arXiv:2205.09105`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maria T. Nowak, Paweł Sobolewski, and Andrzej Sołtysiak,
*Schmidt subspaces of Hankel operators* (`arXiv:2205.09105`).

## Source & Attribution

- **Title**: *Schmidt subspaces of Hankel operators*
- **Author(s)**: Maria T. Nowak, Paweł Sobolewski, and Andrzej Sołtysiak
- **Copyright**: Copyright © 2022 Maria T. Nowak, Paweł Sobolewski, and Andrzej Sołtysiak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.09105v2 (`arXiv:2205.09105v2`); arXiv math.FA (May 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, and supporting identity in `main.tex` is
formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorry`s and no additional axioms.

All objects are stated directly on canonical shared Hilbert-space and function-space carriers:
- Hardy space $H^2(\mathbb{T})$ (`TauCeti.HardySpace`) and its orthogonal complement
  $L^2(\mathbb{T}) \ominus H^2(\mathbb{T})$ (`↥TauCeti.hardySubmoduleᗮ`),
- Toeplitz and Hankel operators (`TauCeti.toeplitz`, `TauCeti.hankel`),
- unilateral forward and backward shifts (`TauCeti.hardyShift`, `TauCeti.hardyBackwardShift`)
  and inner multipliers (`TauCeti.IsInnerMultiplier`),
- bounded analytic functions on the unit disk (`Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`)
  and de Branges–Rovnyak spaces (`DeBrangesRovnyak.DeBrangesRovnyakSpace`).

## Module Map & Result Correspondence

| Module | Source section | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2205.09105/Defs.lean` | Section 1 (pp. 1–3), Section 2 (p. 4), Section 3 (p. 5) | `hankelConjugation`, `hankelConjToOrth`, `hankelConjToHardy`, `hankelConjToHardy_hankel`, `antilinearHankel`, `adjoint_hankel_comp_hankel_eq_antilinearHankel_sq`, `schmidtPlus`, `schmidtMinus`, `IsSingularValue`, `IsSchmidtPair`, `IsNearlyBackwardShiftInvariant`, `coDefectOp`, `DeBrangesRovnyakCoSpace`, `diffQuotientSymbol` |
| `Papers/arxiv-2205.09105/RangeDeBrangesRovnyak.lean` | Section 2, Theorem 1 | `mem_range_toHardy_iff_adjoint_mem_range_coSpace`, `norm_sq_deBrangesRovnyak_eq`, `hankelConj_hankel_conj_mem_range_toHardy`, `hankelConjToDeBrangesRovnyak`, `hankelConjToDeBrangesRovnyak_reproducingKernel`, `dense_span_diffQuotientSymbol_of_mem_extremePoints`, `dense_range_hankelConjToDeBrangesRovnyak_of_mem_extremePoints`, `surjective_hankelConjToDeBrangesRovnyak_of_isInnerElement` |
| `Papers/arxiv-2205.09105/SchmidtToeplitz.lean` | Section 3, Lemma 1, Theorems 2–3 | `schmidtUnimodularSymbol`, `ae_norm_schmidtUnimodularSymbol_eq_one`, `ae_schmidtUnimodularSymbol_eq_div`, `mem_schmidtPlus_mul_of_isInnerMultiplier` (Lemma 1), `mem_schmidtPlus_iff_norm_hankel_eq`, `hankel_eq_hankel_smul_schmidtUnimodularSymbol_of_norm_eq`, `schmidtPlus_eq_ker_toeplitz_of_norm_eq` (Theorem 2), `exists_inner_toeplitz_ker_sandwich` (Theorem 3) |
| `Papers/arxiv-2205.09105/NearlyInvariant.lean` | Section 3, Theorems 4–5 | `backwardShift_adjoint_hankel_hankel_shift`, `commutator_backwardShift_adjoint_hankel_hankel`, `inner_one_mul_eq_zero_of_mem_schmidtPlus`, `isNearlyBackwardShiftInvariant_schmidtPlus` (Theorem 4), `exists_shift_pow_factorization_schmidtPlus`, `isNearlyBackwardShiftInvariant_of_schmidtPlus_eq_shift_pow_map` (Theorem 5), `witness_singularValue_norm_eq`, `witness_schmidtPlus_shift_factor` |

The root umbrella `Papers/arxiv-2205.09105.lean` re-exports all four modules inside
`namespace Papers.arxiv_2205_09105`.

## Formalization Notes

- **Proof of Theorem 2 (`main.tex`, lines 378, 382)**: In the display for
  $H_\varphi^* H_\varphi - s^2 I$, `main.tex` omits the minus sign in $-T_{\bar\varphi} T_\varphi$
  (writing $T_{\bar\varphi} T_\varphi$). The formalization
  (`adjoint_hankel_comp_hankel_sub_sq_eq_neg_toeplitz` in `SchmidtToeplitz.lean`) includes the
  minus sign; the kernel conclusion $\ker(H_\varphi^* H_\varphi - s^2 I) = \ker T_\varphi$ is
  unaffected.
