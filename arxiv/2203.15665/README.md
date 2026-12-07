# Formalization of `arXiv:2203.15665`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Generating the Group of Nonzero Elements of a Quadratic Extension of $\mathbb{F}_{p}$*
- **Author(s)**: Jerry D Rosen, Daniel Sarian, Susan Elizabeth Slome
- **Copyright**: Copyright © 2022 Jerry D Rosen, Daniel Sarian, Susan Elizabeth Slome (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.15665 (`arXiv:2203.15665v2`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, remarks, examples, and the main
generator characterization theorem in Sections 1 and 2 of the staged source
(`main.tex`, dated February 15, 2022; arXiv submission date
2022-03-29 per `SOURCE_LICENSE.txt`).

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside namespace `Papers.arxiv_2203_15665`. In Theorem 12
(`isGenerator_quadExt_iff` and `isPrimitiveRoot_quadExt_iff`), the restriction "$n = -1$ or
$n \ge 2$" from the source text is omitted, proving the equivalence for every integer $n$ that is
a quadratic nonresidue modulo $p$.

## Canonical Mathematical Carriers

- **Quadratic extension $\mathbb{F}_{p^2} = \mathbb{F}_p(\sqrt{n})$**:
  `QuadraticAlgebra (ZMod p) (n : ZMod p) 0` (aliased as `QuadExt p n`).
- **Field norm $N : \mathbb{F}_{p^2}^\times \to \mathbb{F}_p^\times$**:
  `TauCeti.quadraticNormHom (n : ZMod p)`.
- **Quadratic residue units $Q(p)$**: `Subgroup.square (ZMod p)ˣ`.
- **Quadratic residues and nonresidues modulo $p$**: `ZMod.IsQuadResidue`,
  `ZMod.IsQuadNonresidue`, `ZMod.quadResidues`, `ZMod.quadNonresidues`.
- **Legendre symbol and primitive roots**: `legendreSym` and `IsPrimitiveRoot`.

## Module and Result Mapping

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Sec. 1, finite-field background (lines 115–126) | `QuadraticResidues.lean` | `QuadExt`, `sqrtGen`, `sqrtGen_sq`, `quadExt_eq_add_mul_sqrtGen`, `natCard_quadExt`, `natCard_quadExt_units`, `isCyclic_quadExt_units`, `isQuadraticExtension_quadExt` |
| Sec. 1, Definition 1 (lines 127–134) | `QuadraticResidues.lean` | `isQuadResidue_intCast_iff_exists_sq`, `isQuadNonresidue_intCast_iff_not_isSquare`, `isQuadNonresidue_intCast_ne_zero_and_ne_one`, `coe_mem_square_units_iff` |
| Sec. 1, Proposition 2 (lines 139–152) | `QuadraticResidues.lean` | `sqToSquare`, `sqToSquare_surjective`, `mem_ker_sqToSquare_iff`, `card_ker_sqToSquare`, `unitsQuotSqEquivSquare`, `two_mul_card_square_units`, `card_square_units`, `card_quadResidues_via_hom`, `card_quadNonresidues_via_hom`, `nonempty_quadNonresidues` |
| Sec. 1, Definition 3, Prop. 4 (`prop:legendre`), primitive remark (lines 153–173) | `QuadraticResidues.lean` | `legendreSym_eq_ite_isQuadResidue`, `legendreSym_mul`, `isQuadNonresidue_mul_of_isQuadResidue`, `mul_not_mem_square_units_of_mem`, `not_isPrimitiveRoot_of_mem_square_units` |
| Sec. 1, Field Norm & Example 5 (lines 175–197) | `QuadraticResidues.lean` | `leftMul_one_quadExt`, `leftMul_sqrtGen_quadExt`, `toMatrix_leftMul_quadExt`, `algebraNorm_quadExt_eq`, `coe_quadraticNormHom_apply` |
| Sec. 2, Proposition 6 (`prop:norm map`, lines 212–236) | `QuadraticResidues.lean` | `exists_nat_pos_not_isSquare_mul`, `exists_sq_sub_not_isSquare`, `quadraticNormHom_surjective` |
| Sec. 2, Remark 7 (lines 237–239) | `QuadraticResidues.lean` | `card_ker_quadraticNormHom` |
| Sec. 2, Lemma 8 (`lem:kernel`, lines 241–251) | `MainTheorem.lean` | `baseUnitsHom`, `quadraticNormHom_smul_base`, `sq_div_norm_mem_ker_quadraticNormHom` |
| Sec. 2, Lemma 9 (`homomorphism`, lines 252–263) | `MainTheorem.lean` | `homMulInv`, `homMulInv_apply` |
| Sec. 2, Proposition 10 (`prop:kernel map`, lines 264–283) | `MainTheorem.lean` | `kernelMap`, `coe_kernelMap_apply`, `ker_kernelMap`, `card_quot_ker_kernelMap`, `kernelMap_surjective` |
| Sec. 2, Lemma 11 (`lem:p+1,p-1`, lines 284–291) | `MainTheorem.lean` | `gcd_pred_succ_eq_two` |
| Sec. 2, Theorem 12 (`thm:main result`, lines 293–345) | `MainTheorem.lean` | `conjHom`, `baseUnits_quadraticNormHom_eq_mul_conjHom`, `coe_kernelMap_eq_div_conjHom`, `sq_eq_one_quadExt_iff`, `isGenerator_quadExt_iff`, `isPrimitiveRoot_quadExt_iff` |
| Non-vacuity and independence witnesses | `MainTheorem.lean` | `isGenerator_mod_five_witness`, `isGenerator_mod_seven_witness`, `nonGenerator_normGen_kerFail_mod_five_example`, `nonGenerator_kerGen_normFail_mod_seven_example` |

## File Layout

- `Papers/arxiv_2203_15665.lean`: Top-level re-export module.
- `Papers/arxiv_2203_15665/QuadraticResidues.lean`: Quadratic residues, Legendre symbol, quadratic
  extensions, multiplication matrix, field norm, and norm surjectivity.
- `Papers/arxiv_2203_15665/MainTheorem.lean`: Kernel map, main generator theorem, primitive-root
  equivalence, and concrete witnesses on $\mathbb{F}_5(\sqrt{2})$ and $\mathbb{F}_7(\sqrt{-1})$.
- `## Formalization Notes`: Formalization notes (`None.`).
