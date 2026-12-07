# Improved Low-Depth Set-Multilinear Circuit Lower Bounds (`arXiv:2205.00611`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Deepanshu Kush and Shubhangi Saraf,
*Improved Low-Depth Set-Multilinear Circuit Lower Bounds* (`arXiv:2205.00611`),
proved entirely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Improved Low-Depth Set-Multilinear Circuit Lower Bounds*
- **Author(s)**: Deepanshu Kush, Shubhangi Saraf
- **Copyright**: Copyright © 2022 Deepanshu Kush, Shubhangi Saraf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00611 (`arXiv:2205.00611v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization proves superpolynomial lower bounds for low-depth and unbounded-depth
set-multilinear arithmetic formulas computing explicit Nisan–Wigderson polynomials over any
field `K`, using the symmetric random-word relative-rank method:

- **Bounded-depth lower bound (Theorems 1 & 4, Remark 1)**: for every field `K`, sufficiently
  large `n` (with `N = n ^ 2` variables partitioned into `n` blocks of size `n`), and every
  product-depth `Δ ≥ 1`, any semantically (or syntactically) set-multilinear formula of
  product-depth at most `Δ` computing the explicit degree-`n` set-multilinear polynomial
  `paddedNwPoly K n hn` requires size at least
  `N ^ ((1 / 240) * (n ^ (1 / Δ) / Δ))` (and `d ^ (d ^ (1 / Δ) / (24 * Δ))` for `NW_{2^k, d}`
  when `1 ≤ Δ ≤ log d / log log d`).
- **Unbounded-depth lower bound (Theorems 2 & 7)**: for every field `K` and `n ≥ 2 ^ 242`
  (or `2 ^ 241 ≤ d ≤ 2 ^ k`), any semantically (or syntactically) set-multilinear formula
  computing `paddedNwPoly K n hn` (resp. `NW_{2^k, d}`) has leaf size and node count at least
  `N ^ ((1 / 1920) * log₂ N)` (resp. `d ^ (log₂ d / 120)`).
- **Semantic-to-syntactic normalization**: `exists_isSetMultilinear_of_isSemSetMultilinear`
  converts any semantically set-multilinear `SPFormula` over an integral domain/field into a
  syntactically set-multilinear `SPFormula` computing the same polynomial without increasing
  node count, leaf size, or product-depth.
- **Appendix A (Word Polynomials)**: proves that for every balanced symmetric word
  `w ∈ {k, -k}^d` (`∑ w_i = 0`), the Limaye–Srinivasan–Tavenas word polynomial
  `wordPolyAllSinks K w` has full relative rank `1` yet admits a depth-3 (`ΠΣΠ`,
  `productDepth ≤ 2`) set-multilinear formula of size `≤ 1 + (d / 2) * (1 + 3 * 2 ^ k)`.
- **Non-vacuity witnesses**: `exists_setMultilinear_formula_nwPolyFin` and
  `exists_setMultilinear_formula_paddedNwPoly` construct explicit product-depth-`1`
  syntactically (and semantically) set-multilinear formulas computing `nwPolyFin` and
  `paddedNwPoly` for all valid parameters.

## Upstream Libraries Reused

All core algebraic, matrix, and arithmetic-formula carriers are imported directly from
`Mathlib`, `Cslib`, and `CslibFrontier` without duplication:

- `Mathlib.FieldTheory.Finite.GaloisField`, `Mathlib.LinearAlgebra.Lagrange`,
  `Mathlib.Data.Nat.Choose.Central`, `Mathlib.Analysis.SpecialFunctions.Log.Base`
- `CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinear`, `SetMultilinearProd`,
  `SetMultilinearProjection` (`BlockChoice`, `blockMonomial`, `MvPolynomial.IsSetMultilinear`,
  `smProj`)
- `CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi`, `SetMultilinear`,
  `RelativeRank`, `RelativeRankUpper`, `Word`, `WordPolynomial` (`SPFormula`,
  `SPFormula.IsSetMultilinear`, `relMatrix`, `relRank`, `WordVar`, `WordChoice`, `wordPos`,
  `wordNeg`, `wordPoly`, `wordPolyAllSinks`)
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank` and `Kronecker`

## Module Structure

- `Papers/arxiv_2205_00611.lean`: top-level public re-export of the formalization.
- `Papers/arxiv_2205_00611/Defs.lean`: Nisan–Wigderson polynomials (`nwPoly`, `nwPolyFin`,
  `paddedNwPoly`), exact Kronecker and relative-rank multiplicativity (Claim 1),
  semantic-to-syntactic normalization, and uniform sign-word probability + binomial bounds.
- `Papers/arxiv_2205_00611/NisanWigdersonRank.lean`: full relative rank of `NW_{n, d}`
  (Claim 2) and Appendix A (`ΠΣΠ` factorization and depth-3 formula for balanced word
  polynomials).
- `Papers/arxiv_2205_00611/ProbBounds.lean`: clubbing procedure, Claim 6 (`clm:sum-lb`),
  and Claim 10 (`clm:sum-lb-easy`).
- `Papers/arxiv_2205_00611/BoundedDepth.lean`: Lemma 5 (`lem:rk-bd-depth`), Theorem 4
  (`thm:main-bd-depth`), and Remark 1 (`rem:true-bd`).
- `Papers/arxiv_2205_00611/UnboundedDepth.lean`: Product Lemma (Lemma 8, `lem:prod-ub-depth`),
  Lemma 9 (`lem:rk-gen-depth`), and Theorem 7 (`thm:main-gen-depth`).
- `Papers/arxiv_2205_00611/MainTheorems.lean`: Theorems 1 and 2 (`thm-intro:main-bd-depth`,
  `thm-intro:main-gen-depth`) via padding reduction and unconditional non-vacuity witnesses.

## Mapping from Paper Claims to Lean Declarations

All declarations live in `namespace Papers.arxiv_2205_00611`.

| Paper Item (`main.tex`) | Lean Declaration |
| --- | --- |
| Theorem 1 (`thm-intro:main-bd-depth`, L109–112) | `thm_intro_main_bd_depth` |
| Remark 1 (`rem:true-bd`, L120–122) | `thm_main_bd_depth`, `thm_main_bd_depth_explicit` |
| Theorem 2 (`thm-intro:main-gen-depth`, L130–133) | `thm_intro_main_gen_depth` |
| Definition 1 (`def:NW`, L160–169) | `nwPoly`, `nwPolyFin`, `paddedNwPoly` |
| Definition 2 (Relative rank, L173–188) | `Cslib.Circuits.Arithmetic.relMatrix`, `relRank` |
| Definition 3 (Word sums & symmetry, L190–195) | `signVal`, `wordOfSign`, `probUniform` |
| Claim 1 (`clm:rk-props`, L198–207) | `claim_relRank_properties`, `relRank_mul_eq`, `relRank_prod_eq` |
| Claim 2 (`clm:NW-full-rk`, L213–219) | `claim_nw_full_rank`, `rank_relMatrix_nwPoly_of_card`, `relRank_nwPoly_of_card` |
| Theorem 4 (`thm:main-bd-depth`, L225–230) | `thm_main_bd_depth`, `thm_main_bd_depth_explicit` |
| Lemma 5 (`lem:rk-bd-depth`, L234–311) | `lemma_rk_bd_depth`, `probUniform_relRank_bd_depth_bad_le` |
| Claim 6 (`clm:sum-lb`, L276–298) | `claim_sum_lb`, `claim_sum_lb_subset`, `exists_clubbed_partition` |
| Theorem 7 (`thm:main-gen-depth`, L328–333) | `thm_main_gen_depth` |
| Lemma 8 (`lem:prod-ub-depth`, L337–347) | `lemma_prod_ub_depth` |
| Lemma 9 (`lem:rk-gen-depth`, L349–388) | `lemma_rk_gen_depth` |
| Claim 10 (`clm:sum-lb-easy`, L359–372) | `claim_sum_lb_easy`, `claim_sum_lb_easy_log` |
| Appendix A (Word polynomials, L428–456) | `relRank_wordPolyAllSinks_balanced`, `wordPolyAllSinks_eq_prod_sum_of_balanced`, `exists_depthThree_formula_wordPolyAllSinks` |
| Non-vacuity witnesses | `exists_setMultilinear_formula_nwPolyFin`, `exists_setMultilinear_formula_paddedNwPoly` |

## Verification

Build, module-system, axiom, and linter checks (using explicit targets):

```bash
lake build
lake exe module-system 'Papers.arxiv_2205_00611'
lake exe axioms --module 'Papers.arxiv_2205_00611'
lake exe runLinter --no-build
```
