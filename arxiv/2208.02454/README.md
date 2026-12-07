# Algebraic Representation Counts for $x^2 + a y^2 = n$ (`arxiv-2208.02454`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of:

> Thanathat Dechakulkamjorn and Nithi Rungtanapirom, *An algebraic approach to count the number of
> representations of an integer by the quadratic form $x^2+ay^2$ for certain values of $a$*,
> `arXiv:2208.02454v1` (2022).

## Formalization Notes

### 1. Coordinate Swap in Example 3.7 ($X(437805, 11)$)

1. **Exact source location**:
   - `main.tex`, Section 3.2, Example 3.7, line 791 (`arXiv:2208.02454v1`):
     > *"In fact, a computation shows that
     > $$X(n, a) = \left\{\begin{array}{c} (\pm 78, \pm 609), (\pm 114, \pm 543), (\pm 126, \pm 513), \\ (\pm 166, \pm 367), (\pm 182, \pm 271), (\pm 198, \pm 81) \end{array}\right\}."$$*
     Here $a = 11$ and $n = 437805$, and $X(n, a) = \{(x, y) \in \mathbb{Z} \times \mathbb{Z} \mid x^2 + a y^2 = n\}$ (line 648).

2. **Note**:
   All 24 displayed pairs have their coordinates $(x, y)$ swapped relative to the equation $x^2 + 11 y^2 = 437805$:
   - For example, $(78, 609)$ gives $78^2 + 11 \cdot 609^2 = 6084 + 11 \cdot 370881 = 4085775 \ne 437805$, whereas $(609, 78)$ gives $609^2 + 11 \cdot 78^2 = 370881 + 66924 = 437805$.
   - The same holds for every sign combination of each of the six pairs:
     - $114^2 + 11 \cdot 543^2 = 3256335 \ne 437805$, whereas $543^2 + 11 \cdot 114^2 = 437805$;
     - $126^2 + 11 \cdot 513^2 = 2910735 \ne 437805$, whereas $513^2 + 11 \cdot 126^2 = 437805$;
     - $166^2 + 11 \cdot 367^2 = 1509135 \ne 437805$, whereas $367^2 + 11 \cdot 166^2 = 437805$;
     - $182^2 + 11 \cdot 271^2 = 840975 \ne 437805$, whereas $271^2 + 11 \cdot 182^2 = 437805$;
     - $198^2 + 11 \cdot 81^2 = 111375 \ne 437805$, whereas $81^2 + 11 \cdot 198^2 = 437805$.
   - Note that the cardinality calculation in Example 3.7 ($\lvert Y(437805, 11) \rvert = 80$, $n_q = 9315$, $\tau(n_q) = 20$, and $\lvert X(437805, 11) \rvert = 24$) is completely accurate; only the $(x, y)$ ordering in the displayed set is transposed.

3. **Compiling counterexamples and disproofs in Lean** (under `Papers.arxiv_2208_02454`):
   - `Papers/arxiv-2208.02454/LargeHeegner.lean`:
     `not_mem_quadFormSolutions_437805_11_78_609 : (78, 609) ∉ quadFormSolutions 437805 11`.
   - `Papers/arxiv-2208.02454/RepresentationCounts.lean`:
     `not_mem_quadFormSolutions_437805_11_displayed_pairs` proves that none of the 24 sign variants of the six displayed pairs belong to `quadFormSolutions 437805 11`, while verifying that the six swapped pairs `(609, 78)`, `(543, 114)`, `(513, 126)`, `(367, 166)`, `(271, 182)`, `(81, 198)` all satisfy $x^2 + 11 y^2 = 437805$.

4. **Sharp amended statements in Lean** (`Papers/arxiv-2208.02454/LargeHeegner.lean`):
   - `ncard_quadFormSolutions_437805_11 : (quadFormSolutions 437805 11).ncard = 24`.
   - `quadFormSolutions_437805_11_eq`: proves that `quadFormSolutions 437805 11` equals the exact 24-element set
     $$\{(\pm 609, \pm 78), (\pm 543, \pm 114), (\pm 513, \pm 126), (\pm 367, \pm 166), (\pm 271, \pm 182), (\pm 81, \pm 198)\}.$$

## Source & Attribution

- **Title**: *An algebraic approach to count the number of representations of an integer by the quadratic form $x^2+ay^2$ for certain values of $a$*
- **Author(s)**: Thanathat Dechakulkamjorn, Nithi Rungtanapirom
- **Copyright**: Copyright © 2022 Thanathat Dechakulkamjorn, Nithi Rungtanapirom (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.02454 (`arXiv:2208.02454v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations across `Papers/arxiv-2208.02454/*.lean` live inside `namespace Papers.arxiv_2208_02454`.
- **Canonical Carrier Reuse**: Imaginary quadratic fields and rings of integers are modeled directly on `QuadraticAlgebra ℚ ((-(a : ℤ)) : ℚ) 0` and `NumberField.RingOfIntegers` (`𝓞`) using `Mathlib` and `TauCeti` APIs (`Algebra.norm ℤ`, `NumberField.discr`, `Ideal.primesOver`, `ArithmeticFunction.sigma 0`, `TauCeti.heegnerNumbers`, `TauCeti.kroneckerSym`, `TauCeti.IsPrimaryEisenstein`, `TauCeti.BinaryQuadraticForm`, and cubic reciprocity in `TauCeti.NumberTheory.NumberField.Cyclotomic.Three`).
- **Formalization Notes**:
  - Throughout `arXiv:2208.02454v1`, $\mathbb{N}$ denotes the positive integers $\mathbb{Z}_{>0}$ (distinguished from $\mathbb{N}_0 = \{0, 1, 2, \dots\}$ in Eq. (3.5)). In Lean's `ℕ`, formulas involving positive divisors or $p$-adic valuations (`ncard_normSolutions_eq_mul_sum_divisors`, `ncard_quadFormSolutions_one`, `ncard_quadFormSolutions_two`, `ncard_quadFormSolutions_seven_of_four_dvd`, `ncard_quadFormSolutions_three_of_even`, `theoremA`) carry the hypothesis `hn : n ≠ 0`, while the $n = 0$ cardinalities (`|X(0, a)| = |Y(0, a)| = 1`) are proved separately in `Defs.lean`.
  - Minor symbol typos in the preprint text (such as `$X(a,27)$` for `$X(n,27)$` in Theorem A(V)(a) and Theorem 4.3(a), swapped arguments in `$X(7,n)$`/`$Y(7,n)$`/`$X(27,n)$`/`$Y(a,p^k)$` in proofs, `$G_v(\omega) = G_v(\omega)$` for `$G_v(\omega) = G_v(\omega^2)$` in Section 3.2, and `$\lambda_a$` for `$\omega$` in the proof of Theorem 4.3(c)) are formalized with their intended mathematical variables; the concrete coordinate swap in Example 3.7 is documented with compiling disproofs and exact repairs in `## Formalization Notes`.

## Module Architecture

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv-2208.02454.lean` | Umbrella re-exporting all formalization modules. |
| `Papers/arxiv-2208.02454/Defs.lean` | Representation sets $X(n, a)$ and norm fibers $Y(n, a)$, integral bases (`imagSqrt`, `imagHalfGen`), conjugation `imagConj`, unit counts, Heegner PID/UFD properties, inertness of $2$ for squarefree $a \equiv 3 \pmod{8}$, connecting map `quadFormToNorm`, and Lemma 3.5. |
| `Papers/arxiv-2208.02454/ModThreeBox.lean` | Mod-$3$ box `modThreeBoxFinset`, generating polynomials `modThreeFactorPoly` and `modThreeProdPoly`, remainder modulo $X^3 - 1$, and closed cardinality formulas (`three_mul_card_modThreeBoxFinset`, `card_modThreeBoxFinset_rat`). |
| `Papers/arxiv-2208.02454/CubicCriterion.lean` | Cubic residue predicate `IsCubicResidueMod`, third cyclotomic model on `QuadraticAlgebra ℚ (-3) 0`, unique primary Eisenstein associates, and Gauss's cubic criterion for $p = x^2 + 27y^2$ (Theorem 4.2). |
| `Papers/arxiv-2208.02454/NormCount.lean` | Discriminants and Kronecker splitting equivalences, multiplicativity of `normCountDivUnits`, prime-power norm counts, Proposition 2.1, Theorem 3.1 ($a = 1, 2$), Theorem 3.2 ($a = 7$), and concrete checks. |
| `Papers/arxiv-2208.02454/LargeHeegner.lean` | Lemma 3.3, Example 3.4 ($a = 11, p = 5$), `nonRepresentableQRPart`, Theorem 3.6 (Heegner $a \ge 11$), and Example 3.7 ($a = 11, n = 437805$) with exact solution set and coordinate-swap disproof. |
| `Papers/arxiv-2208.02454/Eisenstein.lean` | Theorem 4.1 ($a = 3$), connecting map `psi27To3`, `nonCubicResidueSplitPart`, and Theorem 4.3 ($a = 27$). |
| `Papers/arxiv-2208.02454/RepresentationCounts.lean` | Canonical bridges to `TauCeti.BinaryQuadraticForm`, Legendre squares, and `ZMod` cubes, Introduction Theorem A (`theoremA_partI`–`theoremA_partV`, `theoremA`), joint non-vacuity benchmarks across all regimes, and full Example 3.7 disproof. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1, Theorem A (`thmABC` I–V, lines 591–633) | `RepresentationCounts.lean` | `theoremA_partI`, `theoremA_partII`, `theoremA_partIII`, `theoremA_partIV`, `theoremA_partV`, `theoremA` |
| Section 1, Notation (`O_{-a}`, `\lambda_a`, `\overline{z}`, `N(z)`, `X(n,a)`, `Y(n,a)`, `\varphi_{n,a}`, lines 639–656) | `Defs.lean`, `RepresentationCounts.lean` | `quadFormSolutions`, `quadFormSolutionsFinset`, `normSolutions`, `normSolutionsFinset`, `imagSqrt`, `imagHalfGen`, `imagConj`, `mul_imagConj_eq_norm`, `exists_intCast_add_intCast_mul_imagSqrt`, `exists_intCast_add_intCast_mul_imagHalfGen`, `quadFormToNorm`, `mem_quadFormSolutions_iff_binaryQuadraticForm_eval` |
| Section 2, Kronecker splitting characterization (lines 658–661) | `NormCount.lean` | `discr_imagQuadField_of_mod_four_eq_three`, `discr_imagQuadField_of_mod_four_ne_three`, `kroneckerSym_discr_eq_zero_iff_mem_ramifiedPrimes`, `kroneckerSym_discr_eq_one_iff_ncard_primesOver_eq_two`, `kroneckerSym_discr_eq_neg_one_iff_inert` |
| Section 2, Proposition 2.1, Eq. (2.1), Eq. (2.2) (lines 663–703) and unit orders (line 673) | `Defs.lean`, `NormCount.lean` | `natCard_units_ringOfIntegers_neg`, `eq_one_or_neg_one_of_unit_ringOfIntegers_neg`, `normCountDivUnits`, `ncard_normSolutions_mul_of_coprime`, `isMultiplicative_normCountDivUnits`, `ncard_normSolutions_prime_pow`, `ncard_normSolutions_eq_mul_sum_divisors`, `ncard_normSolutions_eq_mul_sum_divisors_of_mod_four_eq_three` |
| Section 3, Eq. (3.1) (connecting map $\varphi_{n,a}$) and Theorem 3.1 (lines 710–723) | `Defs.lean`, `NormCount.lean` | `injective_quadFormToNorm`, `bijective_quadFormToNorm_of_mod_four_eq_one_or_two`, `ncard_quadFormSolutions_eq_ncard_normSolutions_of_mod_four_eq_one_or_two`, `kroneckerSym_neg_eight_eq_kroneckerSym_neg_two`, `ncard_quadFormSolutions_one`, `ncard_quadFormSolutions_two` |
| Section 3.1, Theorem 3.2 (lines 729–749) | `NormCount.lean` | `ncard_quadFormSolutions_seven_of_four_dvd`, `quadFormSolutions_seven_eq_empty_of_even_of_not_four_dvd`, `ncard_quadFormSolutions_seven_eq_zero_of_even_of_not_four_dvd`, `bijective_quadFormToNorm_seven_of_odd`, `ncard_quadFormSolutions_seven_of_odd` |
| Section 3.2, Lemma 3.3 (lines 753–758) | `LargeHeegner.lean` | `exists_sq_add_mul_sq_iff_prime_dvd_sub_one`, `exists_sq_add_mul_sq_iff_prime_dvd_sub_one_of_kroneckerSym` |
| Section 3.2, Example 3.4 ($a = 11, p = 5$, lines 759–762) | `LargeHeegner.lean` | `kroneckerSym_five_eleven`, `ncard_primesOver_five_eleven`, `five_eq_mul_halfGen_eleven`, `prime_factors_five_eleven`, `not_two_dvd_factors_five_eleven_sub_one`, `five_ne_sq_add_eleven_mul_sq` |
| Section 3.2, Lemma 3.5 (lines 763–768) | `Defs.lean` | `prime_two_ringOfIntegers_of_mod_eight_eq_three`, `bijective_quadFormToNorm_of_mod_eight_eq_three_of_even`, `ncard_quadFormSolutions_eq_ncard_normSolutions_of_mod_eight_eq_three_of_even` |
| Section 3.2, Theorem 3.6 (lines 770–781) and Eqns. (3.5)–(3.7) (lines 813–836) | `ModThreeBox.lean`, `LargeHeegner.lean`, `RepresentationCounts.lean` | `modThreeBoxFinset`, `modThreeFactorPoly`, `modThreeProdPoly`, `coeff_zero_modByMonic_modThreeProdPoly`, `modThreeProdPoly_eq_mul_X_pow_three_sub_one_add`, `three_mul_card_modThreeBoxFinset`, `card_modThreeBoxFinset_rat`, `nonRepresentableQRPart`, `nonRepresentableQRPart_eq_prod_quadraticResidue`, `ncard_quadFormSolutions_eq_ncard_normSolutions_of_heegner_ge_eleven_of_even`, `ncard_quadFormSolutions_of_heegner_ge_eleven_of_odd` |
| Section 3.2, Example 3.7 ($a = 11, n = 437805$, lines 784–793; see `## Formalization Notes`) | `ModThreeBox.lean`, `LargeHeegner.lean`, `RepresentationCounts.lean` | `card_modThreeBoxFinset_example`, `nonRepresentableQRPart_437805_11`, `sigma_zero_9315`, `ncard_normSolutions_437805_11`, `ncard_quadFormSolutions_437805_11`, `not_mem_quadFormSolutions_437805_11_78_609`, `quadFormSolutions_437805_11_eq`, `not_mem_quadFormSolutions_437805_11_displayed_pairs` |
| Section 4, Theorem 4.1 (lines 842–860) | `Eisenstein.lean` | `ncard_quadFormSolutions_three_of_even`, `three_mul_ncard_quadFormSolutions_three_of_odd`, `ncard_quadFormSolutions_three_of_odd` |
| Section 4, Primary Eisenstein primes (line 862) and Theorem 4.2 (lines 864–875) | `CubicCriterion.lean` | `IsCubicResidueMod`, `eisensteinOmegaField`, `eisensteinOmega`, `existsUnique_associated_isPrimaryEisenstein_of_not_dvd_three`, `exists_sq_add_twentySeven_mul_sq_iff_isCubicResidueMod_two`, `isCubicResidueMod_two_iff_primary_dvd_sub_one`, `exists_sq_add_twentySeven_mul_sq_iff_primary_dvd_sub_one`, `prime_eq_sq_add_twentySeven_mul_sq_tfae` |
| Section 4, Theorem 4.3 and Eq. (4.1) (lines 877–932) | `Eisenstein.lean`, `RepresentationCounts.lean` | `psi27To3`, `injective_psi27To3`, `mem_range_psi27To3_iff`, `nine_dvd_of_three_dvd_of_nonempty_quadFormSolutions_twentySeven`, `ncard_quadFormSolutions_twentySeven_of_nine_dvd`, `nonCubicResidueSplitPart`, `nonCubicResidueSplitPart_eq_prod_zmod`, `ncard_quadFormSolutions_twentySeven_of_not_three_dvd_of_even`, `ncard_quadFormSolutions_twentySeven_of_coprime_six` |
