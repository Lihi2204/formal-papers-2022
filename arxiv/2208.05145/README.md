# Reverse Engineered Diophantine Equations over $\mathbb{Q}$ (`arXiv:2208.05145v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Katerina Santicola, *Reverse engineered Diophantine equations over
$\mathbb{Q}$* (`arXiv:2208.05145v1`).

Given a commutative ring $R$, let $\mathcal{P}_R = \{y^n : y \in R,\; n \ge 2\}$ (`perfectPowers`)
be the set of perfect powers in $R$. Answering Samir Siksek's questions over $\mathbb{Z}$ and
$\mathbb{Q}$, Santicola records Stevan Gajović's elementary Lebesgue-based polynomial construction
over $\mathbb{Z}$ (`Question 1`) and proves (`Theorem 3`, resolving `Question 2` in the stronger
integer-coefficient form) that for every finite subset $S \subseteq \mathcal{P}_{\mathbb{Q}}$ of
rational perfect powers there exists $f \in \mathbb{Z}[X]$ such that
$$f(\mathbb{Q}) \cap \mathcal{P}_{\mathbb{Q}} = S.$$

## Source & Attribution

- **Title**: *Reverse Engineered Diophantine Equations over $\mathbb{Q}$*
- **Author(s)**: Katerina Santicola
- **Copyright**: Copyright © 2022 Katerina Santicola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.05145 (`arXiv:2208.05145v1`); DOI: https://doi.org/10.5802/jtnb.1268; arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Layout

### Shared `PaperLib.NumberTheory.Diophantine` Modules

- `PaperLib/NumberTheory/Diophantine/PerfectPowers.lean`: canonical predicate `IsPerfectPower`
  and set `perfectPowers` on any `Monoid`, reduced-fraction perfect-power characterizations over
  $\mathbb{Q}$, cast equivalences $\mathbb{Z} \leftrightarrow \mathbb{Q}$, and dyadic
  non-perfect-power lemmas (`2 ∉ perfectPowers ℚ` and `-2 ^ (2 ^ κ) ∉ perfectPowers ℚ` for
  `κ ≥ 1`).
- `PaperLib/NumberTheory/Diophantine/BinaryRecurrencePowers.lean`: proof under standard Lean
  axioms of the Pethő–Shorey–Stewart theorem on perfect powers in non-degenerate binary linear
  recurrences $a \alpha^t + b \beta^t = y^n$ via Kunrui Yu's $p$-adic linear forms in logarithms and
  number-field $S$-unit finiteness, specialized to $\gamma - 2^t \in \mathcal{P}_{\mathbb{Q}}$
  (`Theorem 5` and the finiteness core of `Lemma 6`).
- `PaperLib/NumberTheory/Diophantine/QuarticDescent.lean`: proofs under standard Lean axioms of
  Lebesgue's theorem $x^2 + 1 = y^n \iff (x = 0 \wedge (y = 1 \vee (\mathrm{Even}\;n \wedge y = -1)))$
  ($n \ge 2$), Fermat's infinite descents on $x^4 - 3 y^4 = z^2$ and $a^2 + b^4 = c^4$ (and
  $4 \mid n$), and Lucas's cubic-quartic descent on $A^4 + B^4 = C^3$.
- `PaperLib/NumberTheory/Diophantine/GeneralizedFermat.lean`: canonical `megatheorem`
  `PaperLib.Int.sq_add_pow_four_ne_pow` ($a^2 + b^4 \neq c^n$ for coprime nonzero integers $a, b$
  and $n \ge 4$), its `@[megatheorem_corollary]` quartic power-sum classifications for
  $A^4 + B^4 = 2 C^n$ (`Corollary 7`) and $A^4 + B^4 = C^n$ (`Corollary 8`), and standard Lean
  axioms coprimality, base-case, and hypothesis-sharpness theorems.

### Paper Modules (`Papers/arxiv_2208_05145`)

All declarations in `Papers/arxiv_2208_05145/` live strictly inside `namespace Papers.arxiv_2208_05145`:

- `Papers/arxiv_2208_05145/Preliminaries.lean`: recalls of Lebesgue's equation (2), `Theorem 4`,
  `Theorem 5`, `Corollary 7`, and `Corollary 8`; Gajović's explicit polynomial $f_S(X) = g_S(X)
  h_S(X) \in \mathbb{Z}[X]$ answering `Question 1`
  (`exists_int_polynomial_range_eval_inter_perfectPowers_eq`), the witness $S = \{-8, 0, 1, 9\}$
  (`range_eval_gajovicPoly_witness`), and the canonical threshold `santicolaThreshold`
  ($\gamma \mapsto D(\gamma)$) for `Lemma 6` with witness `one_le_santicolaThreshold_nine_div_four`.
- `Papers/arxiv_2208_05145/Section3Setup.lean`: Santicola's Section 3 construction
  (`santicolaExp`, `santicolaRootPoly`, `santicolaNonzeroRoots`, `santicolaKappa`, `santicolaShift`,
  `santicolaFactor`, `santicolaAux`, `santicolaPoly`), reduced-fraction arithmetic (`santicolaProdA`,
  `santicolaRedB`, `santicolaRedW`), cleared-denominator evaluation identities, and `Lemma 9`
  (`not_dvd_den_of_odd_prime_dvd_santicolaRedB_pow_add`, `exists_pow_two_eq_gcd_santicolaRedB_pow_add`).
- `Papers/arxiv_2208_05145/MainTheorem.lean`: `Lemma 10` (`santicolaRedB_pow_add_ne_two`), `Lemma 11`
  (`santicolaRedB_eq_zero_of_aeval_eq_zero`), the odd-prime valuation divisibility step
  (`exists_odd_pow_or_two_mul_pow_santicolaRedB_pow_add`), `Theorem 3`
  (`range_aeval_santicolaPoly_inter_perfectPowers`,
  `exists_int_polynomial_range_aeval_inter_perfectPowers_eq`,
  `exists_int_polynomial_range_eval_map_inter_perfectPowers_eq`), `Question 2`
  (`exists_rat_polynomial_range_eval_inter_perfectPowers_eq`), and the non-integer rational
  witness $S = \{-8/27, 0, 1, 9/4\}$ (`range_aeval_santicolaPoly_witness`).

## Source-to-Lean Correspondence

| Source item (`arXiv:2208.05145v1`) | Lean declaration(s) in `Papers.arxiv_2208_05145` | Axiom footprint |
| :--- | :--- | :--- |
| Lebesgue's equation (2) (Section 1) | `sq_add_one_eq_pow_iff` | Standard Lean axioms |
| Question 1 & Gajović's polynomial (Section 1) | `gajovicFactor`, `gajovicAux`, `gajovicPoly`, `mem_of_isPerfectPower_eval_gajovicPoly`, `isPerfectPower_eval_gajovicPoly_iff`, `range_eval_gajovicPoly_inter_perfectPowers`, `exists_int_polynomial_range_eval_inter_perfectPowers_eq`, `range_eval_gajovicPoly_witness` | Standard Lean axioms |
| Question 2 & equation (3) (Section 1) | `exists_rat_polynomial_range_eval_inter_perfectPowers_eq` | Standard Lean axioms + `PaperLib.Int.sq_add_pow_four_ne_pow` |
| Theorem 3 (Section 1 & Section 3) | `santicolaPoly`, `mem_of_isPerfectPower_aeval_santicolaPoly`, `isPerfectPower_aeval_santicolaPoly_iff`, `range_aeval_santicolaPoly_inter_perfectPowers`, `exists_int_polynomial_range_aeval_inter_perfectPowers_eq`, `exists_int_polynomial_range_eval_map_inter_perfectPowers_eq`, `range_aeval_santicolaPoly_witness` | Standard Lean axioms + `PaperLib.Int.sq_add_pow_four_ne_pow` |
| Theorem 4 (Ellenberg et al., Section 1) | `sq_add_pow_four_ne_pow`, `sq_add_pow_four_ne_pow_of_gcd_eq_one` | Standard Lean axioms + `PaperLib.Int.sq_add_pow_four_ne_pow` |
| Theorem 5 (Pethő–Shorey–Stewart, Section 1) | `finite_setOf_isPerfectPower_mul_pow_add_mul_pow`, `exists_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow`, `exists_int_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow` | Standard Lean axioms |
| Lemma 6 (Section 2) | `santicolaThreshold`, `le_santicolaThreshold_of_isPerfectPower`, `not_isPerfectPower_sub_two_pow_of_santicolaThreshold_lt`, `not_mem_perfectPowers_sub_two_pow_of_santicolaThreshold_lt`, `not_isPerfectPower_sub_two_zpow_of_santicolaThreshold_lt`, `not_mem_perfectPowers_sub_two_zpow_of_santicolaThreshold_lt`, `exists_threshold_not_mem_perfectPowers_sub_two_pow`, `exists_int_threshold_not_mem_perfectPowers_sub_two_zpow`, `one_le_santicolaThreshold_nine_div_four` | Standard Lean axioms |
| Corollary 7 (Section 2) | `eq_pm_one_of_pow_four_add_pow_four_eq_two_mul_pow`, `pow_four_add_pow_four_eq_two_mul_pow_iff` | Standard Lean axioms + `PaperLib.Int.sq_add_pow_four_ne_pow` |
| Corollary 8 (Section 2) | `eq_zero_pm_one_of_pow_four_add_pow_four_eq_pow`, `pow_four_add_pow_four_eq_pow_iff` | Standard Lean axioms + `PaperLib.Int.sq_add_pow_four_ne_pow` |
| Section 3 construction (equations (4)–(13)) | `santicolaExp`, `santicolaRootPoly`, `santicolaNonzeroRoots`, `santicolaKappa`, `santicolaShift`, `santicolaFactor`, `santicolaAux`, `santicolaPoly`, `santicolaProdA`, `santicolaRedB`, `santicolaRedW`, `aeval_santicolaFactor_mul_pow_santicolaRedW`, `aeval_santicolaAux_mul_den_mul_pow_santicolaRedW` | Standard Lean axioms |
| Lemma 9 (Section 3) | `not_dvd_den_of_odd_prime_dvd_santicolaRedB_pow_add`, `exists_pow_two_eq_gcd_santicolaRedB_pow_add` | Standard Lean axioms |
| Lemma 10 (Section 3) | `santicolaRedB_pow_add_ne_two` | Standard Lean axioms |
| Lemma 11 (Section 3) | `santicolaRedB_eq_zero_of_aeval_eq_zero` | Standard Lean axioms |
| Odd-prime valuation step (Section 3) | `exists_odd_pow_or_two_mul_pow_santicolaRedB_pow_add` | Standard Lean axioms |

## Formalization Notes

- The effectively computable constants $C(a, b, \alpha, \beta)$ in Theorem 5 and $D(\gamma)$ in
  Lemma 6 are formalized classically via `noncomputable` existence (`santicolaThreshold`).
- Theorem 4, Corollaries 7–8, Theorem 3, and Question 2 depend on the single published `PaperLib`
  megatheorem `PaperLib.Int.sq_add_pow_four_ne_pow` (Bruin 1999; Ellenberg 2004;
  Bennett–Ellenberg–Ng 2010), while Lebesgue's equation, Gajović's construction, Pethő–Shorey–Stewart
  (Theorem 5), Lemma 6, and Lemmas 9–11 are proved under standard Lean axioms only.
