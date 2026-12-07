# On Bi-Variate Poly-Bernoulli Polynomials (`arXiv:2211.09278`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Claudio Pita-Ruiz, *On bi-variate poly-Bernoulli polynomials*,
*Communications in Mathematics* **31** (2023), Issue 1, 179–196 (`arXiv:2211.09278`,
`arXiv:2211.09278v2`; DOI: `10.46298/cm.10327`).

## Formalization Notes

Source file: `CiM_760_Pita_Ruiz.tex` (`arXiv:2211.09278`,
`arXiv:2211.09278v2`; Claudio Pita-Ruiz, *On bi-variate poly-Bernoulli polynomials*,
*Communications in Mathematics* **31** (2023), Issue 1, 179–196).

All sections of `CiM_760_Pita_Ruiz.tex` are mathematically sound; we record two minor index/sum
typographical discrepancies in displayed specializations in Section 4, together with concrete
counterexamples to the literally printed expressions and the corresponding repaired Lean theorems.

### 1. Section 4, equation `(4.51)` (`CiM_760_Pita_Ruiz.tex`, lines 689–691)

- **Printed statement**: Specializing Proposition 4.1 (equation `(4.3)`) to
  $q = 1$, line 691 writes
  $$-\sum_{l=0}^{p_1 + p_2} S_{1, x_1}^{1, x_2, p_2}(p_1, k)\, (-1)^l l!
    \left(\frac{l + 1}{(l + 2)^k} - \frac{l}{(l + 1)^k}\right),$$
  with the order parameter $k$ in the second argument of $S_{1, x_1}^{1, x_2, p_2}(p_1, \cdot)$ in
  place of the summation index $l$ (the analogous index slip $k \leftrightarrow l$ also appears in
  the intermediate proof display `(4.4)` on lines 639–641, whereas Proposition 4.1
  itself in `(4.3)` and the $q = 2$ specialization `(4.6)` correctly write
  $S_{1, x_1}^{1, x_2, p_2}(p_1, l)$).
- **Counterexample (`Papers.arxiv_2211_09278.erratum_eq_4_51_counterexample` in
  `Papers/arxiv_2211_09278/Recurrences.lean`)**: On the non-degenerate positive rational
  parameters $(p_1, p_2, k, x_1, x_2) = (1, 1, 1, 1, 2)$, the left-hand side
  $-x_1 B_{1, 1}^{(1)}(1, 2) + B_{2, 1}^{(1)}(1, 2)$ equals $-1/2$, whereas the literally printed
  right-hand side with $S_{1, 1}^{1, 2, 1}(1, 1)$ evaluates to $-2 \neq -1/2$ (further witnessed
  at $(1, 0, 1, 0, 0)$ with $1/6 \neq -1/3$ and $(1, 1, 0, 0, 0)$ with $-1 \neq 0$).
- **Amended statement (`Papers.arxiv_2211_09278.prop4_2_q_one` in
  `Papers/arxiv_2211_09278/Recurrences.lean`)**: Replacing $S_{1, x_1}^{1, x_2, p_2}(p_1, k)$ by
  $S_{1, x_1}^{1, x_2, p_2}(p_1, l)$ yields the exact identity for all $k \in \mathbb{Z}$,
  $p_1, p_2 \in \mathbb{N}$, and $x_1, x_2 \in R$.

### 2. Section 4, 3-variable item `(b)` (`CiM_760_Pita_Ruiz.tex`, lines 981–988)

- **Printed statement**: In the 3-variable counterpart of Proposition 4.2 (equation
  `(4.1)`), the fourth displayed expression on lines 986–988 writes
  $$\sum_{j_1=0}^{p_1} \sum_{j_2=0}^{p_2} \sum_{j_3=0}^{p_3}
    \binom{p_1}{j_1} \binom{p_2}{j_2} \binom{p_3}{j_3}
    (x_1 + q)^{p_1 - j_1} (x_2 + q)^{p_2 - j_2} (x_3 + q)^{p_3 - j_3}
    S(j_1 + j_2 + j_3, l)\, \frac{(-1)^l (l + q)!}{(l + q + 1)^k},$$
  omitting the outer summation $\sum_{l=0}^{p_1 + p_2 + p_3}$ that precedes the triple sum in the
  parallel 3-variable item `(a)` on line 976 (and in the 2-variable specialization `(4.22)` on
  line 827), leaving the index $l$ unsummed.
- **Counterexample (`Papers.arxiv_2211_09278.erratum_trivar_b_unsummed_counterexample` in
  `Papers/arxiv_2211_09278/TrivariateIdentities.lean`)**: At the non-degenerate positive rational
  parameters $(k, p_1, p_2, p_3, q, x_1, x_2, x_3) = (1, 1, 1, 1, 1, 1, 2, 3)$, the unsummed
  triple-sum expression fails to equal the common value of the three generalized recurrence sums in
  item `(b)` for every single $l \in \mathbb{N}$.
- **Amended statement (`Papers.arxiv_2211_09278.trivar_prop4_1` in
  `Papers/arxiv_2211_09278/TrivariateIdentities.lean`)**: Restoring the outer summation
  $\sum_{l=0}^{p_1 + p_2 + p_3}$ yields the exact 4-way identity over any commutative
  $\mathbb{Q}$-algebra $R$.

## Source & Attribution

- **Title**: *On bi-variate poly-Bernoulli polynomials*
- **Author(s)**: Claudio Pita-Ruiz
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2211.09278 (`arXiv:2211.09278`); DOI: https://doi.org/10.46298/cm.10327; Communications in Mathematics, Volume 31 (2023), Issue 1 (November 22, 2022) cm:10327
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate formulas, numbered equations, propositions, theorems, corollaries, and
$3$-variable / $n$-variable extensions in Sections 1–4 of `CiM_760_Pita_Ruiz.tex`
(`arXiv:2211.09278v2`) are formalized in `namespace Papers.arxiv_2211_09278` over arbitrary
commutative $\mathbb{Q}$-algebras $R$ (`[CommRing R] [Algebra ℚ R]`), proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems
and zero conditional conjecture hypotheses.

Canonical upstream carriers reused include `Nat.stirlingFirst` and `Nat.stirlingSecond`
(`Mathlib.Combinatorics.Enumerative.Stirling`), `_root_.bernoulli` and `Polynomial.bernoulli`
(`Mathlib.NumberTheory.BernoulliPolynomials`), `Polynomial`, `MvPolynomial`, `Polynomial.hasseDeriv`,
and `ascPochhammer` (`Mathlib`), as well as `Bernoulli.intPolyBernoulli`, `Bernoulli.polyBernoulli`,
and `Polynomial.polyBernoulli` (`PaperLib.NumberTheory.BernoulliPolynomial`). Two minor
typographical index/summation slips in Section 4 specializations (`(4.51)` and 3-variable item
`(b)`) are documented with concrete counterexamples and amended statements in
`## Formalization Notes`.

## Module Map

- **`Papers/arxiv_2211_09278.lean`** (`Papers.arxiv_2211_09278`): Top-level umbrella re-exporting
  all modules of the formalization.
- **`Papers/arxiv_2211_09278/GenStirling.lean`**: Section 1 and Section 4 generalized Stirling
  numbers of the second kind (`genStirlingSecond`, `intGenStirlingSecond`, `uniGenStirlingSecond`,
  `multiGenStirlingSecond`), defining falling-Pochhammer / binomial expansions and uniqueness
  (`pow_mul_pow_eq_sum_genStirlingSecond`, `genStirlingSecond_unique`,
  `prod_add_pow_eq_sum_multiGenStirlingSecond`), shift formulas (`genStirlingSecond_shift`),
  expansions via `Nat.stirlingSecond` and `Nat.stirlingFirst`
  (`factorial_mul_genStirlingSecond_eq_sum_stirlingSecond`,
  `genStirlingSecond_eq_sum_stirlingFirst_stirlingSecond`), unit-shift identity
  (`genStirlingSecond_add_one`), and triangular recurrence (`genStirlingSecond_succ_right`,
  `intGenStirlingSecond_succ_right`).
- **`Papers/arxiv_2211_09278/PolyBernoulliBivar.lean`**: Section 2 and Section 4 poly-Bernoulli
  numbers and univariate, bi-variate, $3$-variable, and $n$-variable poly-Bernoulli polynomials
  (`polyBernoulliNum`, `polyBernoulliUni`, `polyBernoulliUniPoly`, `polyBernoulliBivar`,
  `polyBernoulliBivarPoly`, `polyBernoulliMulti`, `polyBernoulliMultiPoly`, `polyBernoulliTrivar`),
  Bayad–Hamahata explicit power-sum formula (`polyBernoulliUni_eq_sum_binom_pow`), bridges to
  `Bernoulli.intPolyBernoulli`, `_root_.bernoulli`, and `Polynomial.bernoulli`, Worpitzky formulas
  (`bernoulli_eq_sum_stirlingSecond`, `aeval_bernoulli_eq_sum_stirlingSecond`), partial derivatives
  (`pderiv_zero_polyBernoulliBivarPoly`, `pderiv_one_polyBernoulliBivarPoly`), addition and binomial
  formulas (`polyBernoulliBivar_add`, `polyBernoulliBivar_add_one`), and closed evaluations at
  orders $k = 0$ and $k = -1$ (`sum_genStirlingSecond_mul_factorial_add`,
  `polyBernoulliBivar_zero_left`, `polyBernoulliBivar_neg_one_left`).
- **`Papers/arxiv_2211_09278/PolynomialTransfer.lean`**: Section 3 polynomial identity transfer
  (Theorem 3.1: `polyBernoulli_of_polynomial_eq`, `polyBernoulli_of_forall_eval_eq`,
  `polyBernoulli_of_infinite_eval_eq`) proved via Hasse-derivative coefficient transfer
  (`sum_choose_pow_sub_eq_of_polynomial_eq`) and generalized Stirling expansions, its $k = 1$
  Bernoulli specialization (`bernoulli_of_polynomial_eq`), two-variable umbral transfer on
  `MvPolynomial (Fin 2) R` (`bivarPolyBernoulli_of_mvPolynomial_eq`), and univariate addition,
  symmetry, and forward-difference binomial identities (`sum_choose_polyBernoulliUni_mul_num`,
  `sum_choose_polyBernoulliUni_mul_num_symm`, `sum_choose_sub_polyBernoulliUni_mul_bernoulli`).
- **`Papers/arxiv_2211_09278/ProductIdentities.lean`**: Section 3 bivariate product and shift
  identities obtained via umbral transfer: Stirling-number product chains
  (`sum_choose_polyBernoulliUni_stirlingSecond_chain`), triple-product poly-Bernoulli and classical
  Bernoulli chains (`sum_choose_polyBernoulliUni_triple_eq`,
  `sum_choose_polyBernoulliNum_mul_uni_param_chain`, `sum_choose_bernoulli_triple_chain`),
  odd-degree vanishing (`sum_choose_neg_one_pow_mul_bernoulli_eq_zero`), factorial--Stirling chains
  (`sum_choose_polyBernoulliUni_stirlingSecond_factorial_chain`), the order-$1$ integer-shift
  difference formula (`polyBernoulliBivar_add_natCast_sub_one_left`), and the six-way shifted
  product chain (`sum_choose_sub_polyBernoulliUni_mul_bernoulli_six_chain`).
- **`Papers/arxiv_2211_09278/Recurrences.lean`**: Section 4 recursive rational coefficients
  `recurrenceR`, the first generalized recurrence (Proposition 4.1: `prop4_2`,
  `prop4_2_q_one`, `prop4_2_q_two`), univariate-shifted specializations (`prop4_2_eq_sum_uni`,
  `prop4_2_eq_sum_uni_self`, `prop4_2_eq_sum_uni_zero`), Carlitz's identity (`carlitz_identity`,
  `polyBernoulliBivar_one_zero_eq`, `prop4_2_one_zero_one`, `prop4_2_one_zero_one_explicit`), and
  closed evaluations at orders $k = 0$ and $k = -1$ (`prop4_2_zero_order`, `prop4_2_neg_one_order`).
- **`Papers/arxiv_2211_09278/SecondRecurrence.lean`**: Section 4 second generalized recurrence
  (Proposition 4.2: `prop4_1`, `prop4_1_hasseDeriv`), specializations at $(0, 1)$ and
  $(1, 0)$ via unsigned Stirling numbers of the first kind and Carlitz's identity
  (`prop4_1_zero_one`, `prop4_1_zero_one_explicit`, `prop4_1_zero_one_order_one`,
  `prop4_1_zero_one_order_one_explicit`), the adjacent index-difference relation
  (`polyBernoulliBivar_succ_snd_sub_succ_fst`), and the binomial index-shift proposition and
  corollaries (`sum_choose_neg_one_pow_polyBernoulliBivar`, `sum_choose_sub_pow_polyBernoulliBivar`,
  `prop_index_shift_bivar`, `sum_choose_sub_pow_polyBernoulliBivar_zero_fst`,
  `sum_choose_sub_pow_polyBernoulliUni_via_index_shift`,
  `sum_choose_neg_one_pow_polyBernoulliBivar_zero_zero`).
- **`Papers/arxiv_2211_09278/TrivariateIdentities.lean`**: Sign-convention bridges to
  `Bernoulli.polyBernoulli` and `Polynomial.polyBernoulli`
  (`polyBernoulliNum_natCast_eq_neg_one_pow_mul_polyBernoulli`, `polyBernoulliUniPoly_natCast_eq`),
  single-axis multivariate reduction (`polyBernoulliMulti_update_zero`,
  `polyBernoulliMulti_one_update_zero`), coordinate permutation symmetry (`polyBernoulliMulti_perm`),
  bivariate reduction (`polyBernoulliTrivar_eq_sum_bivar`), and the four $3$-variable recurrence and
  index-shift families at the end of Section 4 (`trivar_prop4_2`, `trivar_prop4_1`,
  `trivar_alt_index_shift`, `trivar_sub_pow_index_shift`, plus $n$-variable index-shift theorems
  `polyBernoulliMulti_alt_index_shift` and `polyBernoulliMulti_sub_pow_index_shift`).
