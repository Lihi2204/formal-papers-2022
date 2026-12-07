# Some Identities and Properties on Degenerate Stirling Numbers (`arXiv:2201.07431v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, generating-function expansions, lemmas, and
theorems in *"Some identities and properties on degenerate Stirling numbers"* by Taekyun Kim and
Dae San Kim (`arXiv:2201.07431v1`).

## Formalization Notes

The notes below record statement discrepancies observed while formalizing the compiled LaTeX source
`main.tex` of Taekyun Kim and Dae San Kim, *"Some identities and
properties on degenerate Stirling numbers"*, `arXiv:2201.07431v1`.

*(Note on equation numbering: equation numbers below refer to the compiled equation numbers `(1)`–`(60)` in `arXiv:2201.07431v1`.)*

### 1. Theorem 13 (`main.tex`, lines 500–504, `arXiv:2201.07431v1`)

- **Compiled statement**: For $n, p \in \mathbb{Z}$ with $n \ge p \ge 0$,
  $$(-1)^n S_{2, -\lambda}(n, p) = \sum_{k=p}^n L(n, k) (-1)^k S_{2, \lambda}(n, k).$$
- **Note**: On line 496 of compiled Equation `(56)`, the generating-function
  expansion reads
  $\sum_{k=p}^{\infty} L(k, p) (-1)^k \sum_{n=k}^{\infty} S_{2, \lambda}(n, k) \frac{t^n}{n!}$.
  When interchanging the order of summation on line 497 and stating Theorem 13 on line 503, the
  Lah coefficient $L(k, p)$ is printed as $L(n, k)$ (so the right-hand side depends on $p$ only
  through the lower summation limit). Ten lines later, compiled Equation `(58)`
  (`main.tex`, line 514) writes the intended left-hand side
  $\sum_{k=p}^n L(k, p) (-1)^k S_{2, \lambda}(n, k)$ and combines it with Theorem 13 to deduce
  Theorem 14.
- **Counterexample under standing assumptions**: Take $\lambda = 1 \in \mathbb{R}$, $n = 2$, and
  $p = 1$ (satisfying $n \ge p \ge 0$). Since $(x)_{2, -1} = x(x + 1) = (x)_2 + 2(x)_1$ and
  $(x)_{2, 1} = (x)_2$, we have $S_{2, -1}(2, 1) = 2$, $S_{2, 1}(2, 1) = 0$, and
  $S_{2, 1}(2, 2) = 1$, with $L(2, 2) = 1$. Thus $(-1)^2 S_{2, -1}(2, 1) = 2$, whereas the
  printed right-hand side evaluates to
  $L(2, 1)(-1)^1 S_{2, 1}(2, 1) + L(2, 2)(-1)^2 S_{2, 1}(2, 2) = 0 + 1 = 1 \neq 2$. Verified in
  `Ring.neg_one_pow_mul_kimDegStirlingSecond_neg_ne_sum_lahNumber`
  (`Papers/arxiv-2201.07431/LaguerreAndLah.lean`).
- **Formalized statement**: Replacing $L(n, k)$ by $L(k, p)$ gives, for all $n \ge p \ge 0$,
  $$(-1)^n S_{2, -\lambda}(n, p) = \sum_{k=p}^n L(k, p) (-1)^k S_{2, \lambda}(n, k),$$
  formalized and proved over any commutative ring in
  `Ring.neg_one_pow_mul_kimDegStirlingSecond_neg`
  (`Papers/arxiv-2201.07431/LaguerreAndLah.lean`).

### 2. Compiled Equations (53)–(54) (`main.tex`, lines 479–485, `arXiv:2201.07431v1`)

- **Compiled statement**: Compiled Equation `(53)` writes
  $\langle x \rangle_n = \sum_{k=0}^n {n \brack k}_\lambda (x)_{k, \lambda}$ by citing compiled
  Equation `(25)`, and compiled Equation `(54)` concludes that for
  $n \ge l \ge 0$,
  $$L(n, l) = \sum_{k=l}^n {n \brack k}_\lambda S_{2, \lambda}(k, l).$$
- **Note**: Compiled Equation `(25)` (`main.tex`, line 225) expands
  $\langle x \rangle_n$ in the degenerate rising-factorial basis
  $\langle x \rangle_{k, \lambda} = (x)_{k, -\lambda}$ rather than the falling-factorial basis
  $(x)_{k, \lambda}$. Expanding
  $\langle x \rangle_{k, \lambda} = (x)_{k, -\lambda} = \sum_{l=0}^k S_{2, -\lambda}(k, l) (x)_l$
  negates the parameter $\lambda$ in one of the two Stirling factors.
- **Counterexample under standing assumptions**: Take $\lambda = 1 \in \mathbb{R}$, $n = 2$, and
  $l = 1$ (satisfying $n \ge l \ge 0$). Then $L(2, 1) = 2$, while ${2 \brack 1}_1 = 0$,
  ${2 \brack 2}_1 = 1$, $S_{2, 1}(1, 1) = 1$, and $S_{2, 1}(2, 1) = 0$, so
  $\sum_{k=1}^2 {2 \brack k}_1 S_{2, 1}(k, 1) = 0 \neq 2$ (and at $x = 2$,
  $\langle 2 \rangle_2 = 6 \neq 2 = \sum_{k=0}^2 {2 \brack k}_1 (2)_{k, 1}$). Verified in
  `Ring.lahNumber_ne_sum_kimDegUnsignedStirlingFirst_mul` and
  `Ring.eval_ascPochhammer_ne_sum_kimDegUnsignedStirlingFirst_mul`
  (`Papers/arxiv-2201.07431/LaguerreAndLah.lean`).
- **Formalized statement**: For all $n \ge l \ge 0$,
  $$L(n, l) = \sum_{k=l}^n {n \brack k}_\lambda S_{2, -\lambda}(k, l)
            = \sum_{k=l}^n {n \brack k}_{-\lambda} S_{2, \lambda}(k, l),$$
  formalized and proved over any commutative ring in
  `Ring.lahNumber_eq_sum_kimDegUnsignedStirlingFirst_mul_neg` and
  `Ring.lahNumber_eq_sum_neg_kimDegUnsignedStirlingFirst_mul` (together with the polynomial
  identities `Polynomial.ascPochhammer_eq_sum_kimDegUnsignedStirlingFirst_mul_neg` and
  `Polynomial.ascPochhammer_eq_sum_neg_kimDegUnsignedStirlingFirst_mul` in
  `Papers/arxiv-2201.07431/LaguerreAndLah.lean`).

## Source & Attribution

- **Title**: *Some identities and properties on degenerate Stirling numbers*
- **Authors**: Taekyun Kim and Dae San Kim
- **Copyright**: Copyright © 2022 Taekyun Kim and Dae San Kim (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2201.07431v1 (formalized version: `arXiv:2201.07431v1`, submitted 2022-01-19)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under CC BY 4.0 without warranties of any kind (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2201.07431.lean` and `Papers/arxiv-2201.07431/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2201.07431v1`, translating and formalizing the mathematical definitions, statements, and proofs in Lean 4 (including statement repairs documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, generating-function identity, lemma, and theorem in Sections 1 and 2 of the
compiled preprint `arXiv:2201.07431v1` is formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems, custom axioms, or
conditional open-conjecture hypotheses are used, and no sections are omitted.

Routine domain hypotheses required by standard analysis and non-truncated arithmetic are stated
explicitly where expressions divide by $\lambda$ (`lam ≠ 0` in compiled Equation `(8)` and
Theorem 7) or by $1 + \lambda x$ (`1 + lam * x ≠ 0` in compiled Equations `(49)` and `(51)` and
Theorem 11), differentiate real powers (`0 < x` and `0 < 1 + lam * x` in the Rodrigues formulas of
compiled Equations `(7)` and `(48)`), or sum power series analytically (`|t| < 1` and radius bounds
on `HasSum` expansions). Two typographical index/sign discrepancies in compiled Section 2
(Theorem 13 and compiled Equations `(53)`–`(54)`) are documented in `## Formalization Notes`
alongside concrete counterexamples on $\mathbb{R}$ and proofs of the sharp amended identities.

## Section-to-Module Mapping

| Paper Section / Compiled Results (`arXiv:2201.07431v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv-2201.07431.lean` | Re-exports all four modules below |
| Section 1 (Eqs. `(1)`–`(3)`, `(5)`–`(6)`, `(8)`–`(10)`) & Section 2 (Eqs. `(17)`–`(18)`, `(25)`–`(26)`, `(38)`, `(45)`, `(49)`, **Lemma 12**) | `Papers/arxiv-2201.07431/Defs.lean` | `Ring.kimDegAscFactorial`, `Polynomial.kimDegAscPochhammer`, `Ring.kimDegStirlingFirst`, `Ring.kimDegStirlingSecond`, `Ring.kimDegUnsignedStirlingFirst`, `Ring.kimDegRStirlingSecond`, `Polynomial.kimDegBell`, `Ring.kimDegBellPoly`, `Ring.kimDegBell`, `Ring.kimDegGenLaguerre`, `Real.kimDegLog`, `Real.hasSum_kimDegLog_one_add`, `Ring.kimDegStirling_inversion_iff` |
| Section 1 (Eqs. `(4)`, `(8)`, `(11)`–`(12)`) & Section 2 (Eq. `(15)`, **Theorem 1**, Eqs. `(19)`, `(21)`, `(23)`, **Theorem 2**, Eq. `(44)`, **Theorem 10**) | `Papers/arxiv-2201.07431/GeneratingSeries.lean` | `PowerSeries.lahSeries`, `PowerSeries.kimDegLogOneAdd`, `PowerSeries.kimDegStirlingSecondSeries`, `PowerSeries.kimDegStirlingFirstSeries`, `PowerSeries.kimDegRStirlingSecondSeries`, `PowerSeries.kimDegBellSeries`, `Real.hasSum_kimDegStirlingSecond_div_factorial`, `Real.hasSum_kimDegStirlingFirst_div_factorial`, `Ring.sum_choose_mul_kimDegStirlingSecond_mul_degenerateDescFactorial_one`, `Ring.kimDegRStirlingSecond_eq_sum_choose_mul_degenerateDescFactorial`, `Polynomial.degenerateDescPochhammer_comp_add_natCast_eq_sum_kimDegRStirlingSecond`, `Ring.pow_mul_sum_choose_mul_kimDegStirlingSecond_mul_kimDegBellPoly` |
| Section 2 (**Theorems 3, 4, 5, 6, 7, 8, 9** & $\lambda \to 0$ specialization of Theorem 8) | `Papers/arxiv-2201.07431/FirstKindIdentities.lean` | `Ring.inv_factorial_mul_sum_kimDegAscFactorial_mul_kimDegUnsignedStirlingFirst`, `Ring.kimDegStirlingFirst_add_mul_pred_eq_sum`, `Ring.sum_choose_mul_degenerateDescFactorial_mul_kimDegStirlingFirst`, `Ring.sum_choose_mul_degenerateDescFactorial_mul_kimDegStirlingFirst_eq_sum_range`, `Ring.inv_factorial_succ_mul_kimDegUnsignedStirlingFirst_neg`, `Ring.kimDegStirlingFirst_succ_succ_eq_zpow_sum_Icc`, `Ring.kimDegStirlingFirst_succ_succ_eq_double_sum`, `Ring.sum_inv_factorial_mul_kimDegUnsignedStirlingFirst_neg` |
| Section 1 (Eq. `(7)`) & Section 2 (Eqs. `(48)`, `(51)`, **Theorem 11**, Eqs. `(53)`–`(54)`, **Theorem 13**, Eq. `(58)`, **Theorems 14, 15**, counterexamples, non-vacuity witness) | `Papers/arxiv-2201.07431/LaguerreAndLah.lean` | `Real.genLaguerre_eval_eq_rodrigues`, `Real.genLaguerre_eval_eq_iterate_deriv_sub`, `Real.kimDegGenLaguerre_eq_rodrigues`, `PowerSeries.binomialSeries_neg_mul_subst_degExp_eq_kimDegGenLaguerreSeries`, `Real.hasSum_kimDegGenLaguerre_mul_pow`, `Ring.kimDegGenLaguerre_sub_neg_eq_sum_lahNumber`, `Ring.lahNumber_eq_sum_kimDegUnsignedStirlingFirst_mul_neg`, `Ring.neg_one_pow_mul_kimDegStirlingSecond_neg`, `Ring.kimDegStirlingSecond_neg_eq_sum`, `Ring.kimDegUnsignedStirlingFirst_neg_eq_sum_mul_lahNumber`, `Real.exists_kimDegStirling_joint_domain_witness` |
