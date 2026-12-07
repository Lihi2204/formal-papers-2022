# Some Identities for the Narayana Polynomial and Its Derivatives (`arXiv:2206.08949v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nguyen Tien Dung, *"Some identities for the Narayana polynomial and its
derivatives"*, `arXiv:2206.08949v1` (June 18, 2022).

## Formalization Notes

The notes below record one normalization discrepancy encountered while formalizing Nguyen Tien Dung,
*"Some identities for the Narayana polynomial and its derivatives"* (`arXiv:2206.08949v1`, June 18,
2022). All main results (Theorem 1.1, Eqs. (1.3)–(1.5), Lemma 2.1, and Remarks 1.1–1.2 and the
Catalan part of Remark 1.3) hold as stated.

### 1. Factor of `2` in the large Schröder specialization (`main.tex`, Section 1, Remark 1.3, line 118)

- **Compiled source statement (`main.tex`, Section 1, Remark 1.3,
  line 118, `arXiv:2206.08949v1`)**:
  > Similarly, by choosing $z=2,$ we also obtain the identities for the sequence of the large
  > Schröder numbers $S_r:=\frac{1}{2}\mathcal{N}_r(2),r\geq 1.$

- **Mathematical note**:
  Under the paper's definitions $N(r, k) = \frac{1}{r}\binom{r}{k-1}\binom{r}{k}$ and
  $\mathcal{N}_r(z) = \sum_{k=1}^r N(r, k) z^{k-1}$ (`main.tex`, Eqs. (1.1)–(1.2)), evaluating at
  $z = 2$ yields
  $$\mathcal{N}_1(2) = 1, \qquad \mathcal{N}_2(2) = 3, \qquad \mathcal{N}_3(2) = 11, \qquad \mathcal{N}_4(2) = 45, \dots$$
  Because $N(r, 1) = 1$ and $2 \mid 2^{k-1}$ for every $k \ge 2$, the value $\mathcal{N}_r(2)$ is an
  odd integer for every $r \ge 1$; consequently, $\frac{1}{2}\mathcal{N}_r(2)$ is a half-integer and
  never equals an integer or a large Schröder number. Instead, $\mathcal{N}_r(2)$ coincides with the
  small Schröder (super-Catalan) number $s_{r+1}$ (`Nat.smallSchroder (r + 1)`, OEIS A001003), while
  the large Schröder numbers (`Nat.largeSchroder r`, OEIS A006318: $1, 2, 6, 22, 90, \dots$) satisfy
  $$L_r = 2\,\mathcal{N}_r(2) \qquad (r \ge 1),$$
  inverting the factor of $\frac{1}{2}$.

- **Lean counterexamples and amended statements** (`Papers/arxiv_2206_08949/CombinatorialConsequences.lean`):
  - Parity and non-integrality counterexamples on the canonical carriers `Nat.narayanaNumber` and
    `Nat.largeSchroder`:
    - `Papers.arxiv_2206_08949.odd_sum_narayanaNumber_mul_two_pow`
    - `Papers.arxiv_2206_08949.erratum_half_narayanaPoly_eval_two_ne_int`
    - `Papers.arxiv_2206_08949.erratum_half_narayanaPoly_eval_two_ne_largeSchroder`
  - Repaired $z = 2$ specializations for `Nat.largeSchroder` and `Nat.smallSchroder`:
    - `Papers.arxiv_2206_08949.two_mul_narayanaPoly_eval_two_eq_largeSchroder`:
      $2\,\mathcal{N}_r(2) = L_r$ for $r \ge 1$.
    - `Papers.arxiv_2206_08949.narayanaPoly_eval_two_eq_smallSchroder_succ`:
      $\mathcal{N}_r(2) = s_{r+1}$ for $r \ge 1$.
    - `Papers.arxiv_2206_08949.largeSchroder_three_term_recurrence`:
      $L_r = \frac{3(2r - 1)}{r + 1} L_{r - 1} - \frac{r - 2}{r + 1} L_{r - 2}$ for $r \ge 2$.
    - `Papers.arxiv_2206_08949.sum_sub_one_mul_narayanaNumber_mul_two_pow`,
      `Papers.arxiv_2206_08949.sum_Icc_two_sub_one_mul_narayanaNumber_mul_two_pow`, and
      `Papers.arxiv_2206_08949.sum_sub_one_mul_narayanaNumber_mul_two_zpow`:
      $\sum_{k=2}^r (k - 1) N(r, k) 2^{k - 2} = \frac{r - 1}{8}(L_r + L_{r - 1})$ for $r \ge 2$.
    - `Papers.arxiv_2206_08949.sum_sub_one_mul_sub_two_mul_narayanaNumber_mul_two_pow`,
      `Papers.arxiv_2206_08949.sum_Icc_three_sub_one_mul_sub_two_mul_narayanaNumber_mul_two_pow`,
      and `Papers.arxiv_2206_08949.sum_sub_one_mul_sub_two_mul_narayanaNumber_mul_two_zpow`:
      $\sum_{k=3}^r (k - 1)(k - 2) N(r, k) 2^{k - 3} = -\frac{r - 1}{8} L_r + \frac{(r - 1)(2r - 1)}{8} L_{r - 1}$
      for $r \ge 3$.

## Source & Attribution

- **Title**: *Some identities for the Narayana polynomial and its derivatives*
- **Author(s)**: Nguyen Tien Dung
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2206.08949 (`arXiv:2206.08949v1`); arXiv math.CO (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, main identities, remarks, and proofs in `arXiv:2206.08949v1` are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
imported megatheorems and no conditional conjecture hypotheses. One factor-of-two normalization
discrepancy in Section 1, Remark 1.3 (`S_r := (1/2) \mathcal{N}_r(2)` versus the standard large
Schröder relation `L_r = 2 \mathcal{N}_r(2)`) is documented with counterexamples and repaired
identities in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2206_08949.lean`](Papers/arxiv_2206_08949/): top-level umbrella module exporting the
  formalization.
- [`Papers/arxiv_2206_08949/SemicircularExpectation.lean`](Papers/arxiv_2206_08949/SemicircularExpectation.lean):
  - Narayana numbers `Nat.narayanaNumber` field-cast formula (`narayanaNumber_cast_eq`,
    `narayanaNumber_eq_div`, Eq. (1.1)) and Narayana polynomials `narayanaPoly` bridged to
    `Polynomial.modNarayanaPoly` (`narayanaPoly_eq_modNarayanaPoly`, Eq. (1.2)).
  - Unit-radius Wigner semicircle density `semicircleDensity` and law characterization against
    `TauCeti.Probability.semicircleMeasure` (`hasLaw_semicircleMeasure_of_pdf_eq`).
  - Semicircular expectation representation
    $\mathcal{N}_r(z) = \mathbb{E}[(1 + z + 2\sqrt{z}\,X)^{r-1}]$ over $\mathbb{R}$ ($z \ge 0$) and
    $\mathbb{C}$ (`narayanaPoly_eval_eq_expectation`, `narayanaPoly_aeval_complex_eq_expectation`,
    Eq. (2.2)).
  - Semicircular integration-by-parts identity
    $\mathbb{E}[h(X)X] = \frac{1}{3}\mathbb{E}[h'(X)(1 - X^2)]$ for $C^1$ functions (Lemma 2.1,
    `expectation_mul_eq_third_expectation_deriv`,
    `expectation_complex_mul_eq_third_expectation_deriv`).
- [`Papers/arxiv_2206_08949/NarayanaIdentities.lean`](Papers/arxiv_2206_08949/NarayanaIdentities.lean):
  - Auxiliary semicircular moment and parametric-differentiation identities (Eqs. (2.3)–(2.5),
    `narayanaPoly_sub_one_add_mul_eq_expectation`, `z_mul_expectation_sq_eq`,
    `hasDerivAt_narayanaPoly_eval_integral`, `derivative_narayanaPoly_sub_eq_expectation`,
    `second_derivative_narayanaPoly_eval_integral`).
  - Main Theorem 1.1 (`r \ge 3`) in `Polynomial ℝ` and evaluated over $\mathbb{R}$ and $\mathbb{C}$:
    - Three-term recurrence (Eq. (1.3)): `narayanaPoly_three_term_recurrence`,
      `narayanaPoly_eval_three_term_recurrence`,
      `narayanaPoly_aeval_complex_three_term_recurrence`.
    - First-order derivative identity (Eq. (1.4)): `two_mul_X_mul_derivative_narayanaPoly`,
      `derivative_narayanaPoly_eval_eq`, `deriv_narayanaPoly_eq`,
      `deriv_complex_narayanaPoly_eq`.
    - Second-order derivative identity (Eq. (1.5)): `X_sq_mul_second_derivative_narayanaPoly`,
      `second_derivative_narayanaPoly_eval_eq`, `iteratedDeriv_two_narayanaPoly_eq`,
      `iteratedDeriv_two_complex_narayanaPoly_eq`.
- [`Papers/arxiv_2206_08949/LassalleRecurrence.lean`](Papers/arxiv_2206_08949/LassalleRecurrence.lean):
  - Lassalle's integer sequence `lassalleSeq` (`lassalleSeq_recurrence`) and polynomial,
    finite-sum, and convergent-series forms of Lassalle's Narayana recurrence (Remark 1.1,
    Eq. (1.6), `lassalle_recurrence`, `eval_lassalle_recurrence`,
    `tsum_eval_lassalle_recurrence`).
- [`Papers/arxiv_2206_08949/CombinatorialConsequences.lean`](Papers/arxiv_2206_08949/CombinatorialConsequences.lean):
  - First- and second-order derivative recurrences expressing $\mathcal{N}'_r$ and
    $\mathcal{N}''_r$ in terms of $\mathcal{N}_{r-1}$ and $\mathcal{N}_{r-2}$ (Remark 1.2).
  - Specializations at $z = 1$ (`catalan`) and $z = 2$ (`Nat.largeSchroder`, `Nat.smallSchroder`),
    together with parity/non-integrality counterexamples for $\frac{1}{2}\mathcal{N}_r(2)$ and
    repaired large Schröder derivative identities (Remark 1.3; see `## Formalization Notes`).
  - Explicit semicircular integrability guards and concrete probability/polynomial witnesses.
