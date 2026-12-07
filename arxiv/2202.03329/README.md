# Mock theta functions and related combinatorics (`arXiv:2202.03329v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Mock theta functions and related combinatorics* (`arXiv:2202.03329v2`) by
Cristina Ballantine, Hannah E. Burson, Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, and Boya Wen.

## Scope

All compiled definitions, examples, lemmas, propositions, theorems, and corollaries of
`main.tex` (`arXiv:2202.03329v2`) are formalized in
`namespace Papers.arxiv_2202_03329` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no open-conjecture hypotheses.

Two minor discrepancies in the printed prose of `arXiv:2202.03329v2` (the omitted
size-coupling bound in Corollaries 3.4 and 3.5, and the unrepeated zero-part convention for
$a_\phi(m, n)$) are documented with formal counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Mock theta functions and related combinatorics*
- **Author(s)**: Cristina Ballantine, Hannah E. Burson, Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, Boya Wen
- **Copyright**: Copyright © 2022 Cristina Ballantine, Hannah E. Burson, Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, Boya Wen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.03329 (`arXiv:2202.03329v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2202_03329.lean` | Umbrella export for all paper modules |
| `Papers/arxiv_2202_03329/Defs.lean` | Partition statistics, 2-modular and odd Ferrers diagrams, Example 2 (Figure 2), and partition families for $\omega$, $\nu$, $\phi$ |
| `Papers/arxiv_2202_03329/SeriesDefs.lean` | Complex $q$-series (`mockThetaOmega`, `mockThetaNu`, `mockThetaPhi`, bivariate and auxiliary series) and `PowerSeries ℤ` partial positivity $\succeq_S 0$ |
| `Papers/arxiv_2202_03329/OmegaSeries.lean` | Example 1 (Figure 1), Fine `(26.84)`, Lemma 3.1, Andrews–Yee `(8)` & `(16)`, and bivariate $\omega$ generating-series identities |
| `Papers/arxiv_2202_03329/Omega.lean` | Theorem 3.2 with all four proof intermediates, Corollary 3.3, repaired Corollaries 3.4 & 3.5, and $n = 4$ counterexamples |
| `Papers/arxiv_2202_03329/NuSeries.lean` | Lemma 4.1, Example 3 (Figure 3), and bivariate $A_\nu / A_{\nu,2} / B_\nu$ generating-series identities |
| `Papers/arxiv_2202_03329/Nu.lean` | Theorem 4.2, Theorem 4.3, and Corollary 4.4 |
| `Papers/arxiv_2202_03329/PhiAuxSeries.lean` | Combinatorial coefficient interpretations of $F_2(q)$ and $F_3(q)$, and $F_3(q) \succeq 0$ |
| `Papers/arxiv_2202_03329/PhiPsiMap.lean` | Section 5.2 combinatorial map $\Psi$, fiber bounds, and classification of exceptional triples |
| `Papers/arxiv_2202_03329/PhiPropAs.lean` | Proposition 5.2 and Corollary 5.3 |
| `Papers/arxiv_2202_03329/PhiPropBsAnalytic.lean` | Section 5.3.2 Lemma 5.6 and analytic proof of Proposition 5.4 |
| `Papers/arxiv_2202_03329/PhiPropBs.lean` | Section 5.3.1 combinatorial maps $\varphi, \psi, \xi$ and combinatorial proof of Proposition 5.4 |
| `Papers/arxiv_2202_03329/PhiBivarSeries.lean` | Section 5 bivariate combinatorial expansions of $B_\phi(z; q)$, $A_\phi(z; q)$, and self-conjugate expansion of $\phi(q)$ |
| `Papers/arxiv_2202_03329/PhiIdentities.lean` | Series identity for $B_\phi(-z^{-1}; q)$ (Section 5.1.1), $B_\phi(-1; q) = \phi(q)$, Jacobi triple product form of $D_\phi(z; q)$, $A_\phi(z; q) + B_\phi(-z^{-1}; q) = D_\phi(z; q)$, the relation $A_\phi(1; q) = 1 - \phi(q) + 2(-q; q^2)_\infty \sum_{n=1}^\infty q^{n^2}$, and the derivative identity in Theorem 5.1 at $z = 1$ |
| `Papers/arxiv_2202_03329/PhiPositivity.lean` | Combinatorial Proposition 5.4 in `PowerSeries ℤ`, Corollary 5.5, $F_1(q) - 2 F_3(q) \sum_{n=1}^\infty q^{n^2} \succeq 0$, $F_1(q) - F_2(q) \succeq 0$, and analytic evaluation bridge `evalComplexPS` |
| `Papers/arxiv_2202_03329/PhiMain.lean` | $M_2$-rank expansion of $\phi(q)$ and main Theorem 5.1 |

## Correspondence with Compiled Source (`main.tex`)

- **Section 2, Example 1 (Figure 1)**: `example_twoMod_diagram_nineteen`
- **Section 2, Example 2 (Figure 2)**: `example_odd_ferrers_forty_four`
- **Section 3, Lemma 3.1 (Eq. (7))**: `aOmegaEquivAOmegaTwo`, `card_parts_eq_numRows_add_numRowsWithTwo`, `aOmegaBivarSeries_eq_aOmegaTwoBivarSeries_mul`
- **Section 3, Theorem 3.2**: `excess_parts_aOmega_bOmega`, `excess_parts_aOmega_bOmega_eq_filter_gt_one`, `deriv_aOmega_sub_bOmega_eq_proof_one`, `hasDerivAt_aOmega_sub_bOmega_one`, `deriv_aOmega_sub_bOmega_eq_log_sum`, `sum_mul_aOmegaBivar_sub_bOmegaBivar_eq`
- **Section 3, Corollary 3.3**: `sum_parts_bOmegaSet_eq_sum_numRows_aOmegaTwoSet`
- **Section 3, Corollaries 3.4 & 3.5**: repaired statements `excess_parts_aOmega_aOmegaTwo_eq_card_rectPairs`, `excess_parts_aOmega_bOmega_eq_card_rectPairs` and $n = 4$ counterexamples `counterexample_unguarded_corollary_c1_at_four`, `counterexample_unguarded_corollary_c2_at_four` (see [Formalization Notes](#formalization-notes))
- **Section 4, Lemma 4.1**: `aNuEquivANuTwo`, `aNuCount_eq_aNuTwoCount`
- **Section 4, Example 3 (Figure 3)**: `example_nu_decomposition_twenty`
- **Section 4, Theorem 4.2**: `nuExcess_eq_sum_oddPartCount_sub_one`, `nuExcess_eq_sum_rank`, `nuExcess_nonneg`, `nuExcess_nonneg_via_aNuSet`, `hasDerivAt_aNuBivarSeries_sub_bNuBivarSeries_one`, `tsum_nuExcess_eq_tsum_qPochhammer_deriv`
- **Section 4, Theorem 4.3**: `card_aNuSet_even_eq_odd_add_pentagonal`, `card_aNuTwoSet_even_eq_odd_add_pentagonal`
- **Section 4, Corollary 4.4**: `odd_nuExcess_iff_eight_mul_pentagonal`
- **Section 5, Theorem 5.1**: `thm_phimain`, `hasDerivAt_aPhi_add_bPhi_neg_inv_one`, `hasDerivAt_aPhi_add_bPhi_neg_inv_one_eq_evalComplexPS`, `seriesNonneg_phiF1PS_sub_phiF2PS`
- **Section 5, Proposition 5.2**: `seriesNonnegExcept_two_mul_phiF3PS_sub_phiF2PS`, `four_le_coeff_two_mul_phiF3PS_sub_phiF2PS`
- **Section 5, Corollary 5.3**: `seriesNonnegExcept_two_mul_phiF3PS_sub_phiF2PS_mul_squaresSumPS`
- **Section 5, Proposition 5.4**: `coeff_phiF2PS_le_sub_one_add_sub_four` (analytic proof), `sum_card_distinctOddPartitions_le` and `coeff_phiF2PS_le_sub_one_add_sub_four_comb` (combinatorial proof)
- **Section 5, Corollary 5.5**: `seriesNonnegExcept_phiF2PS_mul_squaresSumPS_sub`
- **Section 5, Lemma 5.6**: `puncturedOddProd_mul_poly_eq`, `seriesNonneg_phiGmPS`, `coeff_phiGmPS_eq_zero_of_lt`

## Formalization Notes

This section records factual discrepancies identified in compiled statements of
*Mock theta functions and related combinatorics* (`arXiv:2202.03329v2`,
`main.tex`) during formalization in Lean 4 under standard Lean
axioms, together with formal counterexamples, sharp repairs, and proof-level notes.

---

### 1. Missing size-coupling bound in Corollaries 3.4 and 3.5

- **Location**: Section 3, Corollaries 3.4 and 3.5 (`arXiv:2202.03329v2`).
- **Printed statement**:
  - Corollary 3.4 states that the excess in the total number of parts in all partitions in
    $\mathcal{A}_\omega(n)$ over the total number of rows in all odd Ferrers diagrams of size $n$
    equals the number of pairs $(\xi, \eta) \vdash n$ where $\xi$ is an odd Ferrers diagram and
    $\eta$ is a rectangular partition into odd parts of size at least $3$.
  - Corollary 3.5 states the corresponding identity with $\mathcal{B}_\omega(n)$ on the left and
    $\lambda \in \mathcal{A}_\omega$ on the right.
- **Discrepancy and counterexample**:
  In the third proof of Theorem 3.2 (Eq. (13)), the
  generating function of the excess is
  $$\sum_{k=1}^\infty \frac{q^k}{(q; q^2)_k} \sum_{j=1}^{k-1} \frac{q^{2j+1}}{1 - q^{2j+1}},$$
  where the inner summation index satisfies $1 \le j \le k - 1$, equivalently
  $2j + 1 < 2k$. Inserting $(2j+1)^b$ as $2$-modular rows into an odd Ferrers diagram
  $\xi = (k, \mu)$ requires each inserted row length $j + 1$ not to exceed the first-row length
  $k$, i.e., $\eta_1 < 2\xi_1$ (and under the Lemma 3.1 bijection $\lambda \leftrightarrow \xi$,
  $\eta_1 < 2\lambda_1$). Without this size-coupling bound, at $n = 4$ the part-count excess is
  $0$, whereas the unguarded pair set has cardinality $1$, witnessed by
  $(\xi = (1, \emptyset), \eta = (3))$ (respectively $(\lambda = (1), \eta = (3))$).
- **Formalized counterexamples**:
  - `Papers.arxiv_2202_03329.counterexample_unguarded_corollary_c1_at_four`
    (`Papers/arxiv_2202_03329/Omega.lean`)
  - `Papers.arxiv_2202_03329.counterexample_unguarded_corollary_c2_at_four`
    (`Papers/arxiv_2202_03329/Omega.lean`)
- **Formalized sharp repairs**:
  - `Papers.arxiv_2202_03329.excess_parts_aOmega_aOmegaTwo_eq_card_rectPairs`
    (with `η.largestPart < 2 * ξ.firstRow`)
  - `Papers.arxiv_2202_03329.excess_parts_aOmega_bOmega_eq_card_rectPairs`
    (with `η.largestPart < 2 * λ.largestPart`)

---

### 2. Zero-part convention for the bivariate coefficients $a_\phi(m, n)$ of $A_\phi(z; q)$

- **Location**: Section 5 (`arXiv:2202.03329v2`).
- **Printed statement**:
  $$A_\phi(z; q) := q \sum_{n=0}^\infty z q^n (-z q^{n+1}; q)_n (-z q^{2n+1}; q^2)_\infty
  = \sum_{n=0}^\infty \sum_{m=0}^\infty a_\phi(m, n) z^m q^{n+1},$$
  with prose stating that $a_\phi(m, n)$ is the number of partitions of $n$ into $m$ distinct
  parts such that each even part is at most twice the smallest part.
- **Discrepancy and counterexample**:
  Under the paper's default positive-part convention (Section 2), the empty partition of
  $0$ has $0$ parts, giving $a_\phi^{\mathrm{pos}}(1, 0) = 0$. In contrast, the $n = 0$ summand
  $q z (-z q; q^2)_\infty$ of $A_\phi(z; q)$ has coefficient $1$ at $z^1 q^1$, corresponding to
  the zero-allowed distinct partition $(0)$ of $0$ with $1$ part (matching the explicit convention
  for $B_\nu(z; q)$ in Section 4, where $0$ may occur as a counted
  part).
- **Formalized comparison and repair**:
  - `Papers.arxiv_2202_03329.aPhiBivar_one_zero_and_posPart` (`Papers/arxiv_2202_03329/Defs.lean`):
    proves `aPhiBivar 1 0 = 1 ∧ aPhiPosPartBivar 1 0 = 0`.
  - `Papers.arxiv_2202_03329.aPhiBivarSeries_eq_tsum_aPhiBivar`
    (`Papers/arxiv_2202_03329/PhiBivarSeries.lean`): proves the exact bivariate generating-series
    identity for all $\lVert q \rVert < 1$ and $z \in \mathbb{C}$ using zero-allowed distinct
    partitions `aPhiSet n` (`aPhiBivar m n`).

---

### 3. Proof-level adjustment in Section 5.2 (Proposition 5.2)

- **Location**: Section 5.2, combinatorial proof of Proposition 5.2 (`Papers/arxiv_2202_03329/PhiPropAs.lean`).
- **Note**: In the Step 3 injection of the paper's combinatorial proof, the subcase
  $\xi_1 = \xi_2 = c - 1, \xi_3 = c - 3$ at $c \in \{8, 10\}$ overlaps $\mu(3c - 4)$ and
  certain small-$n$ witness tuples repeat a part. The formalization places $c \le 10$ into the
  finite exception bucket $\mathcal{E}(n)$, runs the injection for $n \ge 56$, and verifies
  $n < 56$ directly, establishing the exact printed statement of Proposition 5.2 with no change
  to the theorem statement.
