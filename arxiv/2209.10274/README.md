# *Some consequences of Glaisher's map and a generalization of Sylvester's theorem* (`arXiv:2209.10274v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization notes for Darlison Nyirenda and Molatelo Rapudi, *Some consequences of Glaisher's map and a generalization of Sylvester's theorem*, `arXiv:2209.10274v3` (`main.tex`).

All stated definitions, propositions, theorems, corollaries, and numerical examples in `arXiv:2209.10274v3` hold verbatim as written. One intermediate display inside the proof of Corollary 2.1 omits a minus sign as recorded below.

### 1. Missing negation sign in the proof of Corollary 2.1 (`main.tex`, line 146)

- **Source location**: `arXiv:2209.10274v3`, Section 2, proof of Corollary 2.1, displayed equation on line 146 of `main.tex`.
- **Printed display (`main.tex`, line 146)**: After establishing (line 137)
  $$\sum_{n=0}^{\infty} d(n) q^n = \sum_{n=0}^{\infty} d(n) q^n + 2 \sum_{n=0}^{\infty} \sum_{k=1}^{n} a_k d(n - k) q^n + 2 \sum_{n=0}^{\infty} f_o(n, 2, t) q^n$$
  where $a_k = (-1)^j$ for $k = 2 t j^2$ ($j \ge 1$) and $a_k = 0$ otherwise, solving for $\sum_{n=0}^{\infty} f_o(n, 2, t) q^n$ omits the minus sign and prints
  $$\sum_{n=0}^{\infty} f_o(n, 2, t) q^n = \sum_{n=0}^{\infty} \left( \sum_{j=1}^{\lfloor \sqrt{\frac{n}{2t}} \rfloor} (-1)^j d(n - 2 t j^2) \right) q^n.$$
- **Note**: Transposing $2 \sum_{n=0}^{\infty} \sum_{k=1}^n a_k d(n - k) q^n$ across the equality negates each coefficient $(-1)^j$, giving $(-1)^{j+1}$ rather than $(-1)^j$. Corollary 2.1 itself (, Equation , line 116) already states the correct coefficient $(-1)^{j+1}$.
- **Counterexample (`n = 2`, `t = 1`)**: Under the paper's standing assumptions ($t = 1 \ge 1$ and $n = 2 \ge 0$), the only partition of $2$ in $F(2, 2, 1)$ is $(2)$ (since $(1, 1)$ repeats the odd part $1$ twice, violating multiplicity $< 2t = 2$), which has $1$ distinct even part, so $f_o(2, 1) = 1$. Meanwhile, $\lfloor \sqrt{2 / (2 \cdot 1)} \rfloor = 1$ and the printed right-hand sum at $n = 2$ evaluates to $(-1)^1 d(0) = -1 \neq 1$. This counterexample is formalized in `Papers.arxiv_2209_10274.mainTex_L146_sign_counterexample` (`Papers/arxiv_2209_10274/Subpartitions.lean`).
- **Sharp verified identity**: `Papers.arxiv_2209_10274.fOdd_eq_sum_dCount` and `Papers.arxiv_2209_10274.fOdd_eq_sum_dCount_realSqrt` in `Papers/arxiv_2209_10274/Subpartitions.lean` prove the exact formula $f_o(n, t) = \sum_{j=1}^{\lfloor \sqrt{n/(2t)} \rfloor} (-1)^{j+1} d(n - 2 t j^2)$ for all $n \ge 0$ and $t \ge 1$.

## Source & Attribution

- **Title**: *Some consequences of Glaisher's map and a generalization of Sylvester's theorem*
- **Author(s)**: Darlison Nyirenda, Molatelo Rapudi
- **Copyright**: Copyright © 2022 Darlison Nyirenda, Molatelo Rapudi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.10274 (`arXiv:2209.10274v3`, 2022-09-21); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all definitions, propositions, theorems, corollaries, explicit bijections, generating-series identities, parity congruences, and worked numerical examples in Sections 1–3 of `main.tex` (`arXiv:2209.10274v3`).

One sign typo inside an intermediate display of the proof of Corollary 2.1 (`main.tex`, line 146) is documented with a compiling counterexample and sharp verified statement in `## Formalization Notes`.

## Overview of Formalized Results

1. **Section 1 — Glaisher reciprocity & classical $q$-series (`GeneratingSeries.lean`)**:
   - Glaisher-type identity $b(n, p, k) = c(n, k, p)$ (`bCount_eq_cCount`), explicit bijection $\phi_{k,p} : B(n, p, k) \simeq C(n, k, p)$ (`phiEquiv`), and the $(3, 2)$ specialization matching distinct $3$-regular partitions with odd parts appearing at most twice (`card_distincts_not_dvd_three_eq_odds_count_lt_three`).
   - Formal (`R⟦X⟧`) and analytic (`‖q‖ < 1`) forms of Euler's distinct-parts $q$-series, Jacobi's triple product, Euler's pentagonal number theorem, and Gauss's square-series identity.
2. **Section 2 — Subpartition identities & 3-dissection (`Subpartitions.lean`, `ThreeRegularDissection.lean`)**:
   - Proposition 2.1 (`fCount_eq_rCount`), explicit forward and inverse bijections $F(n, p, t) \simeq R(n, p)$ (`fSetEquivOfPhi`, `fSetEquiv`) with multiplicity-scaling laws, sum/congruence identities Equations (2.1)–(2.2) (`sum_fCount_Icc_eq_mul_rCount`, `sum_fCount_Icc_modEq_zero`, `dvd_sum_fCount_Icc`), and Corollary 2.1 (`fOdd_eq_sum_dCount`, `fOdd_eq_sum_dCount_realSqrt`).
   - Theorem 2.1 (`powerSeriesMk_bCount_three_two_eq_dissection`, `tsum_bCount_three_two_analytic`), 3-dissection components (`expand_three_dissect_three_zero_bCount_three_two`, `X_sq_mul_expand_three_dissect_three_two_bCount_three_two`), and parity congruences modulo $2$ (`bCount_three_two_modEq_cModNine_four`, `bCount_three_two_modEq_cModNine_one`).
3. **Section 3 — $(\mu, \gamma)$-symmetric partitions & Slater's modulo-16 identities (`SymmetricPartitions.lean`, `SymmetricSeries.lean`, `RogersRamanujan.lean`)**:
   - Partition order (`order`) and $(\mu, \gamma)$-symmetry (`IsMuGammaSymmetric`, `muGammaSymmetrics`), explicit bijection onto distinct parts congruent to $1 + \gamma \pmod{\mu}$ and at least $\gamma + 1$ (`muGammaSymmetricEquiv`), Theorem 3.1 via both bijection (`gCount_eq_distinctCongrCount`) and $q$-series (`gCount_eq_distinctCongrCount_via_series`), and Sylvester's self-conjugate theorem as the $(2, 0)$ specialization (`isMuGammaSymmetric_two_zero_iff_selfConjugate`, `sylvesterEquiv`, `bCount_two_two_eq_selfConjugateCount`).
   - Order-stratified generating series for $g$, $g_e$, and $g_o$ (`powerSeriesMk_gCount_eq_tsum`, `powerSeriesMk_gEven_eq_tsum`, `powerSeriesMk_gOdd_eq_tsum`, `tsum_gCount_analytic`, `tsum_gEven_analytic`, `tsum_gOdd_analytic`), explicit verification of Example 3.1/3.2 and Table 1 at $(n, \mu, \gamma) = (10, 2, 1)$, formal and analytic proofs of Slater's modulo-16 identities (`slaterEven_eq_tprod_div`, `tsum_slaterEven_eq_qPochhammerInf_div`, `slaterOdd_eq_tprod_div`, `tsum_slaterOdd_eq_qPochhammerInf_div`), Theorem 3.2 (`gEven_mul_eq_cModSixteenEven`), Example 3.3 at $(\alpha, n) = (2, 6)$, and Theorem 3.3 (`gOdd_mul_add_half_eq_cModSixteenOdd`).

## Module Map

| File | Contents |
|:--- |:--- |
| [../arxiv-2209.10274.lean](Papers/arxiv_2209_10274/) | Top-level export re-importing all paper modules |
| [Defs.lean](Papers/arxiv_2209_10274/Defs.lean) | Partition sets, counts, `partAt`, `order`, `tailList`, `IsMuGammaSymmetric`, congruence sets |
| [GeneratingSeries.lean](Papers/arxiv_2209_10274/GeneratingSeries.lean) | Restricted partition generating series, `bCount_eq_cCount`, `phiEquiv`, classical $q$-identities |
| [Subpartitions.lean](Papers/arxiv_2209_10274/Subpartitions.lean) | Proposition 2.1, explicit bijection `FSet n p t ≃ RSet n p`, Eqs. (2.1)–(2.2), Corollary 2.1, L146 counterexample |
| [ThreeRegularDissection.lean](Papers/arxiv_2209_10274/ThreeRegularDissection.lean) | Formal and analytic 3-dissection of $b(n, 3, 2)$ and parity congruences modulo $2$ |
| [SymmetricPartitions.lean](Papers/arxiv_2209_10274/SymmetricPartitions.lean) | Explicit bijection `muGammaSymmetricEquiv`, $(2, 0)$ self-conjugate equivalence, Sylvester's theorem |
| [SymmetricSeries.lean](Papers/arxiv_2209_10274/SymmetricSeries.lean) | Order-stratified series for $g, g_e, g_o$, Theorem 3.1 via Cauchy's $q$-binomial, Example 3.1/3.2 & Table 1 |
| [RogersRamanujan.lean](Papers/arxiv_2209_10274/RogersRamanujan.lean) | Slater modulo-16 identities, Theorems 3.2–3.3, Example 3.3, joint positive-input witnesses |

## Reusable `PaperLib` Supporting Modules

- `PaperLib/NumberTheory/QSeries/SlaterBaileyPairs.lean`: Slater's finite $q$-binomial expansions of $(-q; q)_m$ and modulo-16 Bailey pairs.
- `PaperLib/NumberTheory/QSeries/SlaterModSixteen.lean`: Analytic proofs of Slater's two modulo-16 Rogers–Ramanujan identities via Watson's quintuple product.
- `PaperLib/NumberTheory/QSeries/SlaterSixteenSeries.lean`: Formal power-series lift of Slater's modulo-16 identities to `R⟦X⟧`.
