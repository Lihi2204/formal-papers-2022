# Distinct Partitions and Some $q$-Binomial Summation Identities (`arXiv:2206.05062v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. J. Kronenburg, *Distinct Partitions and Some q-Binomial Summation Identities* (`arXiv:2206.05062v4`).

## Source & Attribution

- **Title**: *Distinct Partitions and Some q-Binomial Summation Identities*
- **Author(s)**: M. J. Kronenburg
- **Copyright**: Copyright © 2022 M. J. Kronenburg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05062 (`arXiv:2206.05062v4`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, identity, and theorem in `arXiv:2206.05062v4` (Sections 1–4) is formalized inside `namespace Papers.arxiv_2206_05062` on canonical `Nat.Partition`, `QAnalogue.qBinom` / `polyQBinom`, `PowerSeries`, and `Polynomial` carriers, and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2206.05062.lean` | Root umbrella module re-exporting all submodules. |
| `Papers/arxiv-2206.05062/Defs.lean` | Partition counting functions $P(n)$, $Q(n)$, $P(n, m)$, $Q(n, m)$, $P(n, m, p)$, $P^*(n, m, p)$, $Q(n, m, p)$, $Q^*(n, m, p)$, $P_{\mathrm{most}}(n, p)$, $Q_{\mathrm{most}}(n, p)$, and Section 2 / 3.1 identities (`gaussdef`, `pstar`, `pnmpeq`, `symm`, `qnmpeq`, Eqs. (3.8), (3.11)). |
| `Papers/arxiv-2206.05062/GeneratingFunctions.lean` | Bivariate generating series in `PowerSeries (R⟦X⟧)` (`gen1`, `gen2`) and all Section 3 theorems (Theorems 3.1–3.8 and Eqs. (3.2)–(3.3), (3.12)–(3.13), (3.18)–(3.19)). |
| `Papers/arxiv-2206.05062/QBinomialIdentities.lean` | Polynomial coefficient extraction and all Section 4 $q$-binomial identities (Theorems 4.1–4.8 and Eqs. (1.1)–(1.11), (4.40)–(4.45)). |
| `Papers/arxiv-2206.05062/BinomialSpecializations.lean` | Triangular sign-parity rules (Eqs. (4.46)–(4.47)), Merca Corollaries 2.4 and 3.4 (Eqs. (4.48)–(4.49)), and all 23 $q = 1$ combinatorial identities (Eqs. (1.12)–(1.34)). |

## Correspondence with `arXiv:2206.05062v4`

- **Definitions & Section 2 (`Defs.lean`)**:
  - $P(n), Q(n), P(n, m), Q(n, m), P(n, m, p), P^*(n, m, p), Q(n, m, p), Q^*(n, m, p), P_{\mathrm{most}}(n, p), Q_{\mathrm{most}}(n, p)$: `partCount`, `distinctPartCount`, `exactPartCount`, `exactDistinctPartCount`, `boundedExactPartCount`, `boundedAtMostPartCount`, `boundedExactDistinctPartCount`, `boundedAtMostDistinctPartCount`, `maxPartCount`, `maxDistinctPartCount`.
  - Eq. (2.2): `boundedAtMostPartCount_eq_sum_boundedExactPartCount`.
  - Eq. (2.3) (in Definition 2.1): `qBinom_eq_prod_Icc`.
  - Eq. (2.4): `coeff_polyQBinom_eq_boundedAtMostPartCount`.
  - Eq. (2.5): `boundedAtMostPartCount_eq_boundedExactPartCount_succ`.
  - Eq. (2.6): `qBinom_symm`.
- **Section 3 (`Defs.lean`, `GeneratingFunctions.lean`)**:
  - Eq. (3.1): `boundedExactDistinctPartCount_eq_boundedExactPartCount`.
  - Eqs. (3.2)–(3.3): `prod_one_sub_mul_partGenSeries`, `distinctPartGenSeries_eq_prod`.
  - Theorem 3.1 (Eq. (3.4)): `boundedExactPartCount_eq_sum`.
  - Eq. (3.8): `boundedAtMostDistinctPartCount_eq_sum_boundedExactDistinctPartCount`.
  - Theorem 3.2 (Eq. (3.9)): `boundedExactPartCount_succ_eq_sum_boundedAtMostDistinctPartCount`.
  - Eq. (3.11), `main.tex` lines 302, 304, 310, and Eqs. (3.12)–(3.13): `maxPartCount_eq_sum_boundedExactPartCount`, `maxPartCount_eq_boundedAtMostPartCount`, `maxPartCount_eq_boundedExactPartCount_succ`, `maxPartCount_eq_exactPartCount_add`, `boundedAtMostPartCount_eq_maxPartCount_of_le`, `boundedAtMostDistinctPartCount_eq_maxDistinctPartCount_of_le`, `exactPartCount_add_eq_sum_maxDistinctPartCount`, `exactPartCount_add_eq_partCount`, `partCount_eq_sum_distinctPartCount`.
  - Theorem 3.3 (Eq. (3.14)): `boundedExactDistinctPartCount_eq_sum`.
  - Eqs. (3.18)–(3.19): `boundedAtMostDistinctPartCount_eq_sum_boundedExactPartCount`, `distinctPartCount_eq_sum_partCount`.
  - Theorems 3.4–3.8 (Eqs. (3.20), (3.25), (3.29), (3.31), (3.33)): `sum_boundedExactDistinctPartCount_mul_boundedExactPartCount_third`, `sum_boundedExactPartCount_mul_boundedExactDistinctPartCount_third`, `sum_boundedExactDistinctPartCount_mul_boundedExactPartCount_fourth`, `sum_boundedExactPartCount_mul_boundedExactDistinctPartCount_fourth`, `sum_boundedExactPartCount_mul_boundedExactDistinctPartCount_eq_delta`.
- **Section 4 & Section 1 Identities (`QBinomialIdentities.lean`, `BinomialSpecializations.lean`)**:
  - Theorems 4.1–4.7 (Eqs. (4.1), (4.9), (4.16), (4.22), (4.27), (4.32), (4.37), and Eqs. (1.1)–(1.7)): `sum_qBinom_mul_qBinom_sq_eq_qBinom`, `sum_neg_one_pow_qBinom_mul_qBinom_sq`, `sum_neg_one_pow_qBinom_mul_qBinom_cube`, `sum_neg_one_pow_qBinom_mul_qBinom_cube_alt`, `sum_qBinom_mul_qBinom_quart`, `sum_neg_one_pow_qBinom_mul_qBinom_quart`, `sum_neg_one_pow_qBinom_mul_qBinom_eq_delta`.
  - Theorem 4.8 (Eqs. (4.40)–(4.41)) and Eqs. (4.42)–(4.45) / (1.8)–(1.11): `sum_triangle_neg_one_pow_fst_qBinom`, `sum_triangle_neg_one_pow_snd_qBinom`, `sum_triangle_qBinom_triple_fst`, `sum_triangle_qBinom_triple_snd`, `sum_triangle_qBinom_triple_third`, `sum_triangle_qBinom_triple_fourth`.
  - Eqs. (4.46)–(4.49) (Merca Corollaries 2.4 & 3.4): `half_neg_one_pow_add_neg_one_pow`, `half_neg_one_pow_sub_neg_one_pow`, `sum_triangle_even_of_sum_triangle_neg_one_pow`, `sum_triangle_odd_of_sum_triangle_neg_one_pow`, `sum_triangle_even_neg_one_pow_qBinom_triple`, `sum_triangle_even_neg_one_pow_qBinom_triple_alt`.
  - Eqs. (1.12)–(1.34) (and Section 4 Eqs. (4.7)–(4.8), (4.14)–(4.15), (4.21), (4.26), (4.31), (4.36), (4.39)): all 23 combinatorial binomial specializations in `Papers/arxiv-2206.05062/BinomialSpecializations.lean`.
