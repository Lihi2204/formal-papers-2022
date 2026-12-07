# Differentiation Identities for Hypergeometric Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Hayato Motohashi
- **Publication**: *Expositiones Mathematicae* 40 (2022) 894–909 (`doi:10.1016/j.exmath.2022.07.005`)
- **e-Print**: `arXiv:2212.04271v1` (staged author manuscript: `draft_arXiv.tex`, compiled through `\end{document}`)

## Source & Attribution

- **Title**: *Differentiation identities for hypergeometric functions*
- **Author(s)**: Hayato Motohashi
- **Copyright**: Copyright © 2022 Hayato Motohashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.04271 (`arXiv:2212.04271v1`); DOI: https://doi.org/10.1016/j.exmath.2022.07.005; Expo. Math. 40 (2022) 894-909
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

* **Overlap remark for Eq. (16) at `r = 0` (`draft_arXiv.tex:246-249`, `arXiv:2212.04271v1`)**: The remark states that the first and second lines of Eq. (16) (Theorem 1) are identical at `r = 0`. For `n ≥ 1`, however, the second line at `r = 0` has singular lower parameter `r - n + 1 = 1 - n ∈ ℤ_{≤ 0}` (outside the nonresonant standing domain of Section 2), and its analytic limit as `r → 0` (`0 < ‖r‖ < 1 / 2`) equals twice the first line rather than the first line itself (`32 ≠ 16` in the standing domain `p = 2`, `q = 1`, `n = 1` with `a₂ = 2`, `b₁ = 1`, `z = 1/2`, proved in `Papers.arxiv_2212_04271.generalizedDeriv_one_zero_limit_counterexample`). The genuine `r = 0` overlap instead relates the first line of Eq. (16) at `r = 0` to Eq. (13) with `a₁ = 1`, proved in `Papers.arxiv_2212_04271.generalizedDeriv_one_overlap_eq`.

## Scope

This formalization covers all mathematical definitions, convergence criteria, double-limit
conventions, overlap remarks, theorems, and corollaries in Sections 1–4 of the paper, built
directly over canonical complex hypergeometric functions (`Hypergeometric.generalized`,
`ordinaryHypergeometric`, `Complex.kummerM`, and `Hypergeometric.bilateralPochhammer`) inside
`namespace Papers.arxiv_2212_04271`:

- **Section 1 & Section 2**: Eqs. (1)–(4),
  the `c = n + 1` overlap remark, symbolic witnesses at the Table 1 parameter values
  (`n = 4`, `a = 1/2`, `b = 2/3`, `z = 1/3`), Eqs. (5)–(6), permutation
  invariance, the convergence trichotomy (`p < q + 1`, `p > q + 1`, `p = q + 1` on `‖z‖ < 1`, and
  boundary tests at `z = ±1`, Eqs. (7)–(8)), polynomial truncation (Eq. (9)), the iterated limit
  (Eq. (10)), and upper–lower parameter cancellation (Eq. (11)).
- **Section 3 & Section 4**: Theorem 1 (Eqs. (12)–(16) and overlap remarks) via
  direct term-by-term power-series differentiation and Eqs. (38) and (41); Kummer
  transformations (Eqs. (17)–(19)), Halphen's iterated derivative identity, Corollary 1
  (Eqs. (20)–(24)), and Corollary 2 (Eqs. (25)–(34)).
- **Numerical illustrations**: 15-digit decimal approximations in Table 1 and plotted curves in
  Figure 1 are numerical visualizations; all exact symbolic identities behind Table 1 are proved.

## Module Structure

| Module | Paper Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2212_04271/Prelude.lean` | Sections 1–2 & 4 (Eqs. (1)–(2), (5)–(6), convergence, Eqs. (9)–(11), (38), (41)) | `pochhammer_shift_mul`, `bilateralPochhammer_pos_nat_eq_factorial_div`, `generalized_converges_of_lt`, `generalized_diverges_of_gt`, `generalized_converges_ball`, `generalized_converges_one`, `generalized_converges_neg_one`, `generalized_double_limit_inter`, `generalized_cancel_nonresonant`, `generalized_cancel_terminating` |
| `Papers/arxiv_2212_04271/GeneralizedDeriv.lean` | Section 1 (Eqs. (3)–(4), Table 1), Section 3 Theorem 1 (Eqs. (12)–(16), overlaps), Section 4 proof | `generalizedDeriv_branch1`, `generalizedDeriv_branch2`, `generalizedDeriv_branch3`, `generalizedDeriv_of_int`, `generalizedDeriv_plain`, `generalizedDeriv_upper`, `generalizedDeriv_lower_generic`, `generalizedDeriv_lower_exceptional`, `generalizedDeriv_one_nonneg`, `generalizedDeriv_one_neg`, `gaussDeriv_lower_old`, `gaussDeriv_lower_sp`, `gaussDeriv_table1_*_witness` |
| `Papers/arxiv_2212_04271/ConfluentCorollaries.lean` | Section 3 (Eq. (17), Corollary 1, Eqs. (20)–(24)) | `kummer_first_transform`, `confluentDeriv_branch1`, `confluentDeriv_branch2`, `confluentDeriv_branch3`, `confluentDeriv_plain`, `confluentDeriv_upper`, `confluentDeriv_lower_generic`, `confluentDeriv_lower_exceptional`, `confluentDeriv_diff_one_nonneg`, `confluentDeriv_diff_one_neg` |
| `Papers/arxiv_2212_04271/GaussCorollaries.lean` | Section 3 (Eqs. (18)–(19), Halphen identity, Corollary 2, Eqs. (25)–(34)) | `gauss_euler_transform`, `gauss_pfaff_transform`, `halphen_iteratedDeriv`, `gaussDeriv_euler_branch1`–`3`, `gaussDeriv_pfaff_branch1`–`3`, `gaussDeriv_euler_upper`, `gaussDeriv_euler_plain`, `gaussDeriv_pfaff_plain`, `gaussDeriv_euler_lower_*`, `gaussDeriv_pfaff_lower_*`, `gaussDeriv_euler_diff_one_*`, `gaussDeriv_pfaff_diff_one_*`, `gaussDeriv_pfaff_one_*` |
| `Papers/arxiv_2212_04271.lean` | Umbrella export | Re-exports all four paper modules |
