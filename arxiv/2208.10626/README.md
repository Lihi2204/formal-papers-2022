# Estimates for Truncated Area Functionals on the Bloch Space (`arXiv:2208.10626`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Iason Efraimidis, Alejandro Mas, and Dragan Vukotić, *Estimates for
truncated area functionals on the Bloch space* (`arXiv:2208.10626`, manuscript dated 8 December
2022 (`arXiv:2208.10626v2`); published in *Proceedings of the American Mathematical Society*,
DOI: https://doi.org/10.1090/proc/16382).

## Source & Attribution

- **Title**: *Estimates for truncated area functionals on the Bloch space*
- **Author(s)**: Iason Efraimidis, Alejandro Mas, Dragan Vukotić
- **Copyright**: Copyright © 2023 Iason Efraimidis, Alejandro Mas, Dragan Vukotić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.10626 (`arXiv:2208.10626`, `arXiv:2208.10626v2`); DOI: https://doi.org/10.1090/proc/16382; Proceedings of the American Mathematical Society (Rank #83)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Source version**: `arXiv:2208.10626` (`main.tex` dated `08 December, 2022.`, corresponding to
  `arXiv:2208.10626v2`, published in *Proceedings of the American Mathematical Society* on
  `2023-06-06`).
- **Coverage**: Formalizes every compiled definition, lemma, proposition, theorem, corollary,
  remark, and example in Sections 1–4 of `main.tex` up to
  `\end{document}` (line 466), on the canonical Banach spaces `Complex.DiskBlochSpace`
  ($\mathcal{B}$, with norm $\|f\|_{\mathcal{B}} = |f(0)| + \sup_{z \in \mathbb{D}} (1 - |z|^2)|f'(z)|$)
  and `Complex.DiskDirichletSpace 2` ($\mathcal{D}$) over `Metric.ball (0 : ℂ) 1`.

## Module Overview and Source Correspondence

Umbrella module: [`Papers/arxiv_2208_10626.lean`](Papers/arxiv_2208_10626/). All paper-specific
declarations reside in `namespace Papers.arxiv_2208_10626`.

| Source section & label | Mathematical content | Formal declarations & module |
|:--- |:--- |:--- |
| Section 1 (, lines 97–106) | Bloch space $\mathcal{B}$, Wirths' sharp Taylor-coefficient bound $B_n$, strict monotonicity of $(B_n)_{n \ge 1}$, and monomial Bloch norms | [`wirthsBound`](Papers/arxiv_2208_10626/Basic.lean), [`strictMonoOn_wirthsBound`](Papers/arxiv_2208_10626/Basic.lean), [`norm_taylorCoeff_le_wirthsBound`](Papers/arxiv_2208_10626/Basic.lean), [`sSup_norm_taylorCoeff_eq_wirthsBound`](Papers/arxiv_2208_10626/Basic.lean), [`norm_wirthsBound_smul_monomial`](Papers/arxiv_2208_10626/Basic.lean) |
| Section 1 (`lines 107–115`) | Dirichlet space area integral $\int_{\mathbb{D}} \lvert f'\rvert^2\,dA = \sum_{n \ge 1} n\lvert b_n\rvert^2$, strict inclusion $\mathcal{D} \subsetneq \mathcal{B}$, and boundedness of $\Phi_n$ | [`integral_norm_deriv_sq_diskArea_eq_tsum`](Papers/arxiv_2208_10626/Basic.lean), [`ofDirichlet`](Papers/arxiv_2208_10626/Basic.lean), [`ofDirichlet_injective`](Papers/arxiv_2208_10626/Basic.lean), [`not_surjective_ofDirichlet`](Papers/arxiv_2208_10626/Basic.lean), [`not_summable_mul_norm_taylorCoeff_sq_negLogOneSub`](Papers/arxiv_2208_10626/Basic.lean), [`truncatedArea`](Papers/arxiv_2208_10626/Basic.lean), [`truncatedArea_le_const_mul_norm_sq`](Papers/arxiv_2208_10626/Basic.lean) |
| Section 1 & Section 2.1 | Kayumov's sharp bound for $2 \le n \le 5$, Montel existence of extremal functions for $M_n$, unit-norm property $\|F\|_{\mathcal{B}} = 1$, and rotation invariance | [`truncatedArea_le_of_le_five`](Papers/arxiv_2208_10626/Basic.lean), [`truncatedArea_eq_iff_of_le_five`](Papers/arxiv_2208_10626/Basic.lean), [`maxTruncatedArea`](Papers/arxiv_2208_10626/Basic.lean), [`exists_isExtremalTruncatedArea`](Papers/arxiv_2208_10626/Basic.lean), [`norm_eq_one_of_isExtremalTruncatedArea`](Papers/arxiv_2208_10626/Basic.lean), [`rotateBloch`](Papers/arxiv_2208_10626/Basic.lean), [`isExtremalTruncatedArea_rotateBloch`](Papers/arxiv_2208_10626/Basic.lean) |
| Section 2.2 | Non-negative Taylor coefficients, radial Bloch-norm formula, Taylor-polynomial contraction, and Lemma 1 ($b_m \le \frac{m-k}{2m} b_k$) | [`HasNonnegTaylorCoeffs`](Papers/arxiv_2208_10626/NonnegCoeffs.lean), [`norm_eq_iSup_Ico_of_hasNonnegTaylorCoeffs`](Papers/arxiv_2208_10626/NonnegCoeffs.lean), [`norm_taylorPoly_le_of_hasNonnegTaylorCoeffs`](Papers/arxiv_2208_10626/NonnegCoeffs.lean), [`exists_isExtremalNonnegTruncatedArea`](Papers/arxiv_2208_10626/NonnegCoeffs.lean), [`re_taylorCoeff_le_of_isExtremalNonnegTruncatedArea`](Papers/arxiv_2208_10626/NonnegCoeffs.lean) |
| Section 2.2 (, line 222) | Theorem 2 ($\Phi_n(f) \le n B_n^2$ for all $n \ge 2$ when $b_j \ge 0$, with equality iff $f(z) = B_n z^n$) and linear-phase progression extension | [`truncatedArea_le_of_hasNonnegTaylorCoeffs`](Papers/arxiv_2208_10626/NonnegCoeffs.lean), [`truncatedArea_eq_iff_of_hasNonnegTaylorCoeffs`](Papers/arxiv_2208_10626/NonnegCoeffs.lean), [`isExtremalNonnegTruncatedArea_iff_eq_monomial`](Papers/arxiv_2208_10626/NonnegCoeffs.lean), [`truncatedArea_le_of_exp_linear_phase`](Papers/arxiv_2208_10626/NonnegCoeffs.lean), [`truncatedArea_eq_iff_of_exp_linear_phase`](Papers/arxiv_2208_10626/NonnegCoeffs.lean) |
| Section 3 | Weighted functional $\Phi_n^t$, sharp bound at $t = 2$, exponent monotonicity ($t \le s$), bounds for $t \ge 2$ (general) and $t \ge 1$ ($b_j \ge 0$), and Theorem 3 (failure for all $t < 1$ and $n \ge N(t)$) | [`weightedTruncatedArea`](Papers/arxiv_2208_10626/Basic.lean), [`weightedTruncatedArea_two_le`](Papers/arxiv_2208_10626/NonnegCoeffs.lean), [`weightedTruncatedArea_le_of_le`](Papers/arxiv_2208_10626/NonnegCoeffs.lean), [`weightedTruncatedArea_le_of_two_le`](Papers/arxiv_2208_10626/NonnegCoeffs.lean), [`weightedTruncatedArea_le_of_one_le_of_hasNonnegTaylorCoeffs`](Papers/arxiv_2208_10626/NonnegCoeffs.lean), [`exists_gt_weightedTruncatedArea_of_lt_one`](Papers/arxiv_2208_10626/NonnegCoeffs.lean) |
| Section 4.1 | Radial Parseval inequality, Proposition 4 ($\Phi_n(f) \le n^n / (n-1)^{n-1}$), two-sided comparison $\frac{32}{27} n B_n^2 \le \frac{n^n}{(n-1)^{n-1}} \le \frac{4}{e} n B_n^2$, and ratio limit $4 / e$ | [`sum_sq_mul_norm_taylorCoeff_sq_mul_pow_le`](Papers/arxiv_2208_10626/Basic.lean), [`sum_mul_norm_taylorCoeff_sq_mul_pow_le`](Papers/arxiv_2208_10626/GeneralCase.lean), [`truncatedArea_le_pow_div_pow`](Papers/arxiv_2208_10626/GeneralCase.lean), [`mul_wirthsBound_sq_le_pow_div_pow_and_le`](Papers/arxiv_2208_10626/GeneralCase.lean), [`truncatedArea_le_four_div_exp_mul_wirthsBound_sq`](Papers/arxiv_2208_10626/GeneralCase.lean), [`tendsto_pow_div_pow_div_mul_wirthsBound_sq`](Papers/arxiv_2208_10626/GeneralCase.lean) |
| Section 4.2 (, lines 360–375) | Marty variation via Möbius automorphisms ($b_n = 0 \lor b_{n+1} = 0$ on extremal functions) and strict monotonicity characterization of $(M_n)_{n \ge 1}$ | [`marty_relation_of_isExtremalTruncatedArea`](Papers/arxiv_2208_10626/GeneralCase.lean), [`taylorCoeff_eq_zero_or_succ_eq_zero_of_isExtremalTruncatedArea`](Papers/arxiv_2208_10626/GeneralCase.lean), [`monotone_maxTruncatedArea`](Papers/arxiv_2208_10626/GeneralCase.lean), [`strictMonoOn_maxTruncatedArea_iff`](Papers/arxiv_2208_10626/GeneralCase.lean) |
| Section 4.3 | Absolute-coefficient majorant inequality $\|f\|_{\mathcal{B}} \le \|F\|_{\mathcal{B}}$, Example 5 ($\|f\|_{\mathcal{B}} < \|p_n\|_{\mathcal{B}} < \|F\|_{\mathcal{B}}$), Taylor-truncation norm overshoot, and non-solidity of the unit Bloch ball | [`norm_le_of_taylorCoeff_eq_norm`](Papers/arxiv_2208_10626/GeneralCase.lean), [`exampleMinus`](Papers/arxiv_2208_10626/GeneralCase.lean), [`examplePoly`](Papers/arxiv_2208_10626/GeneralCase.lean), [`examplePlus`](Papers/arxiv_2208_10626/GeneralCase.lean), [`one_lt_norm_examplePoly`](Papers/arxiv_2208_10626/GeneralCase.lean), [`norm_exampleMinus_lt_examplePoly_lt_examplePlus`](Papers/arxiv_2208_10626/GeneralCase.lean), [`exists_unit_bloch_one_lt_norm_taylorPoly`](Papers/arxiv_2208_10626/GeneralCase.lean), [`exists_unit_bloch_not_solid`](Papers/arxiv_2208_10626/GeneralCase.lean) |
