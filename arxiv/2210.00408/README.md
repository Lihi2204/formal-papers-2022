# Enumeration of Random Walk Positions in $L_1$-norm ball in $\mathbb{Z}^d$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint:

- **Title**: *Enumeration of Random Walk Positions in $L_1$-norm ball in $\mathbb{Z}^d$*
- **Authors**: Luchen Shi, Will McCance, Hongjie Zeng
- **Preprint**: [`arXiv:2210.00408v1`](https://arxiv.org/abs/2210.00408) (2022-10-01)

## Source & Attribution

- **Title**: *Enumeration of Random Walk Positions in $L_1$-norm ball in $\mathbb{Z}^d$*
- **Author(s)**: Luchen Shi, Will McCance, Hongjie Zeng
- **Copyright**: Copyright © 2022 Luchen Shi, Will McCance, Hongjie Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00408 (`arXiv:2210.00408v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, calculations, lemmas, and theorems in
`arXiv:2210.00408v1` (`main.tex`), proves unconditionally via polynomial interpolation over
$\mathbb{Q}$ that the Faulhaber matrix recurrence and the generating-function elementary-symmetric
sum agree for all $d \ge 1$ and $0 \le j \le d$ (`openProblemGeneralCoeff_holds`), derives an
explicit $\min(j + 1, d)$-term closed form for $c(d, d - j)$ in terms of unsigned Stirling
numbers of the first kind (`walkCoeffClosedForm`, `openProblemGeneralCoeff_closedForm`), and
documents the minor statement discrepancy in the closed form for $c(d, d - 3)$ (`main.tex` line
571) in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Source section | Lean module | Main results formalized |
| :--- | :--- | :--- |
| Section 1: Preliminaries and Notations | `Papers.arxiv_2210_00408.WalkBall` | `l1Norm`, `l1Norm_eq_piLp_norm`, `l1Norm_le_iff_mem_closedBall`, `l1Norm_eq_one_iff_mem_range_latticeSignedBasis`, `card_nearestNeighbors`, `walkSeqSet`, `card_walkSeqSet` (`(2d)^n`), `walkEndpoint`, `walkPosSet`, `mem_closedBall_of_mem_walkPosSet`, `mem_walkPosSet_iff_latticeWalk_ne_zero`, `mem_walkPosSet_iff` |
| Section 2: Recursive Formula for $\|P_n^d\|$ | `Papers.arxiv_2210_00408.WalkBall`, `Synthesis` | `card_walkPosSet_one`, `card_walkPosSet_two_two` (`= 9`), `card_walkPosSet_succ`, `card_walkPosSet_succ_alt`, `card_walkPosSet_two`, `card_walkPosSet_three`, `card_walkPosSet_four`, `exists_poly_natDegree_eq_card_walkPosSet` |
| Section 3: $\|P_n^d\|$ from Generating Functions | `Papers.arxiv_2210_00408.GeneratingFunction`, `Synthesis` | `walkPosGenFun`, `walkPosGenFun_one`, `walkPosGenFun_eq`, `coeff_inv_one_sub_X_pow`, `card_walkPosSet_eq_sum_choose`, `walkPosPoly`, `card_walkPosSet_eq_eval_walkPosPoly` |
| Section 4: $\|P_n^d\|$ from Faulhaber's Formula (Theorem 1) | `Papers.arxiv_2210_00408.FaulhaberMatrix`, `Synthesis` | `powerVec`, `faulhaberStepMatrix`, `walkCoeffVec`, `walkMatrixPoly`, `sum_range_succ_pow_faulhaber`, `faulhaberStepMatrix_mulVec_eval`, `card_walkPosSet_eq_dotProduct`, `walkPosSet_matrix_representation`, `walkCoeffVec_{two,three,four}` |
| Section 5: Comparing $c(d, d - j)$ from Both Approaches (5.1–5.4, Lemmas 1–3, Open Problem) | `GeneratingFunction`, `FaulhaberMatrix`, `Synthesis` | `walkMatrixPoly_eq_walkPosPoly`, `walkCoeffVec_eq_coeff_walkPosPoly`, `sum_mul_choose`, `sum_sq_mul_choose`, `sum_strictPairs_add`, `sum_strictPairs_mul`, `coeff_sub_{zero,one,two,three,four}_methods_agree`, `walkCoeffVec_five`, `card_walkPosSet_five`, `walkCoeffClosedForm`, `coeff_sub_walkPosPoly_eq_walkCoeffClosedForm`, `OpenProblemGeneralCoeff`, `openProblemGeneralCoeff_holds`, `walkCoeffVec_eq_walkCoeffClosedForm`, `symmSum_eq_walkCoeffClosedForm`, `openProblemGeneralCoeff_closedForm`, `erratum_section5_coeff_d_sub_three_*`, `intended_domain_witness_four_three` |

## Formalization Notes

This file records mathematical discrepancies and formalization choices encountered while
formalizing Luchen Shi, Will McCance, and Hongjie Zeng, *Enumeration of Random Walk Positions in
$L_1$-norm ball in $\mathbb{Z}^d$* (`arXiv:2210.00408v1`, 2022-10-01), in `main.tex`.

### 1. Constant Factor in the Closed Form for $c(d, d - 3)$

- **Source location**: Section 5.4 (`main.tex`, line 571;
  preprint `arXiv:2210.00408v1`).
- **Source statement**: The text states that from the transition matrix $M_d^{d+1}$ one obtains
  $$c(d, d - 3) = \frac{2^{d-2} d}{(d - 3)!}.$$
- **Discrepancy**: At $d = 3$, the paper's own explicit polynomial in Section 2 and Section 4 is
  $|P_n^3| = \frac{2}{3} n^3 + 2 n^2 + \frac{7}{3} n + 1$, whose constant term is
  $c(3, 0) = 1$. Evaluating $\frac{2^{d-2} d}{(d-3)!}$ at $d = 3$ yields
  $\frac{2^1 \cdot 3}{0!} = 6 \ne 1$. In general, $c(d, d - 3)$ is $1/6$ of the stated
  expression for every $d \ge 3$ (for $d \ge 4$, the matrix recurrence gives
  $c(d, d - 3) = \frac{d - 2}{6} c(d - 1, d - 2) + \frac{2}{d - 3} c(d - 1, d - 4)$ from the
  $B_2 = 1/6$ term, with base case $c(3, 0) = 1$, leaving $3 (d - 3)!$ in the denominator and
  $2^{d-3}$ rather than $2^{d-2}$ in the numerator).
- **Lean counterexample**:
  `Papers.arxiv_2210_00408.erratum_section5_coeff_d_sub_three_counterexample` (and
  `Papers.arxiv_2210_00408.erratum_section5_coeff_d_sub_three_ne_forall` for all $d \ge 3$) in
  `Papers/arxiv_2210_00408/Synthesis.lean`.
- **Repaired statement**: For all $d \ge 3$,
  $$c(d, d - 3) = \frac{2^{d-3} d}{3 (d - 3)!},$$
  proved both from the Faulhaber transition matrix (`walkCoeffVec_three_idx` in
  `Papers/arxiv_2210_00408/FaulhaberMatrix.lean`) and on the generating-function polynomial
  (`coeff_sub_three_walkPosPoly` and `coeff_sub_three_eq_symmSum` in
  `Papers/arxiv_2210_00408/Synthesis.lean`).

### 2. General Closed Form for $c(d, d - j)$ (Open Problem 1)

- **Source location**: Section 5.4, Open Problem 1 (`main.tex`, lines 615–617;
  `arXiv:2210.00408v1`).
- **Resolution**: Rewriting $(1 + x)^{d-1} = (2 - (1 - x))^{d-1}$ in the generating function
  $g^d(x) = (1 + x)^{d-1} (1 - x)^{-(d+1)}$ expresses `walkPosPoly d` in the rising-factorial
  basis (`walkPosPoly_eq_sum_ascProd` in `GeneratingFunction.lean`), yielding for all $d \ge 1$
  and $0 \le j \le d$ the explicit $\min(j + 1, d)$-term closed form (`walkCoeffClosedForm d j`)
  $$c(d, d - j) = \sum_{m=0}^{\min(j, d - 1)} (-1)^m 2^{d - 1 - m} \binom{d - 1}{m}
    \frac{\mathrm{stirlingFirst}(d - m + 1, d - j + 1)}{(d - m)!}.$$
  In `Papers/arxiv_2210_00408/Synthesis.lean`, `openProblemGeneralCoeff_closedForm` proves that
  both the Faulhaber-matrix coefficient `walkCoeffVec d ⟨j, _⟩` and the Eq. (25)
  (`main.tex`, line 585) elementary-symmetric binomial sum equal `walkCoeffClosedForm d j` and
  hence equal each other (also stated directly as `openProblemGeneralCoeff_holds`).

### 3. Section 1 Notational Conventions

- **Closed $L_p$ ball (`main.tex`, lines 36–38)**: The prose calls $B^p(r)$ an "open ball"
  while defining it as $\{x \in \mathbb{R}^n : \|x\|_p \le r\}$; `l1Norm_le_iff_mem_closedBall`
  and `mem_closedBall_of_mem_walkPosSet` formalize the defining closed ball `Metric.closedBall`.
- **Unit-length step alphabet (`main.tex`, lines 40–49)**: Lines 44 and 48 print
  $X_i \in \{+1, -1\}^d$, whereas the surrounding definitions on lines 40–41, 46, and 179
  specify the $2d$ unit-length nearest-neighbor steps ($\pm e_i$, $|W_n^d| = (2d)^n$), which
  `walkSeqSet` formalizes via `Fin d × Bool` and `latticeSignedBasis`.
