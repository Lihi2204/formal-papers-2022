# Reproduction Capabilities of Penalized Hyperbolic-Polynomial Splines

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Rosanna Campagna and Costanza Conti**, *Reproduction Capabilities of Penalized Hyperbolic-polynomial Splines* (`arXiv:2202.06678v1`).

## Formalization Notes

The notes below record factual mathematical discrepancies identified while formalizing the compiled source `HP_propertiesArX.tex` (`arXiv:2202.06678v1`), together with compiling Lean 4 counterexamples on genuine carriers and the corrected formulations proved in the codebase.

### 1. Penalty Matrix Band Ordering (Section 1, lines 173–179 vs. Eq. `\eqref{def:problemEP}` and Section 3, lines 302–305, 314–318)

- **Source location**: Section 1, displayed matrix $\mathbf{D}_2^{h,\alpha} \in \mathbb{R}^{n \times (n+2)}$ on lines 173–179, compared against Eq. `\eqref{def:problemEP}` (line 140), the sequence operator definition $(\Delta_2^{h,\alpha} \mathbf{a})_j = a_j - 2 e^{-\alpha h} a_{j-1} + e^{-2\alpha h} a_{j-2}$ (line 147), and the kernel equations $\mathbf{D}_2^{h,\alpha} \mathbf{c} = \mathbf{0}$ and $\mathbf{D}_2^{h,\alpha} \mathbf{d} = \mathbf{0}$ in Section 3 (lines 302–305, 314–318).
- **Note**: In Eq. `\eqref{def:problemEP}` and Section 3, the $r$-th row ($r \in \{0, \dots, n-1\}$, corresponding to $j = r + 2 \in \{2, \dots, n+1\}$) represents $(\Delta_2^{h,\alpha} \mathbf{a})_{r+2} = e^{-2\alpha h} a_r - 2 e^{-\alpha h} a_{r+1} + a_{r+2}$, so the band entries at columns $(r, r+1, r+2)$ are $[e^{-2\alpha h}, -2 e^{-\alpha h}, 1]$. In contrast, the displayed matrix on lines 173–179 prints the entries in reversed order $[1, -2 e^{-\alpha h}, e^{-2\alpha h}]$, which instead represents $e^{-2\alpha h} (\Delta_2^{h,-\alpha} \mathbf{a})_{r+2}$.
- **Compiling Lean counterexample**: `Papers.arxiv_2202_06678.displayedPenaltyMatrix_mulVec_hbReprodCoeffs_ne_zero` in `Papers/arxiv_2202_06678/HBSpline.lean` proves that for the valid configuration $(a, b, n, \alpha) = (0, 1, 2, 1)$ and the HB-spline reproduction coefficient vector $\hat{\mathbf{a}}$ of $x \mapsto e^{-x} \in \mathbb{E}_{2,-1}$, the literal displayed matrix satisfies $\mathbf{D}_{2,\mathrm{disp}}^{h,1} \hat{\mathbf{a}} \ne \mathbf{0}$.
- **Formalized resolution**: Both matrices are defined in `Papers/arxiv_2202_06678/Defs.lean` (`hpPenaltyMatrix` and `displayedPenaltyMatrix`), related by `displayedPenaltyMatrix_eq_smul_hpPenaltyMatrix_neg` ($\mathbf{D}_{2,\mathrm{disp}}^{h,\alpha} = e^{-2\alpha h} \mathbf{D}_2^{h,-\alpha}$) and `displayedPenaltyMatrix_zero_eq_hpPenaltyMatrix` (coincidence at $\alpha = 0$). Using `hpPenaltyMatrix`, `hpPenaltyMatrix_mulVec_hbReprodCoeffs_eq_zero` proves $\mathbf{D}_2^{h,\alpha} \hat{\mathbf{a}} = \mathbf{0}$ for every $f \in \mathbb{E}_{2,-\alpha}$.

### 2. Truncated Difference Identity on $[a, b]$ (Section 3, Eq. `\eqref{eqRep2}`, lines 265–267, and lines 298–310)

- **Source location**: Section 3, Eq. `\eqref{eqRep2}` (lines 265–267) in the proof of Proposition 3.1, and the analogous displays on lines 298–310 in the proof of Proposition 3.3.
- **Note**: For $f \in \mathbb{E}_{2,-\alpha}$ reproduced on $[a, b]$ by $\sum_{j=0}^{n+1} \hat{a}_j B^\alpha_j(x) = f(x)$, Eq. `\eqref{eqRep2}` writes for $x \in [a, b]$:
  $$0 = \Delta_2^{h,\alpha} f(x) = \sum_{j=0}^{n+1} \hat{a}_j \Delta_2^{h,\alpha} B^\alpha_j(x) = \sum_{j=2}^{n+1} (\Delta_2^{h,\alpha} \hat{\mathbf{a}})_j B^\alpha_j(x) + \hat{a}_0 B^\alpha_0(x) + (\hat{a}_1 - 2 e^{-\alpha h} \hat{a}_0) B^\alpha_1(x).$$
  The second equality holds everywhere on $[a, b]$ (`sum_mul_expDiff2Fun_hbBasis_eq_on_Icc`), because the right-boundary terms at $j = n + 2, n + 3$ vanish on $[a, b]$. However, the first equality $0 = \sum_{j=0}^{n+1} \hat{a}_j \Delta_2^{h,\alpha} B^\alpha_j(x)$ fails for $x \in [a, a + 2h) \cap [a, b]$ whenever $f \ne 0$: evaluating $\Delta_2^{h,\alpha}$ at $x$ requires values at $x - h$ and $x - 2h$, which leave $[a, b]$ and enter the support of the omitted left-boundary translates $k = -1, -2$. Equivalently, the boundary terms $\hat{a}_0 B^\alpha_0(x) + (\hat{a}_1 - 2 e^{-\alpha h} \hat{a}_0) B^\alpha_1(x)$ are not identically zero on $[a, b]$.
- **Compiling Lean counterexample**: `Papers.arxiv_2202_06678.sum_mul_expDiff2Fun_hbBasis_not_eq_zero_on_Icc` in `Papers/arxiv_2202_06678/HBSpline.lean` proves that for $(a, b, n, \alpha) = (0, 1, 2, 1)$ and $f(x) = e^{-x} \in \mathbb{E}_{2,-1}$, the truncated sum $\sum_{j=0}^{3} \hat{a}_j (\Delta_2^{h,1} B^1_j)(x)$ is not identically zero on $[0, 1]$.
- **Formalized resolution**: The target conclusion $(\Delta_2^{h,\alpha} \hat{\mathbf{a}})_j = 0$ for $j = 2, \dots, n + 1$ holds unconditionally by combining global bi-infinite reproduction of $\mathbb{E}_{2,-\alpha}$ on $\mathbb{R}$ (`exists_tsum_dilatedHBSpline4_eq_and_expDiff2Seq_eq_zero`) with uniqueness of the $[a, b]$-reproduction coefficients (`expDiff2Fin_eq_zero_of_sum_hbBasis_eq_on_Icc` in `HBSpline.lean`).

### 3. Typographical Slips in Section 2 and Section 3 Displays (lines 215, 224, 231, 233, 309)

- **Compiled source locations**: Section 2, lines 215, 224, 231, and 233; Section 3, line 309.
- **Notes**:
  - On lines 215 and 224, the second order-2 cardinal reproduction identity prints the right-hand side as $x e^{\alpha k}$ rather than $x e^{\alpha x}$ (formalized with the corrected right-hand side in `tsum_cardinalHBSpline2_mul_exp` in `CardinalSpline.lean`).
  - On lines 231 and 233, the negative-frequency order-2 convolution kernel is printed as $B^h_{-\alpha h, h\alpha h}$ and $B^h_{-\alpha h, \alpha h}$ rather than $B^h_{-\alpha h, -\alpha h}$ (formalized in `conv_dilatedHBSpline2_exp` and `conv_dilatedHBSpline2_mul_exp` in `CardinalSpline.lean`).
  - On line 309, the final boundary term $+ (d_1 - 2e^{-\alpha h} d_0) B^\alpha_1(x)$ omits the factor $B^\alpha_1(x)$ in display typesetting.

## Source & Attribution

- **Title**: *Reproduction Capabilities of Penalized Hyperbolic-polynomial Splines*
- **Author(s)**: Rosanna Campagna, Costanza Conti
- **Copyright**: Copyright © 2022 Rosanna Campagna, Costanza Conti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.06678 (`arXiv:2202.06678v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all definitions, analytical propositions, remarks, and numerical-configuration realizations from Sections 1–3 of `arXiv:2202.06678v1` (compiled source `HP_propertiesArX.tex`). All paper declarations live inside `namespace Papers.arxiv_2202_06678`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2202_06678.lean` | Top-level umbrella module re-exporting all submodules. |
| `Papers/arxiv_2202_06678/Defs.lean` | Exponential-polynomial spaces $\mathbb{E}_{2,\alpha}$ and $\mathbb{E}_{4,\alpha}$, cubic polynomial space at $\alpha = 0$, Rolle zero-counting uniqueness, exact `Module.finrank` results, backward second-order exponential difference operators $\Delta_2^{h,\alpha}$, and discrete penalty matrices. |
| `Papers/arxiv_2202_06678/CardinalSpline.lean` | Order-1, order-2, and order-4 cardinal and uniform dilated HB-splines defined by iterated Lebesgue convolution on $\mathbb{R}$, support and positivity, piecewise exponential-polynomial and cubic segment representations, and generator reproduction. |
| `Papers/arxiv_2202_06678/HBSpline.lean` | Unified four-dimensional spline segment space across all $\alpha \in \mathbb{R}$, extended uniform knot partitions, finite $(n + 2)$-element HB-spline basis on $[a, b]$, interval reproduction and linear independence, bi-infinite and truncated summation-by-parts, and kernel equivalence with $\mathbb{E}_{2,-\alpha}$. |
| `Papers/arxiv_2202_06678/HPSpline.lean` | Penalized least-squares objective, normal system, quadratic expansion and global minimizer characterization, strict positive definiteness and unique solvability, exact reproduction of $\mathbb{E}_{2,-\alpha}$ for arbitrary $\lambda$, frequency-reversed reproduction of $\mathbb{E}_{2,\alpha}$ with sharpness counterexamples, and conservation of exponential and classical moments. |
| `Papers/arxiv_2202_06678/Examples.lean` | Concrete realizations on a five-point grid on $[0, 1]$ ($n = 3 < m = 5$) for $(\alpha, \lambda) = (-1, 1)$ and $(0, 1)$, verifying joint satisfiability of hypotheses, exact reproduction of $e^{-x}$ and $x e^{-x}$, and moment conservation. |

## Source Correspondence

| Source Reference (`HP_propertiesArX.tex`) | Lean Declarations (`Papers.arxiv_2202_06678`) |
|:--- |:--- |
| Section 1, Eq. `\eqref{def:E4}` | `expGen₀`, `expGen₁`, `expPolySpace2`, `expPolySpace4`, `cubicPolySpace`, `expSplineSegSpace`, `finrank_expPolySpace2`, `finrank_expPolySpace4_of_ne_zero`, `finrank_expSplineSegSpace` |
| Section 1, Eq. `\eqref{def:problemEP}` | `expDiff2Fun`, `expDiff2Seq`, `expDiff2Fin`, `hpPenalizedObjective`, `hpPenalizedObjective_add`, `isGlobalMinimizer_hpPenalizedObjective_iff_isHPSplineNormalSol` |
| Section 1, Eqs. `\eqref{def:hp}`, `\eqref{expansion2}` | `hbCollocationMatrix`, `hpNormalMatrix`, `hpNormalRhs`, `IsHPSplineNormalSol`, `hpSplineEval`, `hpNormalMatrix_posDef`, `existsUnique_isHPSplineNormalSol`, `hpPenaltyMatrix`, `displayedPenaltyMatrix` |
| Section 2, Eqs. `\eqref{def:B1}`, `\eqref{def:dilatata}` | `cardinalHBSpline1`, `cardinalHBSpline2`, `cardinalHBSpline4`, `dilatedHBSpline2`, `dilatedHBSpline4`, `scaledHBSpline1`, `conv_scaledHBSpline1_eq`, `dilatedHBSpline4_eq_conv_dilatedHBSpline2` |
| Section 2, Eqs. `\eqref{def:E2gen0}`, `\eqref{def:E2gen1}` | `tsum_cardinalHBSpline2_exp`, `tsum_cardinalHBSpline2_mul_exp`, `tsum_dilatedHBSpline2_exp`, `tsum_dilatedHBSpline2_mul_exp` |
| Section 2, Proposition 2.1 | `conv_dilatedHBSpline2_exp`, `conv_dilatedHBSpline2_mul_exp`, `tsum_dilatedHBSpline4_exp`, `tsum_dilatedHBSpline4_mul_exp`, `tsum_dilatedHBSpline4_exp_neg`, `tsum_dilatedHBSpline4_mul_exp_neg`, `tsum_dilatedHBSpline4_zero_pow`, `exists_tsum_dilatedHBSpline4_eq_of_mem_expPolySpace4`, `exists_tsum_dilatedHBSpline4_eq_of_mem_expSplineSegSpace` |
| Section 3, Proposition 3.1 | `uniformStep`, `uniformKnot`, `hbBasis`, `existsUnique_sum_hbBasis_eq_on_Icc`, `hbReprodCoeffs`, `expDiff2Fin_eq_zero_of_sum_hbBasis_eq_on_Icc`, `hbReprodCoeffs_isHPSplineNormalSol`, `hpSplineEval_eq_of_isHPSplineNormalSol_of_mem_expPolySpace2_neg`, `hpSpline_reproduces_expPolySpace2_neg` |
| Section 3, Remark 3.2 | `hbReprodCoeffs_isHPSplineNormalSol_neg_penalty`, `not_hpSpline_reproduces_expGen₀_pos`, `exists_hpSplineEval_ne_expGen₀_pos` |
| Section 3, Proposition 3.3 | `isHPSplineNormalSol_iff`, `hpSpline_exp_moments_weighted_eq`, `hpSpline_exp_moments_eq` |
| Section 3, Remark 3.4 | `hpSpline_classical_moments_eq` |
| Section 3, Figures 1–2 | `sampleGrid5`, `fig1_expNeg_unique_sol_and_reproduction`, `fig2_mulExpNeg_unique_sol_and_reproduction`, `fig_noisy_data_exp_moments_conserved`, `pspline_zero_freq_reproduction_and_moments` |
