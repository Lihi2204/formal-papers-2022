# Improving Group Testing via Gradient Descent (`arXiv:2201.12325v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Improving Group Testing via Gradient Descent* (`arXiv:2201.12325v1`).

## Formalization Notes

All items below refer strictly to the compiled TeX source of `arXiv:2201.12325v1` (`main.tex`). Under the paper's standing parameter domain $p \in [0, 1]^N$ (which explicitly includes $p_i = 1$, e.g., Section 5 line 458) and $Q \in [0, 1]^{T \times N}$ (including binary matrices $Q \in \{0, 1\}^{T \times N}$ produced by discrete initializations or box projection), three division steps in Appendices D and F admit division-by-zero singularities.

### 1. Unguarded division in `G[t, i] = H[t] / (1 - Q_{ti} p_i)` (Appendix D)

- **Source location**: `main.tex` (`arXiv:2201.12325v1`), Appendix D, line 565:
  $$H[t] \triangleq \prod_{j=1}^N (1 - Q_{tj} p_j), \qquad G[t, i] = \frac{H[t]}{1 - Q_{ti} p_i}.$$
- **Note**: When $Q_{ti} = 1$ and $p_i = 1$, the denominator $1 - Q_{ti} p_i$ equals $0$, making $H[t] = 0$ and the ratio $0 / 0$ undefined (and equal to $0$ under totalized division in `ℝ`), whereas $G[t, i] = \prod_{j \ne i} (1 - Q_{tj} p_j)$ can equal $1$.
- **Lean counterexample**: `Papers.arxiv_2201_12325.exists_appD_division_singularity` in [`GradientAndAlgorithm.lean`](Papers/arxiv_2201_12325/GradientAndAlgorithm.lean) on $T = 1, N = 2$ with $p = (0, 1)$ and $Q = \begin{pmatrix} 1 & 1 \end{pmatrix}$ proves $1 - Q_{0, 1} p_1 = 0$, $H[0] = 0$, and $G[0, 1] = 1 \neq 0 = H[0] / (1 - Q_{0, 1} p_1)$.
- **Amended statements**:
  - Guarded division identity `intermG_eq_div_intermH` under `1 - Q t i * p i ≠ 0` and unconditional multiplicative identity `intermG_mul_eq_intermH` ([`GradientAndAlgorithm.lean`](Papers/arxiv_2201_12325/GradientAndAlgorithm.lean)).
  - Unconditional division-free $O(TN)$ prefix–suffix formula `intermGPrefixSuffix_eq_intermG` ([`GradientAndAlgorithm.lean`](Papers/arxiv_2201_12325/GradientAndAlgorithm.lean)).

### 2. Unguarded division by `1 - Q_{lm} p_m` in the factorized gradient (Appendix F)

- **Source location**: `main.tex` (`arXiv:2201.12325v1`), Appendix F, lines 590–594:
  $$\nabla_{Q_{lm}} f(Q) = \frac{p_m}{1 - Q_{lm} p_m} J[l] - (1 - p_m) G[l, m] F[l, m] \left(\frac{1}{1 - Q_{lm} p_m}\right).$$
- **Note**: At boundary configurations with $Q_{lm} = 1$ and $p_m = 1$, the denominator $1 - Q_{lm} p_m$ vanishes, so both fractions divide by $0$ (evaluating to $0 - 0 = 0$ in totalized `ℝ` arithmetic), whereas the actual partial derivative $\frac{\partial f}{\partial Q_{lm}}(Q)$ can be nonzero.
- **Lean counterexample**: `Papers.arxiv_2201_12325.exists_appF_grad_division_singularity` in [`GradientAndAlgorithm.lean`](Papers/arxiv_2201_12325/GradientAndAlgorithm.lean) on $T = 1, N = 2$ with $p = (0, 1)$, $Q = \begin{pmatrix} 1 & 1 \end{pmatrix}$, and $(l, m) = (0, 1)$ proves $1 - Q_{0, 1} p_1 = 0$ and `gradEntry p Q 0 1 = 1 ≠ 0`.
- **Amended statements**:
  - Guarded factorized gradient identity `gradEntry_eq_factorized` under the hypothesis `1 - Q l m * p m ≠ 0` ([`GradientAndAlgorithm.lean`](Papers/arxiv_2201_12325/GradientAndAlgorithm.lean)).
  - Unconditional division-free $O(TN)$ prefix–suffix algorithm `gradEntryFast_eq_gradEntry` ([`GradientAndAlgorithm.lean`](Papers/arxiv_2201_12325/GradientAndAlgorithm.lean)).

### 3. Unguarded division in `F[l, i] = H[i] / (1 - Q_{li} G[l, i])` even for interior priors (Appendix F)

- **Source location**: `main.tex` (`arXiv:2201.12325v1`), Appendix F, line 597:
  $$H[i] \triangleq \prod_{t=1}^T (1 - Q_{ti} G[t, i]), \qquad F[l, i] = \frac{H[i]}{1 - Q_{li} G[l, i]}.$$
- **Note**: Even when every prior is strictly interior ($p_i \in (0, 1)$ for all $i$, so $1 - Q_{ti} p_i \neq 0$ everywhere), a row of $Q \in [0, 1]^{T \times N}$ can satisfy $Q_{li} = 1$ and $Q_{lj} = 0$ for all $j \neq i$ (for instance, at any binary iterate where test $l$ tests individual $i$ alone). Then $G[l, i] = 1$, so $1 - Q_{li} G[l, i] = 0$ and $H[i] = 0$, making $H[i] / (1 - Q_{li} G[l, i])$ undefined ($0 / 0$) while $F[l, i]$ need not vanish. Moreover, substituting the resulting $0 / 0 = 0$ value into $J[l]$ also alters other gradient entries $(l, m)$ for $m \neq i$ where $1 - Q_{lm} p_m \neq 0$.
- **Lean counterexample**: `Papers.arxiv_2201_12325.exists_appF_fmat_division_singularity` in [`GradientAndAlgorithm.lean`](Papers/arxiv_2201_12325/GradientAndAlgorithm.lean) on $T = 2, N = 2$ with strictly interior priors $p = (1/3, 1/2)$ and $Q = \begin{pmatrix} 1 & 0 \\ 1/2 & 1/2 \end{pmatrix}$ proves:
  1. $p_i \in (0, 1)$ and $1 - Q_{ti} p_i \neq 0$ for all $t, i$;
  2. $1 - Q_{0, 0} G[0, 0] = 0$ and $H[0] = 0$, whereas $F[0, 0] = 5/8 \neq 0$;
  3. substituting $F_{\mathrm{div}}[l, i] = H[i] / (1 - Q_{li} G[l, i])$ into the factorized gradient formula at $(l, m) = (0, 1)$ evaluates to $-7/36$, whereas the exact partial derivative `gradEntry p Q 0 1` equals $1/72$.
- **Amended statements**:
  - Guarded division identity `intermFMat_eq_div_intermHCol` under `1 - Q l i * intermG p Q l i ≠ 0` and unconditional multiplicative identity `intermFMat_mul_eq_intermHCol` ([`GradientAndAlgorithm.lean`](Papers/arxiv_2201_12325/GradientAndAlgorithm.lean)).
  - Unconditional division-free $O(TN)$ prefix–suffix computation `intermFMatPrefixSuffix_eq_intermFMat` and `gradEntryFast_eq_gradEntry` ([`GradientAndAlgorithm.lean`](Papers/arxiv_2201_12325/GradientAndAlgorithm.lean)).

## Source & Attribution

- **Title**: *Improving Group Testing via Gradient Descent*
- **Author(s)**: Sundara Rajan Srinivasavaradhan, Pavlos Nikolopoulos, Christina Fragouli, Suhas Diggavi
- **Copyright**: Copyright © 2022 Sundara Rajan Srinivasavaradhan, Pavlos Nikolopoulos, Christina Fragouli, Suhas Diggavi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.12325 (`arXiv:2201.12325v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Verified strictly against the compiled TeX of `arXiv:2201.12325v1` (`main.tex`, stopping at `\end{document}` and excluding `%`-comments and `\iffalse...\fi` blocks such as the commented-out `Algorithm 1` listing and box-plot figures).
- **Formalized coverage**: Covers all mathematical models, theorems, corollaries, relaxation equivalences, calculus derivatives, projected gradient descent updates, and $O(TN)$ factorizations from Sections 2–4 and Appendices A, B, D, E, and F.
- **Outside formalization scope**: Numerical Monte-Carlo simulations and `pgfplots` figures (Section 5, Appendices C and G) and the external Coupon Collector Algorithm (CCA) sampling distribution referenced in Section 4.1 are empirical/external prose without closed-form theorem statements in the source and are not formalized.
- **Statement discrepancies**: Appendices D and F contain three unguarded division expressions that encounter $0/0$ or division-by-zero singularities under the paper's standing assumptions; see `## Formalization Notes`. Each is handled both by proving the exact guarded identity under an explicit nonzero-denominator assumption and by providing an unconditional, division-free $O(TN)$ prefix–suffix algorithm (`gradEntryFast_eq_gradEntry`).

## Module Structure and Source Correspondence

| Source section / label | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec. 2.1 (Eqs. (1)–(5), `main.tex:181–224`) | [`DNDModel.lean`](Papers/arxiv_2201_12325/DNDModel.lean) | `testResult`, `dndEstimate`, `dndEstimate_eq_one_of_infected`, `gammaTerm`, `errorCount`, `expectedErrors`, `expectedErrors_eq_sum_cond_prob`, `expectedErrors_eq_sum_expectation_gamma`, `exists_isMinOn_expectedErrors` |
| Sec. 2.2 (Lemma 1, Eqs. (6)–(7), `main.tex:230–254`) & App. A (Eqs. (13)–(14), `main.tex:501–520`) | [`CombinatorialRelaxation.lean`](Papers/arxiv_2201_12325/CombinatorialRelaxation.lean) | `bernoulliRelObj`, `bernoulliRelObjReal`, `boolVecToUnitInterval`, `boolMatToRealMat`, `le_bernoulliRelObj_of_isMinOn`, `isMinOn_boolVecToUnitInterval`, `isLeast_bernoulliRelObj_iff_isLeast_hypercube`, `combRelaxation_prob_isMinOn_eq_one`, `ae_isMinOn_of_isMinOn_bernoulliRelObj`, `isMinOn_round_of_isMinOn_bernoulliRelObj` |
| Sec. 3.1 (Theorem 1, `main.tex:260–283`) & App. B (Lemma 2, Eq. (15), `main.tex:522–540`) | [`LowerBound.lean`](Papers/arxiv_2201_12325/LowerBound.lean) | `isLogSupermodularMeasure_bernoulliProdMeasure`, `fkg_integral_mul_le`, `fkg_integral_prod_ge_prod_integral`, `gammaTerm_monotone`, `integral_gammaTerm_eq`, `errorsLB`, `errorsLB_le_expectedErrors` |
| Sec. 3.2–3.3 (Corollary 1, Eqs. (8)–(12), `main.tex:297–358`) | [`LowerBound.lean`](Papers/arxiv_2201_12325/LowerBound.lean) | `errorsLBRelObj`, `closedFormObj`, `errorsLBRelObj_eq_closedFormObj`, `isLeast_closedFormObj_iff_isLeast_errorsLB`, `isMinOn_round_of_isMinOn_closedFormObj`, `ae_isMinOn_errorsLB_of_isMinOn_closedFormObj` |
| Sec. 4 (`main.tex:400–446`), App. D (`main.tex:557–565`), App. E (Eq. (16), `main.tex:567–580`), App. F (`main.tex:581–598`) | [`GradientAndAlgorithm.lean`](Papers/arxiv_2201_12325/GradientAndAlgorithm.lean) | `intermH`, `intermG`, `intermF`, `intermG_eq_div_intermH`, `gradEntry`, `gradMatrix`, `gradLinearMap`, `hasFDerivAt_closedFormObj`, `contDiff_closedFormObj`, `hasDerivAt_closedFormObj_coord`, `intermFMat`, `intermHCol`, `intermJ`, `intermFMat_eq_div_intermHCol`, `gradEntry_eq_factorized`, `meanPrior`, `ccwColWeight`, `clampUnitVal`, `clampUnitBox`, `pgdStep`, `pgdIterate`, `stochasticReinitExpectation_eq_closedFormObj`, `prefixProd`, `suffixProd`, `leftExcludedSum`, `rightExcludedSum`, `gradEntryFast`, `gradEntryFast_eq_gradEntry` |

## Non-Vacuity Witnesses and Counterexamples

Each module includes concrete finite-dimensional witnesses verifying joint hypothesis satisfiability and strict separation on intended-domain parameters:

- `exists_combRelaxation_witness_fin2`, `exists_combRelaxation_interior_witness_fin2` ([`CombinatorialRelaxation.lean`](Papers/arxiv_2201_12325/CombinatorialRelaxation.lean))
- `exists_dnd_zero_fn_fp_witness` ([`DNDModel.lean`](Papers/arxiv_2201_12325/DNDModel.lean))
- `exists_lowerBound_strict_gap_witness` ([`LowerBound.lean`](Papers/arxiv_2201_12325/LowerBound.lean)): heterogeneous strictly interior priors on `Fin 2 × Fin 3` exhibiting $0 < \mathcal{E}_{LB}(G) = 75/128 < 21/32 = \mathcal{E}(G)$.
- `exists_pgd_gradient_nonvacuity_witness` ([`GradientAndAlgorithm.lean`](Papers/arxiv_2201_12325/GradientAndAlgorithm.lean)): strictly interior heterogeneous priors with positive objective, nonzero gradient, `HasDerivAt`, PGD unit-box invariance, fast-gradient equality, and stochastic re-initialization expectation identity.
- `exists_appD_division_singularity`, `exists_appF_grad_division_singularity`, `exists_appF_fmat_division_singularity` ([`GradientAndAlgorithm.lean`](Papers/arxiv_2201_12325/GradientAndAlgorithm.lean)): explicit counterexamples to the unguarded division identities in Appendices D and F.
