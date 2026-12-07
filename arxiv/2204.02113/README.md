# RSVD-CUR Decomposition for Matrix Triplets (`arXiv:2204.02113v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Perfect Y. Gidisu and Michiel E. Hochstenbach, *A Restricted SVD Type CUR Decomposition for Matrix Triplets* (`arXiv:2204.02113v5`, DOI `10.1137/22m1500666`, *SIAM Journal on Scientific Computing*), built in `namespace Papers.arxiv_2204_02113` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems.

## Source & Attribution

- **Title**: *A Restricted SVD Type CUR Decomposition for Matrix Triplets*
- **Author(s)**: Perfect Y. Gidisu, Michiel E. Hochstenbach
- **Copyright**: Copyright © 2023 Perfect Y. Gidisu, Michiel E. Hochstenbach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.02113 (`arXiv:2204.02113v5`); DOI: https://doi.org/10.1137/22m1500666; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All theoretical definitions, constructions, algorithms, propositions, and theorems in Sections 1–3 of `RSVD_CUR.tex` (`L146–476`) are formalized unconditionally under standard Lean axioms, together with the homogeneous compound-symmetry and AR(1) covariance definitions/positivity characterizations (`cov:CS`, `cov:AR` at `L483–497`) and constrained generalized Gauss–Markov linear system results (`eq:guass-markov`, §4 `Example 1` at `L685–704`) from Section 4.
- **Empirical benchmarks not formalized**: The randomized MATLAB/Python numerical experiments, empirical datasets, summary tables, and convergence/classification plots in Section 4 (`exp:1`–`exp:5`, random trials of `Example 1`, Tables `tab:exps`, `table:exp1`, `MVDs`, `MLDs`, `thyroidattr`, `thyroidresults`, `markovproblem`, and Figures 1–3 in `Plots/RSVD_CUR_plots/*.tex`) and the narrative conclusions of Section 5 (`sec: con`) are experimental benchmarks and are not formalized as numerical simulations.

## Formalization Notes

Three statement discrepancies were identified in `RSVD_CUR.tex` (`arXiv:2204.02113v5`, DOI `10.1137/22m1500666`), each paired with a machine-checked counterexample in [`Errata.lean`](Papers/arxiv_2204_02113/Errata.lean) (proved under standard Lean axioms) and the sharp repaired statement:

1. **CUR middle-matrix norm optimality (`RSVD_CUR.tex:153`, `arXiv:2204.02113v5`)**:
   The text states that Stewart's middle matrix $M_* = (C^T C)^{-1} C^T A R^T (R R^T)^{-1} = C^+ A R^+$ minimizes $\lVert A - C M R \rVert$ where $\lVert \cdot \rVert$ denotes the spectral norm. In fact, $M_*$ minimizes the **Frobenius** norm $\lVert A - C M R \rVert_F$ (`Papers.arxiv_2204_02113.stewart_frobenius_optimality`), not the spectral norm. Counterexample (`Papers.arxiv_2204_02113.errata_L144_cur_spectral_not_minimal`): with $m = n = 2$, $k = 1$, $A = \begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$, and $\mathbf{p} = \mathbf{s} = (0)$, $C = \begin{bmatrix} 1 \\ 1 \end{bmatrix}$ and $R = \begin{bmatrix} 1 & 1 \end{bmatrix}$ both have rank $1$, $M_* = \begin{bmatrix} 1/2 \end{bmatrix}$ gives $\lVert A - C M_* R \rVert_2 \ge \sqrt{5/2} > 3/2$, whereas $M = \begin{bmatrix} 1/4 \end{bmatrix}$ (rank $1$) achieves $\lVert A - C M R \rVert_2 \le 3/2 < \lVert A - C M_* R \rVert_2$.

2. **Theorem 3.3 first bound for $B$ (`RSVD_CUR.tex:402`, `arXiv:2204.02113v5`)**:
   The first inequality states $\lVert B - C_B M_B R_B \rVert \le \eta_{p_B} \lVert T_{Z_{22}} \rVert + \eta_s \lVert \widehat{T}_Z \rVert \le (\eta_{p_B} + \eta_s) \lVert \widehat{T}_Z \rVert$, swapping $\lVert T_{Z_{22}} \rVert$ and $\lVert \widehat{T}_Z \rVert$. In the QR decomposition $Z = Q_Z T_Z$, the right projection leaves $B(I - U_k U_k^T) = Q_Z \widehat{T}_Z \widehat{D}_B \widehat{U}^T$ (bounded by $\eta_{p_B} \lVert \widehat{T}_Z \rVert$) while the left projection leaves $(I - Q_{Z_k} Q_{Z_k}^T) B = \widehat{Q}_Z T_{Z_{22}} \widehat{D}_B \widehat{U}^T$ (bounded by $\eta_s \lVert T_{Z_{22}} \rVert$). Counterexample (`Papers.arxiv_2204_02113.errata_L420_B_first_bound_false`): with $m = n = \ell = d = 2$, $k = 1$, $T_Z = \begin{bmatrix} 1 & -4/9 \\ 0 & 1/100 \end{bmatrix}$, $D_B = \mathrm{diag}(3/10, 9/10)$, and nontrivial orthogonal $U$, every hypothesis of Theorem 3.3 holds yet $\eta_{p_B} \lVert T_{Z_{22}} \rVert + \eta_s \lVert \widehat{T}_Z \rVert < \lVert B - C_B M_B R_B \rVert$. The sharp bound $\eta_{p_B} \lVert \widehat{T}_Z \rVert + \eta_s \lVert T_{Z_{22}} \rVert$ and the verbatim second bound $(\eta_{p_B} + \eta_s) \lVert \widehat{T}_Z \rVert$ are proved in `Papers.arxiv_2204_02113.theorem1` and `Papers.arxiv_2204_02113.theorem1_ls`.

3. **Theorem 3.3 first bound for $G$ (`RSVD_CUR.tex:403`, `arXiv:2204_02113v5`)**:
   The first inequality states $\lVert G - C_G M_G R_G \rVert \le \gamma_{k+1} (\eta_p \lVert \widehat{T}_W \rVert + \eta_{s_G} \lVert T_{W_{22}} \rVert) \le \gamma_{k+1} (\eta_p + \eta_{s_G}) \lVert \widehat{T}_W \rVert$, swapping $\lVert \widehat{T}_W \rVert$ and $\lVert T_{W_{22}} \rVert$. In the QR decomposition $W = Q_W T_W$, the right projection leaves $G(I - Q_{W_k} Q_{W_k}^T) = \widehat{V} \widehat{D}_G T_{W_{22}}^T \widehat{Q}_W^T$ (bounded by $\gamma_{k+1} \eta_p \lVert T_{W_{22}} \rVert$) while the left projection leaves $(I - V_k V_k^T) G = \widehat{V} \widehat{D}_G \widehat{T}_W^T Q_W^T$ (bounded by $\gamma_{k+1} \eta_{s_G} \lVert \widehat{T}_W \rVert$). Counterexample (`Papers.arxiv_2204_02113.errata_L421_G_first_bound_false`): with $m = n = \ell = d = 2$, $k = 1$, $T_W = \begin{bmatrix} 1 & -2 \\ 0 & 1/100 \end{bmatrix}$, $D_G = \mathrm{diag}(1/2, 1/3)$, and nontrivial orthogonal $V$, every hypothesis of Theorem 3.3 holds yet $\gamma_2 (\eta_p \lVert \widehat{T}_W \rVert + \eta_{s_G} \lVert T_{W_{22}} \rVert) < \lVert G - C_G M_G R_G \rVert$. The sharp bound $\gamma_{k+1} (\eta_p \lVert T_{W_{22}} \rVert + \eta_{s_G} \lVert \widehat{T}_W \rVert)$ and the verbatim second bound $\gamma_{k+1} (\eta_p + \eta_{s_G}) \lVert \widehat{T}_W \rVert$ are proved in `Papers.arxiv_2204_02113.theorem1` and `Papers.arxiv_2204_02113.theorem1_ls`.

## Module Map

| File | Mathematical Contents |
| :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2204_02113/Basic.lean) | Block splitting (`leftCols`, `rightCols`, `subBlock11`–`22`), `qOpNorm`/`spectralNorm` bridges, generalized `IsQuasiDiagonal` (diagonal after removing zero rows and columns, `RSVD_CUR.tex:185` footnote) and `IsMainDiagonal` (`eq:diagmat`), `RestrictedSVD`, square & rectangular double-GSVD constructions (`doubleGSVD_square_eq`, `doubleGSVD_rect_eq`), scaling laws (`rsvd_scaling_relations`), and unconditional existence (`exists_restrictedSVD`) |
| [`Applications.lean`](Papers/arxiv_2204_02113/Applications.lean) | Canonical Correlation Analysis (`ccaRatio`, Lagrange stationarity `cca_lagrange_stationary_eq_eig`, RSVD equivalence & Courant–Fischer optimality `cca_rsvd_connection` for arbitrary possibly singular-covariance `(B, G)`), constrained Gauss–Markov model (`gaussMarkov_consistent_iff`, `gaussMarkov_rsvd_equiv`, `gaussMarkov_reduced_feasible`), and compound symmetry / AR(1) covariance positive definiteness (`csCovariance_posDef_iff`, `ar1CholeskyFactor_mul_transpose`, `ar1Covariance_posDef`) |
| [`QDeim.lean`](Papers/arxiv_2204_02113/QDeim.lean) | Q-DEIM column-pivoted QR specification (`QDeimSpec` including greedy column-pivoting norm-maximization `hPivot`, entrywise bound `QDeimSpec.pivot_abs_le`, `qdeimIndices`, `qdeim_injective_and_isUnit`, and constructive existence via inductive Householder column-pivoted QR `exists_qdeim`) |
| [`DeimConnections.lean`](Papers/arxiv_2204_02113/DeimConnections.lean) | Re-exports `QDeim.lean`; CUR middle matrices (`curMiddlePinv`, `curMiddleLS`, `stewart_frobenius_optimality`), rank-$k$ RSVD-CUR & RSVD-ID (`RsvdCurSelectors`, `rsvdCurOf`, `rsvdColID`, `rsvdRowID`), DEIM (`IsDeimSelection`, `detDeimIndices`, `detDeimIndices_mul_diagonal`), Algorithm 3 (`rsvdCurDeimSelectors`, `rsvdCurDeim_isUnit`), and Proposition 3.2 (`prop1_i_cur_connection`, `prop1_i_cur_selectors_eq`, `prop1_ii_std_cur`, `prop1_iii_gcur`, `prop1_iii_dual_gcur`) |
| [`ErrorAnalysis.lean`](Papers/arxiv_2204_02113/ErrorAnalysis.lean) | Rank-$k$ truncated RSVD (`rsvdTruncA`–`G`, exact remainders & spectral bounds), QR block identities, DEIM oblique-projector QR invariance, Szyld's oblique-projector norm theorem (`spectralNorm_one_sub_deimProj_le`), and left/right orthogonal & oblique projection bounds for $A$, $B$, $G$ |
| [`Theorem1.lean`](Papers/arxiv_2204_02113/Theorem1.lean) | Symmetric-idempotent norm bounds, Mahoney's split (`cur_pinv_error_split`), Sorensen–Embree Lemma 4.2 (`sorensen_embree_lemma4_2`, `sorensen_embree_lemma4_2_ls`), Main Theorem 3.3 (`theorem1`, `theorem1_ls`), and non-degenerate joint non-vacuity witness (`theorem1_nonvacuous_witness`) |
| [`Errata.lean`](Papers/arxiv_2204_02113/Errata.lean) | Standard-Lean-axioms counterexamples (`errata_L144_cur_spectral_not_minimal`, `errata_L420_B_first_bound_false`, `errata_L421_G_first_bound_false`) |

## Source Correspondence

| Source Reference | Main Lean Declarations |
| :--- | :--- |
| §1 (`eq: cur`), Stewart Frobenius optimality | `curMiddlePinv`, `curMiddleLS`, `curMiddlePinv_eq_curMiddleLS`, `stewart_frobenius_pythagoras`, `stewart_frobenius_optimality`, `errata_L144_cur_spectral_not_minimal` |
| §1 & §4 (`eq:guass-markov`, Example 1) | `gaussMarkovObj`, `IsGaussMarkovFeasible`, `gaussMarkov_consistent_iff`, `gaussMarkov_rsvd_equiv`, `gaussMarkov_reduced_feasible` |
| §2 (`RSVD_CUR.tex:250–254`, CCA) | `ccaRatio`, `cca_scale_invariant`, `cca_lagrange_stationary_eq_eig`, `cca_rsvd_connection` |
| §2 (`eq: RSVD`, `eq:diagmat`, double GSVD, scaling) | `RestrictedSVD`, `IsQuasiDiagonal`, `isQuasiDiagonal_iff_removeZeroRowsCols`, `IsMainDiagonal`, `RestrictedSVD.IsRestrictedSVD.fromBlocks_eq`, `doubleGSVD_square_eq`, `doubleGSVD_rect_eq`, `rsvd_scaling_relations`, `exists_restrictedSVD` |
| §3.1 Definition 3.1 (`Dfn1`, `eq: rsvd-cur`) & RSVD-ID (`RSVD:ID`) | `RsvdCurSelectors`, `RsvdCurResult`, `rsvdCurOf`, `rsvdCurOf_coupling`, `rsvdColID`, `rsvdRowID`, `rsvdColID_eq_transpose_ls` |
| §3.1 Algorithms 1–3 (`algo: RSVD`, `algo: DEIM`, Q-DEIM `L291, L471`, `algo: RSVD-CUR-DEIM`) | `IsDeimSelection`, `deimIndices_isDeimSelection`, `isDeimSelection_injective_and_isUnit`, `detDeimIndices`, `detDeimIndices_mul_diagonal`, `QDeimSpec`, `QDeimSpec.pivot_abs_le`, `qdeimIndices`, `qdeim_injective_and_isUnit`, `exists_qdeim`, `rsvdCurDeimSelectors`, `rsvdCurDeim_isUnit` |
| §3.1 Proposition 3.2 (i–iii) (`pp3`) | `GsvdPair`, `gcurDeimSelectors`, `prop1_i_cur_connection`, `prop1_i_cur_selectors_eq`, `prop1_ii_std_cur`, `prop1_iii_gcur`, `prop1_iii_dual_gcur` |
| §3.2 Truncated RSVD & QR Setup (`eq: trsvd`–`part:qr`) | `rsvdTruncA`, `rsvdTruncB`, `rsvdTruncG`, `rsvd_sub_trunc_eq`, `rsvd_truncA_spectralNorm_le`, `rsvd_truncB_spectralNorm_le`, `rsvd_truncG_spectralNorm_le`, `deimProj_qr_invariant`, `spectralNorm_one_sub_deimProj_le` |
| §3.2 Sorensen–Embree Lemma 4.2 & Theorem 3.3 (`theorem1`) | `cur_pinv_error_split`, `sorensen_embree_lemma4_2`, `sorensen_embree_lemma4_2_ls`, `theorem1`, `theorem1_ls`, `theorem1_nonvacuous_witness`, `errata_L420_B_first_bound_false`, `errata_L421_G_first_bound_false` |
| §4 Covariances (`cov:CS`, `cov:AR`) | `csCovariance`, `csCovariance_quadraticForm`, `csCovariance_posDef_one`, `csCovariance_posDef_iff`, `ar1Covariance`, `ar1CholeskyFactor`, `ar1CholeskyFactor_mul_transpose`, `ar1Covariance_posDef` |

## Verification

Build the entire formalization and inspect axioms with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2204_02113'
lake exe axioms --root Papers
```
