# General Error Analysis for Randomized Low-Rank Approximation Methods (`arXiv:2206.08793v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Youssef Diouane, Selime Gürol, Alexandre Scotto di Perrotolo, and Xavier Vasseur,
> *"A general error analysis for randomized low-rank approximation methods"*,
> `arXiv:2206.08793v2` (2022-06-17), https://arxiv.org/abs/2206.08793.

## Scope

Every mathematical definition, lemma, proposition, theorem, corollary, and analytical remark in Sections 2 and 3 of `arXiv:2206.08793v2` is formalized inside `namespace Papers.arxiv_2206_08793` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external megatheorems. Section 4 of the preprint consists solely of empirical numerical illustrations and comparison plots on synthetic $1000 \times 1000$ test matrices and contains no mathematical theorems.

## Formalization Notes

Formalization of:

> Youssef Diouane, Selime Gürol, Alexandre Scotto di Perrotolo, and Xavier Vasseur,
> *"A general error analysis for randomized low-rank approximation methods"*,
> `arXiv:2206.08793v2` (2022-06-17), https://arxiv.org/abs/2206.08793.

Each statement discrepancy below is verified against `main.tex` (`arXiv:2206.08793v2`) and accompanied by a machine-checked counterexample in `Papers/arxiv_2206_08793/Errata.lean`.

---

### 1. Missing Square on Frobenius Norm in Lemma 5

- **Location**: `main.tex` (`arXiv:2206.08793v2`), Lemma 5, lines 524 and 535.
- **Printed statement**: For $M \sim \mathcal{N}_{k,p}(0, \mathrm{Cov}(M) \otimes I_p)$ with $p > k + 1$, non-singular $\mathrm{Cov}(M)$, and $N \in \mathbb{R}^{k \times k}$,
  $$\mathbb{E}\!\left[\|M^\dagger N\|_F^2\right] = \frac{\|(N^\top \mathrm{Cov}(M)^{-1} N)^{1/2}\|_F}{p - k - 1}.$$
- **Note**: The numerator on the right-hand side omits the exponent $2$ on the Frobenius norm. As computed in the proof (`main.tex:533–535`), inverse-Wishart expectation gives
  $$\mathbb{E}\!\left[\mathrm{tr}(N^\top (M M^\top)^{-1} N)\right] = \frac{\mathrm{tr}(N^\top \mathrm{Cov}(M)^{-1} N)}{p - k - 1} = \frac{\|(N^\top \mathrm{Cov}(M)^{-1} N)^{1/2}\|_F^2}{p - k - 1},$$
  since $\mathrm{tr}(B) = \|B^{1/2}\|_F^2$ rather than $\|B^{1/2}\|_F$. Subsequent steps in Lemma 6 (`main.tex:554, 570`) and Theorem 3 (`main.tex:758`) use the squared quantity.
- **Formal repair & counterexample**:
  - Amended identity: `lemma_5_repaired` in `Papers/arxiv_2206_08793/GaussianPreparatory.lean`.
  - Counterexample: `erratum_lemma_5_missing_square` in `Papers/arxiv_2206_08793/Errata.lean` instantiates $k = 2$, $p = 4$, $\mathrm{Cov}(M) = I_2$, and $N = 2 I_2$, proving $\mathbb{E}[\|M^\dagger N\|_F^2] = 8 \neq 2\sqrt{2}$.

---

### 2. Upper Rank Boundary $p = \mathrm{rank}(\mathrm{Cov}(Z))$ in Proposition 2 and Theorems 3–5

- **Location**: `main.tex` (`arXiv:2206.08793v2`), Proposition 2 (`\label{prop:2}`, lines 679–732) and Theorems 3, 4, and 5 (`\label{thm:3}`, lines 745–816).
- **Printed statement**: Under $2 < p \le \min\{\mathrm{rank}(A), \mathrm{rank}(\mathrm{Cov}(Z))\}$ with $r = \mathrm{rank}(\mathrm{Cov}(Z))$, the non-zero mean shift bound includes the prefactor
  $$\frac{e\sqrt{r}}{r - p} \frac{\|\widehat{Z}\|_2}{\sqrt{\lambda_r}},$$
  derived in the proof of Proposition 2 (`main.tex:712, 726–731`) by bounding $\mathbb{E}[\|W^\dagger\|_2] \le \lambda_r^{-1/2} \mathbb{E}[\|(Y_r^\top)^\dagger\|_2]$ for $Y_r \sim \mathcal{N}_{r,p}(0, I_r \otimes I_p)$ via Halko–Martinsson–Tropp Proposition 10.2 / Lemma 5.
- **Note**: At the upper endpoint $p = r = \mathrm{rank}(\mathrm{Cov}(Z))$, the denominator $r - p = 0$ vanishes, and Halko–Martinsson–Tropp Proposition 10.2 requires strict rectangularity $p < r$. Independently of any division-by-zero convention, when $p = r$ (e.g., $p = r = 3$ and $\mathrm{Cov}(Z) = I_3$), $W = Y_3 \sim \mathcal{N}_{3,3}(0, I_3 \otimes I_3)$ is a square Gaussian matrix whose smallest singular value has constant density near $0$, so $\mathbb{E}[\|W^\dagger\|_2] = +\infty$ (`W ↦ ‖W†‖₂` is not integrable).
- **Formal repair & counterexamples**:
  - Amended hypothesis: strict inequality `hp_lt_r : p < CovZ.rank` in `prop_2`, `thm_3`, `thm_4`, and `thm_5` (`ExpectationPropositions.lean`, `ExpectationBounds.lean`, `ImprovedSpectralBounds.lean`), while centered (`Zhat = 0`) versions `thm_3_centered`, `thm_4_centered`, and `thm_5_centered` hold without `p < CovZ.rank`.
  - Counterexamples in `Papers/arxiv_2206_08793/Errata.lean`:
    1. `erratum_prop_2_pinv_not_integrable_at_rank_eq_p` proves (without any division by zero) that at $p = r = 3$, `fun G : Matrix (Fin 3) (Fin 3) ℝ ↦ Matrix.spectralNorm G.pinv` is not integrable under `stdGaussianMatrix 3 3`, giving a counterexample to the Proposition 2 expectation step (`main.tex:712, 731`).
    2. `erratum_thm_3_boundary_rank_eq_p` constructs $n = m = 4$, $k = 1$, $p = r = 3$ with $A = \mathrm{diag}(1, 10^{-2}, 10^{-2}, 0)$, $\mathrm{Cov}(Z) = \mathrm{diag}(1, 10^{-4}, 10^{-4}, 0)$, and nonzero $\widehat{Z}$, satisfying all stated hypotheses of Theorem 3 with $2 < p \le \min\{\mathrm{rank}(A), \mathrm{rank}(\mathrm{Cov}(Z))\}$ while $r - p = 0$ and the expected Frobenius excess error exceeds $1/4 > 1/50 > \min\{\sqrt{a_1}, \sqrt{1}\,\varphi(\sqrt{b_1})\|\Sigma_1\|_2\}$.

---

### 3. Reversed Bracketing Interval Endpoints $[\sigma_i, \sigma_{i+1}]$ in Equation `\label{eq:index:l}`

- **Location**: `main.tex` (`arXiv:2206.08793v2`), Corollary 5-RSVD, equation `\label{eq:index:l}`, line 951.
- **Printed statement**:
  $$\ell = \operatorname*{argmax}_i \left(\frac{\sqrt{1 - \gamma_i^2}}{\sigma_i^{2q}}, \frac{\sqrt{1 - \gamma_{i+1}^2}}{\sigma_{i+1}^{2q}}\right), \quad \text{with } \sigma_{k+1}\sqrt{1 + 1/(2q)} \in [\sigma_i, \sigma_{i+1}], \quad (q \in \mathbb{N}^\star).$$
- **Note**: Because singular values are ordered $\sigma_1 \ge \sigma_2 \ge \dots \ge \sigma_k$ (`main.tex:120`), $\sigma_{i+1} \le \sigma_i$, so the closed interval $[\sigma_i, \sigma_{i+1}]$ is empty whenever $\sigma_{i+1} < \sigma_i$. The intended bracketing condition is $\sigma_{k+1}\sqrt{1 + 1/(2q)} \in [\sigma_{i+1}, \sigma_i]$ (i.e., $\sigma_{i+1} \le \sigma_{k+1}\sqrt{1 + 1/(2q)} \le \sigma_i$).
- **Formal repair & counterexamples**:
  - Amended definition & unimodality proof: `rsvdOptIdx`, `exists_rsvdOptIdx_middle_branch`, and `rsvdSpecObjective_le_rsvdOptIdx` in `Papers/arxiv_2206_08793/RSVDPrep.lean`.
  - Counterexamples in `Papers/arxiv_2206_08793/Errata.lean`: `erratum_rsvd_interval_reversed` proves `Set.Icc (A.singularValue i) (A.singularValue (i + 1)) = ∅` whenever `A.singularValue (i + 1) < A.singularValue i`, and `erratum_rsvd_optIdx_middle_branch_empty` exhibits a rank-$4$ matrix $A = \mathrm{diag}(4, 11/10, 1, 1/2)$ ($k = 2, p = 4, q = 1$) strictly inside the middle branch of `\label{eq:index:l}` where no index $i$ satisfies the printed interval $[\sigma_i, \sigma_{i+1}]$.

## Source & Attribution

- **Title**: *A general error analysis for randomized low-rank approximation methods*
- **Author(s)**: Youssef Diouane, Selime Gürol, Alexandre Scotto Di Perrotolo, Xavier Vasseur
- **Copyright**: Copyright © 2022 Youssef Diouane, Selime Gürol, Alexandre Scotto Di Perrotolo, Xavier Vasseur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.08793 (`arXiv:2206.08793v2`); arXiv math.NA (2022-06-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from `arXiv:2206.08793v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module & Declaration Map

| Module | Paper Section / Labels | Key Lean 4 Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2206_08793.lean` | Root export module | Re-exports all 9 leaf modules |
| `Papers/arxiv_2206_08793/Defs.lean` | Notation & SVD / covariance setup (`\label{sec:2}`, `\label{eq:expectation_norm_omega_k:2}`–`\label{eq:expectation_norm_omega_k:CF}`) | `frobNorm`, `phi`, `svdLeftTop`, `svdLeftBot`, `svdRightTop`, `svdRightBot`, `svdSigmaTop`, `svdSigmaBot`, `svdSigmaHat`, `svdTrunc`, `svdResidual`, `tangentMatrix`, `sineMatrix`, `projCovTop`, `projCovCross`, `projCovBot`, `condCov`, `cDepSp`, `cDepF`, `cSp`, `cF`, `cTotSp`, `cTotF`, `covMinNonzeroEig`, `exists_thin_eig_posSemidef` |
| `Papers/arxiv_2206_08793/Deterministic.lean` | Section 2.1: Deterministic Error Analysis | `spectralNorm_rangeProjector_sub_eq_compl_mul`, `spectralNorm_rangeProjector_sub_le`, `lemma_1`, `thm_1_spectral`, `thm_1_frob`, `thm_1_sharper_spectral`, `thm_1_sharper_frob`, `thm_1_spectral_non_sq`, `thm_1_frob_non_sq`, `thm_1_additive_frob`, `thm_2`, `thm_2_non_sq` |
| `Papers/arxiv_2206_08793/GaussianPreparatory.lean` | Section 2.2: Gaussian Preparatory Results | `ae_rank_matrixNormalMeasure_of_posSemidef`, `ae_rank_svdLeftTop_mul_sub`, `hasLaw_svdBlocks_sub_matrixNormalMeasure`, `lemma_3`, `lemma_3_remark_cov_eq_mul_transpose`, `integral_spectralNorm_pinv_stdGaussianMatrix_le`, `lemma_4_rect`, `lemma_4`, `lemma_5_rect`, `lemma_5_repaired`, `lemma_5_frob_first_moment`, `lemma_6` |
| `Papers/arxiv_2206_08793/ExpectationPropositions.lean` | Section 2.2: Sine-Angle & Mean-Shift Propositions | `spectralNorm_sineMatrix_eq_phi`, `frobNorm_sineMatrix_sq_le_card`, `frobNorm_sineMatrix_sq_le_phi_sq`, `prop_1`, `integral_spectralNorm_pinv_sub_le`, `prop_2` |
| `Papers/arxiv_2206_08793/ExpectationBounds.lean` | Section 2.2: Main Expectation Error Bounds | `thm_3_centered`, `thm_3`, `thm_4_centered`, `thm_4` |
| `Papers/arxiv_2206_08793/ImprovedSpectralBounds.lean` | Section 2.2.2: Improved Spectral-Norm Bounds & Non-Vacuity Witness | `svdSigmaHat_eq_cfcSqrt`, `thm_5_centered`, `thm_5`, `thm_5_tighter_than_thm_4`, `exists_thm_3_4_5_intended_witness` |
| `Papers/arxiv_2206_08793/RSVDPrep.lean` | Section 3: RSVD Power-Iteration Conditioning & Optimal Index | `powerIterMat`, `rsvdSketchMeasure`, `svRatio`, `projCovTop_rsvd`, `projCovCross_rsvd`, `projCovBot_rsvd`, `condCov_rsvd`, `lem_3_rsvd`, `rsvdSpecObjective`, `rsvdOptIdx`, `rsvdOptIdx_zero`, `rsvdOptIdx_of_top_le`, `rsvdOptIdx_of_le_bot`, `exists_rsvdOptIdx_middle_branch`, `rsvdSpecObjective_le_rsvdOptIdx` |
| `Papers/arxiv_2206_08793/RSVD.lean` | Section 3: Randomized SVD Expectation Corollaries | `cor_3_rsvd`, `cor_3_rsvd_zero_le_hmt`, `cor_4_rsvd`, `cor_5_rsvd`, `exists_rsvd_q1_intended_witness` |
| `Papers/arxiv_2206_08793/Errata.lean` | Formalization notes Counterexamples (see `## Formalization Notes`) | `erratum_lemma_5_missing_square`, `erratum_prop_2_pinv_not_integrable_at_rank_eq_p`, `erratum_thm_3_boundary_rank_eq_p`, `erratum_rsvd_interval_reversed`, `erratum_rsvd_optIdx_middle_branch_empty` |
