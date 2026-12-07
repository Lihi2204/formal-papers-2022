# Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joshua Agterberg and Jeremias Sulam, *Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms* (`arXiv:2202.04061v1`).

## Formalization Notes

The notes below record two mathematical discrepancies in the compiled source `main.tex` of Joshua Agterberg and Jeremias Sulam, *Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms* (`arXiv:2202.04061v1`, 2022-02-08), together with the compiling counterexamples and amended formulations proved in `Papers/arxiv_2202_04061/`.

### 1. Orlicz $\psi_\alpha$ Norm Definition and Unit-Variance Sub-Gaussian Normalization

- **Source location**: Section 1.1 (*Notation*, `main.tex` line 126), Appendix C (, `main.tex` line 2237), and Assumption 3 (*Randomness*, , `main.tex` lines 349--353).
- **Statement in `arXiv:2202.04061v1`**:
  - Lines 126 and 2237 write
    $$\|X\|_{\psi_\alpha} := \inf\bigl\{t > 0 : \mathbb{E}\bigl[\exp(|X|^\alpha / t)\bigr] \le 1\bigr\}.$$
  - Assumption 3 (line 350) specifies that each coordinate $Y_{ij}$ has unit variance ($\mathbb{E}[Y_{ij}^2] = 1$) and satisfies $\|Y_{ij}\|_{\psi_2} = 1$, while line 353 notes that Assumption 3 includes i.i.d. standard Gaussian variables $Y_i \sim \mathcal{N}(0, I_p)$.
- **Mathematical discrepancy and compiling counterexamples** (`Papers/arxiv_2202_04061/OrliczConcentration.lean`):
  1. Under the literal unshifted formula $\mathbb{E}[\exp(|Y|^2 / t)] \le 1$, Jensen's inequality / $\exp(u) \ge 1 + u$ gives $\mathbb{E}[\exp(|Y|^2 / t)] \ge 1 + t^{-1}\mathbb{E}[Y^2] = 1 + t^{-1} > 1$ for every $t > 0$ whenever $\mathbb{E}[Y^2] = 1$, so the infimum set is empty (`Papers.arxiv_2202_04061.empty_literal_orliczSet_of_second_moment_one`).
  2. Under the standard Luxemburg $\psi_\alpha$ quasi-norm $\inf\{t > 0 : \mathbb{E}[\exp((|Y|/t)^\alpha) - 1] \le 1\}$ of Vershynin (*High-Dimensional Probability*, 2018, Sections 2.5 and 2.7, cited in Appendix C), every random variable $Y \in L^{\psi_2}(P)$ on a probability space with $\mathbb{E}[Y^2] = 1$ satisfies
     $$\|Y\|_{\psi_2} \ge (\log 2)^{-1/2} > 1$$
     (`Papers.arxiv_2202_04061.one_lt_psiOrliczNorm_two_of_second_moment_one`). In particular, for $Y \sim \mathcal{N}(0, 1)$, $\|Y\|_{\psi_2} = \sqrt{8/3} > 1$ (`Papers.arxiv_2202_04061.gaussianReal_zero_one_psiOrliczNorm_two`).
- **Resolution in Lean**:
  - Orlicz $\psi_\alpha$ norms are formalized via the canonical Luxemburg quasi-norm `ProbabilityTheory.psiOrliczNorm` (`Papers.arxiv_2202_04061.psiOrliczNorm_eq_orliczPsiNorm`).
  - Assumption 3 (`Papers.arxiv_2202_04061.IsSubgaussianNoiseMatrix` and `Papers.arxiv_2202_04061.AssumptionRandomness`) relaxes $\|Y_{ij}\|_{\psi_2} = 1$ to the standard bounded sub-Gaussian condition $\|Y_{ij}\|_{\psi_2} \le K$ for a positive parameter $K > 0$, which includes i.i.d. $\mathcal{N}(0, 1)$ noise at $K = 2$ (`Papers.arxiv_2202_04061.isSubgaussianNoiseMatrix_pi_gaussianReal`) and tracks the explicit $K$-dependence through all downstream bounds.

### 2. Direction of Left-Singular-Subspace Inclusion in Proposition 2

- **Source location**: Section B.6 (*Proof of Lemma `\ref{lem:K3}`*, Proposition 2, , `main.tex` lines 2090--2122).
- **Statement in `arXiv:2202.04061v1`**:
  - Line 2097 (repeated at line 2120) states: *"Furthermore, the left singular subspace of $\Sigma^{1/2}_{J J^c}$ must contain columns of $U_\perp$."*
- **Mathematical discrepancy and compiling counterexample** (`Papers/arxiv_2202_04061/SparsePCAModel.lean`):
  - The proof of Proposition 2 (lines 2108--2115) establishes $(\Sigma^{1/2})_{J J^c}^\top U_J = 0$, which implies that every column of $(\Sigma^{1/2})_{J J^c}$ is orthogonal to $\mathrm{range}(U_J)$ and therefore lies in $\mathrm{range}(U_\perp)$, i.e. the **reverse** inclusion
    $$\mathrm{range}\bigl((\Sigma^{1/2})_{J J^c}\bigr) \subseteq \mathrm{range}(U_\perp).$$
  - Whenever $\Sigma$ is block-diagonal across $J \times J$ and $J^c \times J^c$ with $k < |J|$ (for example, any sparse spiked covariance model $\Sigma = U \Theta U^\top + \sigma^2 I_p$ with $1 \le k < |J| < p$), one has $(\Sigma^{1/2})_{J J^c} = 0$, whose range is $\{0\}$ whereas $\dim \mathrm{range}(U_\perp) = |J| - k \ge 1$. This is verified on the concrete 3-dimensional spiked covariance matrix $\Sigma = \mathrm{diag}(4, 1, 1)$ with $J = \{0, 1\}$ and $k = 1$ in `Papers.arxiv_2202_04061.not_compl_le_range_sigmaSqrtOffDiag_spiked`.
- **Resolution in Lean**:
  - `Papers.arxiv_2202_04061.prop_sigma_props_leftSingularSubspace` proves both the projection identity $U_\perp U_\perp^\top (\Sigma^{1/2})_{J J^c} = (\Sigma^{1/2})_{J J^c}$ and the subspace inclusion $\mathrm{range}((\Sigma^{1/2})_{J J^c}) \subseteq \mathrm{range}(U_\perp)$.
  - Taking transposes gives $(\Sigma^{1/2})_{J J^c}^\top = (\Sigma^{1/2})_{J J^c}^\top U_\perp U_\perp^\top$, which is the exact factorization needed in the proof of Lemma 9 (, lines 2141--2212, formalized in `Papers.arxiv_2202_04061.lem_K3`).

## Source & Attribution

- **Title**: *Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms*
- **Author(s)**: Joshua Agterberg, Jeremias Sulam
- **Copyright**: Copyright © 2022 Joshua Agterberg, Jeremias Sulam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.04061 (`arXiv:2202.04061v1`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, assumptions, lemmas, propositions, and theorems in `main.tex` (`arXiv:2202.04061v1`) are formalized inside `namespace Papers.arxiv_2202_04061` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms. Two mathematical statement discrepancies in `arXiv:2202.04061v1` (the normalization of the Orlicz $\psi_\alpha$ quasi-norm in Section 1.1 / Section 3 / Appendix C, and the direction of the left-singular-subspace inclusion in Proposition 2 of Appendix B.6) are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

| Module | Contents | Source Correspondence (`main.tex`) |
| --- | --- | --- |
| `Papers/arxiv_2202_04061/SubspacePerturbation.lean` | Matrix $(2 \to \infty)$, Frobenius, and max-entry norms; orthogonal Procrustes alignment; $\sin\Theta$ Procrustes distance comparison (`lem_sintheta`, Lemma 10); sorted eigenvalues, leading eigenframes, and Hermitian Davis--Kahan bound (`davis_kahan_proj_bound`). | Section 1.1 (`L128`), Section 3 (`L373--413`), Section 5, Appendix A.1--A.2, Appendix C (`L2266--2271`, Lemma 10) |
| `Papers/arxiv_2202_04061/SparsePCAModel.lean` | Row-sparse leading-eigenframe model (`IsSparseLeadingEigenframe`), debiased two-stage Sparse PCA estimator (`spcaEstimator`, Algorithm 1), principal submatrix spectral decompositions, Sylvester telescoping expansions, and off-diagonal square-root bounds (`prop_sigma_props_norm`, `prop_sigma_props_leftSingularSubspace`, Proposition 2). | Section 1.1, Section 2 (`L134--184`, Algorithm 1), Appendix B.4, Appendix B.6 (`L2090--2116`, Proposition 2) |
| `Papers/arxiv_2202_04061/OrliczConcentration.lean` | Luxemburg $\psi_\alpha$ Orlicz quasi-norm bridge, generalized Bernstein inequality (`generalized_bernstein_orliczPsi1_all`, Theorem 3), Hanson--Wright inequality (`hanson_wright_orliczPsi2_all`, Theorem 4), sample bilinear max-entry concentration, and principal submatrix spectral concentration. | Section 1.1 (`L126`), Section 3 (`L349--353`), Appendix B.1 (`L1075--1163`), Appendix C (`L2232--2258`, Theorems 3--4) |
| `Papers/arxiv_2202_04061/PreliminaryBounds.lean` | Sample covariance model (`obsMatrix`, `sampleCov`, `tildeUJ`, `tildeU`), Assumptions 1--5 (`AssumptionDimensions`, `SeqAssumptionDimensions`, `AssumptionSparsistency`, `AssumptionRandomness`, `AssumptionEigenvalues`, `AssumptionClarity`), error terms $\mathcal{E}_1$--$\mathcal{E}_5$, Lemma 1 (`lem_spectral_bound`), Lemma 2 (`lem_eigengaps`), and Proposition 1 (`lem_dk`). | Section 3 (`L318--386`, Assumptions 1--5), Section 5 (`L505--537`, Lemmas 1--2, Proposition 1), Appendix A (`L601--616`), Appendix A.1 (`L618--686`), Appendix B.1 (`L1075--1203`) |
| `Papers/arxiv_2202_04061/ResidualBounds.lean` | Four-term deterministic Procrustes residual decomposition (`tildeU_sub_mul_procrustes_eq`) and high-probability $(2 \to \infty)$ bounds for $T_1$ (`lem_T1`, Lemma 3) and $T_2$ (`lem_T2`, Lemma 4). | Appendix A.2 (`L695--814`, Lemmas 3--4), Appendix B.2 (`L1236--1367`) |
| `Papers/arxiv_2202_04061/ContourBound.lean` | Riesz--Cauchy contour integral representation of spectral projector differences and high-probability $(2 \to \infty)$ bound for the leading contour residual (`lem_J1`, Lemma 5). | Appendix A.2 (`L775--782`, Lemma 5), Appendix B.3 (`L1369--1540`) |
| `Papers/arxiv_2202_04061/OrthogonalSeries.lean` | Noncommutative power-series expansion of $\Sigma_{JJ}^\perp \tilde U_J$ and high-probability $(2 \to \infty)$ bound (`lem_perp_bound`, Lemma 6). | Appendix A.2 (`L817--827`, Lemma 6), Appendix B.4 (`L1542--1828`) |
| `Papers/arxiv_2202_04061/BlockTermBounds.lean` | Four-block covariance square-root decomposition $K_1 + K_2 + K_3 + K_4$ and high-probability $(2 \to \infty)$ bounds (`lem_K1`, `lem_K2`, `lem_K3`, Lemmas 7--9). | Appendix A.2 (`L850--944`, Lemmas 7--9), Appendix B.5--B.6 (`L1832--2213`) |
| `Papers/arxiv_2202_04061/EntrywiseRecovery.lean` | General five-error-term $(2 \to \infty)$ recovery guarantees (`thm1_finite_sample`, `thm1`, Theorem 2) and incoherent well-conditioned recovery rates (`errTerms_sum_le_of_clarity`, `cor_finite_sample`, `cor`, `cor_bounded_cond`, Theorem 1). | Section 3 (`L423--436`, Theorem 1), Appendix A (`L601--616`, Theorem 2), Appendix A.2 (`L948--960`), Appendix A.3 (`L1022--1063`) |
| `Papers/arxiv_2202_04061/SpikedSparsePCAExample.lean` | High-dimensional ($p_m = (m+4)^5 > n_m = (m+4)^4$) multi-spike ($k = 2$) non-diagonal Gaussian Sparse PCA family with data-driven diagonal thresholding (`diagThresholdSPCA`), proving joint satisfiability of Assumptions 1--5 (`spiked_joint_assumptions`) and instantiating `thm1` and `cor_bounded_cond` (`spiked_thm1`, `spiked_cor_bounded_cond`, `spiked_entrywise_consistency`). | Section 1 (`L101--103`), Section 2 (`L134--184`), Section 3 (`L318--436`), Appendix A (`L601--616`) |

## Main Results

- **Theorem 2 (`Papers.arxiv_2202_04061.thm1_finite_sample`, `Papers.arxiv_2202_04061.thm1`)**: Under Assumptions 1--4, with probability at least $1 - \delta - 19 p^{-4}$ (hence at least $1 - \delta - p^{-2}$ for $p \ge 5$), the Frobenius-optimal Procrustes aligner $W_* \in \mathbb{O}(k)$ satisfies
  $$\|\tilde U - U W_*\|_{2 \to \infty} \le C_K (\mathcal{E}_1 + \mathcal{E}_2 + \mathcal{E}_3 + \mathcal{E}_4 + \mathcal{E}_5).$$
- **Theorem 1 (`Papers.arxiv_2202_04061.cor_finite_sample`, `Papers.arxiv_2202_04061.cor`, `Papers.arxiv_2202_04061.cor_bounded_cond`)**: Under Assumptions 1--5, the two-stage debiased estimator achieves
  $$\|\tilde U - U W_*\|_{2 \to \infty} \le C_{K, c_{\mathrm{inc}}} \left(\kappa^2 \sqrt{\frac{k \log p}{n}} + \kappa^3 \frac{|J| \log p}{n}\right),$$
  reducing to $O\bigl(\sqrt{k \log(p) / n} + |J| \log(p) / n\bigr)$ when $\kappa$ is bounded.
