# Uncertainty Quantification for Sparse Spectral Variational Approximations in Gaussian Process Regression

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Uncertainty quantification for sparse spectral variational approximations
in Gaussian process regression* (`arXiv:2212.11031v2`, submitted 2022-12-21, updated 2023-09-28).

## Formalization Notes

The note below records a proof-level discrepancy observed in the compiled LaTeX source
`arxiv2.tex` (`arXiv:2212.11031v2`, submitted 2022-12-21, updated 2023-09-28) of Dennis Nieman,
Botond Szabo, and Harry van Zanten, *Uncertainty quantification for sparse spectral variational
approximations in Gaussian process regression*, together with a verified Lean 4 counterexample on
a canonical carrier satisfying all standing assumptions of the paper and the repaired proof
formalized here.

---

### 1. Case 2 of the Proof of Theorem 7 Switches to $f_0 = 0$

- **Source location**: `arxiv2.tex`, Appendix A.2 (Proof of Theorem 7, end of Case 2).
- **Argument in source**: Theorem 7 asserts the existence of a single function
  $f_0 \in \mathcal{S}^\beta$ and $0 < p < 2\beta/(d + 2\beta)$ satisfying both the posterior-mean
  MSE lower bound (3.11) ($\mathrm{P}_0 \|\hat{f}_m - f_0\|^2 \gtrsim n^{-p}$) and the posterior
  non-contraction (3.12) along a subsequence. In Case 2 of Appendix A.2 (when
  $n^{p'} \sum_{j > m} \lambda_j \to \infty$ along a subsequence, eq. (A.6)), the proof switches
  to $f_0 = 0$ to apply the centered Gaussian Laplace transform.
- **Note**: When $f_0 = 0$, the variational posterior mean satisfies
  $\mathrm{P}_0 \|\hat{f}_m - 0\|^2 \le \mathrm{P}_0 \mathrm{tr}(C_m) \lesssim m/n$ (via the
  matrix bound `integral_norm_sq_varPostMean_zero_le_trace`), which is $O(n^{r - 1})$. Whenever
  $r < d/(d + 2\beta)$, we have $1 - r > 2\beta/(d + 2\beta) > p$, so
  $n^p \mathrm{P}_0 \|\hat{f}_m\|^2 \to 0$, contradicting (3.11) for every
  $p < 2\beta/(d + 2\beta)$.
- **Counterexample**: `Papers.arxiv_2212_11031.errata_thm_badcontr_zero_function_fails`
  in `Papers/arxiv_2212_11031/LowerBound.lean`. For $d = 1$, $\beta = 1$, $r = 1/4 < 1/3$,
  $m_n = \lfloor n^{1/4} \rfloor$, $\sigma = 1$, and $\lambda_j = (j + 1)^{-5/4}$, all standing
  assumptions and the Case 2 condition (A.6) hold for every $p' > 1/4$, yet for $f_0 = 0$ we have
  $n^p \mathrm{P}_0 \|\hat{f}_{m_n}\|^2 \to 0$ for every $p < 2/3$, so (3.11) fails for $f_0 = 0$.
- **Repair proved**: Theorem 7 **holds as stated** without weakening. In
  `Papers.arxiv_2212_11031.theorem_badcontr` (`Papers/arxiv_2212_11031/LowerBound.lean`), a
  single bounded lacunary function $f_0 \in \mathcal{S}^\beta$ (`lacunaryLp`, supported on dyadic
  indices $2^k - 1$) satisfies (3.11) for all prior spectra and also satisfies (3.12) in Case 2
  via the non-central Gaussian Laplace inequality
  $\mathrm{E}[\exp(-v (Z - a)^2)] \le \mathrm{E}[\exp(-v Z^2)] = (1 + 2v\lambda)^{-1/2}$
  (`integral_exp_neg_mul_sub_sq_le_of_hasLaw_gaussianReal`).

---

### Note on Earlier v1-Only Artifacts Already Resolved in v2

Two typographical slips present in the earlier `arXiv:2212.11031v1` manuscript
(`variationalUQ.tex`) were already corrected by the authors in `arXiv:2212.11031v2`
(`arxiv2.tex`):

1. **Posterior mean scaling (Section 2.1, eq. (2.4) & Appendix A.5)**: `arxiv2.tex` already uses
   the exact formula
   $\hat{f}_m(x) = K_{x\boldsymbol{u}}(\sigma^2 K_{\boldsymbol{u}\boldsymbol{u}} + K_{\boldsymbol{u}\boldsymbol{f}} K_{\boldsymbol{f}\boldsymbol{u}})^{-1} K_{\boldsymbol{u}\boldsymbol{f}} \boldsymbol{y}$.
   The formalization proves Lemma 1 and Appendix A.7 using this v2 formula (`varMeanRKHS`,
   `krrObjective_varMeanRKHS_le`, `krrObjective_eq_iff_eq_varMeanRKHS`), while retaining
   `Papers.arxiv_2212_11031.errata_eq_vpm_missing_sigma_inv_sq` in
   `Papers/arxiv_2212_11031/VariationalKRR.lean` as a historical check against the v1 wording.
2. **Effective-dimension variance sum (Section 3, Remark 6, eq. (3.9))**: `arxiv2.tex` already
   starts the second sum in
   $W_n \asymp \frac{m \wedge J_n}{n} + n \sum_{j = J_n + 1}^{m} \lambda_j^2$ at $j = J_n + 1$.
   The formalization proves this exact equivalence in `Papers.arxiv_2212_11031.varTerm_asymp`,
   while retaining `Papers.arxiv_2212_11031.errata_remark_effdim_varTerm_off_by_one` in
   `Papers/arxiv_2212_11031/LowerBound.lean` as a historical check against the v1 wording.

## Source & Attribution

- **Title**: *Uncertainty quantification for sparse spectral variational approximations in Gaussian process regression*
- **Author(s)**: Dennis Nieman, Botond Szabo, Harry van Zanten
- **Copyright**: Copyright © 2022 Dennis Nieman, Botond Szabo, Harry van Zanten (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11031v2 (`arXiv:2212.11031v2`, submitted 2022-12-21, updated 2023-09-28); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, assumptions, lemmas, propositions, theorems, remarks, and corollaries
from Sections 2–5 and Appendices A–B of `arxiv2.tex`
(`arXiv:2212.11031v2`) are formalized and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.

Section 6 (Numerical experiments) consists of empirical synthetic-data and real-data simulation
plots comparing inducing-variable methods and contains no mathematical theorems or proofs; it is
outside the formalized theorem scope. One proof-level discrepancy remaining in `arxiv2.tex` (the
$f_0 = 0$ switch in Case 2 of Appendix A.2, proof of Theorem 7) is documented with a compiling
counterexample and repaired proof in `## Formalization Notes`, along with a brief note on two
earlier v1-only typographical slips already resolved in `arxiv2.tex`.

## Canonical Carriers

- **Regression space & orthonormal basis**: `MeasureTheory.Lp ℝ 2 μ` for a probability space
  `(X, μ)` with an orthonormal basis `b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)` (0-indexed: `b j`
  corresponds to $\varphi_{j+1}$ in the paper) represented by measurable uniformly bounded
  functions `φ : ℕ → X → ℝ` satisfying `|φ j x| ≤ Cφ` (Assumption 2 / eq. (2.9)).
- **Gaussian process prior & variational posterior**: `ProbabilityTheory.hilbertGaussian` on
  `Lp ℝ 2 μ`, with covariance operator `varPostCovOp` combining the finite-rank inducing-variable
  covariance matrix `varCovMatrix` on the first $m$ spectral modes and the prior tail eigenvalues
  $\lambda_j$ ($j \ge m$).
- **Frequentist data law $\mathrm{P}_0$**: `obsMeasure μ σ f₀ n` on `(Fin n → X) × (Fin n → ℝ)`,
  defined as the pushforward of i.i.d. design points $\mu^{\otimes n}$ and i.i.d. Gaussian noise
  $\mathcal{N}(0, \sigma^2)^{\otimes n}$ under $(x, \varepsilon) \mapsto (x, f_0 \circ x + \varepsilon)$.
- **RKHS & general inducing variables**: `RKHS ℝ H X ℝ` for the KRR characterization (Lemma 1),
  and `InformationTheory.klDiv` together with `multivariateGaussian` for the Appendix A.7
  ELBO/KL variational derivation.

## Module Map

| Module | Paper sections / results | Key declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2212_11031.lean`](Papers/arxiv_2212_11031/) | Umbrella export | Re-exports all submodules |
| [`Defs.lean`](Papers/arxiv_2212_11031/Defs.lean) | Sec. 2.3–4 (eqs. (2.1), (2.7)–(2.9), (2.11)–(2.12), (3.1), (3.3), (3.5), (3.10), (4.1), (4.3); Assumption 2) | `mercerKernel`, `covOperator`, `priorGP`, `varCovMatrix`, `varPostMean`, `varPostCovOp`, `varPostMeasure`, `obsMeasure`, `nuWeight`, `biasTerm`, `varTerm`, `spreadTerm`, `contractionRateSq`, `coverageRatio`, `InSobolevSpace`, `credibleRadius`, `credibleBall` |
| [`VariationalKRR.lean`](Papers/arxiv_2212_11031/VariationalKRR.lean) | Sec. 2.1–2.2 (Lemma 1, eqs. (2.4)–(2.6)), App. A.5, App. A.7 | `varMeanRKHS`, `krrObjective_varMeanRKHS_le`, `krrObjective_eq_iff_eq_varMeanRKHS`, `inducingElbo_le_optInducing`, `inducingElbo_eq_optInducing_iff`, `integral_induced_varMean_eq`, `cov_induced_varMean_eq`, `varMean_spectral_eq_varPostMeanFun`, `varCov_spectral_eq_varPostCovKernel`, `errata_eq_vpm_missing_sigma_inv_sq` |
| [`MatrixBounds.lean`](Papers/arxiv_2212_11031/MatrixBounds.lean) | App. A.1 (Lemma 14, eqs. (A.2)–(A.3)), Vivarelli bound | `gershgorin_circle`, `trace_varCovMatrix_ge_vivarelli`, `designMeasure_gramBadEvent_le`, `trace_varCovMatrix_le_of_not_mem_gramBadEvent`, `integral_trace_varCovMatrix_le` |
| [`MeanLoss.lean`](Papers/arxiv_2212_11031/MeanLoss.lean) | Sec. 3 (Lemma 3, eq. (3.2)), App. A.6 | `shrinkOp`, `empScoreOp`, `popScoreOp`, `expected_norm_sq_varPostMean_sub_shrinkOp_le`, `lemma_loss_general`, `lemma_loss` |
| [`Contraction.lean`](Papers/arxiv_2212_11031/Contraction.lean) | Sec. 3 (Theorem 5, eq. (3.4)), App. A.1 (eq. (A.1)) | `expected_integral_norm_sq_sub_varPostMean_eq`, `theorem_contraction_of_le_general`, `theorem_contraction_general`, `theorem_contraction` |
| [`CredibleRadius.lean`](Papers/arxiv_2212_11031/CredibleRadius.lean) | Sec. 4 (Theorem 8, eq. (4.1)), App. A.3 | `varPostMeasure_credibleBall_eq`, `integral_exp_neg_mul_norm_sq_varPostMeasure`, `credibleRadius_sq_ge_spreadTerm`, `theorem_radius_general`, `theorem_radius` |
| [`Coverage.lean`](Papers/arxiv_2212_11031/Coverage.lean) | Sec. 4 (Theorem 9, eqs. (4.2)–(4.3)), App. A.4 | `theorem_coverage_part1_general`, `theorem_coverage_part2_general`, `theorem_coverage_part3_general`, `theorem_coverage_general`, `theorem_coverage` |
| [`LowerBound.lean`](Papers/arxiv_2212_11031/LowerBound.lean) | Sec. 3 (Remark 6, Theorem 7, eqs. (3.6)–(3.12)), App. A.2 | `elbowIndex`, `biasTerm_asymp`, `spreadTerm_asymp`, `varTerm_asymp`, `lacunaryLp`, `theorem_badcontr`, `errata_remark_effdim_varTerm_off_by_one`, `errata_thm_badcontr_zero_function_fails` |
| [`ExamplesPoly.lean`](Papers/arxiv_2212_11031/ExamplesPoly.lean) | Sec. 5.1 (Corollaries 10–11), App. B.1–B.2 | `corollary_polycontr_upper`, `corollary_polycontr_lower`, `corollary_polyuq_part1`, `corollary_polyuq_part2`, `corollary_polyuq_part3`, `corollary_polyuq_radius` |
| [`ExamplesExp.lean`](Papers/arxiv_2212_11031/ExamplesExp.lean) | Sec. 5.2 (Corollaries 12–13, eqs. (5.1)–(5.2)), App. B.3–B.4 | `expRescaling`, `integral_Ioi_pow_mul_exp_neg`, `exp_rpow_tail_asymp`, `corollary_expcontr_upper`, `corollary_expcontr_lower`, `corollary_expuq_part1`, `corollary_expuq_part2`, `corollary_expuq_part3`, `corollary_expuq_radius` |
| [`Witnesses.lean`](Papers/arxiv_2212_11031/Witnesses.lean) | Concrete intended-domain instantiations | `cosineBasis1D`, `cosineRep1D`, `witness_poly_contraction_and_uq`, `witness_poly_lower_bound`, `witness_exp_contraction_and_uq` |
