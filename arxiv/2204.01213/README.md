# Learning Linear Symmetries in Data Using Moment Matching (`arXiv:2204.01213v1`)

Lean 4 formalization of every mathematical definition, assumption, lemma, proposition, theorem, and corollary in Colin Hagemeyer, *Learning Linear Symmetries in Data Using Moment Matching* (`arXiv:2204.01213v1`, submitted April 3, 2022), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical Mathlib measure-theoretic, inner-product, spectral, and graph carriers.

## Module Map

- [`Papers/arxiv_2204_01213.lean`](Papers/arxiv_2204_01213/): Root umbrella importing and exporting all modules below.
- [`Papers/arxiv_2204_01213/Defs.lean`](Papers/arxiv_2204_01213/Defs.lean): Definitions 1–3 (`IsSymmetry`, `IsSymmetryGroup`, `IsLinearSymmetry`, `IsAffineSymmetry`), population mean and centered covariance operator (`distMean`, `centeredCovarianceOperator`), Proposition 2 (`prop_linearSymmetry_mean_fixed`, `prop_linearSymmetry_covOp_conj`, `prop_linearSymmetry_covMatrix_conj`), Assumption 1 (`IsNormalFiniteOrderSymmetry` and orthogonality of normal finite-order operators), and Sections 4.4–4.5 non-orthogonal and labeled covariance identities.
- [`Papers/arxiv_2204_01213/GraphReduction.lean`](Papers/arxiv_2204_01213/GraphReduction.lean): Proposition 1, encoding a finite simple graph `Γ` on `Fin n` into an atomic Borel probability measure `graphEncodingMeasure Γ` on `EuclideanSpace ℝ (Fin n)` and proving that non-trivial graph automorphisms of `Γ` correspond bijectively to non-trivial linear symmetries (`prop_intractability_reduction`).
- [`Papers/arxiv_2204_01213/SpectralSymmetry.lean`](Papers/arxiv_2204_01213/SpectralSymmetry.lean): Proposition 3 (`prop_involution_of_distinct_eigenvalues`), Corollary 1 (`coro_finiteSymmetryGroup_iso_zmod2`, `G ≃* Multiplicative (Fin n → ZMod 2)`), Proposition 4 (`prop_orthogonal_decomp_sign_diag`), Proposition 5 (`prop_unfixed_mean_coord_zero`), Proposition 6 (`prop_unfixed_proj_median_zero`), and Proposition 7 (`prop_unfixed_proj_skewness_zero` for third-moment skewness, nonparametric skewness, and distance skewness around `0`).
- [`Papers/arxiv_2204_01213/MultipleSymmetries.lean`](Papers/arxiv_2204_01213/MultipleSymmetries.lean): Positive half-space cones `positiveCone`, Lemma 1 (`downward_orbit_eq_of_downwardSeq` and `lemma_downward_orbit_and_symmetry`), and Proposition 8 (`prop_downward_generating_set`, constructing the generating set `{g_j}` of `G`).
- [`Papers/arxiv_2204_01213/SampleBounds.lean`](Papers/arxiv_2204_01213/SampleBounds.lean): Section 5.1 kernels and normalized mean score, Proposition 9 (`prop_clt_bayesian_model_selection`, repaired CLT-based Bayesian model selection threshold), Theorem 1 (`thm_projected_mean_error_bound`), Corollary 2 (`coro_sample_mean_strong_consistency`, `coro_sample_mean_sqrt_n_consistency`, and `coro_sample_mean_sqrt_n_consistency_of_mse`), Corollary 3 (`coro_threshold_estimator_consistency`, amended threshold indicator consistency), and Sections 5.4 and 6 definitions.
- [`Papers/arxiv_2204_01213/Errata.lean`](Papers/arxiv_2204_01213/Errata.lean): Compiling counterexamples on genuine carriers for the three source discrepancies documented in `## Formalization Notes`.

## Scope & Verification Notes

- Every mathematical definition, assumption, lemma, proposition, theorem, and corollary in Sections 2–6 of `Involution_Learning.tex` (`arXiv:2204.01213v1`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 7 reports empirical experiments on synthetic and (E)MNIST datasets rather than mathematical theorems.
- Three local discrepancies in the compiled source statements of Proposition 9, Corollary 3, and Lemma 1 are documented in `## Formalization Notes`, accompanied by concrete counterexamples in [`Papers/arxiv_2204_01213/Errata.lean`](Papers/arxiv_2204_01213/Errata.lean) and sharp amended theorems in [`SampleBounds.lean`](Papers/arxiv_2204_01213/SampleBounds.lean) and [`MultipleSymmetries.lean`](Papers/arxiv_2204_01213/MultipleSymmetries.lean).

## Formalization Notes

The following discrepancies and formalization abstractions were identified when formalizing the compiled source `Involution_Learning.tex` (`arXiv:2204.01213v1`):

1. **Proposition 9 (`Involution_Learning.tex`, Section 5.1.1, lines 557–562) — Reversed likelihood inequality and omitted absolute value**:
   - *Compiled statement*: For $\phi(\lambda) = \lambda$ and $\lambda_i \neq 0$, the paper states
     $$P_{\mathrm{CLT}}(\hat{\mu} \mid \Sigma, m_0) > P_{\mathrm{CLT}}(\hat{\mu} \mid \Sigma, m_1) \iff \frac{\bar{x}_i}{\sqrt{\hat{\lambda}_i}} > \frac{\sqrt{(N+1)\ln(N+1)}}{N}.$$
   - *Discrepancy*: As the paper's own derivation (lines 564–574) shows, a large sample mean indicates the non-zero-mean model $m_1$ rather than the zero-mean model $m_0$, so the likelihood inequality has the opposite direction ($P_{\mathrm{CLT}}(\hat{\mu} \mid \Sigma, m_0) < P_{\mathrm{CLT}}(\hat{\mu} \mid \Sigma, m_1)$), and the threshold compares the magnitude $|\bar{x}_i|$ rather than the signed value $\bar{x}_i$. At $N = 1$, $\hat{\lambda}_i = 1$, $\bar{x}_i = 0$ (and at $\bar{x}_i = -2$), the stated equivalence fails (`erratum_prop9_reversed_inequality` and `erratum_prop9_missing_abs` in [`Errata.lean`](Papers/arxiv_2204_01213/Errata.lean)).
   - *Formalized repair*: [`prop_clt_bayesian_model_selection`](Papers/arxiv_2204_01213/SampleBounds.lean) proves the exact equivalence
     $$\mathcal{N}(\bar{x}_i \mid 0, \hat{\lambda}_i/N) < \mathcal{N}(\bar{x}_i \mid 0, \hat{\lambda}_i + \hat{\lambda}_i/N) \iff \frac{|\bar{x}_i|}{\sqrt{\hat{\lambda}_i}} > \frac{\sqrt{(N+1)\ln(N+1)}}{N}$$
     for $N \ge 1$ and $\hat{\lambda}_i > 0$.

2. **Corollary 3 (`Involution_Learning.tex`, Section 5.3, lines 691–696) — Signed threshold indicator and rate condition**:
   - *Compiled statement*: The paper writes the threshold estimator as $\hat{T}_i(\mathcal{D}) = \mathbb{I}(\hat{\mu}_i < a_n)$ where $\frac{\sqrt{n}}{a_n} \to 0$ and $a_n \to 0$ as $n \to \infty$.
   - *Discrepancy*: First, because $\hat{\mu}_i < a_n$ lacks an absolute value around $\hat{\mu}_i$, whenever $\mu_i < 0$ and $a_n \to 0$, $\hat{\mu}_{n,i} \to \mu_i < 0 < a_n$ eventually, so $\mathbb{I}(\hat{\mu}_{n,i} < a_n) \to 1 \neq 0 = T_i(P)$ (`erratum_coro3_signed_threshold` in [`Errata.lean`](Papers/arxiv_2204_01213/Errata.lean)). Second, the conditions $\sqrt{n}/a_n \to 0$ and $a_n \to 0$ cannot hold simultaneously because $\sqrt{n} = (\sqrt{n}/a_n)\,a_n \to 0$ (`erratum_coro3_rate_contradiction` in [`Errata.lean`](Papers/arxiv_2204_01213/Errata.lean)); the intended rate is $1/(\sqrt{n}\,a_n) \to 0$ (i.e., $\sqrt{n}\,a_n \to \infty$ while $a_n \to 0$).
   - *Formalized repair*: [`coro_threshold_estimator_consistency`](Papers/arxiv_2204_01213/SampleBounds.lean) proves convergence in probability of $\mathbb{I}(|\hat{\mu}_{n,k}| < a_n)$ to $T_k(P)$.

3. **Lemma 1 (`Involution_Learning.tex`, Section 4.3, lines 474–477) — Coordinate-hyperplane nullity**:
   - *Compiled statement*: For any subset $F$ of unfixed eigenvectors, the paper states $G(X_F^+) = X$ and uses $2^m \mu = \sum_{g \in G} g_* (\mu \downharpoonright X_F^+)$.
   - *Discrepancy*: Literally $G(X_F^+) = \{x \in X \mid \forall v \in F,\, \langle v, x \rangle \neq 0\}$ omits the hyperplanes $v^\perp$ (and in particular the origin $0 \notin G(X_F^+)$ whenever $F \neq \emptyset$). When $\mu$ is an arbitrary Borel probability measure placing positive mass on $v^\perp$ (such as $\mu = \delta_0$), $\mu \downharpoonright X_F^+ = 0$ and the group-averaging identity fails (`erratum_lemma1_hyperplane_mass` in [`Errata.lean`](Papers/arxiv_2204_01213/Errata.lean)); it holds under the paper's continuous-density convention (Section 2, line 324) ensuring $\mu(v^\perp) = 0$ for all $v \in F$.
   - *Formalized repair*: [`downward_orbit_eq_of_downwardSeq`](Papers/arxiv_2204_01213/MultipleSymmetries.lean) and [`lemma_downward_orbit_and_symmetry`](Papers/arxiv_2204_01213/MultipleSymmetries.lean) establish the exact orbit set $\{x \mid \forall v \in F,\, \langle v, x \rangle \neq 0\}$ and prove the group-averaging identity and symmetry-lifting conclusion under $\forall v \in F,\, \mu(\{x \mid \langle v, x \rangle = 0\}) = 0$.

4. **Corollaries 2 and 3 (`Involution_Learning.tex`, Section 5.3) — Abstracted estimator-convergence and alignment hypotheses**:
   - In [`SampleBounds.lean`](Papers/arxiv_2204_01213/SampleBounds.lean), `coro_sample_mean_strong_consistency`, `coro_sample_mean_sqrt_n_consistency`, and `coro_threshold_estimator_consistency` take estimator convergence (`hμ_as`, `hSigma_as`, `hμ_op1`, `hSigma_op1`) and eigenvalue/sign alignment (`hmatch`, `halign`) as explicit hypotheses rather than deriving empirical sample-covariance consistency and $\sqrt{n}$-consistency from i.i.d. second/fourth moments. Companion theorems [`coro_sample_mean_sqrt_n_consistency_of_mse`](Papers/arxiv_2204_01213/SampleBounds.lean) and [`strong_law_sample_mean`](Papers/arxiv_2204_01213/SampleBounds.lean) provide the $O(1/n)$ mean-squared-error specialization and the strong law of large numbers for the empirical sample mean.

## Source & Attribution

- **Title**: *Learning Linear Symmetries in Data Using Moment Matching*
- **Author(s)**: Colin Hagemeyer
- **Copyright**: Copyright © 2022 Colin Hagemeyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.01213 (`arXiv:2204.01213v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
