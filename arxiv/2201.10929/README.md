# Task-Oriented Image Semantic Communication Based on Rate-Distortion Theory (`arXiv:2201.10929v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the information-theoretic formulation, optimality conditions,
variational loss relaxations, and mutual-information bounds from:

> Fangfang Liu, Wanjie Tong, Yang Yang, Zhengfen Sun, and Caili Guo,
> *Task-Oriented Image Semantic Communication Based on Rate-Distortion Theory*,
> `arXiv:2201.10929v3` (2022).

## Formalization Notes

All references below are to the compiled text of `main.tex` in version `arXiv:2201.10929v3`. Item 1 documents the explicit finite-alphabet and interior-simplex domain hypotheses used in Theorem 1 (`Papers/arxiv_2201_10929/SelfConsistent.lean`); Items 2–5 each provide a compiling counterexample on genuine intended-domain carriers and a sharp amended theorem in `Papers/arxiv_2201_10929/Errata.lean` for the four typographical errors in `main.tex`.

### 1. Finite alphabets and interior positivity in Theorem 1 (`main.tex:370–393`, `1017–1144`)

- **Compiled statement (`arXiv:2201.10929v3`, Section III-B, Theorem 1, Eqs. (18)–(21), `main.tex:370–393`)**:
  States the coupled self-consistent equations for $p(\hat{\bm{x}} \mid \bm{x})$, $p(\hat{\bm{x}})$, $p(\bm{y} \mid \hat{\bm{x}})$, and $\mu(\bm{x})$ without explicitly listing finiteness of the alphabets or strict positivity hypotheses.
- **Note**:
  Appendix B (`main.tex:1031–1144`) writes finite discrete sums ($\sum_{\bm{x}}$, $\sum_{\hat{\bm{x}}}$, $\sum_{\bm{y}}$), differentiates $\mathcal{L}(p(\hat{\bm{x}} \mid \bm{x}))$ with respect to individual transition entries $p(\hat{\bm{x}} \mid \bm{x})$, takes logarithms $\log(p(\hat{\bm{x}} \mid \bm{x}) / p(\hat{\bm{x}}))$, and divides by $p(\bm{x})$, $p(\hat{\bm{x}} \mid \bm{x})$, and $p(\hat{\bm{x}})$. In particular, if $p(\bm{x}) = 0$ then the row $p(\cdot \mid \bm{x})$ carries zero weight in the Lagrangian and is unconstrained, and if $p(\hat{\bm{x}}) = 0$ then $p(\bm{y} \mid \hat{\bm{x}})$ is undefined ($0/0$).
- **Formalization (`Papers/arxiv_2201_10929/SelfConsistent.lean`)**:
  - `toscSr_selfConsistent_equations` makes explicit the finite discrete alphabets (`[Fintype ιX] [Nonempty ιX] [Fintype ιXHat] [Fintype ιY]`) and strict interior positivity (`0 < pX x`, `0 < pYGivenX x y`, `0 < q x xHat`), from which strict positivity of the induced marginal `0 < channelMarginal pX q xHat` and downstream conditional `0 < downstreamCondLaw pX pYGivenX q xHat y` is proved rather than assumed separately.
  - `exists_bool_toscSr_stationary_witness` exhibits a concrete non-degenerate `Bool × Bool` stationary point satisfying every hypothesis and conclusion simultaneously.

### 2. Blahut–Arimoto downstream conditional update (Eq. (23), `main.tex:410`)

- **Compiled statement (`arXiv:2201.10929v3`, Section III-B, Eqs. (22)–(23), `main.tex:405-413`)**:
  For the $k$-th alternating iteration, Eq. (23) (`main.tex` line 409) updates $p_{k+1}(\hat{\bm{x}}) = \sum_{\bm{x}} p(\bm{x}) p_k(\hat{\bm{x}} \mid \bm{x})$ and the third line of Eq. (23) (`main.tex` line 410) writes:
  $$p_{k+1}(\bm{y} \mid \hat{\bm{x}}) = \sum_{\bm{y}} p(\bm{y} \mid \bm{x}) \frac{p_k(\hat{\bm{x}} \mid \bm{x}) p(\bm{x})}{p_k(\hat{\bm{x}})}.$$
- **Note**:
  1. The summation index is written as $\sum_{\bm{y}}$ rather than $\sum_{\bm{x}}$, which sums out the label variable $\bm{y}$ while leaving $\bm{x}$ unbound, inconsistent with the Bayesian update in Theorem 1 (Eq. (20) at `main.tex:384`, proved in Appendix B Eq. (53) at `main.tex:1047`).
  2. Even after replacing $\sum_{\bm{y}}$ with $\sum_{\bm{x}}$, dividing by the previous iterate $p_k(\hat{\bm{x}})$ instead of the updated marginal $p_{k+1}(\hat{\bm{x}}) = \sum_{\bm{x}} p(\bm{x}) p_k(\hat{\bm{x}} \mid \bm{x})$ violates probability normalization $\sum_{\bm{y}} p_{k+1}(\bm{y} \mid \hat{\bm{x}}) = 1$ whenever $p_{k+1}(\hat{\bm{x}}) \ne p_k(\hat{\bm{x}})$.
- **Counterexample & repair (`Papers/arxiv_2201_10929/Errata.lean`)**:
  - `exists_blahutArimoto_downstreamUpdate_erratum_counterexample` constructs strictly positive distributions on `Bool × Bool` satisfying all positivity and stochasticity hypotheses where both `paperRawDownstreamUpdate` (summing over $y$) and `paperStaleDenomDownstreamUpdate` (summing over $x$ with stale denominator $p_k(\hat{x})$) have row sum $2 \ne 1$.
  - `repaired_blahutArimoto_downstreamUpdate` uses `downstreamCondLaw pX pYGivenX q` (summing over $x$ and normalizing by `channelMarginal pX q xHat`), proving strict positivity, row normalization to $1$, Bayes' rule, and monotone Blahut–Arimoto descent.

### 3. Continuous Gaussian mixture entropy density (Eq. (25), `main.tex:450`)

- **Compiled statement (`arXiv:2201.10929v3`, Section IV-A, Eqs. (25)–(27), `main.tex:449-459`)**:
  $$p_c(z_i) = \sum_{m=1}^{M} \alpha_m \frac{1}{\sigma_m 2\pi} e^{-\frac{1}{2}\left(\frac{z_i - \mu_m}{\sigma_m}\right)}, \qquad p(z_i) = \int_{z_i - 1/2}^{z_i + 1/2} p_c(x)\,dx, \qquad L_R = -\log_2 p(\bm{z}).$$
- **Note**:
  1. In Eq. (25) (`main.tex` line 450), the exponent is missing its square, writing $-\frac{1}{2}\bigl(\frac{z_i - \mu_m}{\sigma_m}\bigr)$ rather than $-\frac{1}{2}\bigl(\frac{z_i - \mu_m}{\sigma_m}\bigr)^2$. Consequently $p_c(z_i)$ grows exponentially as $z_i \to -\infty$ and is not integrable on $\mathbb{R}$.
  2. The normalization constant in Eq. (25) has $2\pi$ rather than $\sqrt{2\pi}$ in the denominator; even after restoring the square in the exponent, a normalized mixture integrates to $1/\sqrt{2\pi} \ne 1$ on $\mathbb{R}$.
- **Counterexample & repair (`Papers/arxiv_2201_10929/Errata.lean` & `VariationalLoss.lean`)**:
  - `paperRawGmmDensity_not_integrable` proves that on a single standard component (`ι = Fin 1`, $\alpha_0 = 1, \mu_0 = 0, \sigma_0 = 1$), the literal formula `paperRawGmmDensity` is not Lebesgue integrable on $\mathbb{R}$.
  - `integral_paperSquaredGmmDensity_eq` and `integral_paperSquaredGmmDensity_ne_one` show that for every simplex weight vector `p : StdSimplex ℝ≥0 ι` and positive scales $0 < \sigma_i$, restoring only the exponent square gives $\int_{\mathbb{R}} p_c^{\mathrm{sq}}(z)\,dz = 1/\sqrt{2\pi} \ne 1$.
  - `repaired_gaussianMixturePDFReal_properties` (together with `integrable_gaussianMixturePDFReal`, `integral_gaussianMixturePDFReal_eq_one`, `gmmBinProb_pos_and_le_one`, and `gmmRateLossBase2_nonneg`) states the repaired model directly on canonical `TauCeti.Probability.gaussianMixturePDFReal p m (fun i ↦ ⟨σ i ^ 2, sq_nonneg (σ i)⟩)`, proving Lebesgue integrability, unit total integral, unit-bin probabilities in $(0, 1]$ (Eq. (26)), and nonnegative base-2 rate loss $L_R(\bm{z}) \ge 0$ (Eq. (27)).

### 4. Gaussian decoder density and negative log-likelihood (Eqs. (40)–(41), `main.tex:557, 568`)

- **Compiled statement (`arXiv:2201.10929v3`, Section IV-B2, Eqs. (39)–(41), `main.tex:546, 557, 568`)**:
  After introducing $p(\bm{x} \mid \bm{z}) = \mathcal{N}(\bm{x}; \mu, \sigma^2 I_D)$ with $\mu = \hat{\bm{x}}$ in Eq. (39), Eqs. (40) and (41) (`main.tex` lines 557 and 568) write:
  $$p(\bm{x} \mid \bm{z}) = \frac{1}{\prod_{i=1}^{D}\sqrt{2\pi \sigma_i^2}} \exp\left(-\frac{1}{2}\left\|\frac{\bm{x} - \hat{\bm{x}}}{\sigma^2}\right\|^2\right),$$
  $$-\ln(p(\bm{x} \mid \bm{z})) = \frac{1}{2}\left\|\frac{\bm{x} - \hat{\bm{x}}}{\sigma^2}\right\|^2 + \frac{D}{2}\ln 2\pi + \frac{1}{2}\sum_{i=1}^{D}\ln \sigma_i^2.$$
- **Note**:
  Inside the squared Euclidean norm, dividing $\bm{x} - \hat{\bm{x}}$ by $\sigma^2$ rather than $\sigma$ produces variance scaling $\sigma^4$ instead of $\sigma^2$ in the exponent and quadratic MSE term. (The notation also mixes scalar $\sigma^2$ inside the norm with coordinatewise $\sigma_i^2$ in the prefactor.)
- **Counterexample & repair (`Papers/arxiv_2201_10929/Errata.lean` & `VariationalLoss.lean`)**:
  - `integral_paperRawGaussianDecoderDensity_eq` proves that in every dimension $D \in \mathbb{N}$ and isotropic scale $\sigma > 0$, the literal density integrates over `EuclideanSpace ℝ (Fin D)` to $\sigma^D$, hence `integral_paperRawGaussianDecoderDensity_ne_one` fails normalization whenever $D \ge 1$ and $\sigma \ne 1$ (e.g., $\sigma = 2$).
  - `paperRawGaussianNegLogLik_ne_true` proves that on `EuclideanSpace ℝ (Fin D)` for $D \ge 1$ and $\sigma = 2$, the literal negative log-likelihood disagrees with $-\ln \mathcal{N}(\hat{\bm{x}}, \sigma^2 I_D)$ (`TauCeti.Probability.multivariateGaussianPDFReal μ ((2 ^ 2) • 1) x`) at $\bm{x} = \bm{\mu} + \bm{e}_0$.
  - `repaired_multivariateGaussianPDFReal_decoder` and `gaussianDecoder_negLogLik_eq_expectedPixelDistortion` prove on `TauCeti.Probability.multivariateGaussianPDFReal μ ((σ ^ 2) • 1)` over `EuclideanSpace ℝ (Fin D)` that the repaired isotropic Gaussian density integrates to $1$ and has expected negative log-likelihood $\frac{D}{2}\ln(2\pi\sigma^2) + \frac{1}{2\sigma^2} D_R(\bm{X}, \hat{\bm{X}})$.

### 5. Contrastive Log-Ratio Upper Bound `I_CLUB` (Eq. (44), `main.tex:605`)

- **Compiled statement (`arXiv:2201.10929v3`, Section IV-B2, Eq. (44), `main.tex:605`)**:
  $$I_{\text{CLUB}} := \mathbb{E}_{p(\bm{x},\bm{y})}[\log p(\bm{y} \mid \bm{x})]\,\mathbb{E}_{p(\bm{x})}\mathbb{E}_{p(\bm{y})}[\log p(\bm{y} \mid \bm{x})].$$
- **Note**:
  In Eq. (44) (`main.tex` line 605), a subtraction sign is omitted between the two expectations, turning the difference $\mathbb{E}_{p(\bm{x},\bm{y})}[\log p(\bm{y} \mid \bm{x})] - \mathbb{E}_{p(\bm{x})}\mathbb{E}_{p(\bm{y})}[\log p(\bm{y} \mid \bm{x})]$ (correctly stated in Algorithm 4 line 10 at `main.tex:695-696`) into a product of two nonpositive expectations.
- **Counterexample & repair (`Papers/arxiv_2201_10929/Errata.lean`)**:
  - `paperRawClubProduct_pos_at_uniform_indep` shows that on the uniform independent distribution on `Bool × Bool`, mutual information is $0$ whereas `paperRawClubProduct` equals $(\ln 2)^2 > 0$.
  - `exists_paperRawClubProduct_lt_mutualInfoSum` constructs a strictly positive correlated joint distribution on `Bool × Bool` ($19/40$ on the diagonal, $1/40$ off-diagonal) with exact conditional $q(x, y) = p(x, y)/p_X(x)$ for which `paperRawClubProduct p q < mutualInfoSum p`, giving a counterexample to the upper-bound property stated at `main.tex:609`.
  - `repaired_clubUpperBound_holds` verifies that the contrastive difference `clubUpperBound p q` vanishes at uniform independence and upper-bounds `mutualInfoSum p` on the correlated binary distribution (and in general via `mutualInfoSum_le_clubUpperBound_exact`).

## Source & Attribution

- **Title**: *Task-Oriented Image Semantic Communication Based on Rate-Distortion Theory*
- **Author(s)**: Fangfang Liu, Wanjie Tong, Yang Yang, Zhengfen Sun, Caili Guo
- **Copyright**: Copyright © 2022 Fangfang Liu, Wanjie Tong, Yang Yang, Zhengfen Sun, Caili Guo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10929 (`arXiv:2201.10929v3`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, and theorems in Sections III–IV and Appendices A–B of `arXiv:2201.10929v3` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms:

- **Formalized mathematical scope**:
  - **Section III-A (System model, Eqs. (1)–(9))**: deterministic semantic codec pipeline (`SemanticCodec`), Rayleigh fading channel transfer (`rayleighChannelOutput`), and the resulting Markov chains (`Y - X - Z`, `Y - X - \hat{X}`, `Y - \hat{X} - \hat{Y}`, `X - Z - \hat{X}`) both noiselessly and across an independent Rayleigh fading channel (`isMarkovTriple_rayleigh_channel_rate`, `isMarkovTriple_rayleigh_channel_task`).
  - **Section III-B & Appendix A (Problem formulation & Lemma 1, Eqs. (10)–(17), (45)–(50))**: MSE pixel-level distortion $D_R$ on `EuclideanSpace ℝ (Fin d)`, KL-divergence task-relevant distortion $D_T$, coupled semantic distortion $D_S = D_R + \beta D_T$, and Lemma 1 ($D_T(X, \hat{X}) = I(X; Y \mid \hat{X}) = I(X; Y) - I(\hat{X}; Y) \ge 0$) in measure-theoretic, kernel-sum, and base-2 logarithmic forms.
  - **Section III-B & Appendix B (Theorem 1 & Blahut–Arimoto descent, Eqs. (18)–(23), (51)–(66))**: first-order Lagrangian calculus on the interior row-simplex, KKT stationarity proving the coupled self-consistent Gibbs equations of Theorem 1, global optimality of any self-consistent fixed point in the convex regime $0 \le \beta \le \lambda$, monotone descent of the three-step alternating Blahut–Arimoto iteration, and fixed-decoder reduction to classical rate–distortion.
  - **Section IV-A & IV-B (Variational relaxation & MI interpretation, Eqs. (24)–(44))**: unbiasedness of the uniform additive quantization noise proxy, Gaussian mixture entropy density (`TauCeti.Probability.gaussianMixturePDFReal`), unit-bin probabilities (`gmmBinProb`), and base-2 rate loss (`gmmRateLossBase2`), entropy rate bound $I(X; \hat{X}) \le I(X; Z) = H(Z)$, Barber–Agakov variational upper bound on $D_T$ and coupled relaxed TOSC-SR loss with exact attainment conditions, isotropic Gaussian semantic decoder negative log-likelihood / MSE relation on `TauCeti.Probability.multivariateGaussianPDFReal`, downstream DPI chain, and MINE / CLUB mutual information bounds.
  - **Section V-C (Information-theoretic explanation)**: formal mutual-information data-processing inequalities supporting the reconstruction/task trade-off analysis.
- **Empirical scope boundary**: Section IV-C ResNet-18/RFBNet neural network training pseudocode (Algorithms 1–5) and Section V numerical simulations and benchmark curves on the STL-10 and Pascal VOC 2007 datasets (Tables I–II, Figs. 4–8) are empirical procedures and experiments outside the mathematical theorem scope.

## Module Structure

- `Papers/arxiv_2201_10929/Defs.lean` — `SemanticCodec`, `rayleighChannelOutput`, `gmmBinProb`, `gmmRateLossBase2`, pixel/task/semantic distortions, extended rate–distortion Lagrangian, coupled `relaxedToscSrLoss`, and concrete `EuclideanSpace ℝ (Fin 2)` / `ℂ` / `StdSimplex` instances.
- `Papers/arxiv_2201_10929/TaskDistortion.lean` — noiseless and Rayleigh fading channel Markov chains, rate and task data-processing inequalities, Lemma 1 (`taskDistortionRV_eq_condMutualInfo`, `taskDistortionRV_eq_sub_mutualInfo`, `expectedTaskDistortionKernel_eq_sub_mutualInfo`, `expectedTaskDistortionBase2_eq_sub_mutualInfoBase2`), and a Boolean non-vacuity witness.
- `Papers/arxiv_2201_10929/SelfConsistent.lean` — Theorem 1 (`toscSr_selfConsistent_equations`), convex sufficiency (`toscSrLagrangian_le_of_selfConsistent`), alternating Blahut–Arimoto monotone descent (`blahutArimoto_step_monotone_descent`), fixed-decoder reduction (`blahutArimoto_fixed_decoder_reduction`), and a `Bool × Bool` stationary witness.
- `Papers/arxiv_2201_10929/VariationalLoss.lean` — quantizer unbiasedness, Gaussian mixture bin probability and rate loss bounds, deterministic-encoder rate bound, coupled Barber–Agakov relaxation (`toscSrObjective_le_relaxedLoss`, `toscSrObjective_eq_relaxedLoss`), isotropic Gaussian decoder NLL–MSE identity (`gaussianDecoder_negLogLik_eq_expectedPixelDistortion`), DPI chain (`downstream_task_dpi_chain`), MINE/CLUB bounds (`mine_and_club_bounds`), and non-degenerate lossy and lossless witnesses.
- `Papers/arxiv_2201_10929/Errata.lean` — compiling counterexamples on genuine carriers and sharp amended theorems for the four compiled formula discrepancies in `arXiv:2201.10929v3`.
- `## Formalization Notes` — detailed mathematical notes on Theorem 1's explicit domain hypotheses and the four source discrepancies.

Shared foundations reused across `Papers/arxiv_2201_10929/`:

- `PaperLib/InformationTheory/KullbackLeibler/VariationalBounds.lean` — Donsker–Varadhan / MINE variational mutual-information lower bound (`mineLowerBound`) and Contrastive Log-Ratio Upper Bound (`clubUpperBound`, `mutualInfoSum`).
- `PaperLib/InformationTheory/RateDistortion/Basic.lean` — discrete Markov triples, Information Bottleneck conditional KL equivalence, and Barber–Agakov conditional cross-entropy variational bounds.
- `PaperLib/InformationTheory/RateDistortion/GibbsSimplex.lean` — Gibbs–Boltzmann channel kernels, variational KL identities, first-order mutual-information derivatives, and interior simplex KKT stationarity.
- `PaperLib/Probability/Kernel/DensityFilter.lean` & `PaperLib/Statistics/Bayesian/NormalInverseGamma.lean` — multivariate Gaussian density normalization and isotropic covariance specialization (`TauCeti.Probability.multivariateGaussianPDFReal`).
