# Mutual Information Learned Classifiers: An Information-Theoretic Viewpoint of Training Deep Learning Classification Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of `arXiv:2209.10058v1` in `namespace Papers.arxiv_2209_10058` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records statement discrepancies identified while formalizing the compiled LaTeX source `main_AAAI2023_V2.tex` of `arXiv:2209.10058v1` (*Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of Training Deep Learning Classification Systems* by Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu, and Wei Shao). For each item, the Lean 4 formalization provides both a compiling counterexample to the literal printed formula on genuine carriers satisfying all standing assumptions of the paper and a complete proof of the amended statement under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 2 (Appendix D, Theorem 7): Main-Text Multiplication vs. Appendix D Division in $Q_Y^g$

- **Source location (`arXiv:2209.10058v1`)**: Section 3, Theorem 2 (`main_AAAI2023_V2.tex` lines 358–368) vs. Appendix D, Theorem 7 (Eq. (20), `main_AAAI2023_V2.tex` lines 707–769).
- **Note**: For a true discrete label distribution $P_Y$ and empirical distribution $\hat{P}_Y$ with ratio $R(y) := P_Y(y) / \hat{P}_Y(y)$ and $\hat{P}_Y^g(y) := \hat{P}_Y(y) R(y) = P_Y(y)$, Appendix D Eq. (20) (`main_AAAI2023_V2.tex` line 722 and line 758) defines the reweighted distribution by division:
  $$Q_Y^g(y) := Q_Y(y) / R(y).$$
  Under this Appendix D definition, $H(\hat{P}_Y^g, Q_Y^g) = H(P_Y, Q_Y) + D_{\mathrm{KL}}(P_Y \Vert \hat{P}_Y) \ge H(Y)$, so the inequality $H(Y) \le \inf_{Q_Y} H(\hat{P}_Y^g, Q_Y^g)$ holds for all $P_Y, \hat{P}_Y$, with $H(Y) = H(\hat{P}_Y^g, Q_Y^g)$ if and only if $Q_Y = P_Y = \hat{P}_Y$ (and $H(Y) = \inf_{Q_Y} H(\hat{P}_Y^g, Q_Y^g)$ if and only if $P_Y = \hat{P}_Y$).
  In the main text (`main_AAAI2023_V2.tex` line 366), the `/` symbol is omitted and $Q_Y^g(y)$ is printed as the product $Q_Y(y) R(y)$. With $Q_Y(y) R(y)$, one has $H(\hat{P}_Y^g, Q_Y R) = H(P_Y, Q_Y) - D_{\mathrm{KL}}(P_Y \Vert \hat{P}_Y)$, whose infimum over $Q_Y$ equals $H(Y) - D_{\mathrm{KL}}(P_Y \Vert \hat{P}_Y) < H(Y)$ whenever $\hat{P}_Y \neq P_Y$.
- **Counterexample & Amended Statement in Lean**: Formalized in `Papers/arxiv-2209.10058/EntropyLearning.lean` (`discreteEntropy_le_sInf_discreteCrossEntropy_reweightedDiv`, `discreteEntropy_le_sInf_discreteCrossEntropy_reweightedDiv_empiricalDist`, and the 4-sample `Fin 4 → Fin 2` empirical counterexample `exists_fin_two_empiricalDist_reweightedMul_lt_discreteEntropy` with $P_Y = (1/2, 1/2)$ and $\hat{P}_Y = (1/4, 3/4)$).

---

### 2. Theorem 4 (Appendix F, Theorem 10): Conditioning on the Error Event $E = 1$ for $C > 2$ Classes

- **Source location (`arXiv:2209.10058v1`)**: Section 5, Theorem 4 (`main_AAAI2023_V2.tex` lines 464–469) and Appendix F, Theorem 10 (`main_AAAI2023_V2.tex` lines 827–914; see also Appendix H, Figure 11, line 1202).
- **Note**: In Appendix F (`main_AAAI2023_V2.tex` line 856), the proof expands $H(E, Y \mid \hat{Y}) = H(E \mid \hat{Y}) + P_E(E = 1) H(Y \mid \hat{Y}, E = 1)$ (where $E = \mathbf{1}_{Y \neq \hat{Y}}$ and $P_{\mathrm{error}} = P_E(E = 1)$) and bounds $H(Y \mid \hat{Y}, E = 1) \le H(Y \mid \hat{Y})$, leading to $H(P_{\mathrm{error}}) \ge (1 - P_{\mathrm{error}})(H(Y) - I(X; Y))$ (line 884) and the lower bound
  $$\max\left(0, \frac{2 + H(Y) - I(X; Y) - \sqrt{(H(Y) - I(X; Y) - 2)^2 + 4}}{4}\right) \le P_{\mathrm{error}}.$$
  - For **binary classification ($C = 2$)**, knowing $\hat{Y}$ and $E = 1$ ($Y \neq \hat{Y}$) uniquely determines $Y$, so $H(Y \mid \hat{Y}, E = 1) = 0 \le H(Y \mid \hat{Y})$ holds unconditionally, and Theorem 4 (as well as Corollary 1) is unconditionally true.
  - For **multi-class classification ($C > 2$)**, conditioning on the single event $E = 1$ can increase conditional entropy ($H(Y \mid \hat{Y}, E = 1)$ is bounded in general by Fano's bound $\log(C - 1)$ rather than $H(Y \mid \hat{Y})$). Under the imbalanced multi-class distribution plotted in Appendix H Figure 11 (`main_AAAI2023_V2.tex` line 1202), where class $0$ has probability $0.7$ and the remaining $C - 1$ classes share $0.3$ evenly, a constant classifier $\hat{Y} \equiv 0$ with an uninformative observation $X \sim \mathcal{N}(0, I_n)$ independent of $Y$ ($I(X; Y) = 0$) forms a Markov chain $Y \to X \to \hat{Y}$ with true error probability $P_{\mathrm{error}} = 0.3$, whereas $H(Y) = H_b(0.3) + 0.3 \log(C - 1)$ grows with $C$ so that the formula in Theorem 4 exceeds $0.3$ for $C \ge 12$ (e.g. $C = 16$).
- **Counterexample & Amended Statements in Lean**: Formalized in `Papers/arxiv-2209.10058/ErrorBounds.lean` (proving the unconditional bound of Theorem 4 for binary classification $|Y| = 2$ in `miErrorLowerBound_le_markovChain_error_of_card_two` and `miErrorLowerBound_le_hybrid_error_of_card_two`, the general-$C$ Fano-repaired quadratic lower bound in `fanoQuadraticErrorLowerBound_le_markovChain_error_of_two_le_card`, and the continuous-feature counterexample `exists_fin_16_hybrid_gaussian_error_lt_miErrorLowerBound` on `EuclideanSpace ℝ (Fin n) × Fin 16` with the Figure 11 prior $p_0 = 7/10$, $p_i = 1/50$).

---

### 3. Appendix G, Lemma 11: Printed Matrix Factors in Shifted Gaussian Quadratic Forms

- **Source location (`arXiv:2209.10058v1`)**: Appendix G, Lemma 11 (displayed quadratic-form identities, `main_AAAI2023_V2.tex` lines 925–951).
- **Note**: For $X \sim \mathcal{N}(\mu, \Sigma)$ on $\mathbb{R}^n$ and an arbitrary square matrix $A \in \mathbb{R}^{n \times n}$, the proof in Appendix G (`main_AAAI2023_V2.tex` line 948) derives $\mathbb{E}_X[X^T A X] = \mathrm{Tr}(A\Sigma) + \mu^T A \mu$ (and analogously $\mathbb{E}_X[(X + \mu)^T A (X + \mu)] = \mathrm{Tr}(A\Sigma) + 4 \mu^T A \mu$). In the displayed statement (lines 928 and 930), the quadratic terms are printed as $\mu^T \Sigma^{-1} \mu$ and $4 \mu^T \Sigma \mu$, reflecting the specialization $A = \Sigma^{-1}$ used subsequently in the proof of Theorem 5 / Theorem 12 (lines 1038, 1108, and 1114). For positive-definite $A \neq \Sigma^{-1}$ (such as $A = 2 I_n$ with $\mu = e_0 \neq 0$ and $\Sigma = I_n$), $\mathbb{E}_X[X^T A X] = 2 + 2 = 4 \neq 3 = \mathrm{Tr}(A\Sigma) + \mu^T \Sigma^{-1} \mu$ and $\mathbb{E}_X[(X + \mu)^T A (X + \mu)] = 2 + 8 = 10 \neq 6 = \mathrm{Tr}(A\Sigma) + 4 \mu^T \Sigma \mu$.
- **Counterexample & Amended Statements in Lean**: Formalized in `Papers/arxiv-2209.10058/QuadraticForms.lean` (proving the three identities for arbitrary $A \in \mathbb{R}^{n \times n}$ with $\mu^T A \mu$ and $4 \mu^T A \mu$, their specialization to $A = \Sigma^{-1}$, and the non-degenerate positive-definite counterexample `exists_counterexample_quadraticFormExpectation_literal` with $A = 2 I_1, \mu = e_0, \Sigma = I_1$).

---

### 4. Theorem 5 (Appendix G, Theorem 12): Exchange of Integral and Minimum in the Lower Bound

- **Source location (`arXiv:2209.10058v1`)**: Section 5, Theorem 5 (`main_AAAI2023_V2.tex` lines 514–519) and Appendix G, Theorem 12 (`main_AAAI2023_V2.tex` lines 953–1127).
- **Note**: For the binary Gaussian classification model $P(Y = -1) = q$, $P(Y = 1) = 1 - q$, $X \mid Y = y \sim \mathcal{N}(y\mu, \Sigma)$, the upper bound $I(X; Y) \le 4 q(1 - q) \mu^T \Sigma^{-1} \mu$ (and consequently Corollary 1 / Appendix G Corollary 2) holds unconditionally. In the derivation of the lower bound in Appendix G (line 1085), the integral $\int_{\mathbb{R}^n} p_X(x) \min(Q_-(x), Q_+(x)) \, dx$ (where $Q_\pm(x) = \frac{1}{2}(x \pm \mu)^T \Sigma^{-1} (x \pm \mu)$) is equated to $\min(I_-, I_+)$ where $I_\pm = \int_{\mathbb{R}^n} p_X(x) Q_\pm(x) \, dx$. Because $\int p_X \min(Q_-, Q_+) \le \min(I_-, I_+)$ holds in the opposite direction, the resulting quantity $\min(I_-, I_+) - \frac{n}{2} = 2 \min(q, 1 - q) \mu^T \Sigma^{-1} \mu$ is in fact a tighter *upper* bound on $I(X; Y)$:
  $$0 \le I(X; Y) \le 2 \min(q, 1 - q) \mu^T \Sigma^{-1} \mu \le 4 q(1 - q) \mu^T \Sigma^{-1} \mu.$$
  In particular, since $I(X; Y) \le H(Y) \le \log 2$, the claimed lower bound $2 \min(q, 1 - q) \mu^T \Sigma^{-1} \mu \le I(X; Y)$ cannot hold whenever $2 \min(q, 1 - q) \mu^T \Sigma^{-1} \mu > \log 2$ (such as the paper's 1D benchmark $\mu = 1, \sigma^2 = 1$ in line 521 with $q = 1/2$, where $2 \min(q, 1 - q) \mu^T \Sigma^{-1} \mu = 1 > \log 2 \ge I(X; Y)$).
- **Counterexample & Amended Statements in Lean**: Formalized in `Papers/arxiv-2209.10058/GaussianModel.lean` and `Papers/arxiv-2209.10058/BinaryErrorBound.lean` (proving the upper bound $I(X; Y) \le 4 q(1 - q) \mu^T \Sigma^{-1} \mu$ in `binaryGaussianMutualInfo_le_four_mul`, the tighter upper bound $I(X; Y) \le 2 \min(q, 1 - q) \mu^T \Sigma^{-1} \mu$ in `binaryGaussianMutualInfo_le_two_mul_min`, the valid integral lower bound from Appendix G (line 1068) in `binaryGaussianMutualInfo_ge_integral_min_sub`, the unconditional error probability lower bound of Corollary 1 / Corollary 2 in `BinaryErrorBound.lean`, and the 1D benchmark counterexample `binaryGaussianMutualInfo_fin_one_lt_two_mul_min` at $q = 1/2, \mu = 1, \Sigma = 1$).

## Source & Attribution

- **Title**: Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of Training Deep Learning Classification Systems
- **Author(s)**: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu, Wei Shao
- **Copyright**: Copyright © 2022 Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu, Wei Shao (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2209.10058 (`arXiv:2209.10058v1`, submitted 2022-09-20)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical license URL: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 without representations or warranties of any kind, as described in Section 5 of the CC BY 4.0 Legal Code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2209.10058/`, the umbrella module `Papers/arxiv-2209.10058.lean`, and the accompanying documentation (`README.md`) constitute an AI-generated formalization and mathematical adaptation of the source preprint `arXiv:2209.10058v1` into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, loss formulations, lemmas, theorems, and corollaries of `arXiv:2209.10058v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Hybrid Continuous-Discrete Information-Theoretic Quantities, Measure-Theoretic Bridges & Data Processing** (`Section 2`, `Figure 2`, `Appendix A`, `Appendix C`):
   - Hybrid continuous-discrete joint distributions $p_{X, Y}$ on $\mathbb{R}^n \times Y$ (`EuclideanSpace ℝ (Fin n) × Y`), marginal feature density $p_X$, marginal label distribution $P_Y$, conditional label distribution $P_{Y \mid X}$, and class-conditional feature density $p_{X \mid Y}$, together with the Bayes factorizations $p(x, y) = p(x) P(y \mid x) = P(y) p(x \mid y)$ (`IsHybridJointPDF`).
   - Hybrid mutual information $I(X; Y)$ (Section 2 Eq. (1), Appendix A Definition 3), differential entropy $h(X)$ and discrete Shannon entropy $H(Y)$ (Appendix A Definition 4), conditional and instance conditional differential entropies $h(X \mid Y)$, $h(X \mid y)$ and conditional and instance conditional discrete entropies $H(Y \mid X)$, $H(Y \mid x)$ (Section 2 Definition 1 / Appendix A Definition 5), continuous cross-entropy $h(p_X, q_X)$ over arbitrary support domains $\Omega \subseteq \mathbb{R}^n$ (`contCrossEntropyOn`, `contCrossEntropy`) and discrete cross-entropy $H(P_Y, Q_Y)$ (Appendix A Definition 6), and conditional cross-entropies $H(P_{Y \mid X}, Q_{Y \mid X})$, $h(p_{X \mid Y}, q_{X \mid Y})$ (Section 2 Definition 2 / Appendix A Definition 7).
   - **Theorem 1** (Appendix C, Theorem 6): Both fundamental hybrid decompositions $I(X; Y) = H(Y) - H(Y \mid X)$ and $I(X; Y) = h(X) - h(X \mid Y)$, instantiated on multi-class isotropic Gaussian mixtures (`exists_multiClass_gaussianMixture_hybridMutualInfo_decomp`).
   - **Measure-Theoretic Hybrid Joint Laws & Markov-Chain DPI** (`HybridMeasure.lean`): `hybridJointMeasure p` on `EuclideanSpace ℝ (Fin n) × Y` bridged via Radon–Nikodym derivatives to `InformationTheory.mutualInfo` (`mutualInfo_hybridJointMeasure`), and the Markov-chain Data Processing Inequality $I(Y; \hat{Y}) \le I(Y; X)$ (`mutualInfo_markovChainLaw_le`) derived from `InformationTheory.klDiv_comp_right_le`.

2. **Conditional Entropy Learning, Mutual Information Learning Objectives, and Empirical Entropy Bounds** (`Table 1`, `Sections 3–4`, `Appendix B`, `Appendix D`, `Appendix E`):
   - The five training loss formulations from Table 1 and Sections 3–4: conditional entropy learning loss (`celLoss`), label smoothing regularization (`celLoss + LSR`), confidence penalty (`celLoss + CP`), label correction (`celLoss + LC`), and mutual information learning loss (`milLoss`), together with the one-hot empirical conditional cross-entropy simplification (Section 3, Eq. (3)), finite-sample empirical distributions `empiricalDist` (`s : Fin N → Y`), and the learned marginal distribution $Q_Y(y; \theta_{Y \mid X}) = \sum_{x \in \mathcal{S}_x} \hat{P}_X(x) Q_{Y \mid X}(y \mid x; \theta_{Y \mid X})$ (`Appendix B`).
   - **Theorem 2** (Appendix D, Theorem 7): Gibbs' inequality $H(Y) \le H(P_Y, Q_Y)$ with equality if and only if $P_Y = Q_Y$, variational identity $H(Y) = \inf_{Q_Y} H(P_Y, Q_Y)$ (both on `probSimplex Y` and `PMF Y`), and empirical reweighting $H(Y) \le \inf_{Q_Y} H(\hat{P}_Y^g, Q_Y^g)$ with $R(y) = P_Y(y) / \hat{P}_Y(y)$, $\hat{P}_Y^g(y) = \hat{P}_Y(y) R(y)$, and $Q_Y^g(y) = Q_Y(y) / R(y)$ as defined in `Appendix D` Eq. (20) (alongside a 4-sample `Fin 2` empirical counterexample for the main-text display $Q_Y(y) R(y)$).
   - **Theorem 3** (Appendix E, Theorem 8): Two-sided error bound $\sum_{y \in [C]} R(y) \log(1 / P_Y(y)) \le H_{P_Y}(Y) - H_{\hat{P}_Y}(Y) \le \sum_{y \in [C]} R(y) \log(1 / \hat{P}_Y(y))$ for $R(y) = P_Y(y) - \hat{P}_Y(y)$ on `probSimplex Y` (and `empiricalDist s`), with equality if and only if $P_Y = \hat{P}_Y$.

3. **Classification Error Probability Lower Bounds and the Binary Gaussian Classification Data Model** (`Section 5`, `Appendix F`, `Appendix G`):
   - **Appendix F, Lemma 9** (Figure 7): Quadratic upper bound $x \log(1/x) + (1 - x) \log(1/(1 - x)) \le 1 - 2(x - 0.5)^2$ for all $x \in [0, 1]$ (in both natural and base-2 logarithms).
   - **Theorem 4** (Appendix F, Theorem 10): Unconditional error probability lower bound $\max(0, (2 + H(Y) - I(X; Y) - \sqrt{(H(Y) - I(X; Y) - 2)^2 + 4}) / 4) \le P_{\mathrm{error}}$ for arbitrary Markov chains $Y \to X \to \hat{Y}$ in binary classification (`|Y| = 2`), the general multi-class (`|Y| ≥ 2`) Fano-repaired quadratic error probability lower bound (`fanoQuadraticErrorLowerBound_le_markovChain_error_of_two_le_card`), and a continuous-$X$ Gaussian-mixture counterexample on `EuclideanSpace ℝ (Fin n) × Fin 16` corresponding to `Appendix H` Figure 11 (`exists_fin_16_hybrid_gaussian_error_lt_miErrorLowerBound`).
   - **Binary Gaussian Classification Data Model** (Section 5 and Appendix G): $Y \in \{-1, 1\}$ (`Bool`) with $P(Y = -1) = q$, $P(Y = 1) = 1 - q$, and $X \mid Y = y \sim \mathcal{N}(y\mu, \Sigma)$ on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) with positive-definite covariance $\Sigma$, bridged to `IsHybridJointPDF`, `hybridMutualInfo`, and `InformationTheory.mutualInfo`.
   - **Appendix G, Lemma 11**: Shifted quadratic-form expectations $\mathbb{E}_X[X^T A X] = \mathrm{Tr}(A\Sigma) + \mu^T A \mu$, $\mathbb{E}_X[(X - \mu)^T A (X - \mu)] = \mathrm{Tr}(A\Sigma)$, and $\mathbb{E}_X[(X + \mu)^T A (X + \mu)] = \mathrm{Tr}(A\Sigma) + 4 \mu^T A \mu$ for any square matrix $A \in \mathbb{R}^{n \times n}$, the specialization $A = \Sigma^{-1}$ used in Theorem 5 / Theorem 12, and a non-degenerate positive-definite counterexample (`A = 2 • 1`) to the literal displays.
   - **Theorem 5** (Appendix G, Theorem 12): Unconditional mutual information upper bound $I(X; Y) \le 4 q(1 - q) \mu^T \Sigma^{-1} \mu$, tighter upper bound $I(X; Y) \le 2 \min(q, 1 - q) \mu^T \Sigma^{-1} \mu$ from the $I_-, I_+$ evaluation, valid integral lower bound (from Appendix G, line 1068), and a counterexample on the paper's 1D benchmark ($q = 1/2, \mu = 1, \sigma^2 = 1$) showing $I(X; Y) \le \log 2 < 1 = 2 \min(q, 1 - q) \mu^T \Sigma^{-1} \mu$.
   - **Corollary 1** (Appendix G, Corollary 2): Unconditional error probability lower bound $\max(0, (2 + H(Y) - 4 q(1 - q) \mu^T \Sigma^{-1} \mu - a) / 4) \le P_{\mathrm{error}}$ (and its substituted-in-$a$ `miErrorLowerBound` form) for the binary Gaussian classification data model under arbitrary Markov classifier kernels and deterministic classifiers, with SNR monotonicity and an unconditional strictly-positive-lower-bound witness (`exists_binaryGaussian_errorProb_strictly_positive_lower_bound`).

Empirical deep neural network training experiments on MNIST and CIFAR-10 (`Section 6` and `Appendix H`) are empirical benchmarks and are outside the scope of mathematical formalization.

## Section-to-Module Mapping

| Source Section / Appendix (`arXiv:2209.10058v1`) | Lean 4 Module |
|:--- |:--- |
| Section 2 (Preliminaries), Appendix A (Definitions), Appendix C (Theorem 6) | `Papers/arxiv-2209.10058/Preliminaries.lean` |
| Section 2 (Mutual Information Definition), Figure 2, Appendix F (Data Processing Inequality) | `Papers/arxiv-2209.10058/HybridMeasure.lean` |
| Table 1, Sections 3–4 (`CELC` & `MILC`), Appendix B, Appendix D (Theorem 7), Appendix E (Theorem 8) | `Papers/arxiv-2209.10058/EntropyLearning.lean` |
| Section 5.1 (Theorem 4), Appendix F (Lemma 9, Theorem 10), Appendix H Figure 11 | `Papers/arxiv-2209.10058/ErrorBounds.lean` |
| Appendix G (Lemma 11 shifted Gaussian quadratic forms) | `Papers/arxiv-2209.10058/QuadraticForms.lean` |
| Section 5.2 (Binary Classification Data Model, Theorem 5), Appendix G (Theorem 12) | `Papers/arxiv-2209.10058/GaussianModel.lean` |
| Section 5.2 (Corollary 1), Appendix G (Corollary 2) | `Papers/arxiv-2209.10058/BinaryErrorBound.lean` |
| Paper Umbrella Re-export | `Papers/arxiv-2209.10058.lean` |
