# Mutual Information Learned Classifiers (`arXiv:2210.01000v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu,
and Wei Shao, *Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of
Training Deep Learning Classification Systems* (`arXiv:2210.01000v1`).

## Scope

- **Formalized coverage**: All mathematical definitions, equations, lemmas, theorems, corollaries,
  and proofs from Sections 2–7 and Appendices A1–A9 of `arXiv:2210.01000v1` are formalized inside
  `namespace Papers.arxiv_2210_01000`, stated on canonical `Mathlib`, `TauCeti`, and
  `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `Fin C`, `PMF`, `Measure`,
  `ProbabilityTheory.multivariateGaussian`, `InformationTheory.mutualInfo`,
  `InformationTheory.mutualInfoRV`, `InformationTheory.shannonEntropyReal`,
  `InformationTheory.shannonDiffEntropy`, `Real.binEntropy`, `Metric.externalCoveringNumber`,
  `Metric.coveringNumber`, `CondIndepFun`, `HasSubgaussianMGF`).
- **Omitted non-theorem sections**: Section 1 (introduction prose), neural-network architecture and
  universal-approximation remarks (Sections 6.1–6.2 prose, whereas all formal mathematical
  definitions—the variational mutual information form, weight-shared population and empirical
  marginals $Q_Y(y \mid \theta)$, and single- and two-network population/empirical objectives
  $I_\Theta, I_\Theta^{(N)}, I_{\Gamma,\Theta}, I_{\Gamma,\Theta}^{(N)}$—are
  formalized in [`SampleComplexity.lean`](Papers/arxiv_2210_01000/SampleComplexity.lean)), Section 8 (empirical benchmarks on
  MNIST, CIFAR-10, and CIFAR-100), Section 9 (conclusions), and Appendix B1 (four illustrative
  CIFAR-10 sample images showing label ambiguity) contain prose, architectural discussion, or
  experimental measurements rather than mathematical theorems and are not formalized.
- **Source discrepancies**: Six mathematical discrepancies in `arXiv:2210.01000v1` (affecting
  Theorems 3.1, 5.2, 6.6, 7.2 and Lemmas 6.5, 7.1) are documented in
  `## Formalization Notes`, each accompanied by a verified counterexample on genuine carriers and an
  amended theorem (together with the verbatim statement on its valid domain where applicable).

## Section-to-Module Mapping

| Paper Section (`arXiv:2210.01000v1`) | Source Items | Lean Module |
| --- | --- | --- |
| Section 2 & Appendix A1 | Definitions 1–4, Eq. (1), Theorem 2.1 | [`Preliminaries.lean`](Papers/arxiv_2210_01000/Preliminaries.lean) |
| Sections 3–4 & Appendices A2–A3 | Empirical distributions, CEL/label-smoothing/MIL objectives, Theorems 3.1 & 4.1 | [`CrossEntropyLearning.lean`](Papers/arxiv_2210_01000/CrossEntropyLearning.lean) |
| Sections 3–4 | Argmax classifier inference (Section 3), naive plug-in MI (Section 4), joint entropy estimation (Section 4) | [`InferenceAndEmpiricalEntropy.lean`](Papers/arxiv_2210_01000/InferenceAndEmpiricalEntropy.lean) |
| Section 5 & Appendix A4 | Error probability, Lemma 5.1, Data Processing Inequality, Theorem 5.2 (binary verbatim & multi-class Fano repair) | [`ErrorProbabilityBounds.lean`](Papers/arxiv_2210_01000/ErrorProbabilityBounds.lean) |
| Section 6.3 & Appendices A5–A6 | Lemma 6.1, Corollary 1, Lemmas 6.2–6.5 (`Metric.externalCoveringNumber` & `Metric.coveringNumber`) | [`ConcentrationAndCovering.lean`](Papers/arxiv_2210_01000/ConcentrationAndCovering.lean) |
| Sections 6.1–6.3 & Appendix A7 | Variational MI form, weight-shared single- & two-network population/empirical objectives, Theorem 6.6 (repaired), joint non-vacuity witness | [`SampleComplexity.lean`](Papers/arxiv_2210_01000/SampleComplexity.lean) |
| Section 7 & Appendices A8–A9 | Lemma 7.1 (repaired), Binary Gaussian model, Theorem 7.2 (upper bound & Hellinger-repaired lower bound), Corollary 2, anisotropic witnesses | [`BinaryGaussianModel.lean`](Papers/arxiv_2210_01000/BinaryGaussianModel.lean) |
| Formalization notes counterexamples & domain witnesses | Counterexamples for Theorems 5.2, 6.6, Lemma 6.5 (`Metric.externalCoveringNumber`, `Metric.coveringNumber`); 3-class witness for Theorem 5.2 repair; randomized Markov-chain witness for Corollary 2 | [`ErrataWitnesses.lean`](Papers/arxiv_2210_01000/ErrataWitnesses.lean) |
| Top-level export | Re-exports all eight modules | [`../arxiv-2210.01000.lean`](Papers/arxiv_2210_01000/) |

## Formalization Notes

The notes below record mathematical discrepancies found while formalizing Jirong Yi, Qiaosheng Zhang,
Zhen Chen, Qiao Liu, and Wei Shao, *Mutual Information Learned Classifiers: an
Information-theoretic Viewpoint of Training Deep Learning Classification Systems*,
`arXiv:2210.01000v1` (`00_MIC.tex`). Each entry cites the exact
compiled location in `arXiv:2210.01000v1`, describes the discrepancy, identifies the compiled Lean
counterexample on genuine carriers satisfying the paper's standing and local assumptions, and lists
the corresponding amended theorem(s).

### 1. Theorem 3.1 (Section 3, lines 783–796; Appendix A2, lines 1595–1605)

- **Discrepancy (rescaling direction and infimum value)**:
  1. In the statement of Theorem 3.1 (line 793), the rescaled distribution is defined by
     multiplying by $R(y) = P_Y(y)/\hat{P}_Y(y)$, namely $Q_Y^g(y) = Q_Y(y) R(y)$, and it is
     asserted that $H(Y) \le \inf_{Q_Y^g} H(\hat{P}_Y^g, Q_Y^g)$. Expanding the sum yields
     $$H(\hat{P}_Y^g, Q_Y \cdot R) = H(P_Y, Q_Y) - D_{\mathrm{KL}}(P_Y \Vert \hat{P}_Y),$$
     which at $Q_Y = P_Y$ equals $H(Y) - D_{\mathrm{KL}}(P_Y \Vert \hat{P}_Y) < H(Y)$ whenever
     $\hat{P}_Y \ne P_Y$. The proof in Appendix A2 (lines 1596 and 1600) instead divides by $R$,
     setting $Q_Y^g(y) = Q_Y(y) / R(y)$, which gives
     $$H(\hat{P}_Y^g, Q_Y / R) = H(P_Y, Q_Y) + D_{\mathrm{KL}}(P_Y \Vert \hat{P}_Y) \ge H(Y).$$
  2. Under the corrected scaling $Q_Y^g = Q_Y / R$, the infimum over probability distributions
     $Q_Y$ equals $H(Y) + D_{\mathrm{KL}}(P_Y \Vert \hat{P}_Y)$ rather than $H(Y)$ as stated in
     Appendix A2 (line 1604), with equality to $H(Y)$ if and only if $P_Y = \hat{P}_Y$.
  3. Real-valued log-ratio identities in Theorems 3.1 and 4.1 also require explicit support
     domination (`P.support ⊆ Q.support` for finite cross-entropy, full support for $R = P_Y/\hat{P}_Y$,
     and `P.support = Phat.support` for two-sided real entropy difference bounds).
- **Lean counterexample**:
  `Papers.arxiv_2210_01000.genCrossEntropy_mul_ratio_lt_entropy` and
  `Papers.arxiv_2210_01000.exists_dataset_and_distributions_witness`
  in [`CrossEntropyLearning.lean`](Papers/arxiv_2210_01000/CrossEntropyLearning.lean).
- **Amended theorems**:
  `Papers.arxiv_2210_01000.genCrossEntropy_div_ratio_eq`,
  `Papers.arxiv_2210_01000.pmfShannonEntropyReal_le_genCrossEntropy`,
  `Papers.arxiv_2210_01000.pmfShannonEntropyReal_eq_genCrossEntropy_iff`,
  `Papers.arxiv_2210_01000.sInf_genCrossEntropy_eq`, and
  `Papers.arxiv_2210_01000.sInf_genCrossEntropy_eq_entropy_iff`
  in [`CrossEntropyLearning.lean`](Papers/arxiv_2210_01000/CrossEntropyLearning.lean).

### 2. Theorem 5.2 (Section 5, lines 945–953; Appendix A4, lines 1670–1675)

- **Discrepancy (multi-class conditioning step)**:
  In Appendix A4 (line 1671), the proof relaxes $H(Y \mid \hat{Y}, E = 1)$ to $H(Y \mid \hat{Y})$
  for arbitrary finite label counts $C$, where $E = \mathbf{1}_{Y \ne \hat{Y}}$. Conditioning on a
  specific event $\{E = 1\}$ can increase conditional entropy (unlike averaging over all values of
  $E$). When $C = 17$, $X \sim \mathrm{Unif}([0, 1]) \subset \mathbb{R}$ independent of $Y$ with
  $P_Y(0) = 1/2$ and $P_Y(k) = 1/32$ for $k \in \{1, \dots, 16\}$, and the constant deterministic
  classifier $\hat{Y} \equiv 0$, we have $I(X; Y) = 0$, $H(Y) = 3 \log 2 > 2$, and
  $P_{\mathrm{error}} = 1/2$, while the left-hand side of the bound in Theorem 5.2
  strictly exceeds $1/2$.
- **Valid regime and repair**:
  For binary classification ($C = 2$, and trivially $C \le 2$), $H(Y \mid \hat{Y}, E = 1) = 0$, so
  Theorem 5.2 holds verbatim. For general $C \ge 2$, applying Fano's inequality
  $H(Y \mid \hat{Y}) \le h_{\mathrm{bin}}(P_{\mathrm{error}}) + P_{\mathrm{error}} \log(C - 1)$
  together with Lemma 5.1 yields the corrected multi-class lower bound
  $$\max\left(0,\ \frac{2 + \log(C - 1) - \sqrt{(2 + \log(C - 1))^2 - 8(H(Y) - I(X; Y) - 1/2)}}{4}\right) \le P_{\mathrm{error}}.$$
- **Lean counterexample**:
  `Papers.arxiv_2210_01000.exists_errorProb_multiclass_paper_bound_false`
  in [`ErrataWitnesses.lean`](Papers/arxiv_2210_01000/ErrataWitnesses.lean).
- **Verbatim (binary) and repaired (multi-class) theorems**:
  `Papers.arxiv_2210_01000.errorProb_ge_of_markov_binary`,
  `Papers.arxiv_2210_01000.errorProb_ge_of_classifier_binary`,
  `Papers.arxiv_2210_01000.errorProb_ge_of_markov_of_card_le_two`,
  `Papers.arxiv_2210_01000.errorProb_ge_of_classifier_of_card_le_two`,
  `Papers.arxiv_2210_01000.errorProb_ge_of_markov_multiclass`, and
  `Papers.arxiv_2210_01000.errorProb_ge_of_classifier_multiclass`
  in [`ErrorProbabilityBounds.lean`](Papers/arxiv_2210_01000/ErrorProbabilityBounds.lean)
  (with a 3-class non-trivial witness `exists_errorProb_multiclass_nontrivial_witness` in
  [`ErrataWitnesses.lean`](Papers/arxiv_2210_01000/ErrataWitnesses.lean)).

### 3. Lemma 6.5 (Section 6.3, line 1124)

- **Discrepancy (large-radius regime)**:
  Lemma 6.5 states $N(r, A) \le (2 c \sqrt{d} / r)^d$ without restricting the radius to
  $r \le 2 c \sqrt{d}$. When $A$ is nonempty and $r > 2 c \sqrt{d}$ (for instance, the unit closed
  ball $A = \overline{B}(0, 1) \subset \mathbb{R}^1$ with $d = 1$, $c = 1$, and $r = 4$), any ball
  cover of $A$ requires at least $1$ center, whereas $(2 c \sqrt{d} / r)^d = 1/2 < 1$.
- **Lean counterexample**:
  `Papers.arxiv_2210_01000.exists_subspace_covering_paper_bound_false`
  in [`ErrataWitnesses.lean`](Papers/arxiv_2210_01000/ErrataWitnesses.lean).
- **Verbatim (small-radius) and unconditional amended theorems**:
  `Papers.arxiv_2210_01000.externalCoveringNumber_subspace_le`,
  `Papers.arxiv_2210_01000.externalCoveringNumber_subspace_le_nat`, and
  `Papers.arxiv_2210_01000.externalCoveringNumber_subspace_le_max_one` (for Mathlib's
  `Metric.externalCoveringNumber`), together with internal `Metric.coveringNumber` bounds
  `Papers.arxiv_2210_01000.coveringNumber_subspace_le`,
  `Papers.arxiv_2210_01000.coveringNumber_subspace_le_max_one`, and finite-cover extraction
  corollaries `exists_ball_cover_subspace_card_le`, `exists_closedBall_cover_subspace_card_le`,
  and `exists_ball_cover_subspace_card_le_max_one` in
  [`ConcentrationAndCovering.lean`](Papers/arxiv_2210_01000/ConcentrationAndCovering.lean).

### 4. Theorem 6.6 (Section 6.3, lines 1129–1145; Appendix A7, lines 1941–1959)

- **Discrepancy (margin positivity and union-bound prefactor)**:
  1. The statement omits positivity of the effective margin
     $$M := \delta P^\# - 4^{\frac{1+m'}{m'}} L_\gamma M_\gamma \sqrt{m'} - 4^{\frac{1+m}{m}} L_\theta M_\theta \sqrt{m} > 0,$$
     which is required in Appendix A7 (line 1941) so that $t = M / (2 P^\#) > 0$. Because $M$ is
     squared in the denominator of the sample-size threshold, a negative value of $M$ makes the
     threshold artificially small while failing to control the estimation error.
  2. In Appendix A7 (lines 1945–1948), the radii
     $r_\gamma = 4^{\frac{1}{2}+\frac{1}{m'}} M_\gamma \sqrt{m'} > 2 M_\gamma \sqrt{m'}$ and
     $r_\theta = 4^{\frac{1}{2}+\frac{1}{m}} M_\theta \sqrt{m} > 2 M_\theta \sqrt{m}$ are
     substituted into $(2 M_\gamma \sqrt{m'} / r_\gamma)^{m'} = 1/4$ and
     $(2 M_\theta \sqrt{m} / r_\theta)^m = 1/4$, cancelling the factor of $2$ from each
     double-sided Hoeffding bound and yielding $\log(1 / \epsilon)$ in line 1953. As noted in
     Item 3 above, the covering number of a nonempty set is at least $1$ rather than $1/4$, so the
     union bound carries prefactor $2 \cdot 1 + 2 \cdot 1 = 4$, giving the threshold with
     $\log(4 / \epsilon)$ in place of $\log(1 / \epsilon)$. Even when $M > 0$, the threshold with
     $\log(1 / \epsilon)$ can fail for $\epsilon$ close to $1$.
  3. (Minor notation slips in Section 6.3 / Appendix A7: line 1100 writes $\max_{\theta \in \Theta_c}$
     where $\max_{\gamma \in \Gamma_c}$ is intended, and lines 1143 and 1958 write $I_\Theta^{(N)},
     I_\Theta$ for $I_{\Gamma, \Theta}^{(N)}, I_{\Gamma, \Theta}$.)
- **Lean counterexamples**:
  `Papers.arxiv_2210_01000.counterexample_sampleComplexity_missing_margin` and
  `Papers.arxiv_2210_01000.counterexample_sampleComplexity_log_factor`
  in [`ErrataWitnesses.lean`](Papers/arxiv_2210_01000/ErrataWitnesses.lean).
- **Formalized statement**:
  `Papers.arxiv_2210_01000.sampleComplexity_empirical_mi` (together with the joint non-vacuity
  witness `exists_sampleComplexity_witness`) in [`SampleComplexity.lean`](Papers/arxiv_2210_01000/SampleComplexity.lean).

### 5. Lemma 7.1 (Section 7, lines 1224–1240)

- **Discrepancy (matrix factor in mean quadratic term)**:
  For $X \sim \mathcal{N}(\mu, \Sigma)$ and an arbitrary square matrix $A \in \mathbb{R}^{n \times n}$,
  Lemma 7.1 (lines 1227 and 1229) writes
  $\mathbb{E}[X^T A X] = \mathrm{tr}(A\Sigma) + \mu^T \Sigma^{-1} \mu$ and
  $\mathbb{E}[(X + \mu)^T A (X + \mu)] = \mathrm{tr}(A\Sigma) + 4 \mu^T \Sigma \mu$
  (and lines 1238 and 1240 repeat $\mu^T \Sigma \mu$ in the specializations $A = \Sigma^{-1}$ and
  $X \sim \mathcal{N}(-\mu, \Sigma)$). The correct identities, consistent with the derivation in
  Appendix A8 (line 1985), have $\mu^T A \mu$ and $4 \mu^T A \mu$ respectively:
  $$\mathbb{E}[X^T A X] = \mathrm{tr}(A \Sigma) + \mu^T A \mu, \qquad \mathbb{E}[(X + \mu)^T A (X + \mu)] = \mathrm{tr}(A \Sigma) + 4 \mu^T A \mu.$$
- **Lean counterexample**:
  `Papers.arxiv_2210_01000.exists_quadForm_paper_formula_false`
  in [`BinaryGaussianModel.lean`](Papers/arxiv_2210_01000/BinaryGaussianModel.lean).
- **Amended theorems**:
  `Papers.arxiv_2210_01000.integral_quadForm_multivariateGaussian`,
  `Papers.arxiv_2210_01000.integral_sub_quadForm_multivariateGaussian`,
  `Papers.arxiv_2210_01000.integral_add_quadForm_multivariateGaussian`, and their Mahalanobis
  specializations `integral_mahalanobis_multivariateGaussian`,
  `integral_sub_mahalanobis_multivariateGaussian`, and
  `integral_add_mahalanobis_multivariateGaussian`
  in [`BinaryGaussianModel.lean`](Papers/arxiv_2210_01000/BinaryGaussianModel.lean).

### 6. Theorem 7.2 (Section 7, lines 1242–1247; Appendix A9, lines 2098–2102)

- **Discrepancy (lower bound on binary Gaussian mutual information)**:
  Theorem 7.2 (line 1245) claims
  $2 \min(q, 1 - q) \mu^T \Sigma^{-1} \mu \le I(X; Y) \le 4 q (1 - q) \mu^T \Sigma^{-1} \mu$.
  While the upper bound holds unconditionally, the lower bound grows linearly without bound as
  $\mu^T \Sigma^{-1} \mu \to \infty$, whereas $I(X; Y) \le H(Y) \le \log 2$ for every binary label
  distribution. The proof in Appendix A9 (line 2101) replaces
  $\int p_X(x) \min(Q_-(x), Q_+(x))\,dx$ with $\min(\int p_X(x) Q_-(x)\,dx, \int p_X(x) Q_+(x)\,dx)$,
  which reverses the direction of the inequality ($\int \min \le \min \int$).
- **Formalization**:
  Using Jensen's inequality / squared Hellinger distance between $\mathcal{N}(-\mu, \Sigma)$ and
  $\mathcal{N}(\mu, \Sigma)$ yields the valid, strictly positive (for $q \in (0, 1)$, $\mu \ne 0$),
  bounded lower bound
  $$2 q (1 - q) \left(1 - \exp\!\left(-\tfrac{1}{2} \mu^T \Sigma^{-1} \mu\right)\right) \le I(X; Y).$$
- **Lean counterexample**:
  `Papers.arxiv_2210_01000.exists_binaryGaussian_paper_lower_bound_false`
  in [`BinaryGaussianModel.lean`](Papers/arxiv_2210_01000/BinaryGaussianModel.lean).
- **Verbatim (upper) and repaired (lower) theorems**:
  `Papers.arxiv_2210_01000.binaryGaussianMutualInfo_le`,
  `Papers.arxiv_2210_01000.toReal_mutualInfo_binaryGaussianJointDensity_le`,
  `Papers.arxiv_2210_01000.binaryGaussianMutualInfo_ge_repaired`, and
  `Papers.arxiv_2210_01000.toReal_mutualInfo_binaryGaussianJointDensity_ge_repaired`
  in [`BinaryGaussianModel.lean`](Papers/arxiv_2210_01000/BinaryGaussianModel.lean).

## Source & Attribution

- **Title**: *Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of Training Deep Learning Classification Systems*
- **Author(s)**: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu, Wei Shao
- **Copyright**: Copyright © 2022 Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu, Wei Shao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.01000 (`arXiv:2210.01000v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
