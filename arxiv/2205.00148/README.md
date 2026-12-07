# Formalization of `arXiv:2205.00148v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, derivations, and
theorems from Jake Ryland Williams and Hunter Scott Heidenreich, *To Know by the Company Words
Keep and What Else Lies in the Vicinity* (`arXiv:2205.00148v1`, arXiv cs.CL, 2022), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five minor mathematical discrepancies identified while formalizing Jake
Ryland Williams and Hunter Scott Heidenreich, *To Know by the Company Words Keep and What Else Lies
in the Vicinity* (`arXiv:2205.00148v1`, arXiv cs.CL, 2022; `acl_latex.tex`).
Every discrepancy below is accompanied by a compiling formal counterexample in
[`Papers/arxiv_2205_00148/ErrataCounterexamples.lean`](Papers/arxiv_2205_00148/ErrataCounterexamples.lean).

### 1. Sign of the Clamped GloVe Vector-Difference Identity under the IFM (`acl_latex.tex:133`)

- **Compiled source statement**: In Section 4.2.1 (`acl_latex.tex:133`), for clamped GloVe
  ($\kappa = 0$, $\log F^m_{t,s} = \vec{u}_t \cdot \vec{v}_s$) trained on the Independent
  Frequencies Model $\hat{F}^m_{t,s} = 2 m f_t f_s / M$, the text writes
  $$(\vec{u}_t - \vec{u}_s) \cdot \vec{v}_w^T = \log(f_s / f_t),$$
  matching the general convention in Definition (Eq. 5, `acl_latex.tex:141-143`).
- **Note**: Substituting $\log \hat{F}^m_{t,w} = \log(2 m f_t f_w / M)$ and
  $\log \hat{F}^m_{s,w} = \log(2 m f_s f_w / M)$ yields
  $$(\vec{u}_t - \vec{u}_s) \cdot \vec{v}_w = \log \hat{F}^m_{t,w} - \log \hat{F}^m_{s,w} = \log\frac{f_t}{f_s} = -\log\frac{f_s}{f_t},$$
  so the ratio inside the logarithm is $f_t / f_s$ rather than $f_s / f_t$ (while the semantic
  equivalence consequence $f_{s_x}/f_{t_x} = f_{s_y}/f_{t_y} \implies (\vec{u}_{t_x} - \vec{u}_{s_x}) \cdot \vec{v}_w = (\vec{u}_{t_y} - \vec{u}_{s_y}) \cdot \vec{v}_w$ holds under either sign).
- **Counterexample & Lean formalization**:
  - **Counterexample** (`counterexample_clamped_glove_ifm_frp_sign` in
    [`Papers/arxiv_2205_00148/ErrataCounterexamples.lean`](Papers/arxiv_2205_00148/ErrataCounterexamples.lean)): On
    $\mathcal{V} = \{0, 1\}$ with $f = (2, 1)$ and $m = 1$, an exact zero-loss clamped ($\kappa = 0$)
    GloVe embedding in $\mathbb{R}^2$ for $\hat{F}^1$ satisfies
    $\langle \vec{u}_0 - \vec{u}_1, \vec{v}_0 \rangle = \log 2 \ne -\log 2 = \log(f_1 / f_0)$,
    violating `HasLeftFreqRatiosProp`.
  - **Amended theorems**: `clamped_glove_ifm_left_diff`, `clamped_glove_ifm_right_diff`, and
    `clamped_glove_ifm_semantic_equiv` in
    [`Papers/arxiv_2205_00148/GloVeFrequencyRatios.lean`](Papers/arxiv_2205_00148/GloVeFrequencyRatios.lean).

### 2. Overall Sign of the SGNS Convergence Equation (`acl_latex.tex:341-345`)

- **Compiled source statement**: In Appendix C (`acl_latex.tex:341-345`),
  the shifted-PMI convergence point of Word2Vec SGNS with noise exponent $\alpha$ and $k$ negative
  samples is written as
  $$\vec{u}_t \vec{v}_s^T = -\log\left[\frac{F^m_{t,s}}{f^m_t}\frac{M_f^{m,\alpha}}{(f^m_s)^\alpha}\right] + \log k,$$
  from which substituting the IFM produces $\vec{u}_w (\vec{v}_t - \vec{v}_s)^T = (1 - \alpha)\log(f^m_s / f^m_t)$ (`acl_latex.tex:184, 352-354`).
- **Note**: Differentiating the SGNS objective
  $F^m_{t,s}\log\sigma(z) + k f^m_t P_{ns}(s)\log\sigma(-z)$ with $P_{ns}(s) = (f^m_s)^\alpha / M_f^{m,\alpha}$
  with respect to $z = \vec{u}_t \cdot \vec{v}_s$ gives $F^m_{t,s}(1 - \sigma(z)) - k f^m_t P_{ns}(s)\sigma(z) = 0$,
  whose unique root is the positive shifted PMI (Levy and Goldberg, 2014; Kenyon-Dean et al., 2020):
  $$\vec{u}_t \cdot \vec{v}_s = +\log\left[\frac{F^m_{t,s}}{f^m_t}\frac{M_f^{m,\alpha}}{(f^m_s)^\alpha}\right] - \log k,$$
  which under the IFM gives $\vec{u}_w \cdot (\vec{v}_t - \vec{v}_s) = (1 - \alpha)\log(f^m_t / f^m_s)$.
  (Note also that in Appendix A, `acl_latex.tex:304-308`, the non-occurrent softmax ansatz error is
  printed as $-\varphi(\vec{u}_t \vec{v}_l^T) = (1 - \beta_t)/k_t$ instead of $-((1 - \beta_t)/n_t)$.)
- **Counterexample & Lean formalization**:
  - **Counterexample** (`counterexample_sgns_paper_convergence_sign` in
    [`Papers/arxiv_2205_00148/ErrataCounterexamples.lean`](Papers/arxiv_2205_00148/ErrataCounterexamples.lean)): On
    $\mathcal{V} = \{0, 1\}$ with $f^m = (2, 1)$, $F = \hat{F}^1$, $\alpha = 3/4$, and $k = 5$, an
    exact stationary-point embedding in $\mathbb{R}^2$ (`IsTrueSGNSConvergent`) fails the printed
    relation `IsPaperSGNSConvergent` (`(1/4)\log 2 \ne -(1/4)\log 2`).
  - **Formalized results**: Both the printed equation (`IsPaperSGNSConvergent`,
    `sgns_paper_ifm_right_frp`, `sgns_paper_ifm_left_zero`) and the exact stationary-point
    equation (`sgnsPairObj_critical_point_iff`, `IsTrueSGNSConvergent`, `sgns_true_ifm_right_frp`)
    are formalized in [`Papers/arxiv_2205_00148/Word2VecSGNS.lean`](Papers/arxiv_2205_00148/Word2VecSGNS.lean).

### 3. Upper Bound of Unrestricted Two-Dyad Analogical Dissonance (`acl_latex.tex:205`)

- **Compiled source statement**: In Section 5.1 (`acl_latex.tex:200-205`, Eq. 8),
  analogical dissonance is defined by
  $$\Delta(x, y \mid \mathcal{D}) = \left|\log\frac{f_t f_{\tilde{s}}}{f_s f_{\tilde{t}}}\right| \Big/ \max_{l \in \mathcal{V}}\{\log f_l\},$$
  and the text states: *"This quantity is entropicly `normalized' by the largest value that the absolute difference could possibly take, occurring when a dyad of ratio $1$ is compared to one with least-most frequent words. This places $\Delta$ in $[0, 1]$."*
- **Note**: When every token occurs at least once ($f_l \ge 1$, so $0 \le \log f_l \le \max_{l} \log f_l$), comparing a dyad of ratio $1$ against a dyad of maximum/minimum frequencies indeed gives $\Delta \le 1$, whereas comparing two general dyads $(t_{\max}, t_{\min})$ and $(t_{\min}, t_{\max})$ yields numerator $2(\max_l \log f_l - \min_l \log f_l)$, placing $\Delta(x, y \mid \mathcal{D})$ in $[0, 2]$ in general (and $[0, 1]$ whenever at least one dyad has frequency ratio $1$).
- **Counterexample & Lean formalization**:
  - **Counterexample** (`counterexample_analogical_dissonance_gt_one` in
    [`Papers/arxiv_2205_00148/ErrataCounterexamples.lean`](Papers/arxiv_2205_00148/ErrataCounterexamples.lean)): For
    $f = (4, 1)$ on $\mathcal{V} = \{0, 1\}$ ($f_w \ge 1$ for all $w$), comparing $x = (0, 1)$ with
    $y = (1, 0)$ yields $\Delta(x, y \mid \mathcal{D}) = \log(16) / \log(4) = 2 > 1$.
  - **Amended bounds**: `analogicalDissonance_le_two`, `analogicalDissonance_le_two_mul_one_sub_ratio`,
    and `analogicalDissonance_le_one_of_ratio_one` in
    [`Papers/arxiv_2205_00148/AnalogicalDissonance.lean`](Papers/arxiv_2205_00148/AnalogicalDissonance.lean).

### 4. Per-Sentence Co-Occurrence Count and Summation Range in Appendix E.2 (`acl_latex.tex:450-455`)

- **Compiled source statement**: In Appendix E.2 (`acl_latex.tex:450-455`), the number of
  co-occurrences in a sentence of length $L$ under a sliding window of radius $m$ is written as
  $$T_{L,m} = (\min(m, L) - 1)\cdot(2L - \min(m, L)),$$
  and the total number of co-occurrences in an $m$-radius sliding-window model is written as
  $T_m = \sum_{L=1}^{m} S_L T_{L,m}$.
- **Note**: In a sentence of length $L$, each token at distance $d \in \{1, \dots, \min(m, L - 1)\}$
  contributes $2(L - d)$ ordered token pairs, giving exact count
  $$T_{L,m}^{\mathrm{exact}} = \sum_{d=1}^{\min(m, L-1)} 2(L - d) = \min(m, L - 1)\bigl(2L - \min(m, L - 1) - 1\bigr).$$
  The printed formula $T_{L,m}$ shifts the window radius by $1$ ($T_{L,m} = T_{L,m-1}^{\mathrm{exact}}$
  for $m \ge 1$, so $T_{L,1} = 0$ even though adjacent words co-occur in a $1$-radius window), and
  summing $T_m$ over $L = 1, \dots, m$ rather than $L = 1, \dots, L_{\max}$ omits all sentences of
  length $L > m$.
- **Counterexample & Lean formalization**:
  - **Counterexample** (`counterexample_sentence_cooc_count_and_sum` in
    [`Papers/arxiv_2205_00148/ErrataCounterexamples.lean`](Papers/arxiv_2205_00148/ErrataCounterexamples.lean)): For
    $L = 3$ and $m = 1$, `paperSentenceCoocCount 3 1 = 0` whereas the exact ordered pair count on
    $\mathrm{Fin}\,3$ is `exactSentenceCoocCount 3 1 = 4`; for a corpus with a single sentence of
    length $4$ ($L_{\max} = 4$) and $m = 1$, `paperTotalCooc S 1 = 0` whereas
    `exactTotalCooc S 4 1 = 6`.
  - **Amended theorems**: `card_coocPairs_eq_exactSentenceCoocCount`,
    `paperSentenceCoocCount_eq_exact_pred`, `exactSamplingRate_nonneg`, `exactSamplingRate_le_one`,
    and `depDensityModel_of_le` in
    [`Papers/arxiv_2205_00148/CoOccurrenceIQR.lean`](Papers/arxiv_2205_00148/CoOccurrenceIQR.lean).

### 5. Sign of the Power-Law Decay Exponent and Index Shift in Appendix E.4 (`acl_latex.tex:482, 518–544`)

- **Compiled source statement**: The theorem statement in Appendix E.4 (`acl_latex.tex:482`) reads:
  *"If the $k$-limiting behavior of the IQR-reduction rate is power-law decay:
  $\delta_{2k, m} \propto M_k^\gamma$, the IQR's limiting, $\mathcal{I}_{\infty,m}$, values are
  positive."*
- **Note**: In the proof immediately following (`acl_latex.tex:516-552`, Eq. 12), the power-law
  decay is explicitly written with a negative exponent $\delta_{2k, m} \approx M_k^{-\gamma} / 10^{b_m}$
  with $\gamma > 0$ (so $\delta_{2k,m}$ decreases as $M_k$ grows and the geometric series
  $\sum_{n=0}^\infty 2^{-n\gamma}$ converges). With $+\gamma > 0$, $M_k^{+\gamma} / 10^{b_m}$ grows
  without bound as $M_k \to \infty$ and exceeds $1$ once $M_k > 10^{b_m/\gamma}$. In addition, note
  an internal index shift within Appendix E.4: the decay ansatz at `acl_latex.tex:518` writes
  $\delta_{2k, m} \approx M_k^{-\gamma} / 10^{b_m}$, whereas the substituted series at
  `acl_latex.tex:524` and the resulting lower bound in Eq. 12 use the shifted index
  $\delta_{2^{n+1}k, m} = M_{2^{n+1}k}^{-\gamma} / 10^{b_m}$ (yielding $M_{2k}^{-\gamma}$ in Eq. 12
  and the positivity threshold $10^{-b_m/\gamma}(2^\gamma - 1)^{-1/\gamma} < M_k$). The
  formalization in `iqr_limit_pos_of_power_law_decay` adopts this `acl_latex.tex:524`/Eq. 12
  indexing so that the closed-form lower bound and positivity threshold match Eq. 12 exactly.
- **Counterexample & Lean formalization**:
  - **Counterexample** (`counterexample_positive_exponent_not_decay` in
    [`Papers/arxiv_2205_00148/ErrataCounterexamples.lean`](Papers/arxiv_2205_00148/ErrataCounterexamples.lean)): For
    $M_k = 10$, $\gamma = 1 > 0$, and $b_m = 0$, $M_k^{+\gamma} / 10^{b_m} = 10 > 1$ (violating
    the update factor $1 - \delta_{2k,m} \ge 0$), whereas $M_k^{-\gamma} / 10^{b_m} = 1/10 < 1$.
  - **Formalized statement**: `iqr_limit_pos_of_power_law_decay` in
    [`Papers/arxiv_2205_00148/IQRLowerBound.lean`](Papers/arxiv_2205_00148/IQRLowerBound.lean).

## Source & Attribution

- **Title**: *To Know by the Company Words Keep and What Else Lies in the Vicinity*
- **Author(s)**: Jake Ryland Williams, Hunter Scott Heidenreich
- **Copyright**: Copyright © 2022 Jake Ryland Williams, Hunter Scott Heidenreich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00148 (`arXiv:2205.00148v1`); arXiv cs.CL (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

- **Formalized scope**: Every mathematical definition, derivation, proposition, theorem, and
  corollary in the compiled source `acl_latex.tex` (Sections 3–6 and
  Appendices A–E) is formalized inside `namespace Papers.arxiv_2205_00148`, built on canonical
  `Mathlib` and `PaperLib` carriers (including `InnerProductSpace ℝ E`, `EuclideanSpace ℝ (Fin n)`,
  `Real.sigmoid`, `Finset.softmax`, `Finset.logSumExp`, `InformationTheory.discreteKLDiv`,
  `InformationTheory.mutualInfo`, `InformationTheory.shannonEntropyReal`, and `PMF`). Empirical
  corpus measurements on GUM, BATS, Google Books N-grams, and WikiText-103 (`Fig. 1–4`, `Tab. 1`)
  are outside the mathematical theorem scope; their underlying mathematical formulas and bounds
  are formalized in full.
- **Discrepancies documented in `## Formalization Notes`**: Five minor sign, normalization-bound, and index
  discrepancies in `arXiv:2205.00148v1` are recorded in `## Formalization Notes` with compiling
  counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2205_00148/ErrataCounterexamples.lean) and exact repairs
  in the corresponding modules.

## Module Map

- [`Papers/arxiv_2205_00148.lean`](Papers/arxiv_2205_00148/): root umbrella module exporting all
  components.
- [`CoOccurrenceIFM.lean`](Papers/arxiv_2205_00148/CoOccurrenceIFM.lean): unigram token totals `M`, `m`-window inflated
  marginals `f^m_t`, total co-occurrence mass `M^m_F`, Zipfian harmonic frequencies
  `f_t = N r_t^{-1}`, and derivation of the Independent Frequencies Model (IFM, Eq. 1).
- [`GloVeFrequencyRatios.lean`](Papers/arxiv_2205_00148/GloVeFrequencyRatios.lean): GloVe weighted least-squares loss
  (Eq. 2), clamped (`κ ∈ {0, 1}`) matrix factorizations (Eqs. 3–4), the frequency-ratios property
  (Eq. 5), clamped and un-clamped GloVe behavior under the IFM, and Euclidean realizability
  witnesses.
- [`Word2VecSoftmax.lean`](Papers/arxiv_2205_00148/Word2VecSoftmax.lean): Word2Vec log-softmax objective (Eqs. 6–7, 9–11),
  gradient critical-point condition, global Kullback–Leibler variational optimality, the
  `\beta_t \to 1^-` limiting ansatz (Appendix A), asymmetric frequency-ratios corollary
  (Appendix B), and Euclidean inner-product realization.
- [`Word2VecSGNS.lean`](Papers/arxiv_2205_00148/Word2VecSGNS.lean): Word2Vec Skip-Gram with Negative Sampling (SGNS) pair
  objective, stationary-point characterization via `Real.sigmoid`, `(1 - \alpha)`-scaled
  asymmetric frequency-ratios theorem (Appendix C), and Euclidean realizability witnesses.
- [`AnalogicalDissonance.lean`](Papers/arxiv_2205_00148/AnalogicalDissonance.lean): normalized analogical dissonance
  `\Delta(x, y \mid \mathcal{D})` (Eq. 8), symmetry, equal-ratio characterization, triangle
  inequality, `[0, 1]` and `[0, 2]` normalization bounds, and frequency-weighted category
  dissonance `D_{\mathcal{D}}(A)`.
- [`CoOccurrenceIQR.lean`](Papers/arxiv_2205_00148/CoOccurrenceIQR.lean): co-occurrence Information Quality Ratio (IQR)
  `\mathcal{I}_{k,m} = I(X; Y) / H(X, Y)`, `[0, 1]` bounds, product-independence and mutual-determinism
  characterizations, vanishing on the IFM, combinatorial sliding-window pair counts, sampling
  rates `q_m \in [0, 1]`, and the power-law dependence density model `\hat{\mathcal{I}}_{k,m}`
  (Appendix E.2).
- [`IQRLowerBound.lean`](Papers/arxiv_2205_00148/IQRLowerBound.lean): sample-doubling recursion, finite and infinite
  telescoping series, zero-limit extreme under constant reduction rate, and closed-form positive
  lower bound for `\mathcal{I}_{\infty,m}` under power-law decay (Eq. 12, Appendix E.4).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2205_00148/ErrataCounterexamples.lean): compiling counterexamples
  corresponding to each discrepancy documented in `## Formalization Notes`.

## Source-to-Lean Summary

| Source Location (`acl_latex.tex`) | Lean Declaration(s) | Summary |
|:--- |:--- |:--- |
| Sec. 3 (`acl_latex.tex:91-98`) | `totalTokens`, `inflatedFreq`, `coocTotal`, `coocTotal_le_two_mul_window_mul_totalTokens`, `harmonicFreq`, `harmonicFreq_antitone_rank` | Zipfian harmonic frequencies, `m`-window co-occurrence marginals, and window inflation upper bound `M^m_F \le 2 m M`. |
| Sec. 4.1, Eq. 1 (`acl_latex.tex:104-110`) | `ifmMatrix`, `ifm_proportionality_constant`, `inflatedFreq_ifmMatrix`, `coocTotal_ifmMatrix` | Derivation of `C_t = 2 m f_t^2 / M` and closed-form IFM `\hat{F}^m_{t,s} = 2 m f_t f_s / M`. |
| Sec. 4.2, Eqs. 2–5 (`acl_latex.tex:112-150`) | `gloveLoss`, `gloveLoss_eq_zero_iff`, `IsClampedGloveFactorization`, `HasLeftFreqRatiosProp`, `HasRightFreqRatiosProp`, `clamped_glove_ifm_left_diff`, `unclamped_glove_ideal_pmi_zero`, `unclamped_glove_power_law_frp` | GloVe loss, clamped (`\kappa = 0`) constant vector-difference action, semantic equivalence, and un-clamped (`\kappa = 1`) `( \gamma - 1 )`-scaled FRP under power-law biases. |
| Sec. 4.2.4, App. A–B, Eqs. 6–7, 9–11 (`acl_latex.tex:158-180, 252-334`) | `softmaxObj`, `hasDerivAt_softmaxRowObj`, `softmax_critical_point_iff`, `softmaxRowObj_ge_of_nonneg`, `ansatzRow`, `tendsto_ansatzRow_pos`, `tendsto_ansatzRow_zero`, `softmax_ifm_right_frp`, `softmax_ifm_left_diff_of_beta_prop` | Word2Vec log-softmax stationary point, global KL optimality, `\beta_t \to 1^-` ansatz limit, and asymmetric right-hand FRP. |
| Sec. 4.2.5, App. C (`acl_latex.tex:181-188, 335-362`) | `powerNormalizer`, `sgnsPairObj`, `sgnsPairObj_critical_point_iff`, `IsPaperSGNSConvergent`, `sgns_paper_ifm_right_frp`, `IsTrueSGNSConvergent`, `sgns_true_ifm_right_frp` | SGNS pair objective stationary point and `(1 - \alpha)`-scaled asymmetric right-hand FRP under the IFM. |
| Sec. 5, Eq. 8 (`acl_latex.tex:195-220`) | `unnormDissonance`, `analogicalDissonance`, `analogicalDissonance_eq_zero_iff`, `analogicalDissonance_triangle`, `analogicalDissonance_le_two`, `analogicalDissonance_le_one_of_ratio_one`, `weightedAnalogyDissonance` | Normalized analogical dissonance `\Delta(x, y \mid \mathcal{D})`, metric properties, normalization bounds, and weighted category average `D_{\mathcal{D}}(A)`. |
| Sec. 6.1, App. E.2 (`acl_latex.tex:224-234, 439-472`) | `infoQualityRatio`, `infoQualityRatio_nonneg`, `infoQualityRatio_le_one`, `infoQualityRatio_eq_zero_iff`, `infoQualityRatio_ifmMatrix_eq_zero`, `depCDF`, `card_coocPairs_eq_exactSentenceCoocCount`, `exactSamplingRate_le_one`, `depDensityModel_of_le` | Co-occurrence IQR `\mathcal{I}_{k,m} \in [0, 1]`, vanishing on the IFM, exact combinatorial sliding-window pair count, and dependence density model `\hat{\mathcal{I}}_{k,m}`. |
| App. E.4, Eq. 12 (`acl_latex.tex:482-552`) | `iqr_doubling_iter`, `iqr_telescoping_sum`, `iqr_limit_eq_one_sub_tsum`, `iqr_limit_eq_zero_of_const_rate`, `iqrLowerBound`, `iqr_limit_gt_lowerBound`, `iqrLowerBound_pos_iff`, `iqr_limit_pos_of_power_law_decay` | Sample-doubling recursion, zero-limit constant-rate extreme, and positive lower bound for `\mathcal{I}_{\infty,m}` under power-law decay. |
