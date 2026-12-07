# On the Performance of Uplink ISAC Systems (`arXiv:2201.01422v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, corollaries, analytical
remarks, and appendices of Chongjun Ouyang, Yuanwei Liu, and Hongwen Yang, *"On the Performance of
Uplink ISAC Systems"* (`arXiv:2201.01422v2`).

## Formalization Notes

Source: Chongjun Ouyang, Yuanwei Liu, and Hongwen Yang, *"On the Performance of Uplink ISAC
Systems"*, `arXiv:2201.01422v2` (`Manuscript.tex`).

All items below concern compiled mathematical formulas in `arXiv:2201.01422v2` and are accompanied
by explicit counterexamples on the paper's genuine probability and matrix carriers under all
standing system assumptions, together with amended theorems proved under standard Lean axioms.

---

### 1. Theorem 1, eq. (5a) and eq. (6a) (`Manuscript.tex:155–156, 168`) — Extra Factorial Factors in Near-User Outage Probability and High-SNR Floor

- **Compiled statement (`arXiv:2201.01422v2`)**: Equation (5a)
  writes
  $$P_{k,i} = 1 - e^{-\frac{\bar{\gamma}_{k,i}}{\alpha_k \rho}} \sum_{l=0}^{N_K} \sum_{n=0}^{l} \frac{\alpha_k^{-l} \alpha_{k'}^n \rho^{n-l} \bar{\gamma}_{k,i}^l}{(l - n)!\, n!\, (\epsilon_k \bar{\gamma}_{k,i} + 1)^{n+1}},$$
  and equation (6a) writes
  $$\lim_{p_{\mathrm{c}} \to \infty} P_{k,i} = \lim_{p_{\mathrm{c}} \to \infty} P_{k',i} = 1 - \sum_{l=0}^{N_K} \frac{\epsilon_k^l \bar{\gamma}_{k,i}^l / l!}{(\epsilon_k \bar{\gamma}_{k,i} + 1)^{l+1}}.$$
- **Note**: In Appendix A (`Manuscript.tex:392`), integrating the regularized
  gamma survival sum against $f_{k'}(y) = e^{-y}$ yields integrals
  $\int_0^\infty y^n e^{-(\epsilon_k \bar{\gamma}_{k,i} + 1) y}\,\mathrm{d}y = n!\,(\epsilon_k \bar{\gamma}_{k,i} + 1)^{-(n+1)}$.
  This $n!$ factor cancels the $n!$ in the binomial denominator $\frac{1}{(l - n)!\, n!}$, leaving
  $(l - n)!$ rather than $(l - n)!\, n!$ in eq. (5a) and removing the $/ l!$ factor in the
  $n = l$ high-SNR limit of eq. (6a) (matching the $p_{\mathrm{c}} \to \infty$ limit of eq. (5b),
  where $\Gamma(n + 1, 0) = n!$ cancels $n!$).
- **Counterexample and formalization**: `counterexample_unrepaired_eq_5a_and_6a` in
  `Papers/arxiv-2201.01422/OutageProbability.lean` instantiates $N = 3, M = 1, L = 3, K = 1$,
  $\alpha_1 = \alpha_{1'} = 1$, $\mathbf{R}_{\mathrm{T}} = \mathbf{I}_1$, $\mathbf{S} = \mathbf{0}$,
  and $\bar{\mathcal{R}}_{1,1} = \bar{\mathcal{R}}_{1',1} = 1$ ($\bar{\gamma}_{1,1} = \bar{\gamma}_{1',1} = 1$),
  showing that the true outage probability is $1 - \frac{15}{8} e^{-1}$ (floor $\frac{1}{8}$)
  whereas the un-repaired expressions evaluate to $1 - \frac{29}{16} e^{-1}$ and $\frac{3}{16}$.
  The amended formulas are proved in `outageProbNearFormula` / `outageProbNear_eq`
  (`OutageProbabilitySeries.lean`) and `outageProbAsymFloor` / `tendsto_outageProbNear_atTop_pc` /
  `tendsto_outageProbEdge_atTop_pc` (`OutageProbability.lean`).

---

### 2. Theorem 2, eq. (7a) (`Manuscript.tex:196`) — Undefined Symbol $\beta_k$ in Exponential Prefactor

- **Compiled statement (`arXiv:2201.01422v2`)**: Equation (7a)
  writes
  $$\bar{\mathcal{R}}_{k',i} = -e^{1/(\beta_k \rho)} \mathrm{Ei}\!\left(-1/(\alpha_{k'} \rho)\right) \log_2 e,$$
  where $\beta_k$ is not defined in the communication model.
- **Note**: Applying Gradshteyn and Ryzhik eq. (4.337.5) to
  $\int_0^\infty e^{-y} \log_2(1 + \alpha_{k'} \rho y)\,\mathrm{d}y$ requires the same parameter
  $\alpha_{k'}$ in both the exponential prefactor and the argument of $\mathrm{Ei}$, giving
  $-e^{1/(\alpha_{k'} \rho)} \mathrm{Ei}(-1/(\alpha_{k'} \rho)) \log_2 e$.
- **Counterexample and formalization**: `counterexample_eq_7a_beta` in
  `Papers/arxiv-2201.01422/ErgodicRate.lean` verifies that any distinct positive coefficient
  $\beta_k \neq \alpha_{k'}$ (e.g., $\beta_1 = 2, \alpha_{1'} = 1, \rho = 1$) disagrees with the
  true expectation; the repaired closed-form identity is proved in `ergodicRateEdgeFormula` and
  `ergodicRateEdge_eq` (`ErgodicRateSeries.lean`).

---

### 3. Theorem 2, eqs. (7b)–(7c) and eqs. (8a), (8c) (`Manuscript.tex:197–200, 206–210`) — Convergence Condition $\alpha_{k'} < 2\alpha_k$ for Infinite Moschopoulos Series

- **Compiled statement (`arXiv:2201.01422v2`)**: Theorem 2 expresses $\bar{\mathcal{R}}_{\mathrm{g},k,i}$
  and $\bar{\mathcal{R}}_{k,i}$ at finite SNR (eqs. (7b)–(7c)) and high SNR (eqs. (8a), (8c)) via
  $T$-term partial sums of the Moschopoulos density expansion anchored at $\alpha_{k'}$, without
  stating a relative-gain bound on $\epsilon_k = \alpha_{k'} / \alpha_k$.
- **Note**: Unlike the bounded-interval outage integral in Theorem 1 eq. (5c)
  (which converges as $T \to \infty$ for all $\alpha_k, \alpha_{k'} > 0$), integrating the power
  series term-by-term over $(0, \infty)$ against $\log_2(1 + \rho \alpha_{k'} z)$ or $\log_2 z$
  produces summands proportional to $(1 - \epsilon_k)^l$ with polynomial-logarithmic growth in $l$,
  which converge as $T \to \infty$ if and only if $|1 - \epsilon_k| < 1$, i.e.,
  $0 < \alpha_{k'} < 2\alpha_k$ (which includes the physical NOMA regime $0 < \alpha_{k'} \le \alpha_k$
  where the near user has stronger large-scale path gain than the cell-edge user).
- **Counterexample and formalization**: `counterexample_theorem_2_series_divergence` in
  `Papers/arxiv-2201.01422/ErgodicRate.lean` proves that at the boundary $\alpha_{k'} = 2\alpha_k$
  ($N = 2, K = 1, \alpha_1 = 1, \alpha_{1'} = 2, \rho = 1$), neither `ergodicRateGroupSeriesTerm`
  nor `ergodicRateAsymSeriesTerm` is summable. Convergence under $0 < \alpha_{k'} < 2\alpha_k$ is
  proved in `hasSum_ergodicRateGroup` (`ErgodicRateSeries.lean`) and
  `tendsto_ergodicRateGroup_highSNR` / `tendsto_ergodicRateNear_highSNR` (`ErgodicRate.lean`),
  while unconditional integral asymptotes and unconditional high-SNR slopes ($0, 1, 1$, and $K$)
  are proved for all $\alpha_k, \alpha_{k'} > 0$ in `tendsto_ergodicRateGroup_highSNR_integral`,
  `tendsto_ergodicRateNear_atTop_integral`, `highSNRSlope_near`, `highSNRSlope_group`, and
  `highSNRSlope_sum` (`ErgodicRate.lean`).

---

### 4. Corollary 1 and Remark 5 (`Manuscript.tex:225–228, 236–238`) — Heterogeneous Sum-Rate Indexing and $\alpha_{k'} = 0$ Specialization

- **Compiled statements (`arXiv:2201.01422v2`)**:
  1. Corollary 1 writes
     $\bar{\mathcal{R}}_i = \sum_{k=1}^K \bar{\mathcal{R}}_{\mathrm{g},k,i} \approx K\big(\log_2(\rho \alpha_{k'}) + \sum_{l=0}^T \frac{\Gamma(l + \bar{N}_K)\psi(l + \bar{N}_K + 1)}{(1 - \epsilon_k)^{-l} l! N_K! \epsilon_k^{-\bar{N}_K} \ln 2}\big)$
     as $p_{\mathrm{c}} \to \infty$, leaving the group index $k$ un-summed on the right-hand side.
  2. Remark 5 states that setting $\alpha_{k'} = 0$ specializes Theorem 1 and Theorem 2 to
     orthogonal multiple access (OMA).
- **Mathematical discrepancies**:
  1. The $K$-fold product in Corollary 1 holds when all $K$ groups share homogeneous large-scale
     gains $(\alpha_k, \alpha_{k'}) = (\alpha_0, \alpha'_0)$, whereas heterogeneous gains across
     groups require summing the group asymptotes over $k \in \{1, \dots, K\}$.
  2. Setting $\alpha_{k'} = 0$ specializes eq. (5a) cleanly to the regularized incomplete gamma CDF
     (`outageProbNear_of_alphaEdge_eq_zero`, `outageProbGroup_of_alphaEdge_eq_zero`), whereas
     formal substitution of $\alpha_{k'} = 0$ ($\epsilon_k = 0$) into eqs. (5c), (7a)–(7b), and
     (8b)–(8c) divides by zero, and formal substitution of $\epsilon_k = 0$ into eq. (8a) yields
     the finite constant $-\psi(1)/\ln 2$ while the true interference-free OMA near-user ergodic
     rate grows logarithmically as $\log_2(\rho \alpha_k) + \psi(\bar{N}_K)/\ln 2 \to +\infty$.
- **Counterexample and formalization**: `counterexample_corollary_1_heterogeneous` and
  `counterexample_remark_5_oma_highSNR` in `Papers/arxiv-2201.01422/ErgodicRate.lean` witness both
  discrepancies on explicit valid ISAC instances. Both the general heterogeneous sum-rate asymptote
  (`tendsto_ergodicSumRate_highSNR`), its homogeneous specialization
  (`tendsto_ergodicSumRate_highSNR_homogeneous`), and the exact OMA closed-form and high-SNR
  asymptotic formulas (`omaErgodicRateFormula`, `ergodicRateNear_eq_omaErgodicRateFormula`,
  `tendsto_ergodicRateNear_highSNR_of_alphaEdge_eq_zero`, `highSNRSlope_near_of_alphaEdge_eq_zero`,
  and `diversityOrderNear_of_alphaEdge_eq_zero`) are proved.

---

### 5. Corollary 2 (`Manuscript.tex:283–292`) — Right-Unitary Freedom in Sensing-Optimal Waveforms

- **Compiled statement (`arXiv:2201.01422v2`)**: Corollary 2
  states that when an optimal radar waveform matrix is adopted, the per-slot radar interference to
  communication signals satisfies $\mathbb{E}\{|\mathbf{w}_k^{\mathsf{H}}\mathbf{G}^{\mathsf{H}}\mathbf{s}_i|^2\} = s_i^\star \lambda_i$
  for $1 \le i \le M$ and $0$ for $M < i \le L$.
- **Note**: Theorem 3 characterizes sensing-optimal waveforms via the Gram
  condition $\mathbf{S}\mathbf{S}^{\mathsf{H}} = \mathbf{U}_{\mathrm{T}}^{\mathsf{H}} \mathbf{\Delta}^\star \mathbf{U}_{\mathrm{T}}$,
  which is invariant under right-multiplication $\mathbf{S} \mapsto \mathbf{S}\mathbf{V}$ by any
  $L \times L$ unitary matrix $\mathbf{V}$ (including time-slot permutations). Right-unitary mixing
  preserves sensing optimality and total frame interference $\sum_{i=1}^L s_i^\star \lambda_i$
  while redistributing radar power across individual slots $1 \le i \le L$.
- **Counterexample and formalization**: `counterexample_corollary_2_right_unitary` in
  `Papers/arxiv-2201.01422/SensingRate.lean` exhibits $N = 2, M = 1, L = 2, K = 1$,
  $\mathbf{R}_{\mathrm{T}} = \mathbf{I}_1$, $p_{\mathrm{s}} = p_{\mathrm{c}} = 1$ with the
  slot-permuted optimal waveform $\mathbf{S}_{\mathrm{alt}} = [0, 1]$, which achieves
  `maxSensingRate` while yielding zero radar interference at slot $i = 1$ ($0 \neq 1 = s_1^\star \lambda_1$).
  The per-slot formula is proved for the canonical temporally aligned optimal waveform
  `canonicalOptimalWaveform` in `optimal_radar_interference_canonical` and
  `optimal_radar_interference_canonical_eq_zero_of_ge`, and total frame interference invariance is
  proved for every optimal waveform in `sum_optimal_radar_interference`.

## Source & Attribution

- **Title**: *On the Performance of Uplink ISAC Systems*
- **Author(s)**: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2201.01422 (`arXiv:2201.01422v2`); arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers.arxiv_2201_01422` is proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems,
and zero unproved conjecture hypotheses.

- **Formalized analytical scope**: All system-model constructions, probability distributions,
  closed-form and infinite-series identities, high-SNR asymptotic limits, diversity orders,
  high-SNR slopes, orthogonal multiple access (OMA) specializations, frequency-division sensing and
  communications (FDSAC) baselines, water-filling radar waveform optimizations, communication–sensing
  rate regions, power-allocation tradeoffs, and the concrete multi-user MIMO parameter set from
  Sections II–VII and Appendices A–D of `arXiv:2201.01422v2` (including the system architecture in
  Figure 1).
- **Empirical plot boundary**: Monte Carlo simulation curves in Figures 2–4 (Section VI) are not
  re-plotted numerically; instead, the exact analytical properties illustrated by those figures
  (high-SNR tracking, superior QoS in radar-free time slots $i > M$, strict sensing-rate dominance
  of ISAC over FDSAC at equal positive communication rates, monotonic communication–sensing power
  tradeoff under $p_{\mathrm{s}} = \beta p_{\mathrm{c}}$, and joint hypothesis satisfiability on
  $N = 4, M = 4, L = 5, K = 2$) are proved analytically.
- **Statement discrepancies**: Minor formula discrepancies identified during formalization (such as
  uncanceled factorial factors in Theorem 1, a symbol typo and series-convergence condition in
  Theorem 2, homogeneous group indexing in Corollary 1, $\alpha_{k'} = 0$ substitution in Remark 5,
  and right-unitary waveform freedom in Corollary 2) are documented with compiling counterexamples
  and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2201.01422.lean` | Top-level umbrella re-exporting all modules in `namespace Papers.arxiv_2201_01422`. |
| `Papers/arxiv-2201.01422/ZeroForcingModel.lean` | Sections II & III-A, eqs. (1)–(3), Appendix A: $2K$-user NOMA pairing, channel submatrices, zero-forcing (ZF) receive combining, orthogonal-complement projection, inter-group interference cancellation, and SIC SINRs and achievable rates. |
| `Papers/arxiv-2201.01422/SystemModel.lean` | Sections II & III-A, Appendix A: joint proper complex Gaussian sample space `isacMeasure`, almost-sure full column rank of channel submatrices, independent $\mathrm{Gamma}(N - 2K + 2, 1)$ and $\mathrm{Exp}(1)$ post-combining channel-gain laws, and interference-plus-noise second moments (re-exporting `ZeroForcingModel`). |
| `Papers/arxiv-2201.01422/OutageProbabilitySeries.lean` | Section III-B, eqs. (4a)–(4c), Theorem 1 eqs. (5a)–(5c), Remark 5, Appendix A: outage probabilities $P_{k,i}$, $P_{k',i}$, $P_{\mathrm{g},k,i}$, closed-form near-user and cell-edge formulas, OMA specializations ($\alpha_{k'} = 0$), and convergent Moschopoulos series for $P_{\mathrm{g},k,i}$ with explicit remainder bounds. |
| `Papers/arxiv-2201.01422/OutageProbability.lean` | Section III-B, Theorem 1 eqs. (6a)–(6b), Remarks 1–2 & 5: common high-SNR outage floor for near and cell-edge users, zero diversity orders, group asymptotic scaling $P_{\mathrm{g},k,i} \sim C p_{\mathrm{c}}^{-(N - 2K + 3)}$ and diversity order $N - 2K + 3$, OMA diversity order $N - 2K + 2$, and counterexample to the uncanceled factorials in eqs. (5a) and (6a). |
| `Papers/arxiv-2201.01422/ErgodicRateSeries.lean` | Section III-C, Theorem 2 eqs. (7a)–(7c), Appendix B: ergodic communication rates $\bar{\mathcal{R}}_{k,i}$, $\bar{\mathcal{R}}_{k',i}$, $\bar{\mathcal{R}}_{\mathrm{g},k,i}$, $\bar{\mathcal{R}}_i$, exact exponential-integral formula for $\bar{\mathcal{R}}_{k',i}$, group-gain convolution density, and convergent series expansions for $0 < \alpha_{k'} < 2\alpha_k$. |
| `Papers/arxiv-2201.01422/ErgodicRate.lean` | Sections III-C & III-D, Theorem 2 eqs. (8a)–(8c), Corollary 1, Remarks 3–5: high-SNR digamma expansions, unconditional high-SNR slopes ($0, 1, 1$, and sum-rate slope $K$ for all $\alpha_k, \alpha_{k'} > 0$), heterogeneous and homogeneous sum-rate asymptotes, exact OMA closed-form and high-SNR asymptotics, FDSAC ergodic sum rate and strict bandwidth monotonicity, and discrepancy counterexamples. |
| `Papers/arxiv-2201.01422/SensingWaterFilling.lean` | Sections II & IV, eqs. (9)–(12), Theorem 3 (water-filling), Appendix C: post-SIC sensing signal $\mathbf{Y}_{\mathrm{s}}$, conditional sensing mutual information $I(\mathbf{Y}_{\mathrm{s}}; \mathbf{G} \mid \mathbf{S}) = N \log_2 \det(\mathbf{I}_L + \mathbf{S}^{\mathsf{H}}\mathbf{R}_{\mathrm{T}}\mathbf{S})$, complex Hadamard inequality and equality characterization, water-filling level existence/uniqueness, optimal waveform characterization, and power monotonicity. |
| `Papers/arxiv-2201.01422/SensingRate.lean` | Sections IV & VI, Theorem 3 eq. (13), Corollaries 2–3 eq. (14), Remarks 6–9, Appendix D: exact active-mode and asymptotic high-SNR sensing rate, high-SNR slope $NM/L$, post-combining radar interference under canonical and general optimal waveforms, orthogonal waveform comparison, isotropic square-array rate $\mathcal{R}(N) = N \log_2(1 + p_{\mathrm{s}}/N)$ monotonicity and limit $p_{\mathrm{s}}\log_2 e$, and FDSAC sensing rate water-filling and strict antitonicity on $[0, 1]$. |
| `Papers/arxiv-2201.01422/QoSInvariance.lean` | Sections III-A, IV (Remark 7), & VI: reverse-order SIC sum-rate invariance, radar-free slot ($i > M$) QoS invariance on OP and ECR, strict OP monotonicity and strict ECR antitonicity in effective interference variance, and strict superiority of radar-free slots over slot $0$. |
| `Papers/arxiv-2201.01422/RateRegion.lean` | Sections V (eqs. (15)–(16)), VI, & VII: rectangular ISAC rate region and FDSAC rate region, strict superiority of ISAC sensing rate over FDSAC at equal positive communication rates, asymptotic ISAC rate bounds ($M < L$ vs. $M = L$), communication–sensing power-allocation tradeoff ($p_{\mathrm{s}} = \beta p_{\mathrm{c}}$), and joint hypothesis verification on the concrete $N = 4, M = 4, L = 5, K = 2$ system. |
