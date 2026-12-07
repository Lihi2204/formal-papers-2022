# Analysis of Error Feedback in Federated Non-Convex Optimization with Biased Compression

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Xiaoyun Li and Ping Li,
*"Analysis of Error Feedback in Federated Non-Convex Optimization with Biased Compression"*,
[`arXiv:2211.14292v1`](https://arxiv.org/abs/2211.14292), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled LaTeX source
`arxiv.tex` (`arXiv:2211.14292v1`) of Xiaoyun Li and Ping Li,
*"Analysis of Error Feedback in Federated Non-Convex Optimization with Biased Compression"*,
along with the explicit Lean 4 counterexamples and sharp amended formulations formalized under
`namespace Papers.arxiv_2211_14292`.

### 1. Pseudocode Update Sign Discrepancy in Algorithms 1–3

- **Location (`arXiv:2211.14292v1`)**: `arxiv.tex`, lines 274–284 (Algorithm 1), lines 305–321
  (Algorithm 2), lines 721–743 (Algorithm 3), and lines 836–851 (Algorithm 4).
- **Issue**:
  1. The compiled pseudocode defines the local drift as
     $\Delta_{t,i} = \theta_{t,i}^{(K+1)} - \theta_t = -\eta_l \sum_{k=1}^K g_{t,i}^{(k)}$ and
     then applies the global update $\theta_{t+1} = \theta_t - \eta \overline{\widetilde{\Delta}}_t$
     (similarly in Fed-EF-SGD, Fed-EF-AMS, two-way compression, and Algorithm 4). Combining the
     two minus signs produces gradient ascent
     $\theta_{t+1} = \theta_t + \eta \eta_l \sum_{i,k} g_{t,i}^{(k)} / n$, causing exponential
     divergence even on the quadratic $f_1(\theta) = \tfrac{1}{2}\|\theta\|^2$ with exact
     compression and exact gradients. Conversely, the appendix convergence proofs
     (`arxiv.tex:1240`, `1405–1411`, `1513`, `1551`, `1579`, `1729–1732`, `1863`, `1887`)
     consistently use $\Delta_{t,i} = \theta_t - \theta_{t,i}^{(K+1)} = \eta_l \sum_{k=1}^K
     g_{t,i}^{(k)}$ (or, equivalently, $\theta_{t+1} = \theta_t + \eta \overline{\widetilde{\Delta}}_t$).
  2. In Algorithm 3, line `721` additionally writes the client
     download update as $\theta_{t,i}^{(1)} = \theta_{t-1,i}^{(1)} + \tilde H_t$, flipping the
     sign relative to the server update $\theta_{t+1} = \theta_t - \eta \tilde H_t$ (`743`) and
     omitting the global learning rate $\eta$, so $\theta_{t,i}^{(1)} \neq \theta_t$ (violating the
     proof's assumption at `751–754`); moreover, line `742` writes
     $\phi_{t+1} = \phi_t + (\theta_{t+1} - \theta_t) - \tilde H_t$ where the proof (`753`, `756`)
     uses $\phi_{t+1} = \phi_t + \overline{\widetilde{\Delta}}_t - \tilde H_t$.
- **Counterexample and formalization**: `exists_pseudocode_ascent_counterexample`
  ([`Algorithms.lean`](Papers/arxiv_2211_14292/Algorithms.lean)), `exists_twoWay_download_update_mismatch`
  ([`TwoWayCompression.lean`](Papers/arxiv_2211_14292/TwoWayCompression.lean)), and `exists_twoWay_phi_update_mismatch`
  ([`TwoWayCompression.lean`](Papers/arxiv_2211_14292/TwoWayCompression.lean)) exhibit these failures explicitly;
  `localDelta`, `fedSgdBiasedTheta`, `fedEfSgdSeq`, `fedEfAmsSeq`, `fedEfPartialSeq`, and
  `fedEfTwoWaySgdSeq` implement the descent and conservation conventions matching the proofs.

### 2. Omitted Upper Bound on $q$ in Theorem 4.1

- **Location (`arXiv:2211.14292v1`)**: `arxiv.tex`, lines 364–375
  (statement) vs. line 1901 (Appendix E.5 proof, lines 1856–1919).
- **Issue**: The statement of Theorem 4.1 omits an upper bound keeping the bias parameter $q$ bounded
  away from $1$, whereas Appendix E.5 (`arxiv.tex:1901`) restricts to
  $q \le 1/32$ (and drops $(1 - q^2)^{-1}$ factors in the final bound). Without bounding $q$ away
  from $1$, no universal leading constant validates Theorem 4.1 as $q \to 1^-$ on $f_1(\theta) =
  \tfrac{1}{2}\|\theta\|^2$ with exact deterministic gradients and $C(z) = (1 - q)z$.
- **Counterexample and formalization**: `exists_fedSgdBiased_large_q_counterexample`
  ([`Convergence.lean`](Papers/arxiv_2211_14292/Convergence.lean)) refutes the unrestricted display for every candidate
  constant $M \in \mathbb{R}$; `fedSgdBiased_convergence` formalizes the valid bound under
  $q \le 1/32$.

### 3. Factor of $2$ in Lemma D.2 Part 1

- **Location (`arXiv:2211.14292v1`)**: `arxiv.tex`, lines
  1494–1501 (statement) and lines 1511–1517 (proof).
- **Issue**: Part 1 of Lemma D.2 asserts
  $\mathbb{E}[\|\overline{\Delta}_t\|^2] \le \frac{\eta_l^2}{n^2}\mathbb{E}[\|\sum_{i=1}^n
  \sum_{k=1}^K \nabla f_i(\theta_{t,i}^{(k)})\|^2] + \frac{\eta_l^2 K}{n}\sigma^2$
  without a factor of $2$ on the first term, implicitly treating the cross-term
  $\mathbb{E}[\langle \sum_{k} \nabla f_i(\theta_{t,i}^{(k)}), \sum_{k} (g_{t,i}^{(k)} -
  \nabla f_i(\theta_{t,i}^{(k)})) \rangle]$ as zero. Because $\theta_{t,i}^{(k)}$ for $k \ge 1$
  depends on earlier stochastic gradients, the cross-term does not vanish in general and violates
  the factor-$1$ inequality already for $n = 1$, $K = 2$ on $f_1(\theta) = 1 + \cos(\theta_0)$ with
  Rademacher noise.
- **Counterexample and formalization**: `exists_lemma2_part1_counterexample`
  ([`ErrorBounds.lean`](Papers/arxiv_2211_14292/ErrorBounds.lean)) refutes the factor-$1$ bound on a $2$-step Bernoulli
  space; `avgDelta_norm_sq_bound_local` proves the sharp Cauchy–Schwarz factor-$2$ version used in
  Part 2 and all downstream theorems.

### 4. Omitted Local-Drift Term in Theorem 4.2 and Corollary 1 Part 1

- **Location (`arXiv:2211.14292v1`)**: `arxiv.tex`, lines 390–396
  and 418–427 (statements) vs. lines 1432 and 1455–1475 (appendix proof of Theorem 4.2).
- **Issue**: In the appendix proof of Theorem 4.2 (`arxiv.tex:1432`), applying Lemma D.3 yields the
  smoothness/consensus drift term $+\frac{5}{2}\eta\eta_l^3 K^2 L^2(\sigma^2 + 6 K \sigma_g^2)$
  (omitted in the summed display at lines 1455–1475),
  which contributes $+\frac{5}{2}\eta_l^2 K L^2(\sigma^2 + 6 K \sigma_g^2)$ in Theorem 4.2 and
  $+O(\frac{1}{TK}(\sigma^2 + 6 K \sigma_g^2))$ in Corollary 1 Part 1 (both retained in Theorem 4.3
  and Theorem 4.4). Because the remaining heterogeneity term $10 \eta \eta_l^3 C_1 K^2 L^3 (\sigma^2
  + 6 K \sigma_g^2)$ scales linearly with $\eta$ while the local-drift error persists at $\eta \to
  0^+$ (even with $q = 0$, $C = \mathrm{id}$, $K = 2$, $n = 2$, and heterogeneous quadratics
  $\sigma_g > 0$), no universal constant validates Theorem 4.2 without this term; the same holds for
  Corollary 1 Part 1 when $T = N^2$, $K = 2$, $n = 2$, $L = 1$, $\sigma = 0$, and $\sigma_g > 0$.
- **Counterexample and formalization**: `exists_fedEfSgd_missing_drift_counterexample` and
  `exists_fedEfSgd_coro_missing_drift_counterexample` ([`ConvergenceSGD.lean`](Papers/arxiv_2211_14292/ConvergenceSGD.lean))
  witness the failure of both un-repaired displays; `fedEfSgd_convergence` and
  `fedEfSgd_coro_rate` establish the amended bounds including the local-drift terms.

### 5. Omitted $\epsilon \le 1$ Regime, Step-Size Scaling, and Large-$T$ Threshold in Theorem 4.3 and Corollary 1 Part 2

- **Location (`arXiv:2211.14292v1`)**: `arxiv.tex`, lines 408–414
  and 418–427 (statements) vs. lines 1350, 1364, and 1387–1390 (appendix proof).
- **Issue**:
  1. In Theorem 4.3 (`arxiv.tex:408–414`), the proof explicitly assumes $\epsilon < 1$ (`arxiv.tex:1350`)
     to bound $\sqrt{\epsilon} \le 1$ in the initialization coefficient when dividing by
     $\frac{\eta\eta_l T K}{16\sqrt{\epsilon}}$ (`arxiv.tex:1364`), yet $\epsilon \le 1$ is omitted
     from the theorem statement (`arxiv.tex:409`). As $\epsilon \to \infty$ with fixed $\eta_l$ and
     scaled $T$, the effective stepsize shrinks while the un-repaired right-hand side fails to
     retain $\sqrt{\epsilon}$ in the initialization numerator.
  2. In Corollary 1 Part 2 (`arxiv.tex:418–427`), `arxiv.tex:419` sets
     $\eta_l = \Theta(\frac{1}{K \sqrt{T}})$ without $\sqrt{\epsilon}$ and without $\epsilon \le 1$:
     for unbounded $\epsilon$ (such as $\epsilon = (256 T)^2$), choosing $\eta = \sqrt{K n}$ and
     $\eta_l = \frac{1}{8 K L \sqrt{T} M_{\mathrm{ams}}}$ satisfies $K n \le T$ and all four
     Theorem 4.3 step-size conditions (`arxiv.tex:409`), yet the three-term display of
     `arxiv.tex:425` fails; conversely, for small $\epsilon \in (0, 1]$, satisfying Theorem 4.3's
     step-size conditions requires $\eta_l = \frac{\sqrt{\epsilon}}{8 K L \sqrt{T} M_{\mathrm{ams}}}$
     together with the gradient threshold $T \ge \bigl(\frac{4 (1 + q^2)^{3/2} G}{8 (1 - q^2) L M_{\mathrm{ams}}}\bigr)^2$.
     Moreover, `arxiv.tex:425` drops Theorem 4.3's $\frac{(C_1 + 1) G^2 d}{T \sqrt{\epsilon}}$ term
     (`arxiv.tex:412`), which persists non-asymptotically (`+ ((C₁ + 2) * G^2 * d) / (T * √ε)`)
     and is absorbed into $\frac{\sigma^2}{\sqrt{T K n}}$ under the large-$T$ threshold
     $\sqrt{K n}\,(C_1 + 2) G^2 d \le \sigma^2 \sqrt{\epsilon T}$ (equivalently
     $T \ge \frac{K n (C_1 + 2)^2 G^4 d^2}{\sigma^4 \epsilon}$ when $\sigma > 0$, or $G d = 0$).
- **Counterexample and formalization**: `exists_fedEfAms_large_eps_counterexample` and
  `exists_fedEfAms_coro_large_eps_counterexample` ([`AmsWitnesses.lean`](Papers/arxiv_2211_14292/AmsWitnesses.lean))
  witness the failure of the simplified displays for unrestricted $\epsilon > 0$;
  `fedEfAms_convergence` proves the $\sqrt{\epsilon}$-scaled Theorem 4.3 bound for all $\epsilon > 0$,
  `fedEfAms_convergence_eps_le_one` recovers Theorem 4.3 under $0 < \epsilon \le 1$,
  `fedEfAms_coro_rate` proves the non-asymptotic Corollary 1 Part 2 bound retaining
  $\frac{(C_1 + 2) G^2 d}{T \sqrt{\epsilon}}$, and `fedEfAms_coro_rate_large_T` recovers the exact
  three-term display under the large-$T$ threshold
  $\sqrt{K n}\,(C_1 + 2) G^2 d \le \sigma^2 \sqrt{\epsilon T}$.

### 6. Omitted $m^2 / n^2$ Factor in Step-Size Condition of Theorem 4.4

- **Location (`arXiv:2211.14292v1`)**: `arxiv.tex`, lines 441–452
  (statement; step-size conditions at line 443) vs. lines 1811–1837 (appendix error-sum
  recurrence for partial participation at lines 1812, 1821–1823, 1831, 1836).
- **Issue**: In partial participation with $m$ of $n$ clients sampled uniformly without replacement,
  the error-accumulator contraction rate per round degrades from $1 - q^2$ to
  $1 - \frac{m}{n}(1 - q^2)$, introducing an $O(n^2/m^2)$ factor on the gradient coefficient in the
  virtual-iterate error bound (contributing $32 C_1 \frac{n^2}{m^2} K^2 L^2 \eta^2 \eta_l^2$ to the
  descent coefficient of $\mathbb{E}[\|\nabla f(\theta_t)\|^2]$, as reflected at `arxiv.tex:1812`,
  `1831`). Consequently, absorbing this term requires $128 C_1 n^2 K L \eta \eta_l \le m^2$ rather
  than the full-participation bound $32 C_1 K L \eta \eta_l \le 1$ displayed in `arxiv.tex:443`
  (and `1836`). When $n = N^2$, $m = N \gg T$, all five literal step-size inequalities hold while
  the un-repaired $O(1/(\eta\eta_l T))$ bound violates convergence as $\frac{n}{m}(1 - q)^{-1}$
  diverges.
- **Counterexample and formalization**: `exists_fedEfPartial_missing_ratio_counterexample`
  ([`PartialWitnesses.lean`](Papers/arxiv_2211_14292/PartialWitnesses.lean)) witnesses the failure on the finite
  product probability space of without-replacement client samples; `fedEfPartial_convergence`
  ([`ConvergencePartial.lean`](Papers/arxiv_2211_14292/ConvergencePartial.lean)) proves Theorem 4.4 under the repaired
  `128 * C₁ * n^2 * K * L * η * η_l ≤ m^2` condition (and directly handles the sharp local
  step-size condition `6 * K * L * η_l ≤ 1` of `arxiv.tex:443` via `consensus_error_bound_sharp`).

### 7. Per-Client vs. Client-Averaged Consensus Bound in Lemma D.1

- **Location (`arXiv:2211.14292v1`)**: `arxiv.tex`, lines 1485–1490 (Lemma D.1).
- **Issue**: Lemma D.1 asserts $\mathbb{E}[\|\theta_{t,i}^{(k)} - \theta_t\|^2] \le 5 \eta_l^2 K
  (\sigma^2 + 6 K \sigma_g^2) + 30 \eta_l^2 K^2 \mathbb{E}[\|\nabla f(\theta_t)\|^2]$ pointwise for
  every individual client $i \in [n]$ under Assumption 2, which only bounds the
  client-averaged heterogeneity $\frac{1}{n}\sum_{i=1}^n \|\nabla f_i(\theta_t) -
  \nabla f(\theta_t)\|^2 \le \sigma_g^2$. When $n = 1000$, $K = 2$, $L = 0$, $\sigma = 0$,
  $\sigma_g = 1$ with $f_0(\theta) = \sqrt{500}\,\theta$, $f_1(\theta) = -\sqrt{500}\,\theta$, and
  $f_2 = \dots = f_{999} = 0$, client $0$ has $\|\theta_{0,0}^{(2)} - \theta_0\|^2 = 2000\,\eta_l^2
  > 120\,\eta_l^2$.
- **Counterexample and formalization**: `exists_per_client_consensus_counterexample`
  ([`Lemmas.lean`](Papers/arxiv_2211_14292/Lemmas.lean)) provides a counterexample to the literal per-client inequality; `consensus_error_bound`
  (for $8 K L \eta_l \le 1$) and `consensus_error_bound_sharp` (for $6 K L \eta_l \le 1$) prove
  the valid client-averaged consensus bound $\frac{1}{n}\sum_{i=1}^n \mathbb{E}[\|\theta_{t,i}^{(k)}
  - \theta_t\|^2]$ used throughout all convergence proofs.

### 8. Error Accumulation, Missing Drift, and Pointwise Server Error in Two-Way Compression (Appendix on Two-Way Compression)

- **Location (`arXiv:2211.14292v1`)**: `arxiv.tex`, lines 710 and
  748–779 (appendix on two-way compression).
- **Issue**:
  1. The appendix on two-way compression (`arxiv.tex:750`) asserts Theorem 4.2's conditions and rate
     verbatim for Algorithm 3. Because the proof reduces to the Fed-EF-SGD proof, it
     inherits the local-drift term $+\frac{5}{2}\eta_l^2 K L^2(\sigma^2 + 6 K \sigma_g^2)$ from
     Lemma D.3; without this term, the Theorem 4.2 display fails even at $q = 0$ ($\mathcal{C} =
     \mathrm{id}$).
  2. Cascading the client uplink error accumulators ($O(q^2/(1-q^2)^2)$) with the server downlink
     error accumulator $\phi_{t+1} = \phi_t + \overline{\widetilde{\Delta}}_t - \mathcal{C}(\phi_t
     + \overline{\widetilde{\Delta}}_t)$ yields an error-accumulation multiplier of order
     $q^2 / (1 - q^2)^4$ (`C₁ = 2 + 32 * q^2 * (1 + 4 * q^2 + q^4) / (1 - q^2)^4`) rather than
     Theorem 4.2's $(1 - q^2)^{-2}$ factor.
  3. Line `778` further asserts pointwise $\mathbb{E}[\|\phi_t\|^2] =
     \Theta(\mathbb{E}[\|\bar e_t\|]^2)$. Even with Top-$1$ compression on $n = 2$ clients in
     $\mathbb{R}^2$, $1$-sparse local updates produce $\bar e_1 = 0$ identically while their
     average $\frac{1}{2}(-e_0 - e_1)$ leaves nonzero server compression residual $\|\phi_1\|^2 \ge
     1/4 > 0$; only the round-summed bound by $\sum_t \mathbb{E}[\|\bar\Delta_t\|^2]$ holds.
- **Counterexample and formalization**: `exists_twoWay_missing_drift_counterexample` and
  `exists_twoWay_pointwise_server_err_counterexample` ([`TwoWayCompression.lean`](Papers/arxiv_2211_14292/TwoWayCompression.lean))
  witness the missing drift and false pointwise server-error claim (complementing
  `exists_twoWay_download_update_mismatch` and `exists_twoWay_phi_update_mismatch` for lines `721`
  and `742`); `fedEfTwoWaySgd_convergence` and `fedEfTwoWaySgd_coro_rate` prove the repaired
  non-asymptotic and tuned step-size bounds with the cascaded $(1 - q^2)^{-4}$ constant and
  local-drift term.

## Source & Attribution

- **Title**: *Analysis of Error Feedback in Federated Non-Convex Optimization with Biased Compression*
- **Author(s)**: Xiaoyun Li, Ping Li
- **Copyright**: Copyright © 2022 Xiaoyun Li, Ping Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.14292 (`arXiv:2211.14292v1`); arXiv stat.ML (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and
appendix analyses compiled in `arxiv.tex`
(`arXiv:2211.14292v1`), including the reusable compressor library additions in
`PaperLib/Optimization/Compression/Biased.lean`:

- **Non-theorem content**: Empirical deep-learning experiments and benchmark tables/figures in the
  source manuscript are non-mathematical evaluation content and are excluded.
- **Faithfulness & formalization notes**: Several statements in `arXiv:2211.14292v1` omit a sign flip,
  constant/drift term, or step-size/contraction condition needed for validity; each case is
  documented with a compiling counterexample and a sharp amended theorem in
  `## Formalization Notes`.

## Module Map

| Module / File | Paper Correspondence | Main Declarations |
| --- | --- | --- |
| [`PaperLib.Optimization.Compression.Biased`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Compression/Biased.lean) | Definitions 1–2, Propositions 3.1–3.2 | `Optimization.IsDeviateCompressor`, `Optimization.groupedSignApply`, `Optimization.heavySignApply` |
| [`Papers.arxiv_2211_14292.Algorithms`](Papers/arxiv_2211_14292/Algorithms.lean) | Eq. (1), Assumptions 1–4, Algorithms 1–4, Section 4.3, Appendix A stochastic quantizer | `clientAvgObj`, `clientAvgGrad`, `IsSmoothClients`, `topKRateApply`, `isDeviateCompressor_groupedSignUniform`, `isDeviateCompressor_heavySignRate`, `fedSgdBiasedTheta`, `fedEfSgdSeq`, `fedEfAmsSeq`, `fedEfPartialSeq`, `fedEfTwoWaySgdSeq`, `stocQuantizerApply`, `stocQuantizer_unbiased`, `stocQuantizer_sparsity_le`, `stocQuantizer_bits_sparsity_le`, `HasBoundedVariance`, `HasCompressionDiscrepancy`, `HasBoundedGradients`, `exists_pseudocode_ascent_counterexample` |
| [`Papers.arxiv_2211_14292.Lemmas`](Papers/arxiv_2211_14292/Lemmas.lean) | Lemma D.1 | `consensus_error_bound_sharp`, `consensus_error_bound`, `exists_per_client_consensus_counterexample` |
| [`Papers.arxiv_2211_14292.ErrorBounds`](Papers/arxiv_2211_14292/ErrorBounds.lean) | Lemmas D.2–D.3 | `avgDelta_norm_sq_bound_local`, `avgDelta_norm_sq_bound`, `exists_lemma2_part1_counterexample`, `inner_weighted_grad_avgDelta_le`, `inner_grad_avgDelta_sharp`, `inner_grad_avgDelta_le` |
| [`Papers.arxiv_2211_14292.MomentumBounds`](Papers/arxiv_2211_14292/MomentumBounds.lean) | Lemmas D.4–D.5 | `uncompressedMom_norm_le`, `sum_uncompressedMom_norm_sq_le`, `errorSeq_norm_sq_le`, `avgErr_norm_sq_le`, `sum_avgErr_norm_sq_le` |
| [`Papers.arxiv_2211_14292.AdaptiveBounds`](Papers/arxiv_2211_14292/AdaptiveBounds.lean) | Lemmas D.6–D.8 | `errorMom_norm_sq_le`, `sum_errorMom_norm_sq_le`, `fedEfAms_sec_nonneg_and_vHat_mono`, `fedEfAms_vHat_le`, `fedEfAmsVirtual_succ`, `invSqrtDiff_l1_sum_le`, `invSqrtDiff_norm_sq_sum_le` |
| [`Papers.arxiv_2211_14292.Convergence`](Papers/arxiv_2211_14292/Convergence.lean) | Theorem 4.1, Eq. (2) | `fedSgdBiased_convergence`, `fedSgdBiased_coro_rate`, `exists_fedSgdBiased_large_q_counterexample` |
| [`Papers.arxiv_2211_14292.ConvergenceSGD`](Papers/arxiv_2211_14292/ConvergenceSGD.lean) | Theorem 4.2, Corollary 1 Part 1 | `virtual_sgd_convergence`, `fedEfSgd_convergence`, `fedEfSgd_coro_rate`, `exists_fedEfSgd_missing_drift_counterexample`, `exists_fedEfSgd_coro_missing_drift_counterexample` |
| [`Papers.arxiv_2211_14292.AdaptiveDescent`](Papers/arxiv_2211_14292/AdaptiveDescent.lean) | Fed-EF-AMS proof (Terms I–IV) | `fedEfAmsVirtual_sm_and_memLp`, `invSqrtDiff_integrable_and_sums`, `fedEfAms_round_le` |
| [`Papers.arxiv_2211_14292.ConvergenceAMS`](Papers/arxiv_2211_14292/ConvergenceAMS.lean) | Theorem 4.3, Corollary 1 Part 2 | `fedEfAms_convergence`, `fedEfAms_convergence_eps_le_one`, `fedEfAms_coro_rate`, `fedEfAms_coro_rate_large_T` |
| [`Papers.arxiv_2211_14292.AmsWitnesses`](Papers/arxiv_2211_14292/AmsWitnesses.lean) | Theorem 4.3 & Corollary 1 Part 2 large-$\epsilon$ formalization notes witnesses | `exists_fedEfAms_large_eps_counterexample`, `exists_fedEfAms_coro_large_eps_counterexample` |
| [`Papers.arxiv_2211_14292.PartialParticipation`](Papers/arxiv_2211_14292/PartialParticipation.lean) | Section 4.3 & partial-participation appendix helpers | `roundPreSamplingSigma`, `IsUniformClientSampling`, `integral_uniformClientSampling_eq`, `uniform_powersetCard_partial_update_le`, `subset_avgDelta_norm_sq_le`, `partial_per_client_err_sum_le` |
| [`Papers.arxiv_2211_14292.TwoWayCompression`](Papers/arxiv_2211_14292/TwoWayCompression.lean) | Two-way compression appendix, Algorithm 3 | `fedEfTwoWaySgd_convergence`, `fedEfTwoWaySgd_coro_rate`, `exists_twoWay_download_update_mismatch`, `exists_twoWay_phi_update_mismatch`, `exists_twoWay_missing_drift_counterexample`, `exists_twoWay_pointwise_server_err_counterexample` |
| [`Papers.arxiv_2211_14292.ConvergencePartial`](Papers/arxiv_2211_14292/ConvergencePartial.lean) | Theorem 4.4 & tuned rate | `fedEfPartial_convergence`, `fedEfPartial_coro_rate` |
| [`Papers.arxiv_2211_14292.PartialWitnesses`](Papers/arxiv_2211_14292/PartialWitnesses.lean) | Theorem 4.4 step-size formalization note witness | `exists_fedEfPartial_missing_ratio_counterexample` |
| [`Papers.arxiv_2211_14292.JointWitness`](Papers/arxiv_2211_14292/JointWitness.lean) | Assumptions 1–4 & Section 4.3 | `exists_joint_federated_witness` |
| [`Papers.arxiv_2211_14292`](Papers/arxiv_2211_14292/) | Root paper umbrella | Re-exports all paper modules |
