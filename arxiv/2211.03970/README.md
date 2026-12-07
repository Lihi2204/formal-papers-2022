# On the Algorithmic Stability and Generalization of Adaptive Optimization Methods

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in `arXiv:2211.03970v1`, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five mathematical statement discrepancies encountered while formalizing the
compiled LaTeX source `main.tex` of `arXiv:2211.03970v1` (*On the
Algorithmic Stability and Generalization of Adaptive Optimization Methods*, Han Nguyen, Hai Pham,
Sashank J. Reddi, and Barnabás Póczos, 2022). Each item below cites the compiled source location in
`arXiv:2211.03970v1`, pairs it with a compiling counterexample on genuine Euclidean and
product-measure carriers in `Papers/arxiv_2211_03970/Counterexamples.lean` satisfying all standing
assumptions of the paper, and points to the amended theorem proved under standard Lean axioms.

---

### 1. Section 4 Assumption (2) and Lemma 2: One-Sided vs. Two-Sided Loss Boundedness

- **Compiled source location (`arXiv:2211.03970v1`)**: `main.tex`,
  Section 4 Assumption (2) (line 524), Lemma 2 (lines 538–543), and Appendix B (lines 2031–2041).
- **Note**: Assumption (2) on line 524 states the one-sided upper bound $f(x, z) \le M$ for
  all $(x, z) \in \Omega \times \mathcal{Z}$, and Lemma 2 assumes only Assumptions (1) and (2) to
  conclude
  $$\mathbb{E}\lvert f(x_T; z) - f(x'_T; z) \rvert \le 2M \frac{t_0}{n} + \mu \Delta_T.$$
  In Appendix B (lines 2037–2038), the proof bounds $\lvert f(x_T; z) - f(x'_T; z) \rvert$ on the
  complement event $A^c$ by $2 \sup_{x, z} \lvert f(x; z) \rvert \le 2M$, which uses the two-sided
  bound $\lvert f(x, z) \rvert \le M$. Under the one-sided upper bound $f(x, z) \le M$ alone, a
  $\mu$-Lipschitz $L$-smooth loss can take large negative values, making
  $\mathbb{E}\lvert f(x_T; z) - f(x'_T; z) \rvert$ strictly larger than
  $2M \frac{t_0}{n} + \mu \Delta_T$.
- **Lean counterexample**:
  `Papers.arxiv_2211_03970.counterexample_upperBoundedLoss_stability_decomp`
  (`Papers/arxiv_2211_03970/Counterexamples.lean`), constructing the smooth Lipschitz loss
  $f(x, b) = -\sqrt{x_0^2 + 1} + (\pm 1) x_0$ on `EuclideanSpace ℝ (Fin 1)` satisfying
  `IsSmoothLipschitzLoss f 2 1`, `IsUpperBoundedLoss f 1` ($f \le 1$), `HasSecondMomentBounds`, and
  `DifferAtOne` at $n = 2$, $t_0 = T = 1$, where $\Delta_1 = 0$ so the right-hand side equals $1$
  while the expected absolute loss difference equals $5$.
- **Amended Lean statements**:
  `Papers.arxiv_2211_03970.integral_abs_loss_sub_le_condParamDist`,
  `Papers.arxiv_2211_03970.integral_abs_loss_sub_le_stateCondParamDist`, and
  `Papers.arxiv_2211_03970.integral_abs_loss_sub_le_noHitCondParamDist`
  (`Papers/arxiv_2211_03970/ConditionalEvents.lean`), formulated under two-sided boundedness
  `IsBoundedLoss f M` ($\lvert f(x, z) \rvert \le M$) matching Appendix B. Both `IsBoundedLoss` and
  `IsUpperBoundedLoss` are defined in `Papers/arxiv_2211_03970/Defs.lean`.

---

### 2. Appendix I Supportive Lemma 4: Printed $(\lambda_1 + \epsilon)^2$ Denominator vs. $\lambda_1 + \epsilon$

- **Compiled source location (`arXiv:2211.03970v1`)**: `main.tex`,
  Appendix I Lemma 4 (lines 2337–2354) and Appendix C (line 2084).
- **Note**: The display statement of Lemma 4 (line 2340) prints
  $$\left\lVert \frac{1}{\sqrt{v_{t+1} + \epsilon}} - \frac{1}{\sqrt{v'_{t+1} + \epsilon}} \right\rVert_2
    \le \frac{1}{2\sqrt{\lambda_1 + \epsilon}(\lambda_1 + \epsilon)^2} \lVert v_{t+1} - v'_{t+1} \rVert_2,$$
  whereas both the proof of Lemma 4 on line 2352 and its citation in the proof of Theorem 2
  (Appendix C, line 2084) prove and apply the factor
  $\frac{1}{2\sqrt{\lambda_1 + \epsilon}(\lambda_1 + \epsilon)}$ (exponent $3/2$ rather than $5/2$;
  line 2350 also omits the outer $1/2$ power transiently before restoring it on line 2351). When
  $\lambda_1 + \epsilon > 1$, the printed $(\lambda_1 + \epsilon)^2$ denominator makes the bound
  strictly too small.
- **Lean counterexample**:
  `Papers.arxiv_2211_03970.counterexample_vecInvSqrtEps_sq_denom`
  (`Papers/arxiv_2211_03970/Counterexamples.lean`), exhibiting a genuine `aomTraj` trajectory on
  `EuclideanSpace ℝ (Fin 1)` satisfying `IsSmoothLipschitzLoss`, `IsBoundedLoss`,
  `HasSecondMomentBounds` ($\lambda_1 = 0$, $\epsilon = 4$), and `DifferAtOne` for which the
  left-hand side equals $1/6$ while the printed right-hand side equals $5/64 < 1/6$.
- **Amended Lean statements**:
  `Papers.arxiv_2211_03970.norm_vecInvSqrtEps_sub_le` and
  `Papers.arxiv_2211_03970.norm_vecInvSqrtEps_aomTraj_sub_le`
  (`Papers/arxiv_2211_03970/ConditionalEvents.lean`), establishing the
  $\frac{1}{2\sqrt{\lambda_1 + \epsilon}(\lambda_1 + \epsilon)}$ bound proved on line 2352 and used
  in Theorems 2 and 5.

---

### 3. Section 4 Theorem 4 and Appendix F: Conditioning Event at $t_0 \ge 2$ and Inner Sum Index

- **Compiled source location (`arXiv:2211.03970v1`)**: `main.tex`,
  Section 4 equations (12)–(13) (lines 499–501), Theorem 4 (lines 784–796), and
  Appendix F (lines 2249–2280).
- **Note**: In Appendix F (lines 2253–2261), the one-step inequality
  $H_{t+1} \le \lVert A_t \rVert_2 H_t + \frac{1}{n}(\frac{c}{t}Y + \alpha_t Z)$ for the joint
  Euclidean state-distance norm $H_t = \sqrt{\Delta_t^2 + \Sigma_t^2}$ is unrolled from $t = t_0$
  to $T > t_0$ without a homogeneous initial term $(\prod_{k=t_0+1}^T \cdots) H_{t_0}$, implicitly
  assuming $H_{t_0} = 0$. Under equations (12)–(13), $\Delta_t = \mathbb{E}[\delta_t \mid \delta_{t_0} = 0]$
  and $\Sigma_t = \mathbb{E}[\sigma_t \mid \delta_{t_0} = 0]$ condition only on parameter
  coincidence $\{\delta_{t_0} = 0\}$ (`zeroParamDistEvent`). For $t_0 \in \{0, 1\}$ (with common
  initialization and nonzero first step size), $\{\delta_{t_0} = 0\}$ forces $\sigma_{t_0} = 0$ so
  $H_{t_0} = 0$ holds automatically (`zeroParamDistEvent_zero_eq_zeroStateDistEvent`,
  `zeroParamDistEvent_one_eq_zeroStateDistEvent`). For $t_0 \ge 2$, however, trajectories that
  select the differing data point prior to $t_0$ can reconverge in parameter ($x_{t_0} = x'_{t_0}$)
  while retaining distinct second-moment accumulators ($v_{t_0} \ne v'_{t_0}$), giving
  $\Sigma_{t_0} > 0$ and $H_{t_0} > 0$. Conditioning instead on full-state coincidence
  $\{\delta_{t_0} = 0 \wedge \sigma_{t_0} = 0\}$ (`zeroStateDistEvent`) or on the no-hit event
  $\{I > t_0\}$ (`noHitEvent`, which Appendix B line 2040 already uses to bound the complement
  probability by $t_0 / n$) ensures $H_{t_0} = 0$ for every $t_0 \in \mathbb{N}$ while preserving
  Lemma 2 and all downstream stability bounds. In addition, Theorem 4 (line 791) and Appendix F
  (lines 2264–2275) print $\sum_{k=t+1}^T \alpha_t$ inside the exponential where the unrolled
  product (lines 2261–2263) yields $\sum_{k=t+1}^T \alpha_k$.
- **Lean counterexample**:
  `Papers.arxiv_2211_03970.counterexample_joint_state_norm_zeroParamDist`
  (`Papers/arxiv_2211_03970/Counterexamples.lean`), constructing a smooth bounded sinusoidal loss on
  `EuclideanSpace ℝ (Fin 1)` and neighboring samples ($n = 2$) satisfying all assumptions of
  Theorem 4 at $t_0 = 2$, $T = 3$ where trajectories reconverge at $x_2 = x'_2$ with $v_2 \ne v'_2$,
  so $\sqrt{\Delta_3^2 + \Sigma_3^2} > 1/8$ strictly exceeds the unrolled inhomogeneous sum
  ($< 1/8$).
- **Amended Lean statements**:
  `Papers.arxiv_2211_03970.stateCondParamDist_le_sum` and
  `Papers.arxiv_2211_03970.noHitCondParamDist_le_sum` (vanishing boundary term for all $t_0 \le T$
  under full-state coincidence or the no-hit event),
  `Papers.arxiv_2211_03970.condParamDist_le_init_add_sum` (retaining the explicit $\Sigma_{t_0}$
  homogeneous term under `zeroParamDistEvent`), and
  `Papers.arxiv_2211_03970.condParamDist_zero_le_sum` /
  `Papers.arxiv_2211_03970.condParamDist_one_le_sum` (exact homogeneous-free bound on
  `condParamDist` at $t_0 = 0$ and $t_0 = 1$), all written with $\sum_{k \in (t, T]} \alpha_k$ in
  `Papers/arxiv_2211_03970/StabilityBounds.lean`.

---

### 4. Section 4 Corollary 3 and Appendix H: Missing Factor $\mu$ in $B$, Exponent $A^2/(A+1)$ vs. $A/(A+1)$, and Integer Cutoff $t_0$

- **Compiled source location (`arXiv:2211.03970v1`)**: `main.tex`,
  Section 4 Corollary 3 (lines 882–896) and Appendix H (lines 2306–2331).
- **Note**: Three algebraic details in the $t_0$-optimization step from Corollary 2 to
  Corollary 3 require adjustment:
  1. Main-text Corollary 3 (line 893) writes
     $B := (cY + \alpha Z)\exp(\gamma \frac{c^2 D_1}{2})\frac{1}{c\sqrt{D_1} + \alpha D_2}$,
     omitting the Lipschitz factor $\mu$ present in Corollary 2 (line 870) and in Appendix H's
     definition of $B$ (line 2319).
  2. Evaluating $g(x) = 2Mx + B(T/x)^A$ at its continuous stationary point
     $x^* = \left(\frac{AB}{2M}\right)^{\frac{1}{A+1}} T^{\frac{A}{A+1}}$ (line 2328) gives
     $$B \left(\frac{T}{x^*}\right)^A = \frac{B}{\left(\frac{AB}{2M}\right)^{\frac{A}{A+1}}} T^{\frac{A}{A+1}},$$
     whereas both Corollary 3 (line 886) and Appendix H (line 2330) print the denominator exponent
     $\frac{A^2}{A+1}$ instead of $\frac{A}{A+1}$.
  3. Because the step cutoff $t_0$ in Lemma 2 and Corollary 2 is a positive integer ($t_0 \in \mathbb{N}$,
     $t_0 \ge 1$) rather than an arbitrary positive real $x^* > 0$, choosing $t_0 = \lceil x^* \rceil \in [x^*, x^* + 1)$
     contributes at most an additive discretization term $2M / n$ for every $T \ge 1$ (and using
     `integral_abs_loss_sub_le_noHitCondParamDist` avoids needing $t_0 \le n$ when $x^* > n$).
- **Lean counterexamples**:
  `Papers.arxiv_2211_03970.counterexample_adagrad_cor3_printed_main`
  (`Papers/arxiv_2211_03970/Counterexamples.lean`), a genuine one-dimensional `aomTraj` instance
  satisfying all standing and schedule hypotheses of Corollary 3 at $n = 2$, $T = 1$ whose expected
  loss gap exceeds $80{,}000$ while the printed main-text right-hand side is strictly below
  $80{,}000$; and `Papers.arxiv_2211_03970.counterexample_cor3_appx_exponent_subst`
  (`Papers/arxiv_2211_03970/Counterexamples.lean`), verifying for $(n, T, M, A, B) = (2, 1, 1, 2, 4)$
  that the printed $A^2 / (A + 1)$ expression is strictly smaller than
  $\inf_{x > 0} \frac{1}{n}(2Mx + B(T/x)^A)$.
- **Amended Lean statements**:
  `Papers.arxiv_2211_03970.adagrad_tradeoff_eq_at_opt` and
  `Papers.arxiv_2211_03970.adagrad_tradeoff_min_le` (exact continuous trade-off minimum with
  exponent $A / (A + 1)$), `Papers.arxiv_2211_03970.integral_abs_loss_sub_le_adagrad_sublinear`
  (discrete cutoff $t_0 = \lceil x^* \rceil$ for all $T \ge 1$ with `adagradConstB` retaining $\mu$,
  exponent $A / (A + 1)$, and additive $2M / n$ rounding term), and
  `Papers.arxiv_2211_03970.integral_abs_loss_sub_le_adagrad_sublinear_pure` (pure
  $O(T^{A/(A+1)} / n)$ bound whenever $x^* \ge 1$), in
  `Papers/arxiv_2211_03970/StabilityBounds.lean`.

---

### 5. Section 5 Theorem 5 and Weight-Decay Contraction Interval: Sign of $1 - \eta_t \lambda$

- **Compiled source location (`arXiv:2211.03970v1`)**: `main.tex`,
  Section 5 Theorem 5 (lines 942–959) and Frobenius-contraction parameter selection
  (lines 1015–1045).
- **Note**: From the decoupled weight-decay update
  $x_{t+1} - x'_{t+1} = (1 - \eta_t \lambda)(x_t - x'_t) - \eta_t (\cdots)$, norm homogeneity yields
  $\lVert (1 - \eta_t \lambda)(x_t - x'_t) \rVert_2 = \lvert 1 - \eta_t \lambda \rvert \delta_t$.
  Theorem 5 (line 945) writes $(1 - \eta_t \lambda)\Delta_t$ without absolute values, which holds
  when $\eta_t \lambda \le 1$ ($1 - \eta_t \lambda \ge 0$). In the constant-schedule Frobenius-norm
  contraction argument (lines 1026–1034), the upper bound imposed on $\lambda$ is
  $1 - \eta(\lambda - U) > 0$, i.e., $\lambda < U + \frac{1}{\eta}$. Because $U > 0$ when $n \ge 2$
  and $L > 0$, the regime $\frac{1}{\eta} < \lambda < U + \frac{1}{\eta}$ is nonempty, and when
  $1 - \eta \lambda < -1$ one can simultaneously satisfy $1 - \eta(\lambda - U) > 0$ and the printed
  Frobenius inequality $(1 - \eta(\lambda - U))^2 + \eta^2 V^2 + (1 - \beta)^2 W^2 + \beta^2 < 1$
  while the actual linear factor $\lvert 1 - \eta\lambda \rvert > 1$ causes $\Delta_T$ to diverge
  exponentially as $T \to \infty$. Requiring $\lambda \le \frac{1}{\eta}$ — which defines a
  nonempty interval
  $\left(U + \frac{1 - \sqrt{1 - \eta^2 V^2 - (1 - \beta)^2 W^2 - \beta^2}}{\eta},\, \frac{1}{\eta}\right]$
  whenever $\eta^2(U^2 + V^2) + (1 - \beta)^2 W^2 + \beta^2 < 1$ — ensures both $\eta\lambda \le 1$
  and $\lVert R \rVert_F < 1$, yielding the stated iteration-independent uniform stability bound.
- **Lean counterexample**:
  `Papers.arxiv_2211_03970.counterexample_adamw_weight_decay_range`
  (`Papers/arxiv_2211_03970/Counterexamples.lean`), constructing a smooth bounded one-dimensional
  `adamwTraj` instance with $\eta = 4/5$, $\beta = 900/901$, $\lambda = 25/4$, $\epsilon = 9$
  ($1 - \eta\lambda = -4$) satisfying all standing assumptions and every printed inequality on
  lines 1016–1034, for which both Theorem 5's unguarded $(1 - \eta\lambda)\Delta_t$ inequality fails
  at $t_0 = 0, t = 1$ and $\Delta_T \to \infty$ as $T \to \infty$.
- **Amended Lean statements**:
  `Papers.arxiv_2211_03970.condParamDist_adamwTraj_succ_le_abs` (unconditional
  $\lvert 1 - \eta_{t+1}\lambda \rvert$ recurrence),
  `Papers.arxiv_2211_03970.condParamDist_adamwTraj_succ_le` (printed $(1 - \eta_{t+1}\lambda)$
  recurrence under $\eta_{t+1}\lambda \le 1$),
  `Papers.arxiv_2211_03970.adamw_lam_lower_lt_inv_eta`,
  `Papers.arxiv_2211_03970.frobenius_norm_adamwMatrix_lt_one_of_mem_interval`,
  `Papers.arxiv_2211_03970.exists_adamw_contraction_params`,
  `Papers.arxiv_2211_03970.integral_paramDist_adamwTraj_le_of_contraction`, and
  `Papers.arxiv_2211_03970.isUniformlyStableInExpectation_adamwTraj`
  (`Papers/arxiv_2211_03970/WeightDecay.lean`).

## Source & Attribution

- **Title**: *On the Algorithmic Stability and Generalization of Adaptive Optimization Methods*
- **Author(s)**: Han Nguyen, Hai Pham, Sashank J. Reddi, Barnabás Póczos
- **Copyright**: Copyright © 2022 Han Nguyen, Hai Pham, Sashank J. Reddi, Barnabás Póczos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.03970 (`arXiv:2211.03970v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Formalized scope**: Every formalizable mathematical definition, lemma, theorem, and corollary in
  Sections 3, 4, and 5 and Appendices A–I of `arXiv:2211.03970v1` is formalized inside
  `namespace Papers.arxiv_2211_03970` on canonical `Mathlib` Euclidean, Bochner-integral,
  product-measure, conditional-probability, and matrix-norm carriers. Sections 1, 2, and 6 and
  Appendices J and K consist of motivation, related-work prose, and empirical neural-network
  benchmark experiments and contain no mathematical theorems.
- **Statement discrepancies**: Five statement discrepancies in `arXiv:2211.03970v1` (one-sided vs.
  two-sided loss boundedness in Assumption (2)/Lemma 2, a printed $(\lambda_1 + \epsilon)^2$
  denominator typo in Supportive Lemma 4, conditioning on $\{\delta_{t_0} = 0\}$ at $t_0 \ge 2$ and
  an inner sum-index typo in Theorem 4/Appendix F, a missing factor $\mu$ and $A^2/(A+1)$ exponent
  typo plus integer rounding of $t_0$ in Corollary 3/Appendix H, and the upper weight-decay bound
  $\lambda \le 1/\eta$ in Section 5 Theorem 5 and the AdamW contraction interval) are documented in
  `## Formalization Notes` with compiling counterexamples on genuine carriers in
  `Counterexamples.lean` alongside their amended theorems.

## Mathematical Overview & Carriers

- **Parameters and moments**: `EuclideanSpace ℝ (Fin d)`, Fréchet gradients `gradient`, and
  ordinary differential equations via `HasDerivAt`.
- **Sampling and stochastic optimization randomness**: i.i.d. data-sample product measure
  `sampleMeasure P n = Measure.pi (fun _ : Fin n ↦ P)` and uniform algorithm index-stream product
  measure `aomIndexMeasure n = Measure.infinitePi (fun _ : ℕ ↦ uniformOn Set.univ)` on `ℕ → Fin n`,
  with conditional expectations taken against `MeasureTheory.cond` (`(aomIndexMeasure n)[|E]`).
- **Coupled state-recurrence matrices**: `Matrix (Fin 2) (Fin 2) ℝ` with the Euclidean operator norm
  (`Matrix.toEuclideanCLM` / `Matrix.Norms.L2Operator`) in Section 4 and the Frobenius norm
  (`Matrix.Norms.Frobenius`) in Section 5.
- **Indexing convention**: Step-size and second-moment schedules follow Section 3.3's 1-indexed
  convention (`aomTraj` and `adamwTraj` invoke `η (t + 1)` and `β (t + 1)` when stepping from
  iterate `t` to `t + 1`), matching $\eta_t = c / t$ for $t \ge 1$ without division by zero at
  $t = 0$.

## Section-to-Module Mapping

| Source section (`arXiv:2211.03970v1`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 3.1 (Lemma 1) & Appendix A | `RiskGeneralization.lean` | `populationRisk`, `empiricalRisk`, `excessRisk`, `expectedGenError`, `expectedOptError`, `expectedExcessRisk_le_add` |
| Section 3.2 (Definition 1, Theorem 1) | `RiskGeneralization.lean` | `IsUniformlyStable`, `IsUniformlyStableInExpectation`, `abs_expectedGenError_le_of_isUniformlyStable`, `abs_expectedGenError_le_of_isUniformlyStableInExpectation`, `exists_excessRisk_and_uniformStability_witness` |
| Section 3.3 (Equations (2)–(4) and (5)–(7)) | `Defs.lean` | `vecSq`, `vecInvSqrtEps`, `vecAdaptiveDir`, `AOMFullState`, `aomGeneralStep`, `IsAOMODESolution` |
| Sections 4 & 5 trajectories, events, assumptions & constants | `Defs.lean` | `aomStep`, `aomTraj`, `adamwStep`, `adamwTraj`, `aomIndexMeasure`, `DifferAtOne`, `condParamDist`, `condSecondMomentDist`, `stateCondParamDist`, `noHitCondParamDist`, `IsSmoothLipschitzLoss`, `IsBoundedLoss`, `HasSecondMomentBounds`, `HasAdamWSecondMomentBounds`, `aomMatrix`, `constD1`, `constD2`, `zetaTwoConst` |
| Section 4 Lemma 2, Appendix B & Appendix I Lemma 4 | `ConditionalEvents.lean` | `DependsOnPrefix`, `measureReal_compl_noHitEvent_le`, `cond_integral_step_eq_sum`, `norm_vecInvSqrtEps_sub_le`, `norm_vecInvSqrtEps_aomTraj_sub_le`, `integral_abs_loss_sub_le_condParamDist`, `integral_abs_loss_sub_le_stateCondParamDist`, `integral_abs_loss_sub_le_noHitCondParamDist` |
| Section 4 Theorems 2–3, Lemma 3 & Appendices C–E | `StepRecurrence.lean` | `condParamDist_succ_le`, `stateCondParamDist_succ_le`, `noHitCondParamDist_succ_le`, `condSecondMomentDist_succ_le`, `condDist_succ_le_aomMatrix_mulVec`, `norm_toEuclideanCLM_aomMatrix_le`, `l2_opNorm_aomMatrix_le` |
| Section 4 Theorem 4, Corollaries 1–3 & Appendices F–H | `StabilityBounds.lean` | `stateCondParamDist_le_sum`, `noHitCondParamDist_le_sum`, `condParamDist_le_init_add_sum`, `condParamDist_zero_le_sum`, `condParamDist_one_le_sum`, `integral_abs_loss_sub_le_adam_const_beta`, `integral_abs_loss_sub_le_decaying_alpha`, `integral_abs_loss_sub_le_adagrad_sublinear`, `integral_abs_loss_sub_le_adagrad_sublinear_pure`, `isUniformlyStableInExpectation_aomTraj_adagrad`, `abs_expectedGenError_aomTraj_adagrad_le`, `abs_expectedGenError_aomTraj_adagrad_le_of_isBoundedLoss`, `exists_adagrad_stability_witness`, `exists_adagrad_generalization_witness` |
| Section 5 Theorem 5 & AdamW Frobenius contraction | `WeightDecay.lean` | `condParamDist_adamwTraj_succ_le_abs`, `condParamDist_adamwTraj_succ_le`, `stateCondDist_adamwTraj_succ_le_adamwMatrix_mulVec`, `frobenius_norm_sq_adamwMatrix`, `one_sub_sq_mul_add_sq_eq_one_iff`, `one_sub_sq_mul_add_sq_lt_one`, `frobenius_norm_adamwMatrix_lt_one_of_mem_interval`, `exists_adamw_contraction_params`, `integral_paramDist_adamwTraj_le_of_contraction`, `isUniformlyStableInExpectation_adamwTraj`, `abs_expectedGenError_adamwTraj_le`, `abs_expectedGenError_adamwTraj_le_of_isBoundedLoss`, `exists_adamw_stability_witness` |
| Counterexamples for statement discrepancies (see `## Formalization Notes`) | `Counterexamples.lean` | `counterexample_upperBoundedLoss_stability_decomp`, `counterexample_vecInvSqrtEps_sq_denom`, `counterexample_joint_state_norm_zeroParamDist`, `counterexample_adagrad_cor3_printed_main`, `counterexample_cor3_appx_exponent_subst`, `counterexample_adamw_weight_decay_range` |
