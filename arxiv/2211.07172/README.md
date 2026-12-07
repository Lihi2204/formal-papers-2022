# Pilot-Aided Distributed Multi-Group Multicast Precoding Design for Cell-Free Massive MIMO

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, optimization results, distributed
precoding algorithms, high-SNR asymptotic analysis, and pilot-aided over-the-air (OTA) signaling
framework from `arXiv:2211.07172v2` (compiled source: `Journal_two_col_final.tex` with `Definitions.tex`).

## Source & Attribution

- **Title**: *Pilot-Aided Distributed Multi-Group Multicast Precoding Design for Cell-Free Massive MIMO*
- **Author(s)**: Bikshapathi Gouda, Italo Atzeni, Antti Tölli
- **Copyright**: Copyright © 2022 Bikshapathi Gouda, Italo Atzeni, Antti Tölli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.07172 (`arXiv:2211.07172v2`); arXiv cs.IT (2022, updated 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 theorems in [`Papers/arxiv_2211_07172.lean`](Papers/arxiv_2211_07172/) and its eight
submodules are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s, zero external axioms, and zero open-conjecture assumptions.

- **Formalized analytical content**: Every mathematical definition, optimization formulation, KKT
  characterization, steepest-descent proof, gradient-projection equivalence, high-SNR asymptotic
  analysis, pilot-aided channel estimation decomposition, OTA reconstruction equivalence, and
  orthogonal pilot-overhead lower bound in Sections II–V, Table I, the appendices, and the
  analytical effective sum-group rate formula in Section VI of `Journal_two_col_final.tex`.
- **Formalization notes & repairs**: Five mathematical discrepancies identified during
  formalization (the intra-group rate sandwich in Eq. (41) of the proof of Proposition 1, the
  spatial degrees-of-freedom condition in Proposition 1, the over-the-air UL-3 cross-term equation
  in Section V-A, the steepest-descent sign conventions in Theorems 1 and 3, and non-uniform
  weights with general orthogonal pilots in the local MMSE and Distributed BR precoder equations)
  have compiling counterexamples and repaired statements documented in
  [Formalization Notes](#formalization-notes) and proved in [Errata.lean](Papers/arxiv_2211_07172/Errata.lean) and the
  corresponding core modules.
- **Outside analytical scope**: The Monte Carlo Rayleigh-fading simulation plots in Section VI
  (`Figdata/fig*plot.tex`) are empirical figures rather than mathematical theorems; the analytical
  effective sum-group rate formula $R_{\mathrm{eff}}^{(i)}$ in Section VI and its pilot-overhead
  monotonicity properties are formalized in [PilotEstimation.lean](Papers/arxiv_2211_07172/PilotEstimation.lean).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2211_07172/Defs.lean) | Sec II (Eqs. (1)–(3)), Sec III (Eqs. (24)–(35)) | `outerProd`, `selectionMatrix`, `stackBsVec`, `aggChannel`, `aggPrecoder`, `effDownlinkChannel`, `effUplinkChannel`, `groupEffUplinkChannel`, `perBsPowerFeasible`, `sinr`, `groupRate`, `sumGroupRate`, `mse`, `sumGroupMse`, `weightedSumMse`, Lagrangians |
| [RealCalculus.lean](Papers/arxiv_2211_07172/RealCalculus.lean) | Wirtinger real gradients (Secs III–V) | `realInnerDual`, `HasRealGrad`, `hermitianQuadratic_add_eq`, `hasRealGrad_hermitianQuadratic`, `isStrictGlobalMin_hermitianQuadratic` |
| [ProblemFormulation.lean](Papers/arxiv_2211_07172/ProblemFormulation.lean) | Sec II (Eq. (1)), Sec III-A/B (Eqs. (25)–(36)), App A | `receivedSignal`, `integral_norm_sq_combiner_sub_symbol_eq_mse`, `convexOn_mse_combiner`, `convexOn_mse_precoder`, `not_convexOn_mse_joint`, `mmseCombiner`, `mse_mmseCombiner_eq_inv_one_add_sinr`, `optPrecoder`, `subgradUpdateMu`, `normalizedSubgradUpdateMu`, `subgradUpdateLambda` |
| [BestResponse.lean](Papers/arxiv_2211_07172/BestResponse.lean) | Sec IV-A (Theorem 1), Sec V-B (Theorem 3) | `quadNorm`, `IsSteepestDescentDir`, `crossTerms`, `distBrStep`, `brBlockCovMatrix`, `distBrStep_isSteepestDescentDir`, `lagrangianFullHessian`, `brGsBlockCovMatrix`, `distBrGsStep`, `distBrGsStep_isSteepestDescentDir`, `distBrStep_exists_strict_decrease`, `distBrGsStep_exists_strict_decrease` |
| [GradientBased.lean](Papers/arxiv_2211_07172/GradientBased.lean) | Sec IV-B (Theorem 2) | `sumMseGradBs`, `sumMseGradAgg`, `projBsPowerBall`, `distGbStep`, `centGbStep`, `distGbStep_eq_centGbStep`, `distGbIter_eq_centGbIter`, `distGbStep_unicast_eq_centGbStep`, `exists_pos_step_weightedSumMse_lt_distGbUnprojStep` |
| [HighSnrAsymptotics.lean](Papers/arxiv_2211_07172/HighSnrAsymptotics.lean) | Sec III-B (Proposition 1, Eqs. (37)–(42)), App B | `normEffChannel`, `zfPrecoder`, `tendsto_normEffChannel_optPrecoder_zero`, `exists_globalMin_weightedSumMse`, `exists_globalMin_sumGroupMse`, `zfAchievable_of_linearIndependent`, `optPowerSumMse`, `optPowerSumGroupMse`, `singleGroup_rate_sandwiched`, `highSnr_rate_diff_const`, `prop1_tendsto_normalized_rate_diff`, `prop1_globalMin_tendsto_normalized_rate_diff`, `prop1_globalMin_tendsto_normalized_rate_diff_of_linearIndependent` |
| [PilotEstimation.lean](Papers/arxiv_2211_07172/PilotEstimation.lean) | Sec II-A (Eqs. (4)–(23)), Sec III-C, Sec V (Algs 1–4, Table I), Sec VI | `ulLsEst`, `ul1LsEst`, `ul2LsEst`, `dlLsEst`, `ul3LsEst`, `fullNetworkTerm`, `rxMmseCombiner_eq_mmseCombiner`, `localMmsePilotPrecoder_timeOrth_eq_localMmsePrecoder`, `distBrPilotStep_timeOrth_eq_distBrStep`, `distBrGsPilotStep_eq_distBrGsStep`, `distGbPilotStep_eq_distGbStep`, `bidirectional_pilot_overhead_lower_bounds`, `effectiveSumGroupRate` |
| [Errata.lean](Papers/arxiv_2211_07172/Errata.lean) | Compiled discrepancy witnesses & joint non-vacuity (`Journal_two_col_final.tex`) | `ce1_rate_sandwich_violation`, `ce2_no_spatial_dof_rate_divergence`, `ce3_ul3_ls_ne_crossTerms`, `ce4_unnegated_steps_not_steepestDescent`, `ce4_sign_convention_witness`, `ce5_nonuniform_omega_hadamard_ne`, `intendedDomain_joint_nonvacuity` |
| [../arxiv_2211_07172.lean](Papers/arxiv_2211_07172/) | Public module umbrella | Exports all eight modules above |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2211_07172
lake exe axioms --module Papers.arxiv_2211_07172
```

## Formalization Notes

This section records mathematical discrepancies and typographical inconsistencies observed in
compiled `Journal_two_col_final.tex` of:

> Bikshapathi Gouda, Italo Atzeni, and Antti Tölli,
> *Pilot-Aided Distributed Multi-Group Multicast Precoding Design for Cell-Free Massive MIMO*,
> `arXiv:2211.07172v2` (2022, updated 2024).

Each mathematical discrepancy below is paired with a compiling counterexample and repaired theorem
under standard Lean axioms in
[`Papers/arxiv_2211_07172/Errata.lean`](Papers/arxiv_2211_07172/Errata.lean) (and the corresponding main modules).

---

### 1. Multi-Group Failure of the Intra-Group Rate Sandwich (Eq. (41), Proof of Proposition 1)

- **Compiled claim**: In the proof of Proposition 1 (Section III-B), Eq. (41) asserts that for
  every multicast group $g \in \mathcal{G}$ and every UE $k \in \mathcal{K}_g$,
  $$
  \min_{\bar k \in \mathcal{K}_g} R^{\mathrm{S\text{-}MSE}}_{\bar k} \le R^{\mathrm{SG\text{-}MSE}}_k \le \max_{\bar k \in \mathcal{K}_g} R^{\mathrm{S\text{-}MSE}}_{\bar k},
  $$
  where $R^{\mathrm{S\text{-}MSE}}_{\bar k}$ and $R^{\mathrm{SG\text{-}MSE}}_k$ denote the rates
  attained under sum MSE minimization (Eq. (34), $\omega_k = 1$) and sum-group MSE minimization
  (Eq. (24)), respectively.
- **Discrepancy**: For $G \ge 2$ groups, the two objectives allocate different transmit powers
  across groups. Even on orthogonal channels, a group can receive strictly more power under
  sum-group MSE minimization than under sum MSE minimization (while another group receives
  strictly less), violating both the upper and lower sandwich inequalities simultaneously for every
  BS power budget $\rho_{\mathrm{BS}} > 1$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2211_07172.ce1_rate_sandwich_violation`
  constructs a 5-UE, 2-group, single-BS, 5-antenna system (`ce1Channel`, `ce1GroupOf`,
  $|\mathcal{K}_0| = 1$, $|\mathcal{K}_1| = 4$, $\sigma_{\mathrm{UE}}^2 = 1$). For every
  $\rho_{\mathrm{BS}} > 1$, global minimizers exist for both objectives, and every pair of
  minimizers satisfies
  $R^{\mathrm{S\text{-}MSE}}_{k'} < R^{\mathrm{SG\text{-}MSE}}_0$ on group $0$ and
  $R^{\mathrm{SG\text{-}MSE}}_k < R^{\mathrm{S\text{-}MSE}}_{k'}$ on group $1$.
- **Repair (`HighSnrAsymptotics.lean`)**:
  - `Papers.arxiv_2211_07172.singleGroup_rate_sandwiched` establishes Eq. (41) under the true
    hypothesis $G = 1$ (together with equal-MSE fairness in group $0$ and MMSE combiners).
  - `Papers.arxiv_2211_07172.prop1_tendsto_normalized_rate_diff` establishes Eq. (42) for all
    $G \ge 1$ by directly comparing the high-SNR power allocations `optPowerSumMse` and
    `optPowerSumGroupMse`, while `Papers.arxiv_2211_07172.prop1_globalMin_tendsto_normalized_rate_diff`
    proves Proposition 1 directly on actual global minimizers of sum MSE and sum-group MSE for all
    $G \ge 1$ without passing through Eq. (41).

---

### 2. Spatial Degrees-of-Freedom Condition in Proposition 1 (Section III-B)

- **Compiled claim**: Proposition 1 (Section III-B) states unconditionally that as
  $\rho_{\mathrm{BS}} \to \infty$, the UE-specific rates obtained from sum MSE minimization
  (Eq. (34)) asymptotically approximate those from sum-group MSE minimization (Eq. (24)).
- **Discrepancy**: The proof relies on the high-SNR precoder approaching a zero-forcing-like
  solution so that inter-group interference vanishes ($c_{k\bar k} \to 0$ for
  $\bar k \notin \mathcal{K}_{g_k}$). That nullspace condition requires sufficient transmit spatial
  degrees of freedom (for example, linearly independent inter-group effective uplink channels as in
  `tendsto_normEffChannel_optPrecoder_zero`). When $BM < G$, inter-group interference cannot be
  nulled, and sum MSE and sum-group MSE minimization can exclusively serve different groups.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2211_07172.ce2_no_spatial_dof_rate_divergence`
  exhibits a system with $B = M = N = 1$, $K = 3$, $G = 2$ (`ce2Channel`, `ce2GroupOf`,
  $|\mathcal{K}_0| = 1$ with channel gain $2$, $|\mathcal{K}_1| = 2$ with channel gain $1$). For
  every $\rho_{\mathrm{BS}} > 1/2$, every global sum MSE minimizer allocates all power to group $1$
  and every global sum-group MSE minimizer allocates all power to group $0$, giving
  $R_1^{\mathrm{S\text{-}MSE}} = \log_2(1 + \rho_{\mathrm{BS}}) > 0$ and
  $R_1^{\mathrm{SG\text{-}MSE}} = 0$, hence
  $|R_1^{\mathrm{S\text{-}MSE}} - R_1^{\mathrm{SG\text{-}MSE}}| / R_1^{\mathrm{S\text{-}MSE}} = 1$.
- **Repair (`HighSnrAsymptotics.lean`)**: `exists_globalMin_weightedSumMse` and
  `exists_globalMin_sumGroupMse` prove existence of global minimizers for every $\rho_{\mathrm{BS}} \ge 0$;
  `tendsto_normEffChannel_optPrecoder_zero` establishes the zero-forcing nullspace limit under
  linear independence of the effective uplink channels `aggEffUplinkChannel H v₀`;
  `zfAchievable_of_linearIndependent` extracts a feasible zero-inter-group-interference beamformer;
  and `prop1_globalMin_tendsto_normalized_rate_diff` (with corollary
  `prop1_globalMin_tendsto_normalized_rate_diff_of_linearIndependent`) proves the repaired
  Proposition 1 limit $\lim_{\rho_{\mathrm{BS}} \to \infty} |R_k^{\mathrm{S\text{-}MSE}} - R_k^{\mathrm{SG\text{-}MSE}}| / R_k^{\mathrm{S\text{-}MSE}} = 0$
  for actual global minimizers under $0 < \sigma_{\mathrm{UE}}^2$, nonempty groups, and
  zero-forcing achievability (while `prop1_tendsto_normalized_rate_diff` covers Eq. (42)).

---

### 3. Over-the-Air `UL-3` Cross-Term Equation (Section V-A)

- **Compiled claim**: In Section V-A, the `UL-3` cross-term reconstruction equation states that
  $\hat{\boldsymbol{\xi}}_{b,g} \triangleq \frac{1}{\tau^{\mathrm{DL}}\sqrt{\beta^{\mathrm{UL\text{-}3}}}} \mathbf{Y}_b^{\mathrm{UL\text{-}3}} \mathbf{p}_g^{\mathrm{DL}}$
  estimates the inter-BS cross terms $\boldsymbol{\xi}_{b,g} \triangleq \sum_{\bar b \ne b} \sum_{k \in \mathcal{K}} \omega_k \mathbf{H}_{b,k} \mathbf{v}_k \mathbf{v}_k^{\mathrm{H}} \mathbf{H}_{\bar b,k}^{\mathrm{H}} \mathbf{w}_{\bar b,g}$ (introduced in Section IV-A), with noiseless orthogonal-pilot value equal to $\boldsymbol{\xi}_{b,g}$.
- **Discrepancy**: In the received `UL-3` signal model (Section V-A), each UE $k$ reflects its full
  received downlink pilot matrix $\mathbf{Y}_k^{\mathrm{DL}}$, which contains signals from **all**
  BSs $b' \in \mathcal{B}$ (including $b' = b$). Consequently, in the noiseless orthogonal-pilot
  regime, $\frac{1}{\tau^{\mathrm{DL}}\sqrt{\beta^{\mathrm{UL\text{-}3}}}} \mathbf{Y}_b^{\mathrm{UL\text{-}3}} \mathbf{p}_g^{\mathrm{DL}}$
  equals the full-network sum
  $\sum_{b' \in \mathcal{B}} \sum_{k \in \mathcal{K}} \omega_k \mathbf{h}_{b,k} \mathbf{h}_{b',k}^{\mathrm{H}} \mathbf{w}_{b',g} = \boldsymbol{\xi}_{b,g} + \sum_{k \in \mathcal{K}} \omega_k \mathbf{h}_{b,k} \mathbf{h}_{b,k}^{\mathrm{H}} \mathbf{w}_{b,g}$
  rather than $\boldsymbol{\xi}_{b,g}$ alone. (The downstream Distributed BR, Distributed BR-GS,
  and Distributed GB pilot-based update equations in Section V already rely on this full-network
  sum directly.)
- **Related compiled notation typos in Section V**:
  - The first line of the `UL-3` received signal display omits the scaling factor
    $\sqrt{\beta^{\mathrm{UL\text{-}3}}}$ (included in the expanded second line).
  - The `UL-3` received signal and cross-term reconstruction displays write noise matrix
    $\mathbf{Z}_k^{\mathrm{UL\text{-}3}}$ where the BS noise
    $\mathbf{Z}_b^{\mathrm{UL\text{-}3}} \in \mathbb{C}^{M \times \tau^{\mathrm{DL}}}$ is intended.
  - The pilot-based Distributed BR and Distributed BR-GS precoder update equations write
    $(\mathbf{p}_g^{\mathrm{DL}})^{\mathrm{H}}$ where $\mathbf{p}_g^{\mathrm{DL}} \in \mathbb{C}^{\tau^{\mathrm{DL}} \times 1}$
    is required by matrix dimensions (contrast the Distributed GB update equation in Section V-C,
    which uses $\mathbf{p}_g^{\mathrm{DL}}$).
- **Counterexample & Repair (`Errata.lean`, `PilotEstimation.lean`)**:
  `Papers.arxiv_2211_07172.ce3_ul3_ls_ne_crossTerms` gives an explicit two-BS noiseless orthogonal
  instance where the normalized `UL-3` least-squares correlation differs from `crossTerms`;
  `noiselessUl3Signal_ls_eq_crossTerms_add_selfBs` and `ul3LsEst_eq_decomp_corrected` prove the
  exact full-network identity `fullNetworkTerm = crossTerms + selfBs`.

---

### 4. Steepest-Descent Sign Convention in Theorems 1 and 3 (Sections IV-A and V-B)

- **Compiled claim**: Theorem 1 (Section IV-A), its derivation equations, and Theorem 3
  (Section V-B) state that $\Delta\mathbf{w}_{b,g}^\star$ (and aggregated $\Delta\mathbf{w}_g^\star$)
  is a steepest descent direction for the sum MSE minimization.
- **Discrepancy**: Because Section IV-A defines
  $\Delta\mathbf{w}_{b,g}^\star \triangleq \mathbf{w}_{b,g}^{(i-1)} - \mathbf{w}_{b,g}$ and updates
  via $\mathbf{w}_{b,g}^{(i)} = \mathbf{w}_{b,g}^{(i-1)} - \alpha_{\mathrm{BR}} \Delta\mathbf{w}_{b,g}^\star$,
  we have $\Delta\mathbf{w}_g^\star = +\mathbf{C}^{-1} \nabla_{\mathbf{w}_g} \mathcal{L}$ (and
  $+\mathbf{D}^{-1} \nabla_{\mathbf{w}_g} \mathcal{L}$ for Distributed BR-GS). Since $\mathbf{C}$ and
  $\mathbf{D}$ are positive definite, whenever $\nabla_{\mathbf{w}_g} \mathcal{L} \neq \mathbf{0}$,
  $\Re \langle \nabla_{\mathbf{w}_g} \mathcal{L}, +\Delta\mathbf{w}_g^\star \rangle > 0$, so
  $+\Delta\mathbf{w}_g^\star$ is a steepest *ascent* direction; the subtracted movement direction
  $-\Delta\mathbf{w}_g^\star$ is the quadratic-norm steepest *descent* direction.
- **Counterexample & Repair (`Errata.lean`, `BestResponse.lean`)**:
  `Papers.arxiv_2211_07172.ce4_unnegated_steps_not_steepestDescent` proves for arbitrary networks
  that $+\Delta\mathbf{w}_g^\star$ and $+\Delta\mathbf{w}_g^{\mathrm{GS},\star}$ fail
  `IsSteepestDescentDir` whenever $\nabla_{\mathbf{w}_g} \mathcal{L} \neq 0$, and
  `ce4_sign_convention_witness` demonstrates strict Lagrangian increase for $\mathbf{w} + \alpha\Delta\mathbf{w}^\star$
  versus strict decrease for `distBrUpdate` ($\mathbf{w} - \alpha\Delta\mathbf{w}^\star$).
  `distBrStep_isSteepestDescentDir`, `distBrGsStep_isSteepestDescentDir`,
  `distBrStep_exists_strict_decrease`, and `distBrGsStep_exists_strict_decrease` formalize the
  steepest-descent property of the negated movement vectors `-Δw*` and `-Δw^{GS,*}`.

---

### 5. Non-Uniform Weights with General Orthogonal Pilots in Local MMSE and Distributed BR (Section V-A and Appendix C)

- **Compiled claim**: The pilot-based local MMSE precoder equation and the Distributed BR update
  equation form the local covariance term
  $\mathbf{Y}_b^{\mathrm{UL\text{-}1}} \boldsymbol{\Omega} (\mathbf{Y}_b^{\mathrm{UL\text{-}1}})^{\mathrm{H}}$
  with $\boldsymbol{\Omega} \triangleq \mathrm{Diag}(\omega_1, \dots, \omega_K) \in \mathbb{R}^{K \times K}$
  for general UE weights $\{\omega_k\}_{k \in \mathcal{K}}$ and orthogonal pilots
  $\{\mathbf{p}_k^{\mathrm{UL\text{-}1}}\}_{k \in \mathcal{K}}$.
- **Discrepancy**: Multiplying $\mathbf{Y}_b^{\mathrm{UL\text{-}1}} \in \mathbb{C}^{M \times \tau^{\mathrm{UL\text{-}1}}}$
  by the $K \times K$ diagonal matrix $\boldsymbol{\Omega}$ requires $\tau^{\mathrm{UL\text{-}1}} = K$
  and specifically requires the pilots $\mathbf{p}_k^{\mathrm{UL\text{-}1}}$ to be time-orthogonal
  (proportional to standard basis vectors $\mathbf{e}_k$). For general orthogonal pilots (such as
  $K \times K$ Hadamard pilots) and non-uniform weights $\omega_k$, the cross terms across pilot
  columns do not cancel in $\mathbf{Y}_b^{\mathrm{UL\text{-}1}} \boldsymbol{\Omega} (\mathbf{Y}_b^{\mathrm{UL\text{-}1}})^{\mathrm{H}}$.
  Moreover, even with time-orthogonal pilots ($\tau^{\mathrm{UL\text{-}1}} = K$) when
  $\sigma_{\mathrm{BS}}^2 > 0$, $\mathbb{E}[\mathbf{Z}_b^{\mathrm{UL\text{-}1}} \boldsymbol{\Omega} (\mathbf{Z}_b^{\mathrm{UL\text{-}1}})^{\mathrm{H}}] = (\sum_{k \in \mathcal{K}} \omega_k)\sigma_{\mathrm{BS}}^2 \mathbf{I}_M$
  rather than $\tau^{\mathrm{UL\text{-}1}}\sigma_{\mathrm{BS}}^2 \mathbf{I}_M$, so the
  $-\tau^{\mathrm{UL\text{-}1}}\sigma_{\mathrm{BS}}^2 \mathbf{I}_M$ subtraction additionally requires
  $\frac{1}{K}\sum_{k \in \mathcal{K}} \omega_k = 1$ (or noiseless reception $\sigma_{\mathrm{BS}}^2 = 0$).
- **Counterexample & Repair (`Errata.lean`, `PilotEstimation.lean`)**:
  `Papers.arxiv_2211_07172.ce5_nonuniform_omega_hadamard_ne` gives a 2-UE orthogonal Hadamard
  pilot instance with $\boldsymbol{\omega} = (1, 3)$ where
  $\frac{1}{2\beta^{\mathrm{UL\text{-}1}}} \mathbf{Y}_b^{\mathrm{UL\text{-}1}} \boldsymbol{\Omega} (\mathbf{Y}_b^{\mathrm{UL\text{-}1}})^{\mathrm{H}} \neq \sum_k \omega_k \mathbf{h}_{b,k} \mathbf{h}_{b,k}^{\mathrm{H}}$.
  `noiselessUl1Signal_pilot_projected_cov` proves that weighting after per-UE pilot projection
  recovers $\sum_k \omega_k \mathbf{h}_{b,k} \mathbf{h}_{b,k}^{\mathrm{H}}$ for arbitrary orthogonal
  pilots and arbitrary $\omega_k$; `localMmsePilotPrecoder_unit_weights_eq_localMmsePrecoder` and
  `distBrPilotStep_unit_weights_eq_distBrStep` establish exact recovery under uniform weights
  $\omega_k = 1$ with general orthogonal pilots and noise; and
  `localMmsePilotPrecoder_timeOrth_eq_localMmsePrecoder` and `distBrPilotStep_timeOrth_eq_distBrStep`
  establish exact recovery for arbitrary weights $\omega_k \ge 0$ under noiseless (`σBsSq = 0`,
  `Zul1 = 0`) time-orthogonal pilots.

---

### Minor Typographical Notes (Quietly Normalized in Formalization)

- Eq. (18) (Section II-A, `UL-2` LS estimate): writes $(\mathbf{p}_{\bar g}^{\mathrm{UL\text{-}2}})^{\mathrm{H}} \mathbf{p}_g$
  instead of $(\mathbf{p}_{\bar g}^{\mathrm{UL\text{-}2}})^{\mathrm{H}} \mathbf{p}_g^{\mathrm{UL\text{-}2}}$.
- Effective downlink channel definition (Section II-A, preceding Eq. (19)): writes $\mathbf{w}_{b,g}$
  in place of $\mathbf{w}_{b,g_k}$ for UE $k$'s intended group channel.
- Boundary text for the per-BS power-ball projection in Section IV-B: writes $\hat{\mathbf{w}}_{b,\bar g}^{(i)}$
  for $\tilde{\mathbf{w}}_{b,\bar g}^{(i)}$ (at the exact boundary $\sum_{\bar g} \|\tilde{\mathbf{w}}_{b,\bar g}^{(i)}\|^2 = \rho_{\mathrm{BS}} > 0$, both scaling branches evaluate to $1$).
- Eq. (42) (Section III-B, Proof of Proposition 1): writes $u_{g_{\bar k}}$ inside the extrema over
  $\bar k \in \mathcal{K}_g$ (equal to $u_g$).
- Distributed GB perfect-CSI remark (Section V-C): writes $\tau^{\mathrm{UL\text{-}1}} \to \infty$
  where Distributed GB uses $\tau^{\mathrm{UL\text{-}2}} \to \infty$.
