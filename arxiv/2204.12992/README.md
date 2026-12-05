# Estimation of Recursive Route Choice Models with Incomplete Trip Observations

Lean 4 formalization of `arXiv:2204.12992v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement discrepancies noted during the Lean 4 formalization of
Tien Mai, The Viet Bui, Quoc Phong Nguyen, and Tho V. Le, *"Estimation of Recursive Route Choice
Models with Incomplete Trip Observations"*, `arXiv:2204.12992v1`
(`main_v2.tex`), together with compiling counterexamples on route
choice network carriers and the corresponding amended statements.

---

### 1. Terminal Destination Boundary Value $V(d)$ vs. $b_d = 1$ in $\mathbf{Z} = \mathbf{M}\mathbf{Z} + \mathbf{b}$

- **Source location (`arXiv:2204.12992v1`)**: Section 2, Equation (1) (line 385), Equation (2)
  (RL Bellman equation, line 393), paragraph following Equation (2) (line 396), and Equation (3)
  (NRL Bellman equation, line 403) and its follow-up definition (lines 406–408, which also write
  $Z_k = \exp(v(k)/\mu_k)$ with lowercase $v(k)$ for $V(k)$) of `main_v2.tex`.
- **Note**: Equations (1)–(3) write the boundary value of the value function $V$ at
  the absorbing destination dummy link $k = d$ as $V(d) = 1$, while line 396 defines
  $Z_k = \exp(V(k)/\mu)$ for all $k \in \widetilde{\mathcal{A}}$ and sets the terminal vector entry
  to $b_d = 1$ in the linear system $\mathbf{Z} = \mathbf{M}\mathbf{Z} + \mathbf{b}$ (and similarly
  in the NRL system on line 408 and the path-probability formula on line 528). Since $d$ has no
  outgoing links ($A(d) = \emptyset$), row $d$ of $\mathbf{M}$ is zero, so
  $(\mathbf{M}\mathbf{Z} + \mathbf{b})_d = b_d = 1$. However, if $V(d) = 1$, then
  $Z_d = \exp(V(d)/\mu) = \exp(1/\mu) \neq 1$. In the standard Recursive Logit specification of
  Fosgerau, Frejinger, and Karlström (2013), the terminal value is $V(d) = 0$ so that
  $Z_d = \exp(0/\mu) = 1 = b_d$ (or equivalently, if $V(d) = V_d$, one sets $b_d = \exp(V_d/\mu)$).
  Note that link choice probabilities $P(a \mid k) = \exp((v(a\mid k) + V(a) - V(k))/\mu_k)$ at
  non-destination links $k \neq d$ are invariant under any constant shift of $V$, provided $V(k)$
  satisfies the Bellman recursion at $k \neq d$.
- **Lean counterexamples**:
  - `Papers.arxiv_2204_12992.not_rlExpValue_eq_mulVec_add_of_satisfiesRLBellmanEq2`
    in `Papers/arxiv_2204_12992/RecursiveModels.lean` (verified on the 2-link route choice network
    `twoLinkNetwork` with $\mu = 1$ and $v(1 \mid 0) = -1$).
  - `Papers.arxiv_2204_12992.not_nrlExpValue_eq_sum_rpow_add_of_satisfiesNRLBellmanEq3`
    in `Papers/arxiv_2204_12992/RecursiveModels.lean` (verified on `twoLinkNetwork` with constant
    scale $\mu \equiv 1$ for Equation (3)'s unit boundary $V(d) = 1$).
- **Amended Lean statements**:
  - `Papers.arxiv_2204_12992.rlExpValue_eq_mulVec_add_iff_satisfiesRLBellman` (equivalence of
    $\mathbf{Z} = \mathbf{M}\mathbf{Z} + \mathbf{b}$ with $b_d = 1$ and the RL Bellman equation
    `SatisfiesRLBellman` with $V(d) = 0$).
  - `Papers.arxiv_2204_12992.rlExpValue_eq_mulVec_add_iff_satisfiesRLBellmanWithBoundary`
    (general boundary equivalence for any $V(d) = V_{\mathrm{dest}}$ using
    $b_d = \exp(V_{\mathrm{dest}}/\mu)$).
  - `Papers.arxiv_2204_12992.nrlExpValue_eq_sum_rpow_add_iff_satisfiesNRLBellman` and
    `Papers.arxiv_2204_12992.nrlExpValue_eq_sum_rpow_add_iff_satisfiesNRLBellmanWithBoundary`
    (analogous equivalences for the NRL nonlinear system).

---

### 2. Sign of the Single-Target Reaching-Probability Jacobian Display

- **Source location (`arXiv:2204.12992v1`)**: Section 4.1, unnumbered display equation (line 597) vs.
  Section 4.2, Equation (17) (DC missing-probability gradient, line 730) of `main_v2.tex`.
- **Note**: In Section 4.1 (line 597), the partial derivative of
  $\boldsymbol{\pi}^a = (\mathbf{I} - \mathbf{Q}^a)^{-1}\mathbf{h}^a$ with respect to $\theta_j$ is
  written with a leading minus sign:
  $$\frac{\partial \boldsymbol{\pi}^a}{\partial \theta_j}
    = -(\mathbf{I} - \mathbf{Q}^a)^{-1}\frac{\partial \mathbf{Q}^a}{\partial \theta_j}
      (\mathbf{I} - \mathbf{Q}^a)^{-1}\mathbf{h}^a
    = -(\mathbf{I} - \mathbf{Q}^a)^{-1}\frac{\partial \mathbf{Q}^a}{\partial \theta_j}
      \boldsymbol{\pi}^a.$$
  Because $\frac{\partial}{\partial \theta_j}(\mathbf{I} - \mathbf{Q}^a) = -\frac{\partial \mathbf{Q}^a}{\partial \theta_j}$,
  the two minus signs in $\frac{\partial A^{-1}}{\partial \theta_j} = -A^{-1}\frac{\partial A}{\partial \theta_j}A^{-1}$
  cancel, yielding a positive sign (which is stated accurately for the composed system in Section
  4.2, Equation (17), line 730).
- **Lean counterexamples**:
  - `Papers.arxiv_2204_12992.jacobian_sign_discrepancy_fin2` in
    `Papers/arxiv_2204_12992/DirectReaching.lean` (verified on a 2-link substochastic family on
    `Fin 2` with $a = 1$ at $\theta = 1/2$).
  - `Papers.arxiv_2204_12992.jacobian_sign_discrepancy_rl_fin3` in
    `Papers/arxiv_2204_12992/DirectReaching.lean` (verified on a 3-link RL branching network
    `threeLinkBranchNet` with negative utility `threeLinkBranchUtility 0`, exact RL Bellman value
    `threeLinkBranchValue t`, and genuine `HasDerivAt` differentiation at $t = 0$).
- **Amended Lean statements**: `Papers.arxiv_2204_12992.hasDerivAt_reachingProb`,
  `Papers.arxiv_2204_12992.hasDerivAt_reachingProbVec`, and
  `Papers.arxiv_2204_12992.reachingProbJacobian_eq_iff` in
  `Papers/arxiv_2204_12992/DirectReaching.lean`, together with
  `Papers.arxiv_2204_12992.hasDerivAt_dcSolutionMatrix_apply` and
  `Papers.arxiv_2204_12992.dcJacobian_eq_and_unique` for Equation (17) in
  `Papers/arxiv_2204_12992/DCAlgorithm.lean`.

---

### 3. Transpose Convention for $\mathbf{Q}^0$ and Return-Cycle Normalization in Theorem 1

- **Source location (`arXiv:2204.12992v1`)**: Section 4.2, definition of $\mathbf{Q}^0$ (lines
  608–614), Theorem 1 (DC linear system theorem, lines 624–630), and proof of Theorem 1 (lines 631–726) of
  `main_v2.tex`.
- **Note**:
  1. **Transpose orientation between line 611 and the proof of Theorem 1 (lines 632, 646)**:
     In the display preceding Theorem 1 (line 611), the $\widetilde{\mathcal{A}} \times \widetilde{\mathcal{A}}$
     block of $\mathbf{Q}^0$ is written with entries $\mathbf{Q}^0_{s,s'} = P(s' \mid s)$, while column
     $j$ of $\mathbf{H}$ (lines 618–621) places $1$ at the origin link $s = u_j$ (and at
     $s = |\widetilde{\mathcal{A}}| + 1$) and Theorem 1 reads row $v_j$ of
     $\boldsymbol{\Pi} = (\widetilde{\mathbf{I}} - \mathbf{Q}^0)^{-1}\mathbf{H}$
     ($\Pi_{v_j, j}$). In contrast, the proof of Theorem 1 (lines 632 and 646) defines the
     $\widetilde{\mathcal{A}} \times \widetilde{\mathcal{A}}$ block of $\mathbf{Q}^j$ and
     $\mathbf{Q}^0$ using the transposed transition entries $\mathbf{Q}^j_{s,s'} = P(s \mid s')$ for
     $s \in A(s')$ (so that $\widehat{\mathbf{Q}} = (\mathbf{Q}^0)^{\mathsf{T}}$ has row sums
     $\sum_{s' \in A(s)} P(s' \mid s)$). Under the un-transposed definition of line 611,
     $\Pi_{v_j, j} = ((\mathbf{I} - \mathbf{P})^{-1})_{v_j, u_j}$ evaluates transitions from $v_j$
     to $u_j$ rather than from $u_j$ to $v_j$; under the transposed definition used in the proof of
     Theorem 1 (line 646),
     $\Pi_{v_j, j} = ((\mathbf{I} - \mathbf{P}^{\mathsf{T}})^{-1})_{v_j, u_j} = ((\mathbf{I} - \mathbf{P})^{-1})_{u_j, v_j}$.
  2. **Expected visit count vs. first-hitting probability on networks with return cycles**:
     Whereas Section 4.1 zeros out row $a$ in $\mathbf{Q}^a$ so that $a$ becomes absorbing and
     $((\mathbf{I} - \mathbf{Q}^a)^{-1}\mathbf{h}^a)_u = \pi^a(u)$ is the exact hitting probability
     on arbitrary networks, the target-independent matrix $\mathbf{Q}^0$ in Section 4.2 retains the
     outgoing transitions from $v_j$. Consequently, $((\mathbf{I} - \mathbf{P})^{-1})_{u_j, v_j}$ is
     the fundamental-matrix expected number of visits to $v_j$ starting from $u_j$. By the renewal
     identity
     $$(\mathbf{I} - \mathbf{P})\boldsymbol{\pi}^{v_j}
       = \bigl(1 - (\mathbf{P}\boldsymbol{\pi}^{v_j})_{v_j}\bigr)\mathbf{h}^{v_j},$$
     this expected visit count coincides directly with the hitting probability $\pi^{v_j}(u_j)$
     whenever $(\mathbf{P}\boldsymbol{\pi}^{v_j})_{v_j} = 0$ (no positive-probability path from
     $v_j$ returns to $v_j$, as holds on any acyclic network or at $v_j = d$), and on general
     networks with cycles satisfies the exact diagonal normalization
     $$\pi^{v_j}(u_j) = \frac{\Pi_{v_j, j}}{((\widetilde{\mathbf{I}} - \mathbf{Q}^0)^{-1})_{v_j, v_j}}
       = \frac{((\mathbf{I} - \mathbf{P})^{-1})_{u_j, v_j}}{((\mathbf{I} - \mathbf{P})^{-1})_{v_j, v_j}}.$$
- **Lean counterexamples**:
  - `Papers.arxiv_2204_12992.dc_transpose_counterexample_fin3` in
    `Papers/arxiv_2204_12992/DCAlgorithm.lean` (3-link acyclic RL network $0 \to 1 \to 2 = d$ on
    `threeLinkDAG` with distinct unconnected pair $(0, 2)$, negative utilities, and RL Bellman
    solution, where $\pi^2(0) = 1$ and the transposed DC matrix of line 646 gives $\Pi_{2, 0} = 1$,
    while the un-transposed matrix of line 611 gives $0 \neq 1$).
  - `Papers.arxiv_2204_12992.dc_cyclic_counterexample_fin4` in
    `Papers/arxiv_2204_12992/DCAlgorithm.lean` (4-link cyclic RL network `fourLinkCycleNet`
    $0 \to 1 \leftrightarrow 2 \to 3 = d$ with negative utilities, RL Bellman solution, and
    transition probabilities $P_{0,1} = P_{1,2} = 1$, $P_{2,1} = P_{2,3} = 1/2$, evaluated at the
    distinct unconnected pair $(0, 2)$ where $\pi^2(0) = 1$, the unnormalized DC entry is
    $\Pi_{2, 0} = 2 \neq 1$, and the normalized ratio is
    $\Pi_{2, 0} / ((\widetilde{\mathbf{I}} - \mathbf{Q}^0)^{-1})_{2, 2} = 2/2 = 1 = \pi^2(0)$).
- **Amended Lean statements**:
  - `Papers.arxiv_2204_12992.isUnit_one_sub_dcMatrix` and
    `Papers.arxiv_2204_12992.isUnit_one_sub_dcMatrixPaper` (invertibility of
    $\widetilde{\mathbf{I}} - \mathbf{Q}^0$ under both conventions).
  - `Papers.arxiv_2204_12992.dcSinglePairMatrix_mulVec_add_eq` (the exact column-decomposition
    identity from the proof of Theorem 1).
  - `Papers.arxiv_2204_12992.reachingProb_eq_dcSolutionMatrix_of_noReturn` and
    `Papers.arxiv_2204_12992.reachingProb_eq_dcSolutionMatrix_of_row_zero` (direct recovery
    $\pi^{v_j}(u_j) = \Pi_{v_j, j}$ when $v_j$ has no return cycle).
  - `Papers.arxiv_2204_12992.reachingProb_eq_dcSolutionMatrix_div` (unconditional normalized
    recovery $\pi^{v_j}(u_j) = \Pi_{v_j, j} / ((\widetilde{\mathbf{I}} - \mathbf{Q}^0)^{-1})_{v_j, v_j}$
    on arbitrary networks with cycles).

## Source & Attribution

- **Title**: *Estimation of Recursive Route Choice Models with Incomplete Trip Observations*
- **Author(s)**: Tien Mai, The Viet Bui, Quoc Phong Nguyen, Tho V. Le
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2204.12992 (`arXiv:2204.12992v1`); arXiv econ.EM (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope of the Formalization

All mathematical definitions, recursive Bellman formulations, propositions, theorems, algebraic
decompositions, and analytic gradient/Jacobian formulas in Sections 2–5 of `arXiv:2204.12992v1` are
formalized under standard Lean axioms across six leaf modules and a root re-export file:

- **Shared Definitions (`Papers/arxiv_2204_12992/Defs.lean`)**:
  - Route choice networks $\mathcal{G} = (\mathcal{A}, \mathcal{V})$ extended with an absorbing
    destination dummy link $d \in \widetilde{\mathcal{A}} = \mathcal{A} \cup \{d\}$
    (`RouteNetwork`), digraph conversion (`RouteNetwork.toDigraph`), connected and unconnected link
    transition pairs (`RouteNetwork.IsConnectedPair`, `RouteNetwork.IsUnconnectedPair`), complete
    vs. incomplete path observations (`RouteNetwork.IsCompletePath`,
    `RouteNetwork.IsIncompletePath`), transition-pair decomposition (`pathTransitionPairs`,
    `connectedLinkPairs`, `unconnectedLinkPairs`), gap stitching (`stitchPathList`,
    `stitchIncompletePath`), and path enumeration (`firstHitPaths`, `completePathsToDest`).
  - Recursive Logit (RL) and Nested Recursive Logit (NRL) Bellman operators (`rlBellmanRHS`,
    `SatisfiesRLBellman`, `SatisfiesRLBellmanWithBoundary`, `SatisfiesRLBellmanEq2`,
    `nrlBellmanRHS`, `SatisfiesNRLBellman`, `SatisfiesNRLBellmanWithBoundary`,
    `SatisfiesNRLBellmanEq3`), exponentiated value vectors (`rlExpValue`, `nrlExpValue`), utility
    matrices (`rlUtilityMatrix`, `nrlUtilityMatrix`), link and path choice probabilities (`rlLinkProb`,
    `nrlLinkProb`, `pathChoiceProb`, `enumeratedReachingProb`), Borlänge model specifications
    (`borlangeLinkUtility`, `borlangeNRLScale`), NFXP objectives (`nfxpConnectedLogLikelihood`,
    `nfxpCompleteLogLikelihood`), and reaching-probability linear-system definitions
    (`HasNoRecurrentClass`, `targetIndicator`, `absorbedTransitionMatrix`,
    `SatisfiesReachingRecursion`, `reachingProbVec`, `reachingProb`).
- **Section 2 (`Papers/arxiv_2204_12992/RecursiveModels.lean`)**:
  - Equation (1) Extreme Value Type I (Gumbel) random-utility maximization derivations of the RL
    (Eq. 2) and NRL (Eq. 3) Bellman equations and link choice probabilities, including scaled
    standard Gumbel random utilities $\varepsilon = \mu_k \varepsilon'$ (`rumBellmanRHS_eq_rlBellmanRHS`,
    `choiceProb_eq_rlLinkProb_of_centeredGumbelMeasure`,
    `rumBellmanRHS_scaled_stdGumbel_eq_nrlBellmanRHS`, `choiceProb_scaled_stdGumbel_eq_nrlLinkProb`).
  - Exact equivalence of the RL Bellman equation with the linear system
    $\mathbf{Z} = \mathbf{M}\mathbf{Z} + \mathbf{b}$
    (`rlExpValue_eq_mulVec_add_iff_satisfiesRLBellman`), and of the NRL Bellman equation with the
    nonlinear system $Z_k = \sum_{a \in A(k)} M_{ka} Z_a^{\phi_{ka}} + b_k$
    (`nrlExpValue_eq_sum_rpow_add_iff_satisfiesNRLBellman`), alongside literal unit-boundary
    disproofs (`not_rlExpValue_eq_mulVec_add_of_satisfiesRLBellmanEq2`,
    `not_nrlExpValue_eq_sum_rpow_add_of_satisfiesNRLBellmanEq3`).
  - Softmax equivalence, row-substochasticity of transition matrices
    (`isRowSubstochastic_rlTransitionMatrix`, `isRowSubstochastic_nrlTransitionMatrix`),
    Independence from Irrelevant Alternatives (`rlLinkProb_div_rlLinkProb_eq`), telescoping RL
    path-probability formulas (`pathChoiceProb_rlLinkProb_eq_exp`,
    `pathChoiceProb_rlLinkProb_dest_eq_div`), Equation (4) first-hitting-path series
    (`enumeratedReachingProb_firstHitPaths_eq_pow_mulVec`,
    `hasSum_enumeratedReachingProb_firstHitPaths`), and closed-form DAG Bellman existence and
    uniqueness (`rlDAGValue`, `satisfiesRLBellman_rlDAGValue`,
    `eq_rlDAGValue_of_satisfiesRLBellman`).
- **Section 3, Eqs. 5–11 & Algorithm 1 (`Papers/arxiv_2204_12992/EMAlgorithm.lean`)**:
  - Partitioning observed paths into connected link pairs $\sigma_n^1$ (`connectedLinkPairs`) and
    unconnected link pairs $\sigma_n^2$ (`unconnectedLinkPairs`), equality of NFXP-I and NFXP-C on
    complete observations (`nfxpConnectedLogLikelihood_eq_nfxpCompleteLogLikelihood_of_complete`),
    and complete-path stitching correctness (`isCompletePath_stitchIncompletePath`,
    `pathTransitionPairs_stitchIncompletePath_perm`,
    `log_pathChoiceProb_rlLinkProb_stitchIncompletePath`).
  - Exact expected log-likelihood $R(\boldsymbol{\theta} \mid \bar{\boldsymbol{\theta}})$ and
    equality of its joint and marginal gap expectations over arbitrary (possibly infinite)
    `MeasureTheory` probability spaces (`expectedLogLikelihoodJoint_eq_expectedLogLikelihoodMarginal`,
    `expectedLogLikelihoodJoint_pi_eq_expectedLogLikelihoodMarginal`,
    `expectedLogLikelihoodJoint_discrete_eq_expectedLogLikelihoodMarginal`).
  - Monte Carlo sampled surrogate $\widehat{R}(\boldsymbol{\theta} \mid \boldsymbol{\theta}^t)$
    (`sampledExpectedLogLikelihood`, `sampledExpectedLogLikelihoodFromProbs`), normalized sample
    weights (`totalSampleProb`, `normalizedSampleWeight`), and Algorithm 1 M-step optimality and
    stopping criteria (`IsEMMaxStep`, `emHasConverged`).
  - Equations (9)–(11) product-simplex expansion of $\widehat{R}(\boldsymbol{\theta} \mid
    \boldsymbol{\theta}^t)$ over $\mathcal{S}^n = [S]^{K_n}$ into a convex combination of
    stitched complete-path log-likelihoods (`mul_log_eq_sum_tupleSampleWeight_filter`,
    `connectedLogProb_eq_mul_sum_tupleSampleWeight`,
    `sampledExpectedLogLikelihood_eq_sum_tupleSampleWeight_stitch`,
    `sampledExpectedLogLikelihood_eq_sum_tupleSampleWeight_completePath`).
- **Section 3, Proposition 1 & Eq. 12 (`Papers/arxiv_2204_12992/EMConcavity.lean`)**:
  - **Proposition 1**: Concavity of
    $\widehat{R}(\boldsymbol{\theta} \mid \boldsymbol{\theta}^t)$ in $\boldsymbol{\theta}$ under
    the RL model when deterministic link utilities are linear in $\boldsymbol{\theta}$, proved on
    arbitrary convex parameter sets `S` (covering cyclic networks on Bellman convergence domains)
    as well as in the finite path-enumeration log-sum-exp formulation and directly from
    `SatisfiesRLBellman` on finite DAGs (`concaveOn_log_pathChoiceProb_rlLinkProb`,
    `concaveOn_sampledExpectedLogLikelihood_rl`,
    `concaveOn_univ_sampledExpectedLogLikelihood_pathSet`,
    `concaveOn_univ_sampledExpectedLogLikelihood_rl_of_dag`,
    `concaveOn_univ_sampledExpectedLogLikelihoodFromProbs_rl_of_dag_eval`), paired with a
    concrete non-vacuity witness on a 4-link diamond network
    (`nonvacuity_concaveOn_univ_sampledExpectedLogLikelihood_rl_of_dag`).
- **Section 4.1 (`Papers/arxiv_2204_12992/DirectReaching.lean`)**:
  - Absorbing substochastic matrix theory without recurrent classes
    (`isUnit_one_sub_of_hasNoRecurrentClass`), network reachability bridges
    (`RouteNetwork.hasNoRecurrentClass_of_reaches_dest`, `isUnit_one_sub_rlTransitionMatrix`,
    `isUnit_one_sub_nrlTransitionMatrix`), and equivalence of `SatisfiesReachingRecursion` with the
    linear system $(\mathbf{I} - \mathbf{Q}^a)\boldsymbol{\pi}^a = \mathbf{h}^a$
    (`satisfiesReachingRecursion_iff_linear_system`).
  - **Proposition 2**: Invertibility of $\mathbf{I} - \mathbf{Q}^a$
    (`isUnit_one_sub_absorbedTransitionMatrix`,
    `isUnit_one_sub_absorbedTransitionMatrix_of_hasNoRecurrentClass`), existence and uniqueness of
    the reaching probability vector $\boldsymbol{\pi}^a = (\mathbf{I} - \mathbf{Q}^a)^{-1}\mathbf{h}^a$
    (`existsUnique_satisfiesReachingRecursion`), and probability bounds $0 \le \pi^a(k) \le 1$
    (`reachingProb_nonneg`, `reachingProb_le_one`).
  - Genuine `HasDerivAt` analytic differentiation for $(1 - \mathbf{Q})^{-1}$,
    $\boldsymbol{\pi}^a$, and the RL/NRL value functions (`hasDerivAt_reachingProb`,
    `hasDerivAt_reachingProbVec`, `reachingProbJacobian_eq_iff`,
    `hasDerivAt_rlBellman_linear_system`, `hasDerivAt_rlDAGValue_linear_system`,
    `hasDerivAt_nrlBellman_linear_system`), together with sign-discrepancy counterexamples for the
    Section 4.1 display (`jacobian_sign_discrepancy_fin2` and the full RL `Fin 3` witness
    `jacobian_sign_discrepancy_rl_fin3`).
- **Section 4.2 (`Papers/arxiv_2204_12992/DCAlgorithm.lean`)**:
  - Decomposition-Composition (DC) extended matrices on $\widetilde{\mathcal{A}} \cup \{r\}$
    (`dcMatrix`, `dcMatrixPaper`, `dcSourceMatrix`, `dcSinglePairMatrix`, `dcArtificialVec`) and the
    column-decomposition identity $\mathbf{Q}^j\boldsymbol{\pi}^j + \mathbf{q} = \mathbf{Q}^0\boldsymbol{\pi}^j + \mathbf{H}_{:,j}$
    (`dcSinglePairMatrix_mulVec_add_eq`).
  - **Theorem 1**: Invertibility of $\widetilde{\mathbf{I}} - \mathbf{Q}^0$
    (`isUnit_one_sub_dcMatrix`, `isUnit_one_sub_dcMatrixPaper`), direct hitting-probability recovery
    $P(v_j \mid u_j) = \Pi_{v_j, j}$ when $v_j$ has no positive-probability return cycle
    (`reachingProb_eq_dcSolutionMatrix_of_noReturn`), and the general renewal-normalized formula
    $P(v_j \mid u_j) = \Pi_{v_j, j} / ((\widetilde{\mathbf{I}} - \mathbf{Q}^0)^{-1})_{v_j, v_j}$
    valid on arbitrary networks with cycles (`reachingProb_eq_dcSolutionMatrix_div`), alongside the
    counterexamples `dc_transpose_counterexample_fin3` (`threeLinkDAG`) and
    `dc_cyclic_counterexample_fin4` (`fourLinkCycleNet`).
  - Equation (17) genuine `HasDerivAt` DC Jacobian calculus (`hasDerivAt_dcSolutionMatrix_apply`,
    `hasDerivAt_reachingProb_via_dc`, `hasDerivAt_dcSolutionMatrix_rl_of_bellman`,
    `dcJacobian_eq_and_unique`), Algorithm 2 linear-system count
    $(T+1)N^{\mathrm{dest}}$ independent of the number of unconnected pairs
    (`dcLinearSystemCount_independent_of_pairs`), LU factorization solver equivalence
    (`luSolve_eq_inv_mul`, `luSolve_of_isLowerTriangular_isUpperTriangular`), analytic parameter
    derivatives of RL and NRL link choice probabilities (`hasDerivAt_rlLinkProb`,
    `hasDerivAt_nrlLinkProb`), and the 4-link diamond route choice network benchmark
    (`diamondNetwork`, `reachingProb_diamond_zero_three_eq_dcSolutionMatrix`).
- **Section 5 (`Papers/arxiv_2204_12992/{Defs,RecursiveModels,EMConcavity}.lean`)**:
  - Borlänge 4-attribute linear RL instantaneous utility specification (`borlangeLinkUtility`,
    `borlangeLinkUtilityLinearMap`, `isLinearInParams_borlangeLinkUtility`), 3-attribute exponential
    NRL scale specification (`borlangeNRLScale`), and NFXP-I / NFXP-C baseline log-likelihood
    objectives (`nfxpConnectedLogLikelihood`, `nfxpCompleteLogLikelihood`,
    `nfxpConnectedLogLikelihood_eq_nfxpCompleteLogLikelihood_of_complete`). Empirical summary
    tables and runtime plots from the Borlänge GPS dataset in Section 5.2 and the Appendix are
    numerical experiment outputs rather than formal theorems.

See `## Formalization Notes` for formalization notes and compiling counterexamples
regarding minor statement discrepancies in `arXiv:2204.12992v1`.

---

## Section-to-Module Mapping

| Paper Section (`arXiv:2204.12992v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Shared Network, Path-Stitching, RL/NRL, EM, and DC Carriers | `Papers/arxiv_2204_12992/Defs.lean` | `RouteNetwork`, `RouteNetwork.IsConnectedPair`, `RouteNetwork.IsUnconnectedPair`, `RouteNetwork.IsCompletePath`, `RouteNetwork.IsIncompletePath`, `stitchIncompletePath`, `SatisfiesRLBellman`, `SatisfiesNRLBellman`, `rlLinkProb`, `nrlLinkProb`, `SatisfiesReachingRecursion`, `reachingProb` |
| Section 2: Recursive Route Choice Models and the Missing Data Issue | `Papers/arxiv_2204_12992/RecursiveModels.lean` | `rumBellmanRHS_eq_rlBellmanRHS`, `choiceProb_eq_rlLinkProb_of_centeredGumbelMeasure`, `rumBellmanRHS_scaled_stdGumbel_eq_nrlBellmanRHS`, `rlExpValue_eq_mulVec_add_iff_satisfiesRLBellman`, `nrlExpValue_eq_sum_rpow_add_iff_satisfiesNRLBellman`, `not_rlExpValue_eq_mulVec_add_of_satisfiesRLBellmanEq2`, `not_nrlExpValue_eq_sum_rpow_add_of_satisfiesNRLBellmanEq3`, `rlLinkProb_div_rlLinkProb_eq`, `pathChoiceProb_rlLinkProb_dest_eq_div`, `hasSum_enumeratedReachingProb_firstHitPaths`, `rlDAGValue`, `eq_rlDAGValue_of_satisfiesRLBellman` |
| Section 3: EM Formulation, Surrogate, and Product-Simplex Expansion (Eqs. 5–11, Alg. 1) | `Papers/arxiv_2204_12992/EMAlgorithm.lean` | `connectedLinkPairs`, `unconnectedLinkPairs`, `isCompletePath_stitchIncompletePath`, `log_pathChoiceProb_rlLinkProb_stitchIncompletePath`, `expectedLogLikelihoodJoint_eq_expectedLogLikelihoodMarginal`, `expectedLogLikelihoodJoint_discrete_eq_expectedLogLikelihoodMarginal`, `sampledExpectedLogLikelihood`, `IsEMMaxStep`, `sampledExpectedLogLikelihood_eq_sum_tupleSampleWeight_stitch` |
| Section 3: Concavity Under RL (Proposition 1, Eq. 12) | `Papers/arxiv_2204_12992/EMConcavity.lean` | `IsLinearInParams`, `IsLinearInParamsOn`, `concaveOn_log_pathChoiceProb_rlLinkProb`, `concaveOn_sampledExpectedLogLikelihood_rl`, `concaveOn_univ_sampledExpectedLogLikelihood_pathSet`, `concaveOn_univ_sampledExpectedLogLikelihood_rl_of_dag`, `nonvacuity_concaveOn_univ_sampledExpectedLogLikelihood_rl_of_dag` |
| Section 4.1: Direct Reaching Probabilities and Jacobians (Proposition 2) | `Papers/arxiv_2204_12992/DirectReaching.lean` | `RouteNetwork.hasNoRecurrentClass_of_reaches_dest`, `isUnit_one_sub_absorbedTransitionMatrix`, `existsUnique_satisfiesReachingRecursion`, `hasDerivAt_reachingProb`, `hasDerivAt_reachingProbVec`, `reachingProbJacobian_eq_iff`, `hasDerivAt_rlBellman_linear_system`, `hasDerivAt_nrlBellman_linear_system`, `jacobian_sign_discrepancy_fin2`, `jacobian_sign_discrepancy_rl_fin3` |
| Section 4.2: The Decomposition-Composition Algorithm (Theorem 1, Algorithm 2) | `Papers/arxiv_2204_12992/DCAlgorithm.lean` | `dcSinglePairMatrix_mulVec_add_eq`, `isUnit_one_sub_dcMatrix`, `reachingProb_eq_dcSolutionMatrix_of_noReturn`, `reachingProb_eq_dcSolutionMatrix_div`, `dc_transpose_counterexample_fin3`, `dc_cyclic_counterexample_fin4`, `hasDerivAt_dcSolutionMatrix_apply`, `hasDerivAt_reachingProb_via_dc`, `dcJacobian_eq_and_unique`, `luSolve_of_isLowerTriangular_isUpperTriangular`, `hasDerivAt_rlLinkProb`, `hasDerivAt_nrlLinkProb`, `diamondNetwork` |
| Section 5.1: Data and Experimental Settings (Borlänge specifications & NFXP baselines) | `Papers/arxiv_2204_12992/Defs.lean`, `RecursiveModels.lean`, `EMAlgorithm.lean`, `EMConcavity.lean` | `borlangeLinkUtility`, `borlangeLinkUtilityLinearMap`, `isLinearInParams_borlangeLinkUtility`, `borlangeNRLScale`, `nfxpConnectedLogLikelihood`, `nfxpCompleteLogLikelihood`, `nfxpConnectedLogLikelihood_eq_nfxpCompleteLogLikelihood_of_complete` |
| Paper Umbrella | `Papers/arxiv_2204_12992.lean` | Re-exports all paper modules under `namespace Papers.arxiv_2204_12992` |
