# Finitely Repeated Adversarial Quantum Hypothesis Testing (`arXiv:2212.02314v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Finitely Repeated Adversarial Quantum Hypothesis Testing* by Yinan Hu and
Quanyan Zhu (`arXiv:2212.02314v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems.

## Formalization Notes

The notes below record four mathematical statement discrepancies encountered while formalizing
`MAIN_IFAC_draft.tex` (`arXiv:2212.02314v1`), together with their
compiling density-matrix counterexamples in `Papers/arxiv_2212_02314/Errata.lean` (and
`Papers/arxiv_2212_02314/RadarSanov.lean`) and the corresponding amended theorems proved under
standard Lean axioms.

---

### 1. Reciprocal Bayesian Threshold Ratio in Eq. (6) (`MAIN_IFAC_draft.tex`, lines 226–231)

- **Source statement (`arXiv:2212.02314v1`)**: Minimizing the detector's counterfactual Bayesian
  risk (Eq. (5))
  $$c_{1,n}\,\mathrm{Tr}\!\big((\mathbf{1} - \Pi_1^n)\rho_1^{\otimes n}\big) + c_{0,n}\,\mathrm{Tr}\!\big(\Pi_1^n \rho_0^{\otimes n}\big)$$
  over POVM effects $0 \le \Pi_1^n \le \mathbf{1}$ is paired in Eq. (6) with the threshold
  $\tau(n) = c_{1,n} / c_{0,n}$ in $\rho_1^{\otimes n} - \tau(n)\rho_0^{\otimes n}$.
- **Note**: Rewriting the objective up to the $\Pi_1^n$-independent term $c_{1,n}$ gives
  $$c_{1,n} - c_{1,n}\,\mathrm{Tr}\!\left(\Pi_1^n\left(\rho_1^{\otimes n} - \frac{c_{0,n}}{c_{1,n}}\rho_0^{\otimes n}\right)\right),$$
  so minimizing risk requires projecting onto the positive eigenspace of
  $\rho_1^{\otimes n} - (c_{0,n} / c_{1,n})\rho_0^{\otimes n}$ rather than
  $\rho_1^{\otimes n} - (c_{1,n} / c_{0,n})\rho_0^{\otimes n}$.
- **Compiling counterexample**: `exists_bayesianRisk_lt_inverted_threshold_helstromProj`
  (`Papers/arxiv_2212_02314/Errata.lean`) exhibits positive definite single-qubit density matrices
  $\rho_1 = \mathrm{diag}(3/5, 2/5)$ and $\rho_0 = \mathrm{diag}(1/2, 1/2)$ with positive costs
  $c_0 = 1, c_1 = 2$ for which $\Pi_1^*(c_0/c_1) = \mathbf{1}$ achieves Bayesian risk $1$, whereas
  $\Pi_1^*(c_1/c_0) = 0$ incurs strictly larger Bayesian risk $2$.
- **Formalized statement**: `bayesianRisk_helstromProj_le` and
  `StackelbergGame.detectorStrategy_optimal` (`Papers/arxiv_2212_02314/HelstromGame.lean`) prove
  global optimality of `helstromProj (c₀ / c₁) σ₁ σ₀` for all $c_1 > 0$.

---

### 2. Separability vs. Tensor-Product Factorization in Lemma 1 and Eqs. (15)–(16) (`MAIN_IFAC_draft.tex`, lines 391–412)

- **Source statement (`arXiv:2212.02314v1`)**: Lemma 1 (Eq. (15)) states that if
  $\rho_1^{\otimes n} - \beta_n^{-1}\Pi_1^{n*}$ has only separable quantum states as its
  eigenvectors (expanded in an orthonormal product eigenbasis in Eq. (16) of its proof), then the
  optimal Gibbs state
  $$\rho_1^{(n)*} = \frac{\exp(\ln \rho_1^{\otimes n} - \beta_n^{-1}\Pi_1^{n*})}{\mathrm{Tr}(\exp(\ln \rho_1^{\otimes n} - \beta_n^{-1}\Pi_1^{n*}))}$$
  factors as a single tensor product $\alpha_{(1)} \otimes \cdots \otimes \alpha_{(n)}$ of
  single-site density matrices.
- **Note**:
  1. Even when $\rho_1$ and $\rho_0$ commute so that both
     $\rho_1^{\otimes n} - \beta_n^{-1}\Pi_1^{n*}$ and
     $\ln \rho_1^{\otimes n} - \beta_n^{-1}\Pi_1^{n*}$ admit a common orthonormal product
     eigenbasis, the collective Helstrom projector $\Pi_1^{n*}$ couples the $n$ sites
     non-additively. Exponentiating a non-additive diagonal Hamiltonian produces a classical convex
     mixture of product states, which does not factor as a single tensor product
     $\alpha_{(1)} \otimes \cdots \otimes \alpha_{(n)}$ unless $\ln \rho_1^{\otimes n} -
     \beta_n^{-1}\Pi_1^{n*}$ is a Kronecker sum up to an identity shift.
  2. Moreover, for $d = 2, n = 2$, the swap-invariant operator
     $\rho_1^{\otimes 2} - \beta_2^{-1}\Pi_1^{2*}$ always admits the entangled antisymmetric
     singlet $|01\rangle - |10\rangle$ as an eigenvector for every pair of Hermitian single-qubit
     operators $\rho_1, \rho_0$, so the literal hypothesis that *every* eigenvector is a product
     state is never satisfied on two qubits.
- **Compiling counterexamples**:
  - `exists_product_eigenbasis_not_piKronecker_optimalAttackerAlt`
    (`Papers/arxiv_2212_02314/Errata.lean`) proves on commuting positive definite qubit density
    matrices $\rho_1 = \mathrm{diag}(3/4, 1/4)$, $\rho_0 = \mathrm{diag}(1/4, 3/4)$ at $n = 2,
    \tau = 1, \beta = 1$ that both operators are diagonal in the computational product basis, yet
    `optimalAttackerAlt` satisfies $\sigma^*_{00,00}\sigma^*_{11,11} \ne
    \sigma^*_{01,01}\sigma^*_{10,10}$ and therefore equals no tensor product `Matrix.piKronecker α`.
  - `singlet_eigenvector_of_two_qubit_helstrom_combination` and
    `exists_entangled_eigenvector_swap_invariant_helstrom` (`Papers/arxiv_2212_02314/Errata.lean`)
    prove that `twoQubitSinglet` ($|01\rangle - |10\rangle$) is entangled and is an eigenvector of
    $\rho_1^{\otimes 2} - \beta^{-1}\Pi_1^{2*}$ for all Hermitian single-qubit matrices $\rho_1,
    \rho_0$ and scalars $\tau, \beta$.
- **Amended theorems**: `optimalAttackerAlt_eq_piKronecker_iff`
  (`Papers/arxiv_2212_02314/Separability.lean`) proves the exact necessary and sufficient additive
  Kronecker-sum characterization of single-tensor factorization, while
  `isConvexProductSeparable_gibbsDensity_diagonal` proves Werner convex-mixture product
  separability (`IsConvexProductSeparable`) for all product-diagonal Gibbs Hamiltonians.

---

### 3. Weight Coupling in Definition 2 (Eq. (18)) and Single- vs. Multi-Copy Normalization in Lemma 2 (Eq. (22)) (`MAIN_IFAC_draft.tex`, lines 423–432 and 465–476)

- **Source statements (`arXiv:2212.02314v1`)**:
  1. Definition 2 (Eq. (18)) defines $W_1(\sigma_1, \sigma_0)$ as the minimum of $\sum_{i=1}^n c_i$ over
     $c_i \ge 0$ and density matrices $\sigma_1^{(i)}, \sigma_0^{(i)} \in \mathcal{S}^{\otimes n}$
     with $\mathrm{Tr}_i \sigma_1^{(i)} = \mathrm{Tr}_i \sigma_0^{(i)}$ and
     $\sigma_1 - \sigma_0 = \sum_{i=1}^n (\sigma_1^{(i)} - \sigma_0^{(i)})$, omitting the weight
     factors $c_i$ in the decomposition equality.
  2. In the proof of Lemma 2 (Eq. (22), line 473), single-copy $W_1$ is
     written as $\|\alpha_1 - \rho_1\|_1$ without the factor $1/2$ from De Palma et al. (2021).
- **Note**:
  1. Without $c_i$ multiplying $\sigma_1^{(i)} - \sigma_0^{(i)}$ (or bounding
     $\|D_i\|_1 \le 2 c_i$), the variables $c_i \ge 0$ are decoupled from the decomposition, so
     setting $c_i = 0$ makes the infimum $0$ whenever a decomposition exists (in particular for
     every pair of single-site density matrices).
  2. Under the canonical quantum $W_1$ normalization of De Palma et al. (2021), single-site $W_1$
     equals $\frac{1}{2}\|\sigma_1 - \sigma_0\|_1$, so for $n = 1$ local robustness
     $\|E_1 - \mathrm{id}\|_\diamond \le \varepsilon$ implies the sharper bound
     $W_1(E_1(\rho_1), \rho_1) \le \varepsilon / 2 \le \varepsilon$, whereas on $n \ge 3$ copies
     $W_1(E_1(\rho_1)^{\otimes n}, \rho_1^{\otimes n})$ scales as $n(\varepsilon / 2)$ and can
     strictly exceed $\varepsilon$.
- **Compiling counterexamples**:
  - `literal_uncoupled_wasserstein_eq_zero`, `literalUncoupledWasserstein_fin_one_eq_zero`, and
    `exists_literalUncoupledWasserstein_zero_lt_quantumWassersteinOne`
    (`Papers/arxiv_2212_02314/Errata.lean`) show that the uncoupled infimum collapses to $0$ on
    distinct density matrices where `quantumWassersteinOne` is strictly positive.
  - `quantumWassersteinOne_fin_one_strictly_lt_schattenNorm_one` and
    `exists_isLocallyRobust_kraus_quantumWassersteinOne_tensorState_gt`
    (`Papers/arxiv_2212_02314/Errata.lean`) prove strict inequality $\frac{1}{2}\|\sigma_1 -
    \sigma_0\|_1 < \|\sigma_1 - \sigma_0\|_1$ for $\sigma_1 \ne \sigma_0$ at $n = 1$ and exhibit a
    locally robust qubit Kraus channel whose $3$-copy product output satisfies
    $W_1(E(\rho_1)^{\otimes 3}, \rho_1^{\otimes 3}) > \varepsilon$.
- **Amended definitions and theorems**: `quantumWassersteinOne` and
  `quantumWassersteinOne_eq_sInf_densityPairs` (`Papers/arxiv_2212_02314/QuantumWasserstein.lean`)
  establish the coupled De Palma et al. metric, and `quantumWassersteinOne_fin_one_eq`,
  `quantumWassersteinOne_le_half_of_isLocallyRobust`, `quantumWassersteinOne_le_of_isLocallyRobust`,
  and `quantumWassersteinOne_piKronecker_le_of_isLocallyRobust`
  (`Papers/arxiv_2212_02314/LocalRobustness.lean`) prove the single-copy and $n$-copy bounds.

---

### 4. Acceptance-Boundary Region $\mathcal{R}$ and Commutativity in Theorem 1 (Eqs. (20)–(21)) (`MAIN_IFAC_draft.tex`, lines 448–461 and 478–493)

- **Source statement (`arXiv:2212.02314v1`)**: Theorem 1 defines (Eq. (20))
  $$\mathcal{R} = \{\hat{\rho}^{(n)} \in \mathcal{S}^{\otimes n} : \hat{\rho}_1^{(n)} - \tau(n)\rho_0^{\otimes n} = \Pi_1^{n*}\}$$
  and bounds (Eq. (21)) the asymptotic worst-case log-miss rate under locally robust operations by
  $$-\inf_{W_1(\rho_1', \rho_1) \le \varepsilon,\; \rho_1^{(n)} \in \mathcal{R}} S(\rho_1^{(n)} \Vert \rho_1')$$
  for general (not necessarily commuting) hypothesis states $\rho_0, \rho_1$.
- **Note**:
  1. *Emptiness and dimension mismatch of $\mathcal{R}$*: Taking traces in
     $\hat{\rho}^{(n)} - \tau(n)\rho_0^{\otimes n} = \Pi_1^{n*}$ gives
     $1 - \tau(n) = \mathrm{Tr}(\Pi_1^{n*})$. Because $\Pi_1^{n*}$ is an orthogonal projection, its
     trace is a nonnegative integer, whereas for every $\tau(n) > 0$ with $\tau(n) \ne 1$ (including
     the Section 4 radar schedule $\tau(n) = (0.7 n + 1.5)/(n + 1)$ for every $n \in \mathbb{N}$),
     $1 - \tau(n)$ cannot equal a nonnegative integer, making $\mathcal{R} = \emptyset$. In
     addition, $S(\rho_1^{(n)} \Vert \rho_1')$ pairs an $n$-copy operator $\rho_1^{(n)} \in
     \mathcal{S}^{\otimes n}$ with a single-copy operator $\rho_1' \in \mathcal{S}$.
  2. *Commutativity requirement for the single-letter relative-entropy rate*: Even after replacing
     $\mathcal{R}$ by the nonempty single-letter Sanov miss region
     `sanovMissRegion ρ₁ ρ₀` $= \{\nu \in \mathcal{S}: S(\nu \Vert \rho_0) \le S(\nu \Vert
     \rho_1)\}$ and setting $\varepsilon = 0, \tau = 1$, for noncommuting states $(\rho_1, \rho_0)$
     the symmetric Helstrom error exponent is governed by the quantum Chernoff exponent
     $-\min_{0 \le s \le 1} \ln \mathrm{Tr}(\rho_1^{1-s}\rho_0^s)$ rather than
     $\inf_{\nu \in \text{sanovMissRegion}} S(\nu \Vert \rho_1)$, and the actual log-miss rate can
     strictly exceed $-\inf_{\nu} S(\nu \Vert \rho_1)$.
- **Compiling counterexamples**:
  - `literalTheoremOneRegion_empty_of_ne_one` (`Papers/arxiv_2212_02314/Errata.lean`) and
    `paperRadar_literalTheoremOneRegion_eq_empty` (`Papers/arxiv_2212_02314/RadarSanov.lean`) prove
    $\mathcal{R} = \emptyset$ for all $\tau > 0$ with $\tau \ne 1$, and hence for every $n \in
    \mathbb{N}$ under the Section 4 radar schedule.
  - `exists_noncommuting_untainted_missRate_gt_sanov_bound` (`Papers/arxiv_2212_02314/Errata.lean`)
    proves for $\rho_1 = \mathrm{diag}(16/25, 9/25)$ and $\rho_0 = |+\rangle\langle +|$ at
    $\varepsilon = 0, \tau = 1$ that `sanovMissRegion ρ₁ ρ₀ = {ρ₀}` with
    $S(\rho_0 \Vert \rho_1) = \ln(25/12)$, while $1 - P_D^n(\Pi_1^{n*}) \ge \frac{1}{2}(1/2)^n$,
    strictly exceeding $e^{-n S(\rho_0 \Vert \rho_1)} = (12/25)^n$ for all $n \ge 17$ with a
    uniform positive asymptotic log-rate gap $\frac{1}{2}\ln(25/24) > 0$.
- **Amended theorems**: `ErrorBounds.lean` proves both:
  1. General noncommuting states: Audenaert's quantum Chernoff inequality
     `re_trace_helstrom_error_le_rpow_mul_rpow` and the multi-copy bounds
     `falseAlarmRate_helstromProj_le_rpow`, `untainted_missRate_helstromProj_le_rpow`, and
     `missRate_piKronecker_le_of_smul_le`.
  2. Commuting states (`Commute ρ₁ ρ₀`): the uniform distributionally robust Sanov bounds
     `eventually_missRate_le_exp_adversarialSanov` and `eventually_inv_mul_log_missRate_le` over
     `sanovMissRegion ρ₁ ρ₀` and `adversarialSanovExponent ε ρ₁ ρ₀`, instantiated on the commuting
     Fock-basis radar states `(paperRadarAlt, paperRadarNull)` in `RadarSanov.lean` (while the
     noncommuting coherent-state radar benchmark `(coherentPaperRadarAlt, coherentPaperRadarNull)`
     instantiates Audenaert's quantum Chernoff bounds).

## Source & Attribution

- **Title**: *Finitely Repeated Adversarial Quantum Hypothesis Testing*
- **Author(s)**: Yinan Hu, Quanyan Zhu
- **Copyright**: Copyright © 2022 Yinan Hu, Quanyan Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02314 (`arXiv:2212.02314v1`); arXiv quant-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled mathematical definition, proposition, lemma, theorem, and case-study construction in
`MAIN_IFAC_draft.tex` (`arXiv:2212.02314v1`, lines 136–557) is
formalized inside `namespace Papers.arxiv_2212_02314` on canonical finite-dimensional matrix,
entropy, partial-trace, Schatten-norm, and quantum-channel carriers under standard Lean axioms.

Where a literal formula or statement in `arXiv:2212.02314v1` admits a concrete counterexample on
finite-dimensional density matrices (documented with compiling counterexamples in `## Formalization Notes` and
`Papers/arxiv_2212_02314/Errata.lean`), this formalization proves both the counterexample to the
literal statement and the repaired mathematical theorem:

1. **Counterfactual Bayesian Helstrom detection (Section 2)**: optimal Helstrom threshold
   projection `helstromProj (c₀ / c₁) σ₁ σ₀` minimizing `bayesianRisk c₀ c₁ P σ₁ σ₀` for `c₁ > 0`
   (repairing the reciprocal cost ratio `c₁ / c₀` in Eq. (6)), together with positivity and
   `(1 / n) log τ(n) → 0` asymptotics for rational threshold schedules `thresholdSchedule`.
2. **Stackelberg game and Gibbs attacker equilibrium (Section 2.1 & Appendix A)**: `StackelbergGame`
   between the passive detector and KL-regularized attacker, proving global optimality, strict
   uniqueness, and trace-preserving Kraus channel realizability of
   `(optimalAttackerAlt, optimalAttackerNull)` via the quantum Gibbs variational principle
   (`attackerUtility_optimal_le`, `attackerUtility_eq_optimal_iff`,
   `StackelbergGame.exists_optimal_krausStrategies`), without requiring the null reference state
   `ρ₀` to be invertible (accommodating singular photonic states such as the Section 4 radar null
   state).
3. **Separability of optimal Gibbs strategies (Section 3, Lemma 1)**: exact necessary and
   sufficient additive Kronecker-sum condition (`optimalAttackerAlt_eq_piKronecker_iff`) for
   tensor-product factorization `⨂ i, α_i`, alongside frame-invariant Werner convex-mixture product
   separability (`IsConvexProductSeparable`, `isConvexProductSeparable_gibbsDensity_diagonal`,
   `isConvexProductSeparable_gibbsDensity_unitary_diagonal`) when the Gibbs Hamiltonian is diagonal
   in any orthonormal product eigenbasis.
4. **Quantum Wasserstein distance of order 1 and local robustness (Section 3, Definition 2,
   Assumption 1 & Lemma 2)**: `quantumWassersteinOne` with coupled nonnegative weights `c_i`
   (restoring the formulation of De Palma, Marvian, Trevisan, and Lloyd 2021, proved equivalent to
   the neighboring density-pair infimum in `quantumWassersteinOne_eq_sInf_densityPairs`), full
   metric axioms, diamond-norm local robustness `IsLocallyRobust`, single-copy bound
   `W₁(E(ρ), ρ) ≤ ε / 2 ≤ ε`, and $n$-copy hybrid-telescoping bound `W₁(⨂_i E_i(ρ), ρ^{⊗ n}) ≤
   n (ε / 2)`.
5. **Multi-copy error exponents and adversarial Sanov–DRO bounds (Section 3, Theorem 1)**:
   - General noncommuting states: Audenaert's quantum Chernoff trace inequality
     (`re_trace_helstrom_error_le_rpow_mul_rpow`) and multi-copy false-alarm and Loewner-dominated
     adversarial miss-rate bounds (`falseAlarmRate_helstromProj_le_rpow`,
     `missRate_piKronecker_le_of_smul_le`).
   - Commuting states (`Commute ρ₁ ρ₀`): single-letter `sanovMissRegion` and Wasserstein
     distributionally robust exponent `adversarialSanovExponent`, proving uniform exponential and
     guarded logarithmic upper bounds (`eventually_missRate_piKronecker_le_exp_of_wasserstein_le`,
     `eventually_missRate_le_exp_adversarialSanov`, `eventually_inv_mul_log_missRate_le`) over the
     full single-site Wasserstein ball and arbitrary sequences of locally robust site operations
     `E_1, …, E_n` under `(1 / n) log τ(n) → 0`.
6. **Quantum radar spoofing case study (Section 4)**: normalized truncated coherent states
   (`truncatedCoherentState`, `norm_truncatedCoherentState`, `truncatedCoherentDensity`, Eq. (25))
   and both interpretations of Eq. (26) on photonic Hilbert space:
   - Fock-basis diagonal model (`QuantumRadar.lean`): `radarNullState`, `radarAltState`,
     `paperRadarNull`, `paperRadarAlt`, closed-form $n$-pulse Helstrom projector and error rates
     on `(N_B = 0.4, k = 1, l = 2, x = 0.8, τ(n) = (0.7 n + 1.5)/(n + 1))` (`P_F^n = 0`,
     untainted miss rate `(1/5)^n`, exact Gibbs miss rate, single-pulse photon-number shifts, and
     `λ ≥ 1` exponential decay vs. `0 < λ < 1` collapse), `paperRadarStackelbergGame`, explicit
     locally robust amplitude-damping Kraus spoofing channel `radarSpoofingKraus`, and exact
     Sanov exponent `adversarialSanovExponent 0 paperRadarAlt paperRadarNull = Real.log 5` in
     `RadarSanov.lean`.
   - Noncommuting coherent-state model (`CoherentQuantumRadar.lean`): `coherentRadarNullState` and
     `coherentRadarAltState` built from `truncatedCoherentDensity`, proving noncommutativity
     (`not_commute_coherentRadarAltState_coherentRadarNullState`), full support at `K = 2`
     (`posDef_coherentRadarAltState_fin_three`), and singularity of the null state
     (`not_posDef_coherentRadarNullState`). On the five-level benchmark parameters (`K = 4`,
     `ζ₀ = 1`, `ζ₁ = 2`, `N_B = 0.4`, `x = 0.8`) matching Figures 2–3, it proves strictly positive
     single-pulse false-alarm rate (`coherentPaperRadar_falseAlarmRate_one_pos`) and
     `P_F^1 < P_D^1`, instantiates `coherentPaperRadarStackelbergGame` (`K = 4`) and
     `coherentPaperRadarFin3StackelbergGame` (`K = 2`, with `attackerStrategies_optimal`), and
     constructs the locally robust replacement spoofing Kraus channel `coherentRadarSpoofingKraus`
     (`diamondNorm ≤ 2 * γ`, null-state invariance, single-pulse strict degradation, and `n`-copy
     Wasserstein bound), while `RadarSanov.lean` proves exponential decay `P_F^n → 0`,
     `1 - P_D^n → 0`, and adversarial spoofing miss-rate bounds via the Audenaert quantum Chernoff
     overlap `coherentPaperRadarBhattacharyya ∈ (0, 1)`.

## Section-to-Module Mapping

| Source section (`MAIN_IFAC_draft.tex`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Section 1.1 & Section 2 (`lines 186–249`) | `Papers/arxiv_2212_02314/Basic.lean` | `IsEffect`, `pureDecisionRule`, `tensorState`, `detectionRate`, `falseAlarmRate`, `isTracePreservingKraus`, `krausAction`, `replacementKraus`, `toQuantumChannel`, `channelTensorId`, `diamondNorm` |
| Section 2, Section 2.1 & Appendix A (`lines 217–343, 548–556`) | `Papers/arxiv_2212_02314/HelstromGame.lean` | `bayesianRisk`, `helstromProj`, `passiveDecisionRule`, `bayesianRisk_helstromProj_le`, `thresholdSchedule`, `tendsto_inv_mul_log_thresholdSchedule`, `regParam`, `attackerUtility`, `StackelbergGame`, `optimalAttackerNull`, `optimalAttackerAlt`, `attackerUtility_optimal_le`, `attackerUtility_eq_optimal_iff`, `StackelbergGame.exists_optimal_krausStrategies` |
| Section 3, Lemma 1 (`lines 391–412`) | `Papers/arxiv_2212_02314/Separability.lean` | `optimalAttackerAlt_eq_piKronecker_of_multiKroneckerSum`, `gibbsDensity_eq_piKronecker_iff`, `optimalAttackerAlt_eq_piKronecker_iff`, `IsConvexProductSeparable`, `isConvexProductSeparable_gibbsDensity_diagonal`, `isConvexProductSeparable_gibbsDensity_unitary_diagonal` |
| Section 3, Definition 2 (`lines 420–432`) | `Papers/arxiv_2212_02314/QuantumWasserstein.lean` | `partialTraceCompl`, `IsWassersteinDecomp`, `exists_isWassersteinDecomp`, `quantumWassersteinOne`, `quantumWassersteinOne_eq_zero_iff`, `quantumWassersteinOne_triangle`, `quantumWassersteinOne_eq_sInf_densityPairs` |
| Section 3, Assumption 1 & Lemma 2 (`lines 435–476`) | `Papers/arxiv_2212_02314/LocalRobustness.lean` | `quantumWassersteinOne_fin_one_eq`, `quantumWassersteinOne_piKronecker_le`, `IsLocallyRobust`, `isLocallyRobust_id`, `quantumWassersteinOne_le_half_of_isLocallyRobust`, `quantumWassersteinOne_le_of_isLocallyRobust`, `quantumWassersteinOne_piKronecker_le_of_isLocallyRobust` |
| Section 3, Theorem 1 (`lines 448–493`) | `Papers/arxiv_2212_02314/ErrorBounds.lean` | `re_trace_helstrom_error_le_rpow_mul_rpow`, `falseAlarmRate_helstromProj_le_rpow`, `missRate_piKronecker_le_of_smul_le`, `sanovMissRegion`, `adversarialSanovExponent`, `eventually_missRate_piKronecker_le_exp_of_wasserstein_le`, `eventually_missRate_le_exp_adversarialSanov`, `eventually_inv_mul_log_missRate_le` |
| Section 4 (`lines 503–537`, Fock model) | `Papers/arxiv_2212_02314/QuantumRadar.lean` | `truncatedCoherentNormFactor`, `truncatedCoherentState`, `norm_truncatedCoherentState`, `truncatedCoherentDensity`, `radarNullState`, `radarAltState`, `paperRadarNull`, `paperRadarAlt`, `radarThreshold`, `paperRadar_helstromProj_eq`, `paperRadar_falseAlarmRate_eq_zero`, `paperRadar_untainted_missRate_eq`, `paperRadar_gibbs_missRate_eq`, `paperRadar_singlePulse_photon_shift`, `paperRadarStackelbergGame`, `radarSpoofingKraus`, `exists_locallyRobust_spoofing_strict_degradation` |
| Section 4 (`lines 503–537`, coherent-state model) | `Papers/arxiv_2212_02314/CoherentQuantumRadar.lean` | `coherentRadarNullState`, `coherentRadarAltState`, `not_commute_coherentRadarAltState_coherentRadarNullState`, `posDef_coherentRadarAltState_fin_three`, `not_posDef_coherentRadarNullState`, `coherentPaperRadarNull`, `coherentPaperRadarAlt`, `coherentPaperRadar_falseAlarmRate_one_pos`, `coherentPaperRadar_detectionRate_one_gt_falseAlarmRate_one`, `coherentPaperRadarStackelbergGame`, `coherentPaperRadarFin3StackelbergGame`, `coherentRadarSpoofingKraus`, `exists_locallyRobust_coherent_spoofing_strict_degradation` |
| Discrepancy witnesses | `Papers/arxiv_2212_02314/Errata.lean` | `exists_bayesianRisk_lt_inverted_threshold_helstromProj`, `exists_product_eigenbasis_not_piKronecker_optimalAttackerAlt`, `singlet_eigenvector_of_two_qubit_helstrom_combination`, `literal_uncoupled_wasserstein_eq_zero`, `exists_isLocallyRobust_kraus_quantumWassersteinOne_tensorState_gt`, `literalTheoremOneRegion_empty_of_ne_one`, `exists_noncommuting_untainted_missRate_gt_sanov_bound` |
| Section 3 + Section 4 synthesis | `Papers/arxiv_2212_02314/RadarSanov.lean` | `paperRadar_literalTheoremOneRegion_eq_empty`, `paperRadar_adversarialSanovExponent_zero_eq`, `paperRadar_eventually_missRate_le_exp_adversarialSanov`, `paperRadar_spoofing_eventually_inv_mul_log_missRate_le`, `coherentPaperRadar_literalTheoremOneRegion_eq_empty`, `coherentPaperRadarBhattacharyya`, `coherentPaperRadar_falseAlarmRate_le_rpow`, `tendsto_coherentPaperRadar_falseAlarmRate_zero`, `coherentPaperRadar_untainted_missRate_le_rpow`, `tendsto_coherentPaperRadar_untainted_missRate_zero`, `coherentPaperRadar_spoofing_missRate_le_rpow`, `coherentPaperRadar_spoofing_eventually_inv_mul_log_missRate_le` |
