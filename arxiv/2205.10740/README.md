# Formalization of Balci & Bakolas (`arXiv:2205.10740v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Isin M. Balci and Efstathios Bakolas, *"Exact SDP Formulation for
Discrete-Time Covariance Steering with Wasserstein Terminal Cost"*, `arXiv:2205.10740v1` (2022).

## Formalization Notes

The notes below record statement discrepancies, sign/transpose typos, and omitted side conditions
identified in Isin M. Balci and Efstathios Bakolas, *"Exact SDP Formulation for Discrete-Time
Covariance Steering with Wasserstein Terminal Cost"*, `arXiv:2205.10740v1`
(`main.tex`). Every item below is accompanied by a compiling
counterexample and corrected proof inside `Papers/arxiv_2205_10740/`.

### 1. Eq. (7b) (`main.tex` line 195): Inverse Q-Parametrization Sign Typo

- **Source statement**: After defining $\bm{\Theta} = \bm{\mathcal{K}}(\mathbf{I} - \mathbf{G_u}\bm{\mathcal{K}})^{-1}$ in Eq. (7a), Eq. (7b) states the inverse relation $\bm{\mathcal{K}} = \bm{\Theta}(\mathbf{I} - \mathbf{G_u}\bm{\Theta})^{-1}$.
- **Note**: Differentiating or multiplying $(\mathbf{I} - \mathbf{G_u}\bm{\mathcal{K}})(\mathbf{I} + \mathbf{G_u}\bm{\Theta}) = \mathbf{I}$ shows that the inverse of $\bm{\Theta} = \bm{\mathcal{K}}(\mathbf{I} - \mathbf{G_u}\bm{\mathcal{K}})^{-1}$ is $\bm{\mathcal{K}} = \bm{\Theta}(\mathbf{I} + \mathbf{G_u}\bm{\Theta})^{-1}$, not $\bm{\Theta}(\mathbf{I} - \mathbf{G_u}\bm{\Theta})^{-1}$. Note also `main.tex` line 168 writes $j \in \{0, \dots, N-1\}$ with $k \ge j$ when describing the policy indexing matching $0 \le \tau \le k \le N-1$.
- **Counterexample and formalization**:
  - `erratum_eq9b_counterexample` (`WitnessesAndErrata.lean`): On `N = 2`, $n = m = 1$ with $A_k = B_k = 1$, $K_{0,0} = K_{1,1} = 1$, $(I - G_u \Theta)$ is invertible yet $(\Theta (I - G_u \Theta)^{-1})_{1,0} = 2 \ne 0 = K_{1,0}$.
  - Repair (`StateHistoryPolicy.lean`): `gainOfQParam`, `gainOfQParam_qParamOfGain`, `qParamOfGain_gainOfQParam`, and `qParamEquiv` establish the exact bijection with $(I + G_u \Theta)^{-1}$.

### 2. Theorem 1 (`main.tex` lines 362–385) and Section 4 Dimension Typos

- **Source statement**: Theorem 1 asserts $J(\pi_2^\star) \le J(\pi_1^\star)$ without assuming Assumption 1 (`NonSingularStateCov`), while its proof invokes Lemma 1 whose formulas use $(\Sigma_k^{(1)})^{-1}$. (In addition, line 246 writes $Q_k^{(2)} \in \mathbb{S}_n^+$ instead of $\mathbb{S}_m^+$, and lines 277–278/333 write $K_\tau^{(1)}$ and $M_k$ instead of $K_{k,\tau}^{(1)}$ and $U_k$.)
- **Note**: Under Problem 1's standing assumptions ($W_k \succeq 0$, $\Sigma_0 \succ 0$), state-history feedback can annihilate state variance in a subspace, making $\Sigma_1$ singular so $(\Sigma_1)^{-1}$ does not exist.
- **Counterexample and formalization**:
  - `erratum_thm1_singular_stateCov_witness` (`WitnessesAndErrata.lean`): For $N = 2$, $n = m = 2$, $A_k = B_k = R_k = \Sigma_0 = \Sigma_d = I_2$, $W_k = 0$, the state-history gain $K_{0,0} = \frac{1}{2}\begin{bmatrix}-1 & 1\\ 1 & -1\end{bmatrix}$ yields rank-1 $\Sigma_1 = \frac{1}{2}\begin{bmatrix}1 & 1\\ 1 & 1\end{bmatrix}$, giving a counterexample to `NonSingularStateCov P` and invertibility of $\Sigma_1$.
  - Repair (`RandomizedPolicy.lean`): `equivalence_policies_causal_pseudoInv` and `equivalence_policies_pseudoInv` replace $(\Sigma_k^{(1)})^{-1}$ by the Moore–Penrose pseudoinverse `Matrix.covariancePseudoInverse`, proving Theorem 1 unconditionally (`optimal_randomized_le_stateHistory`, `sInf_randomized_le_sInf_stateHistory`), while `equivalence_policies` formalizes Lemma 1 under explicit `NonSingularStateCov P`.

### 3. Eq. (22) (`main.tex` line 407): Missing Transpose on `K_k`

- **Source statement**: Eq. (22) writes $\mathrm{tr}(R_k(K_k \Sigma_k K_k + Q_k))$ inside the NLP objective.
- **Note**: The control covariance is $U_k = K_k \Sigma_k K_k^\top + Q_k$ (Eq. (13)), so the second $K_k$ must be transposed; $K_k \Sigma_k K_k$ is not well-typed when $m \ne n$.
- **Counterexample and formalization**:
  - `erratum_eq21_missing_transpose_counterexample` (`WitnessesAndErrata.lean`): For $K = \begin{bmatrix}0 & 1\\ -1 & 0\end{bmatrix}$, $\Sigma = R = I_2$, $Q = 0$, $\mathrm{tr}(R(K \Sigma K + Q)) = -2 \ne 2 = \mathrm{tr}(R(K \Sigma K^\top + Q))$.
  - Repair (`SdpFormulation.lean`): `nlpObjective` uses $K_k \Sigma_k K_k^\top + Q_k$ (`randControlCov`) and is proved equal to Problem 1's `realObjective` in `realObjective_randomized_eq_nlpObjective`.

### 4. Lemma 3 (`main.tex` lines 454–498): Singular `M` and `X ↦ X²` Löwner Monotonicity

- **Source statement**: Lemma 3 states $M \in \mathbb{S}_n^+$ (positive semidefinite) while using $M^{-1/2}$ in the LMI constraint (30), and justifies $(\sqrt{M} N \sqrt{M})^{1/2} \succeq L \iff \sqrt{M} N \sqrt{M} \succeq L^2$ in Eq. (32a) by invoking Löwner monotonicity of $X \mapsto X^2$.
- **Statement discrepancies**:
  1. When $M$ is singular ($M \in \mathbb{S}_n^+ \setminus \mathbb{S}_n^{++}$), $M^{-1/2}$ does not exist and the LMI epigraph becomes unbounded below.
  2. $X \mapsto X^2$ is not Löwner-monotone on $\mathbb{S}_n^+$ for $n \ge 2$: $0 \preceq A \preceq B$ does not imply $A^2 \preceq B^2$, so the forward implication of Eq. (32a) fails.
- **Counterexample and formalization**:
  - `erratum_lemma3_singular_M_counterexample` (`WitnessesAndErrata.lean`): With $M = 0 \in \mathbb{S}_2^+$ and $N = I_2$, every $t I_2$ ($t \ge 0$) satisfies the LMI (using the pseudoinverse $0$), giving $-\mathrm{tr}(t I_2) = -2t \to -\infty$ whereas $\varphi(0, I_2) = 0$.
  - `erratum_lemma3_square_not_monotone` (`WitnessesAndErrata.lean`): With $A = \begin{bmatrix}1 & 1\\ 1 & 1\end{bmatrix}$ and $B = \begin{bmatrix}2 & 1\\ 1 & 1\end{bmatrix}$, $0 \preceq A \preceq B$ holds yet $[1, -4](B^2 - A^2)[1, -4]^\top = -5 < 0$, so $A \preceq (\sqrt{I_2} B^2 \sqrt{I_2})^{1/2} = B$ while $A \notin \mathcal{M}(B^2, I_2)$.
  - Repair (`SdpFormulation.lean`): Require $M \succ 0$ (`hM : M.PosDef`) and use only the reverse implication ($L^2 \preceq \sqrt{M} N \sqrt{M} \implies L \preceq (\sqrt{M} N \sqrt{M})^{1/2}$ via Loewner–Heinz monotonicity of $X \mapsto X^{1/2}$ in `buresNegTrace_le_neg_trace_of_mem`) together with direct verification of $L^\star = (\sqrt{M} N \sqrt{M})^{1/2} \in \mathcal{M}(N, M)$ (`sqrt_bures_mem_buresLmiSet`), establishing `isLeast_buresNegTrace` and `buresNegTrace_eq_sInf`.

### 5. Theorem 2 (`main.tex` lines 523–542): Unassumed Nonsingularity and Covariance Minimizer Non-Uniqueness

- **Source statement**: Theorem 2 asserts exact point-to-point correspondence formulas $K'_k = P''_k (\Sigma''_k)^{-1}$ and $Q'_k = M''_k - P''_k (\Sigma''_k)^{-1} (P''_k)^\top$ between any NLP minimizer $\pi'$ and SDP minimizer $x''$ without requiring $\Sigma''_k \succ 0$ or uniqueness of covariance minimizers.
- **Statement discrepancies**:
  1. When $W_k$ is only positive semidefinite, $\Sigma''_k$ can be forced singular at every SDP feasible point.
  2. Even with $W_k \succ 0$ and $\Sigma''_k \succ 0$, covariance minimizers can be non-unique (e.g., when $A_k$ is singular), so an arbitrary NLP minimizer need not satisfy $K'_k = P''_k (\Sigma''_k)^{-1}$ for an independently chosen SDP minimizer (nor need $Q'_k = 0$ hold without `IsUnit (P.A k)`).
- **Counterexample and formalization**:
  - `erratum_thm2_singular_sigma_counterexample` (`WitnessesAndErrata.lean`): With $N = 2$, $A_0 = B_0 = 0$, $W_k = 0$, every SDP feasible point has $\Sigma_1'' = 0$.
  - `erratum_thm2_nonunique_minimizer_counterexample` (`WitnessesAndErrata.lean`): For $N = 1$, $A_0 = 0$, $B_0 = W_0 = \Sigma_0 = R_0 = \lambda = 1$, $\Sigma_d = 16$, both $(K' = 0, Q' = 3)$ and $(K' = 1, Q' = 2)$ minimize $J_{\mathrm{NLP}}$, breaking the cross-minimizer identity despite $\Sigma_0'', \Sigma_1'' \succ 0$ and showing `Q' ≠ 0` when $A_0$ is singular.
  - Repair (`SdpFormulation.lean`): `sInf_sdpObjective_eq_sInf_nlpObjective`, `sdp_nlp_minimizer_equivalence`, and `sdp_nlp_mean_eq_of_minimizers` prove exact infimum equality, bidirectional minimizer maps (recovering exact inverses whenever $\Sigma''_k \succ 0$), and global uniqueness of the mean trajectory $(v_k, \mu_k)$.

### 6. Theorem 3 Proof (`main.tex` lines 598–659): Dual Constraint Typo and Unverified Slater Condition

- **Source statement**: In the proof of Theorem 3, Eq. (37a) writes $Q \in \mathbb{S}_n^+$ (line 602, should be $\mathbb{S}_{m+n}^+$) and Eq. (37b) writes $Q_{11} - (R - Y H Y^\top) = \mathbf{0}$ (line 603), and the proof invokes strong duality and complementary slackness (Eqs. (38)–(40)) for the single-step SDP Eq. (36) without checking Slater's condition.
- **Statement discrepancies**:
  1. $Y \in \mathbb{R}^{n \times m}$ and $H \in \mathbb{S}_n$, so $Y H Y^\top$ is ill-typed when $m \ne n$ and produces wrong signs/dimensions even when $m = n$, violating weak duality. (The correct constraint is $Q_{11} = R - Y^\top H Y$.)
  2. Even for the corrected dual, strict primal feasibility (Slater's condition) can fail at boundary points where the minimum trace is strictly greater than the dual supremum, so no dual multiplier satisfying complementary slackness exists.
- **Counterexample and formalization**:
  - `erratum_eq32b_weak_duality_fails` (`WitnessesAndErrata.lean`): On $S = \mathrm{diag}(1/100, 1)$, $R = I_2$, $Y = \begin{bmatrix}0 & 1\\ 0 & 0\end{bmatrix}$, $Z = S + \mathrm{diag}(1, 0)$, the primal has cost $1$ while literal Eq. (37) attains dual cost $9 > 1$.
  - `erratum_thm3_dual_unattained` (`WitnessesAndErrata.lean`): For the corrected dual on $S = R = Y = 1$, $Z = 0$ ($1 \times 1$), the unique primal point $(M = 1, P = -1)$ has cost $1$ while every dual feasible point satisfies dual objective $< 1$.
  - Repair (`DeterministicOptimality.lean`): Alongside formalizing weak duality and complementary slackness for the corrected dual (`singleStep_weak_duality`, `singleStep_zero_excess_of_complementary_slackness`), `singleStep_zero_excess_of_min` proves $M - P \Sigma^{-1} P^\top = 0$ unconditionally without Slater's condition via whitening, block SVD (`Matrix.exists_isBlockSVD`), and orthogonal Procrustes trace maximization (`Matrix.exists_orthogonal_mem_traceMaximizerSet`), yielding `nlp_minimizer_Q_eq_zero` and `sdp_minimizer_deterministic` faithfully.

## Source & Attribution

- **Title**: *Exact SDP Formulation for Discrete-Time Covariance Steering with Wasserstein Terminal Cost*
- **Author(s)**: Isin M. Balci, Efstathios Bakolas
- **Copyright**: Copyright © 2022 Isin M. Balci, Efstathios Bakolas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.10740 (`arXiv:2205.10740`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: All mathematical definitions, problems, assumptions, lemmas, theorems,
  and remarks across Sections 2–5 of `main.tex` (`arXiv:2205.10740v1`),
  together with joint non-vacuity witnesses for the Section 6 numerical systems (`N = 60`,
  `λ = 0.5`, and the `n`-dimensional double integrator family). Section 6 numerical simulation plots
  and solver runtime benchmarks (`Figures 1–2`) are empirical visualizations rather than mathematical
  theorems; their underlying problem instances are verified in `WitnessesAndErrata.lean`.
- **Formalization notes**: Mathematical typos and proof gaps in `arXiv:2205.10740v1` — all minor algebraic typos
  or omitted regularity hypotheses whose corrected statements are proved here — are documented with
  compiling counterexamples in `## Formalization Notes`.

## Module Map

| Module | Section | Key Declarations |
| --- | --- | --- |
| `ProblemSetup.lean` | §2 | `CovarianceSteeringProblem`, `noiseMeasure`, `CausalPolicy`, `IsDeterministicCausal`, `stateSeq`, `controlSeq`, `objective`, `realObjective`, `gaussian_wasserstein_sq_formula` |
| `StateHistoryPolicy.lean` | §3 | `StateHistoryPolicy`, `stateMean`, `gammaMat`, `guMat`, `gwMat`, `barS`, `qParamEquiv`, `covMatrix_concatState`, `covMatrix_concatControl`, `dcpJ`, `realObjective_stateHistory_eq_dcpJ`, `convexOn_dcpJ1`–`convexOn_dcpJ4` |
| `RandomizedPolicy.lean` | §4 | `RandomizedPolicy`, `randStateCov`, `randControlCov`, `map_stateSeq_randomized`, `map_controlSeq_randomized`, `covMatrix_stateSeq_succ_causal`, `NonSingularStateCov`, `equivalence_policies`, `equivalence_policies_pseudoInv`, `equivalence_policies_causal_posDef`, `optimal_randomized_le_stateHistory`, `sInf_randomized_le_sInf_stateHistory` |
| `SdpFormulation.lean` | §5 (Part 1) | `nlpObjective`, `realObjective_randomized_eq_nlpObjective`, `exists_posSemidef_sub_quad_iff_fromBlocks`, `buresNegTrace`, `buresLmiSet`, `isLeast_buresNegTrace`, `buresNegTrace_eq_sInf`, `SdpFeasible`, `sdpObjective`, `sdpMeanObjective`, `sdpCovObjective`, `sdpObjective_eq_mean_add_cov`, `sInf_sdpObjective_eq_sInf_nlpObjective`, `sdp_nlp_minimizer_equivalence`, `sdp_nlp_mean_eq_of_minimizers`, `strictConvexOn_sdpMeanObjective`, `sdp_separable_sInf` |
| `DeterministicOptimality.lean` | §5 (Part 2) | `SingleStepFeasible`, `SingleStepDualFeasible`, `singleStep_weak_duality`, `singleStep_zero_excess_of_complementary_slackness`, `singleStep_zero_excess_of_min`, `randStateCov_posDef_of_posDef`, `randStateCov_posDef_of_nonSingularStateCov`, `nlp_minimizer_Q_eq_zero`, `nlp_minimizer_Q_eq_zero_of_nonSingularStateCov`, `nlp_minimizer_Q_eq_zero_of_posDef_noise`, `sdp_minimizer_deterministic`, `sdp_minimizer_deterministic_of_nonSingularStateCov`, `sdp_minimizer_deterministic_of_posDef_noise` |
| `WitnessesAndErrata.lean` | §6 & Formalization notes | `nonSingularStateCov_of_posDef`, `sec6Problem`, `sec6Theorem3_hypotheses_joint`, `doubleIntegratorProblem`, `doubleIntegrator_2d_3d_joint`, and all formalization notes counterexamples |
| `Papers/arxiv_2205_10740.lean` | Umbrella | Re-exports all six submodules of `Papers.arxiv_2205_10740` |
