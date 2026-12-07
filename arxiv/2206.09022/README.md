# Designing MacPherson Suspension Architectures using Bayesian Optimization (`arXiv:2206.09022v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, generalized-inverse formulation, Gaussian
process predictive variance reduction theorem, Algorithm 1 Bayesian optimization loop, and
two-tier convergence criteria from **Sinnu Susan Thomas, Jacopo Palandri, Mohsen Lakehal-ayat,
Punarjay Chakravarty, Friedrich Wolf-Monheim, and Matthew B. Blaschko**, *"Designing MacPherson
Suspension Architectures using Bayesian Optimization"* (`arXiv:2206.09022v1`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies and formalization notes identified in the compiled
LaTeX source `main.tex` of `arXiv:2206.09022v1` (*Designing
MacPherson Suspension Architectures using Bayesian Optimization* by Sinnu Susan Thomas, Jacopo
Palandri, Mohsen Lakehal-ayat, Punarjay Chakravarty, Friedrich Wolf-Monheim, and Matthew B.
Blaschko).

---

### 1. Proposition 1 — Termination of Expected Improvement (`main.tex`, Section 2.3, lines 231–248)

#### Compiled Source Statement and Proof
In Section 2.3 (`main.tex`, lines 231–248), Proposition 1 states that for any fixed
$\varepsilon > 0$, the convergence criterion
$$\max_{\mathbf{y} \in \mathcal{Y}} \mathrm{EI}(\mathbf{y}) \le \varepsilon$$
applied to Algorithm 1 will terminate. The proof (lines 238–248) argues that:
1. by Bull (2011), Theorem 2, $f(\mathbf{y}^+) - \min_{\mathbf{y} \in \mathcal{Y}} f(\mathbf{y})$
   is decreasing, so the numerator term $-\mu(\mathbf{y}) + f(\mathbf{y}^+) + \xi$
   (Equation (15), line 245) is decreasing;
2. the standard normal CDF $\Phi$ and density $\phi$ are bounded; and
3. by Theorem 1, the predictive standard deviation
   $\sigma(\mathbf{y})$ is decreasing, from which the proof concludes that
   $\max_{\mathbf{y} \in \mathcal{Y}} \mathrm{EI}(\mathbf{y}) \le \varepsilon$ is eventually
   reached.

#### Note
1. **Printed $+\xi$ sign when $\xi > \varepsilon > 0$**: In Equation (5)
   (, lines 140–141) and Equation (15) (line 245), the
   closed-form expression for $\mathrm{EI}(\mathbf{y})$ adds $+\xi$ rather than subtracting the
   exploration margin $-\xi$ (as standard in minimization Expected Improvement). Because
   $\mathrm{EI}(\mathbf{y}) \ge \max(-\mu(\mathbf{y}) + f(\mathbf{y}^+) + \xi, 0)$ for all
   $\sigma(\mathbf{y}) \ge 0$ (`Papers.arxiv_2206_09022.max_le_expectedImprovementAcq`), at the
   incumbent observed design point $\mathbf{y}_n^+ \in \mathcal{Y}$ in any noiseless interpolating
   Gaussian process with positive definite Gram matrix, $\mu_n(\mathbf{y}_n^+) = f(\mathbf{y}_n^+)$
   and $\sigma_n(\mathbf{y}_n^+) = 0$, giving
   $$\mathrm{EI}_n(\mathbf{y}_n^+) = \xi > \varepsilon.$$
   Thus when $0 < \varepsilon < \xi$, Algorithm 1 never satisfies
   $\max_{\mathbf{y} \in \mathcal{Y}} \mathrm{EI}_n(\mathbf{y}) \le \varepsilon$.
2. **Logical gap in the monotonicity-only proof argument**: Monotone decrease of
   $-\mu_n(\mathbf{y}) + f(\mathbf{y}_n^+) + \xi$ and monotone decrease of $\sigma_n(\mathbf{y})
   \ge 0$ imply that $\mathrm{EI}_n(\mathbf{y})$ is **monotonically non-increasing**
   (`Papers.arxiv_2206_09022.expectedImprovementAcq_mono_step`), but monotonicity alone does not
   force a sequence bounded below by a positive limit $\sigma_\infty \ge \varepsilon\sqrt{2\pi}$
   to drop below $\varepsilon$.

#### Lean Counterexamples and Amended Theorems
- **Counterexamples** (in `Papers/arxiv_2206_09022/MacPhersonCaseStudy.lean`):
  - `Papers.arxiv_2206_09022.not_satisfiesEICriterion_gpPosterior_of_pos_xi` (for any noiseless GP
    posterior with positive definite Gram matrix and $\varepsilon < \xi$).
  - `Papers.arxiv_2206_09022.macpherson_pos_xi_never_terminates` (concrete Algorithm 1 trajectory
    on $\mathcal{Y}_{\mathrm{HP}} = [0, 1]^3$ with `squaredExpKernel 1 1`, $\xi = 10^{-2}$, and
    $\varepsilon = 10^{-3}$ that never terminates at any iteration $n \in \mathbb{N}$).
  - `Papers.arxiv_2206_09022.not_satisfiesEICriterion_of_std_lower_bound` (demonstrating the gap
    in the monotonicity-only proof argument).
- **Amended Theorems** (in `Papers/arxiv_2206_09022/ExpectedImprovementTermination.lean`):
  - `Papers.arxiv_2206_09022.algorithm1_ei_terminates_of_posSemidef`,
    `Papers.arxiv_2206_09022.algorithm1_ei_terminates_sSup_of_posSemidef`, and
    `Papers.arxiv_2206_09022.algorithm1_ei_terminates_of_rkhs`: proving under standard Lean
    axioms that for any nonempty compact domain $\mathcal{Y}$, continuous strictly positive
    definite covariance kernel $k$, continuous prior mean $\mu_0$, objective $f$ with
    $f - \mu_0 \in \mathcal{H}_k$, and exploration shift $\xi \le 0$ (covering both the unshifted
    $\xi = 0$ formula and the standard minimization shift $-\xi_{\mathrm{exp}}$), **every**
    Algorithm 1 Expected Improvement trajectory terminates in finitely many iterations for every
    $\varepsilon > 0$.
  - `Papers.arxiv_2206_09022.bestObservedValue_sub_sInf_le_of_satisfiesEICriterion` (proving the
    quantitative suboptimality guarantee $f(\mathbf{y}_N^+) - \inf_{\mathbf{y} \in \mathcal{Y}}
    f(\mathbf{y}) \le \mathrm{bullEIRatio}(M) \cdot \varepsilon$ at termination when $\xi = 0$).

---

### 2. Equation (5) — Exploration Offset $\xi$ in Expected Improvement (`main.tex`, Section 2.1, lines 139–141, )

#### Compiled Source Statement
In Section 2.1, Equation (5) (, `main.tex`,
lines 139–141), the paper writes:
$$\mathrm{EI}(\mathbf{y}) = \mathbb{E}[\max\{0, f(\mathbf{y}^+) - f(\mathbf{y})\}] =
  (-\mu(\mathbf{y}) + f(\mathbf{y}^+) + \xi)\Phi\left(\frac{-\mu(\mathbf{y}) + f(\mathbf{y}^+) +
  \xi}{\sigma(\mathbf{y})}\right) + \sigma(\mathbf{y})\phi\left(\frac{-\mu(\mathbf{y}) +
  f(\mathbf{y}^+) + \xi}{\sigma(\mathbf{y})}\right).$$

#### Note
For $f(\mathbf{y}) \sim \mathcal{N}(\mu(\mathbf{y}), \sigma(\mathbf{y})^2)$ with
$\sigma(\mathbf{y}) > 0$, the closed-form expression on the right-hand side is the expectation of
the $\xi$-shifted improvement $\mathbb{E}[\max\{0, f(\mathbf{y}^+) + \xi - f(\mathbf{y})\}]$ rather
than the unshifted expectation $\mathbb{E}[\max\{0, f(\mathbf{y}^+) - f(\mathbf{y})\}]$; because
Expected Improvement is strictly increasing in its target threshold when $\sigma(\mathbf{y}) > 0$,
the two lines of Equation (5) are equal if and only if $\xi = 0$.

#### Lean Characterization and Amended Theorems
- **Exact $\xi$-shifted integral identity**:
  `Papers.arxiv_2206_09022.integral_improvement_gaussianReal_eq_expectedImprovementAcq`
- **Unshifted ($\xi = 0$) integral identity**:
  `Papers.arxiv_2206_09022.integral_unshifted_improvement_gaussianReal_eq_expectedImprovementAcq_zero`
- **Necessary and sufficient consistency condition ($\xi = 0$)**:
  `Papers.arxiv_2206_09022.unshifted_integral_eq_expectedImprovementAcq_iff`
  (in `Papers/arxiv_2206_09022/AcquisitionAndInverse.lean`).

---

### 3. Strict Predictive Variance Decrease Remark Following Theorem 1 (`main.tex`, Section 2.3, line 227)

#### Compiled Source Statement
Immediately following Theorem 1 (, `main.tex`, line 227), the paper
remarks: *"Furthermore, for a covariance function that is strictly positive definite (i.e. the rank
of the covariance matrix is equal to its size), the variance will be strictly decreasing over a
bounded domain $\mathcal{Y}$."*

#### Mathematical Discrepancy and Formalization Note
By the one-step Schur-complement update formula
(`Papers.arxiv_2206_09022.gpPosteriorVar_sumElim_unit`),
$$\sigma_n^2(f(y)) = \sigma_{n-1}^2(f(y)) -
  \frac{\mathrm{Cov}_{n-1}(f(y_n), f(y))^2}
       {\sigma_{n-1}^2(f(y_n)) + \sigma_{\mathrm{noise}}^2}.$$
Consequently, even when the covariance function is strictly positive definite, strict inequality
$\sigma_n^2(f(y)) < \sigma_{n-1}^2(f(y))$ holds at $y \in \mathcal{Y}$ if and only if the
conditional cross-covariance $\mathrm{Cov}_{n-1}(f(y_n), f(y)) \ne 0$
(`Papers.arxiv_2206_09022.gpPosteriorVar_sumElim_lt_iff`). In particular, in the noiseless
regime ($\sigma_{\mathrm{noise}} = 0$), strict decrease holds at the newly added point $y = y_n$
(`Papers.arxiv_2206_09022.gpPosteriorVar_sumElim_lt_self_noiseless`), whereas at any previously
observed training point $y = y_i$ ($1 \le i \le n - 1$),
$\sigma_n^2(f(y_i)) = \sigma_{n-1}^2(f(y_i)) = 0$ by
`ProbabilityTheory.gpPosteriorVar_eval_of_posDef` (instantiated on
$\mathcal{Y}_{\mathrm{HP}} = [0, 1]^3$ with `squaredExpKernel 1 1` in
`Papers.arxiv_2206_09022.macpherson_strict_variance_counterexample`).

---

### 4. Equation (4) — Upper-Tail vs. Lower-Tail Probability of Improvement (`main.tex`, Section 2.1, lines 129–133)

#### Formalization Note
In Section 2.1, lines 129–133, the text introduces Maximum Probability of Improvement for a
minimization problem (*"most likely to improve than the minimal value of $f(y^+)$ observed so
far"*), but Equation (4) displays the maximization upper-tail formula
$$\mathrm{MPI}(\mathbf{y}) = P(f(\mathbf{y}) \ge f(\mathbf{y}^+) + \xi) =
  \Phi\left(\frac{\mu(\mathbf{y}) - f(\mathbf{y}^+) - \xi}{\sigma(\mathbf{y})}\right).$$
The formalization proves both the printed upper-tail Gaussian identity
(`Papers.arxiv_2206_09022.gaussianReal_Ici_eq_maxProbImprovement`) and the minimization
lower-tail identity $P(f(\mathbf{y}) \le f(\mathbf{y}^+) - \xi) =
\Phi((f(\mathbf{y}^+) - \xi - \mu(\mathbf{y}))/\sigma(\mathbf{y}))$
(`Papers.arxiv_2206_09022.gaussianReal_Iic_eq_minProbImprovement`), as well as their coincidence
characterization $\mu(\mathbf{y}) = f(\mathbf{y}^+)$
(`Papers.arxiv_2206_09022.maxProbImprovement_eq_minProbImprovement_iff`).

## Source & Attribution

- **Title**: *Designing MacPherson Suspension Architectures using Bayesian Optimization*
- **Author(s)**: Sinnu Susan Thomas, Jacopo Palandri, Mohsen Lakehal-ayat, Punarjay Chakravarty, Friedrich Wolf-Monheim, Matthew B. Blaschko
- **Copyright**: Copyright © 2019 for this paper by its authors. Use permitted under Creative Commons License Attribution 4.0 International (CC BY 4.0). Copyright © 2022 Sinnu Susan Thomas, Jacopo Palandri, Mohsen Lakehal-ayat, Punarjay Chakravarty, Friedrich Wolf-Monheim, Matthew B. Blaschko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09022 (`arXiv:2206.09022v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, equations, theorem statements, and proof arguments in Sections 2.1,
2.2, and 2.3 (together with the mathematical optimization formulation of Section 3) of
`arXiv:2206.09022v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) without custom axioms or external megatheorems, stated on the canonical Gaussian
process, RKHS, and Expected Improvement carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Section 2.1 — Bayesian Optimization Surrogates, Acquisition Functions, and Algorithm 1**:
  - Global minimization over a design domain $\mathcal{Y}$ (Equation (1)), finite-sample Gaussian
    process marginal distribution $f_{1:n} \sim \mathcal{N}(\mu(\mathbf{y}_{1:n}), \mathbf{K})$
    (Equation (2)), canonical covariance Gram matrix `ProbabilityTheory.gpGramMatrix`
    (Equation (3)), and strict positive definiteness for the squared-exponential kernel
    `ProbabilityTheory.squaredExpKernel` at distinct sample designs.
  - Maximum Probability of Improvement (Equation (4)) and Expected Improvement (Equation (5),
    ), their Gaussian tail-probability and expectation
    representations under `ProbabilityTheory.gaussianReal`, consistency characterization of the
    exploration parameter $\xi$, uniform sandwich bounds, and continuity on domains with
    nonnegative predictive standard deviation.
  - Full sequential Bayesian Optimization loop (Algorithm 1, , and Equation (6))
    coupled to `ProbabilityTheory.gpPosteriorMean` and `ProbabilityTheory.gpPosteriorStd`:
    incumbent best value $f_{\min}$ and best design point $\mathbf{y}_{\min}$, greedy Expected
    Improvement maximization (`IsAlgorithm1EIStep`, `IsAlgorithm1EIRun`), deterministic
    antitonicity of the incumbent minimum and optimality gap, and existence of Algorithm 1
    trajectories on any nonempty compact design domain (`exists_algorithm1EIRun_of_isCompact`).
- **Section 2.2 — Generalized Inverse Problems via Least-Squares Residual Minimization**:
  - Forward discipline model $g : \mathcal{Y} \to \mathcal{X}$, squared Euclidean residual
    objective $f(\mathbf{y}) = \|g(\mathbf{y}) - \mathbf{x}\|^2$, and generalized-inverse solution
    predicate $\mathbf{y}^* \in g^\dagger(\mathbf{x}):= \arg\min_{\mathbf{y} \in \mathcal{Y}}
    \|g(\mathbf{y}) - \mathbf{x}\|^2$ (Equations (7)–(8), ).
  - Existence of generalized-inverse solutions on nonempty compact design domains $\mathcal{Y}
    \subset \mathbb{R}^m$ for continuous forward models, zero-residual equivalence
    $f(\mathbf{y}) = 0 \iff g(\mathbf{y}) = \mathbf{x}$, and the reflexive generalized-inverse
    identity $g(g^\dagger(g(\hat{\mathbf{y}}))) = g(\hat{\mathbf{y}})$ for feasible targets.
- **Section 2.3 — Two-Tier Convergence Criteria, Theorem 1, and Proposition 1**:
  - **Tier-1 Residual Criterion (Equations (9)–(11))**: target feasibility
    $\inf_{\mathbf{y} \in \mathcal{Y}} \|g(\mathbf{y}) - \mathbf{x}\|^2 = 0$, eventual termination
    $\|g(\mathbf{y}_n^+) - \mathbf{x}\|^2 < \varepsilon$ when the incumbent residual converges to
    $0$ (and directly along Algorithm 1 trajectories for feasible targets via Bull's inequality,
    `algorithm1_tier1_terminates_of_feasible`), and non-termination across all iterations in the
    infeasible regime $\inf_{\mathbf{y} \in \mathcal{Y}} \|g(\mathbf{y}) - \mathbf{x}\|^2 >
    \varepsilon$.
  - **Theorem 1 (, Equation (12))**: exact one-step Schur-complement
    predictive variance update formula on canonical `ProbabilityTheory.gpPosteriorVar` for both
    noiseless ($\sigma_{\mathrm{noise}} = 0$) and noisy ($\sigma_{\mathrm{noise}} \ne 0$) GP
    regression, monotonicity of predictive variance $\sigma_n^2(f(y)) \le \sigma_{n-1}^2(f(y))$
    and standard deviation $\sigma_n(f(y)) \le \sigma_{n-1}(f(y))$, sharp necessary and sufficient
    conditions for strict variance decrease $\sigma_n(f(y)) < \sigma_{n-1}(f(y))$, and the
    single-site variance upper bound `gpPosteriorVar_le_single_site`.
  - **Proposition 1 (Termination of Expected Improvement, Equations (13)–(15))**: monotone decrease
    of Expected Improvement from decreasing improvement surplus and predictive standard deviation,
    repaired finite-time termination of **actual Algorithm 1** (`IsAlgorithm1EIRun`) for all
    $\xi \le 0$ on compact domains with continuous strictly positive definite kernels and
    $f - \mu_0 \in \mathcal{H}_k$ (`algorithm1_ei_terminates_of_posSemidef`,
    `algorithm1_ei_terminates_of_rkhs`), quantitative optimality guarantee at termination
    $f(\mathbf{y}_N^+) - \inf_{\mathbf{y} \in \mathcal{Y}} f(\mathbf{y}) \le
    \mathrm{bullEIRatio}(M) \cdot \varepsilon$
    (`bestObservedValue_sub_sInf_le_of_satisfiesEICriterion`), and compiling counterexamples
    documenting the printed $+\xi$ sign discrepancy and proof-step gap (see `## Formalization Notes`).
- **Section 3 — Case Studies (Equations (16)–(17))**:
  - The empirical simulation curves produced by proprietary MSC ADAMS 18.1, HEEDS Sherpa, and
    MATLAB `fmincon` software in Section 3 are empirical software evaluations. Their mathematical
    formulation (Equations (16)–(17) on the compact normalized 3D hardpoint box
    $\mathcal{Y}_{\mathrm{HP}} = [0, 1]^3 \subset \mathbb{R}^3$ and 2D bump-steer / roll-steer
    target space $\mathcal{X} = \mathbb{R}^2$ with tolerance $\varepsilon = 10^{-3}$) is
    instantiated end-to-end—including Theorem 1, feasible and infeasible generalized-inverse
    problems, an actual Algorithm 1 Expected Improvement trajectory, Tier-2 termination, and the
    quantitative optimality bound—in `macpherson_suspension_joint_nonvacuity_witness`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Eqs. 1–6, Algorithm 1 ) | `Papers/arxiv_2206_09022/AcquisitionAndInverse.lean` | `IsGlobalMinimizer`, `posDef_gpGramMatrix_squaredExpKernel`, `hasLaw_gpFiniteMarginal`, `maxProbImprovement`, `minProbImprovement`, `expectedImprovementAcq`, `integral_improvement_gaussianReal_eq_expectedImprovementAcq`, `continuousOn_expectedImprovementAcq`, `bestObservedValue`, `bestObservedPoint`, `antitone_bestObservedValue` |
| Section 2.2 (Eqs. 7–8 ) | `Papers/arxiv_2206_09022/AcquisitionAndInverse.lean` | `inverseResidualObjective`, `IsGeneralizedInverseSolution`, `exists_isGeneralizedInverseSolution_of_isCompact`, `generalizedInverse_exact_of_mem_image`, `generalizedInverse_reflexive` |
| Section 2.3 (Eqs. 9–12, Theorem 1 ) | `Papers/arxiv_2206_09022/VarianceReduction.lean` | `IsFeasibleTarget`, `SatisfiesResidualCriterion`, `eventually_satisfiesResidualCriterion_of_tendsto_zero`, `not_satisfiesResidualCriterion_of_infeasible`, `gpPosteriorVar_sumElim_unit`, `gpPosteriorVar_fin_succ`, `gpPosteriorVar_fin_succ_le`, `gpPosteriorStd_fin_succ_le`, `gpPosteriorStd_fin_succ_le_of_ne_zero`, `gpPosteriorVar_sumElim_lt_iff`, `gpPosteriorVar_le_single_site` |
| Section 2.1 (Algorithm 1) & Section 2.3 (Proposition 1, Eqs. 13–15) | `Papers/arxiv_2206_09022/ExpectedImprovementTermination.lean` | `SatisfiesEICriterion`, `expectedImprovementAcq_mono_step`, `IsAlgorithm1EIRun`, `exists_algorithm1EIRun_of_isCompact`, `abs_sub_gpPosteriorMean_le_of_rkhs`, `tendsto_gpStepStd_next_zero_of_isCompact`, `algorithm1_ei_terminates_of_posSemidef`, `algorithm1_ei_terminates_of_rkhs`, `bestObservedValue_sub_sInf_le_of_satisfiesEICriterion`, `algorithm1_tier1_terminates_of_feasible` |
| Section 2.3 (Counterexamples) & Section 3 (Eqs. 16–17) | `Papers/arxiv_2206_09022/MacPhersonCaseStudy.lean` | `not_satisfiesEICriterion_gpPosterior_of_pos_xi`, `macpherson_pos_xi_never_terminates`, `not_satisfiesEICriterion_of_std_lower_bound`, `macpherson_strict_variance_counterexample`, `macphersonHardpointDomain`, `isCompact_macphersonHardpointDomain`, `macpherson_suspension_joint_nonvacuity_witness` |
