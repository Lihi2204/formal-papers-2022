# The Kind of Silence: Managing a Reputation for Voluntary Disclosure in Financial Markets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2210.11315v2` (`Kind_of_Silencev-v2-arXiv.tex`, last revised `2023-02-23`; initial v1 `2022-10-20`), isolated inside `namespace Papers.arxiv_2210_11315`.

## Formalization Notes

All source citations below refer strictly to the compiled body (`lines 1–2793`, ending at `\end{document}`) of `Kind_of_Silencev-v2-arXiv.tex` (`arXiv:2210.11315v2`, last revised `2023-02-23`). Each item includes a compiling Lean 4 counterexample on genuine model carriers together with the corresponding repaired or appropriately scoped theorem.

---

### 1. Missing Arrival-Probability Factor $q$ in `(cond)` and `(cond-π)`

- **Source location**: Section 3.1 (`lines 651–652, 681–682`).
- **Note**: With arrival probability $q$ and $p := 1 - q$, the printed equations write
  $$\gamma_s = \frac{p \gamma_t + q \int_0^{\gamma_s} x\,d\mathbb{Q}_t(x)}{p + \mathbb{Q}_t(\gamma_s)} \quad \text{and} \quad \gamma_s = \frac{p \gamma_t + \pi q \int_0^{\gamma_s} x\,d\mathbb{Q}_t(x)}{p + \pi \mathbb{Q}_t(\gamma_s)},$$
  omitting the factor $q$ in the denominators (instead of `p + q Q_t(gamma_s)` and `p + pi q Q_t(gamma_s)`). Because $\mathbb{Q}_t(ND_s(\gamma_s)) = p + \pi q \mathbb{Q}_t(\gamma_s)$, the omitted factor is required for consistency with `(indif)`, `(put)`, and `(r-n val)` whenever $q \ne 1$ and $\pi \mathbb{Q}_t(\gamma_s) > 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2210_11315.printed_cond_eq_counterexample` ([`DiscreteThreshold.lean`](Papers/arxiv_2210_11315/DiscreteThreshold.lean)): for $\mu = \frac{1}{2}(\delta_1 + \delta_3)$, $q = 1/2$, $\pi = 1$, $\gamma_t = 2$, the indifference solution is $\gamma_s = 5/3$ while the printed `(cond)` RHS evaluates to $5/4 \ne 5/3$.
  - `Papers.arxiv_2210_11315.printed_condPi_eq_counterexample` ([`Counterexamples.lean`](Papers/arxiv_2210_11315/Counterexamples.lean)): for $\mu = \frac{1}{2}(\delta_1 + \delta_3)$, $q = 1/2$, $\pi = 1/2$, $\gamma_t = 2$, the indifference solution is $\gamma_s = 9/5$ while the printed `(cond-π)` RHS evaluates to $3/2 \ne 9/5$.
- **Formalized statement**: `nonDisclosureVal`, `dyeThreshold_iff_put`, `dyeThreshold_iff_protectivePut`, `dyeThreshold_eq_riskNeutral` ([`DiscreteThreshold.lean`](Papers/arxiv_2210_11315/DiscreteThreshold.lean)).

---

### 2. Global Sufficiency of Proposition 1 (Optimality Rule)

- **Source location**: Section 3.4, Proposition 1 (`lines 869–885`).
- **Note**: Proposition 1 is stated as a necessary and sufficient condition for global optimality of $\pi$ via the pointwise Hamiltonian rule ($\gamma_t \ge \gamma_t^* \Rightarrow \pi_t = 1$, $\gamma_t < \gamma_t^* \Rightarrow \pi_t = 0$). Because the state dynamics and running payoff `(obj-2)` are jointly non-concave in $(\gamma, \pi)$, the Pontryagin Maximum Principle provides necessity (which holds cleanly at interior continuity points of any optimal control), whereas multiple distinct stationary bang-bang controls can satisfy the pointwise switching-curve inequalities globally without achieving the global maximum.
- **Lean counterexample**: `Papers.arxiv_2210_11315.proposition1_sufficiency_counterexample` ([`Counterexamples.lean`](Papers/arxiv_2210_11315/Counterexamples.lean)): for $\sigma = 4$, $\lambda = 4/5$, $\alpha = 1$, $\beta = 10$ ($\kappa = 9/10$), there exists $\theta_{\mathrm{cf}} \in (0, 1/6)$ such that `candidFirstPolicy θ_cf` satisfies the pointwise switching rule at every $t \in [0, 1]$ ($\gamma_t < \gamma_t^*$ on $[0, \theta_{\mathrm{cf}})$ and $\gamma_t = \gamma_t^*$ on $[\theta_{\mathrm{cf}}, 1]$), yet `sparingFirstPolicy (7 / 10)` yields strictly larger `(obj-1)` and `(obj-2)` objective values.
- **Scoped formulation**: `proposition1_necessary`, `proposition1_necessary_objective1` ([`PontryaginAnalysis.lean`](Papers/arxiv_2210_11315/PontryaginAnalysis.lean)).

---

### 3. Theorem 2a Existence Condition ($\gamma_0^* > 1$ vs. Global Domination on $[0, \theta)$)

- **Source location**: Section 2, Theorem 2a (`lines 369–373`) and Section 5, Proof of Theorem 2a (`lines 1278–1299`).
- **Note**: At the first-order location $e^{-\lambda g(\theta)} = \kappa$, the inequality
  $$\frac{g(\theta)}{\theta h(0)} > \frac{\log \kappa^{-1}}{\kappa^{-1} - 1}$$
  is equivalent to left-endpoint domination $\gamma_0^* > 1$. The proof states (`lines 1285–1286`) that $\gamma_0^* > 1$ also ensures $\gamma_t^* > \gamma_t = 1$ for all $t \in [0, \theta)$ because $(\theta - t)h(t)$ is decreasing. However, $\gamma_t^* > 1$ requires $\kappa e^{\lambda g(t)}(1 + \lambda(\theta - t)h(t)) < 1$, where the exponentially growing factor $e^{\lambda g(t)}$ competes against the decreasing term $(\theta - t)h(t)$. Near $t = \theta$, the local slope at $t = \theta^-$ has the right sign iff $\eta(\theta) \le \lambda$; when $\lambda < \eta(\theta)$, $\gamma_t^* < 1$ occurs on a left neighborhood of $\theta$ even when $\gamma_0^* > 1$.
- **Lean counterexample**: `Papers.arxiv_2210_11315.theorem2a_printed_condition_counterexample` ([`Counterexamples.lean`](Papers/arxiv_2210_11315/Counterexamples.lean)): for $\sigma = 2$, $\theta = 19/20$, $\lambda = 120$, $\beta = 1$, $\kappa = e^{-120 g(19/20)}$, the printed inequality and $\gamma_0^* > 1$ hold, yet $\lambda < \eta(\theta)$, $\gamma_t^* > 1$ fails on $[0, \theta)$, and `candidFirstPolicy θ` is not optimal.
- **Formalized statement**: `theorem2a_switchingCurve_iff`, `theorem2a_equilibrium_necessary` ([`SingleSwitch.lean`](Papers/arxiv_2210_11315/SingleSwitch.lean)), proving that $\gamma_t^* > 1$ for all $t \in [0, \theta)$ holds if and only if $\eta(\theta) \le \lambda$ (note that $\eta(\theta) \le \lambda$ also implies $\gamma_0^* > 1$).

---

### 4. Theorems 3a, 3b, Corollary (`lines 535–550`), and Corollary 5 (Downstream State Variation)

- **Source location**: Section 2 (`lines 484–550`) and Appendix B (`lines 2175–2355`).
- **Note**: The Appendix B derivation (`lines 2178–2185`) isolates the variation with respect to $\theta_i$ to the two adjacent intervals $[\theta_{i-1}, \theta_{i+1}]$, writing $I(\pi)/\beta = \sum_{i=1}^n I_i(\pi, \theta_i)/\beta$ and treating $\tilde{\gamma}$ as independent of earlier switches. Shifting $\theta_i$ also alters $\gamma_{\theta_j}$ (and hence $\bar\kappa_j = \kappa \gamma_{\theta_j}$) on every subsequent candid interval $[\theta_j, \theta_{j+1})$ for $j > i$, contributing an extra downstream variation term whenever $i < n$. At the final switch $i = n$ ($\theta_{n+1} = 1$), no downstream candid intervals exist and the unadjusted Theorem 3a/3b equations are exact; for $i < n$, interior switches of globally maximizing alternating policies satisfy the full variational derivative rather than the unadjusted Theorem 3a/3b equations, and Corollary 5's collapse $\theta_3 = \theta_2$ applies to the truncated local two-interval objective rather than global maximizers of `(obj-2)`.
- **Lean counterexample**: `Papers.arxiv_2210_11315.theorem3_candidFirst_two_switch_counterexample` ([`Counterexamples.lean`](Papers/arxiv_2210_11315/Counterexamples.lean)): for $\sigma = 4$, $\lambda = 4/5$, $\alpha = 2$, $\beta = 5$ ($\kappa = 3/5$), satisfying $(1 + \lambda h(0))^{-1} < \kappa < e^{-\lambda g(1)}$, there exists an interior 2-switch candid-first policy $0 < \theta_1 < \theta_2 < 1$ maximizing `(obj-2)` over all 2-switch candid-first alternating policies whose switches are stationary for `(obj-2)` yet satisfy $\kappa < e^{-\lambda g(\theta_1)}$ (not $e^{-\lambda g(\theta_1)} = \kappa$) and $\theta_2 \ne \theta_1$.
- **Amended / scoped formulation**: `hasDerivAt_objective2_alternatingPolicy_update`, `hasDerivAt_objective2_alternatingPolicy_piecewiseKappa`, `theorem3_final_switch_iff`, `theorem3_piecewiseKappa_final_switch_iff`, `theorem3_local_stationarity`, and `corollary5_local_collapse` ([`MultiSwitch.lean`](Papers/arxiv_2210_11315/MultiSwitch.lean)).

---

### 5. Lemma 3 Endpoint Bound ($\eta(\theta_1)$ vs. $\eta(0)$)

- **Source location**: Section 6, Lemma 3 (`lines 1480–1488`) and Appendix B, Proof of Lemma 3 (`lines 2571–2624`).
- **Note**: In the proof of Lemma 3, the inequality $h(t)e^{\lambda g(t)} > h(\theta_1)e^{\lambda g(\theta_1)}$ for $t \in [0, \theta_1)$ is deduced from $\gamma_t > \gamma_t^*$ on $[0, \theta_1)$ and $\gamma_{\theta_1} = \gamma_{\theta_1}^*$. The proof then asserts (`lines 2611–2624`) that $h(t)e^{\lambda g(t)}$ must decrease on $[0, \theta_1]$ and takes the bound at $t = 0$, $\lambda < \eta(0) = -h'(0)/h(0)^2$. Since $\eta(t) = -h'(t)/h(t)^2$ is strictly increasing on $[0, 1)$, $\lambda < \eta(0)$ is sufficient for decrease on $[0, \theta_1]$ (and implies the weaker necessity bound $\lambda < \eta(\theta_1)$), whereas $\gamma_t > \gamma_t^*$ on $[0, \theta_1)$ and $\gamma_{\theta_1} = \gamma_{\theta_1}^*$ do not imply $\lambda < \eta(0)$ when $h(t)e^{\lambda g(t)}$ increases near $0$ while remaining above $h(\theta_1)e^{\lambda g(\theta_1)}$; what always follows is the sharp endpoint bound $\lambda < \eta(\theta_1)$.
- **Lean counterexample**: `Papers.arxiv_2210_11315.lemma3_proof_step_counterexample` ([`Counterexamples.lean`](Papers/arxiv_2210_11315/Counterexamples.lean)): for $\sigma = 4$, $\lambda = 1/2$, $\theta_1 = 1/2$, $\theta_2 = 3/4$, $\beta = 1$, $\kappa = (1 + \frac{1}{8}h(1/2))^{-1}$, the 2-switch sparing-first policy satisfies $\gamma_t^* < \gamma_t$ strictly on $[0, \theta_1)$ and $\gamma_{\theta_1} = \gamma_{\theta_1}^*$, while $\eta(0) < \lambda < \eta(\theta_1)$.
- **Formalized statement**: `lemma3_repaired` ([`SparingImpossibility.lean`](Papers/arxiv_2210_11315/SparingImpossibility.lean)), proving $\lambda < \eta(\theta_1)$, which directly yields unconditional analytical impossibility of optimal sparing-first multi-switching for $n = 2$ and all $n \ge 2$ (`sparingFirst_two_switch_impossible`, `sparingFirst_multi_switch_impossible`).

---

### 6. Proposition A Lower Bound on $\lambda$ at $\bar\theta = T_{\kappa, \lambda}^{-1}(1)$

- **Source location**: Section 6, Proposition A (`lines 1563–1577`) and Appendix B, Proof of Proposition A (`lines 2626–2674`).
- **Note**: Proposition A requires
  $$\lambda > (\kappa^{-1} - 1)\max\left\{\frac{|h'(1)|}{h(\bar\theta)^2}, \frac{1}{h(0)}\right\}$$
  where $\bar\theta$ is defined (`lines 2634–2635`) as the unique solution to $T_{\kappa,\lambda}(\bar\theta) = \bar\theta + (\kappa^{-1} - 1)/(\lambda h(\bar\theta)) = 1$, i.e., $\lambda(1 - \bar\theta)h(\bar\theta) = \kappa^{-1} - 1$. However, since $h(1) = 0$ and $h$ is strictly concave on $[0, 1]$, the mean-value theorem gives $h(\bar\theta) < (1 - \bar\theta)|h'(1)|$, which multiplies out to $\lambda < (\kappa^{-1} - 1)|h'(1)|/h(\bar\theta)^2$. Thus the printed lower bound on $\lambda$ cannot hold at $\bar\theta$.
- **Lean counterexample**: `Papers.arxiv_2210_11315.propositionA_printed_hypothesis_unsatisfiable` ([`Counterexamples.lean`](Papers/arxiv_2210_11315/Counterexamples.lean)) proves that for all $\sigma > 0$, $\kappa \in (0, 1)$, $\lambda > 0$, and $\bar\theta \in (0, 1)$ solving $\bar\theta + (\kappa^{-1}-1)/(\lambda h(\bar\theta)) = 1$, one necessarily has $\lambda < (\kappa^{-1}-1)|h'(1)|/h(\bar\theta)^2$.
- **Formalized statement**: `propositionA_repaired` ([`SparingImpossibility.lean`](Papers/arxiv_2210_11315/SparingImpossibility.lean)) replaces $\bar\theta$ by any interior cutoff $\theta_0 \in (0, 1)$ satisfying $(\kappa^{-1} - 1)/((1 - \theta_0)h(\theta_0)) \le \lambda$ and $(\kappa^{-1} - 1)|h'(1)|/h(\theta_0)^2 < \lambda$, establishing the conclusion for all $\theta \in [0, \theta_0]$. Joint non-vacuity of these hypotheses is witnessed by `propositionA_repaired_inhabited` at $(\sigma, \kappa, \lambda, \theta_0) = (2, 1/10, 200, 1/10)$.

---

### 7. Example 3 Stated Volatility Parameter ($\sigma = 2$ vs. $\sigma = 4$)

- **Source location**: Section 4.3, Example 3 (`lines 1006–1009`).
- **Note**: Example 3 lists $\theta_1 = 0.175$, $\kappa = 0.594$ on $[0, \theta_1)$, $\lambda = 3.2$, and $\sigma = 2$. At $\sigma = 2$, $h(0) = 2\Phi(1) - 1 < 0.71$, so $g(0.175) < 0.175 \cdot 0.71$ and $e^{-3.2 g(0.175)} > 2/3 > 0.594$. (The quoted switching parameters match $\sigma = 4$, as in Examples 1–2.)
- **Lean verification**: `Papers.arxiv_2210_11315.example3_sigma2_mismatch` ([`Counterexamples.lean`](Papers/arxiv_2210_11315/Counterexamples.lean)).

## Source & Attribution

- **Title**: *The Kind of Silence: Managing a Reputation for Voluntary Disclosure in Financial Markets*
- **Author(s)**: Miles B. Gietzmann, Adam J. Ostaszewski
- **Copyright**: Copyright © 2022–2023 Miles B. Gietzmann, Adam J. Ostaszewski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.11315 (`arXiv:2210.11315v2`, 2023-02-23; v1 2022-10-20); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization compiles **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

Every compiled mathematical definition, lemma, proposition, theorem, and corollary across Sections 2–6 and Appendices A–B of `arXiv:2210.11315v2` is formalized, subject to the following explicit scope and mathematical refinements:

- **Continuous-time Poisson limit**: Section 3.2 derives the continuous-time protective-put rate ODE `(cont-eq)` directly as the $s \searrow t$ Poisson arrival limit of discrete Black–Scholes protective-put expectations (`tendsto_lognormal_protectivePut`, `tendsto_discreteLimit_protectivePut` in [DiscreteThreshold.lean](Papers/arxiv_2210_11315/DiscreteThreshold.lean)), leading into the deterministic Pontryagin optimal control formulation on $[0, 1]$ (`ControlModel.lean`) rather than constructing an ambient filtered continuous-time Poisson probability space.
- **Analytical multi-switch impossibility**: Section 6 discusses heuristic numerical evidence that $T(0) < 0$ rules out a second switch in constant-$\kappa$ sparing-first equilibria. Using the repaired sharp Lemma 3 (`lemma3_repaired`) and Proposition B (`propositionB_equil`), [SparingImpossibility.lean](Papers/arxiv_2210_11315/SparingImpossibility.lean) establishes unconditional analytical impossibility of optimal sparing-first alternating policies for $n = 2$ and all $n \ge 2$ (`sparingFirst_two_switch_impossible`, `sparingFirst_multi_switch_impossible`).
- **Numerical illustrations (`Examples 1–2`)**: Section 4.1–4.2 (`lines 914–994`, Figures 2a–2b and 3) presents numerical plots of single-switching equilibrium coexistence (alongside Figures 1 and 4–6 in the arXiv TeX source archive). The underlying equilibrium, coexistence, and monotonicity theorems are proved symbolically in [SingleSwitch.lean](Papers/arxiv_2210_11315/SingleSwitch.lean), and Example 3's parameter mismatch is checked in [Counterexamples.lean](Papers/arxiv_2210_11315/Counterexamples.lean).
- **Scoped and amended statements**: Certain equations and hypotheses in `arXiv:2210.11315v2` require adjusted statements (`(cond)`/`(cond-π)` denominator factor $q$, necessity-only scope for Proposition 1, $\eta(\theta) \le \lambda$ in Theorem 2a, full downstream variation vs. final-switch / local-pair scope in Theorem 3a/3b & Corollary 5, sharp $\eta(\theta_1)$ bound in Lemma 3, and cutoff $\theta_0 < T_{\kappa,\lambda}^{-1}(1)$ in Proposition A). Each discrepancy, its compiling counterexample on genuine model carriers, and its amended theorem are documented in `## Formalization Notes` and proved in [Counterexamples.lean](Papers/arxiv_2210_11315/Counterexamples.lean).

## Upstream Canonical Carriers Reused

- `TauCeti.Probability.Distributions.Gaussian.Smooth` (`stdNormCDF`, Gaussian PDF/CDF derivatives)
- `PaperLib.Probability.GaussianTail.MillsRatio` (Gaussian upper/lower tail inequalities `gaussianQ`, `gaussianQ_lt_mitrinovic`, `two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ`)
- `TauCeti.Probability.Finance.BlackScholes.Basic` (`TauCeti.BlackScholes.riskNeutralPrice_put`)
- `PaperLib.Optimization.Control.MaximumPrinciple.Basic` (`Dynamics.pontryaginHamiltonian`, `Dynamics.IsPiecewiseAdmissibleProcess`, `TauCeti.IsPiecewiseC1On`)

## Module Overview

1. [`DiscountKernel.lean`](Papers/arxiv_2210_11315/DiscountKernel.lean) — Protective-put kernel $h(t) = 2\Phi(\sigma(1-t)/2)-1$, derivatives, strict concavity, cumulative integral $g(t)$, Appendix B.1 closed form, hazard-curvature ratio $\eta(t) = -h'(t)/h(t)^2$, and unimodality of $h(t)e^{\lambda g(t)}$.
2. [`DiscreteThreshold.lean`](Papers/arxiv_2210_11315/DiscreteThreshold.lean) — Discrete non-disclosure valuation `nonDisclosureVal`, Dye indifference equivalence, Section 3 (i) Minimum Principle, Black–Scholes put pricing, and continuous-time Poisson limit.
3. [`ControlModel.lean`](Papers/arxiv_2210_11315/ControlModel.lean) — Piecewise-deterministic trajectory, rescaled control state $\gamma^\pi$, `(obj-1)`/`(obj-2)` equivalence, normal Pontryagin Hamiltonian, co-state $\mu_t$, switching curve $\gamma^*_t$, Proposition 3, and Corollary 4.
4. [`BaselinePolicies.lean`](Papers/arxiv_2210_11315/BaselinePolicies.lean) — Proposition 2 (co-state ODEs, monotonicity, $\lambda$-sensitivity, dichotomy), Corollary 1, and Corollary 2 / Qualitative Corollary ($\pi \equiv 0$ optimality for small $\lambda$).
5. [`PontryaginAnalysis.lean`](Papers/arxiv_2210_11315/PontryaginAnalysis.lean) — Convex spike variations, Proposition 1 (necessary condition for `(obj-1)` and `(obj-2)`), Qualitative Corollary, and Non-mixing Theorem (Theorems 1S and 1).
6. [`SingleSwitch.lean`](Papers/arxiv_2210_11315/SingleSwitch.lean) — Candid-first (`0 → 1`) and sparing-first (`1 → 0`) policies, Lemmas 2a/2b, Theorems 2a/2b (unique switching location, switching-curve domination equivalence, Pontryagin necessity, Remark monotonicity bounds, comparative statics $\theta'(\lambda)$), and coexistence threshold $\lambda_{\mathrm{crit}}$.
7. [`AlternatingPolicies.lean`](Papers/arxiv_2210_11315/AlternatingPolicies.lean) — General $n$-switch alternating policies, Lemma 4 trajectory formulas, monotonicity of $\bar\kappa_i$, reduced objective sum (constant and piecewise-constant $\kappa$), and certainty-equivalent $\kappa$.
8. [`MultiSwitch.lean`](Papers/arxiv_2210_11315/MultiSwitch.lean) — Exact full variational derivative of `(obj-2)`, scoped final-switch Theorem 3a/3b (constant and piecewise-constant $\kappa$), truncated local-pair Theorem 3a/3b & Corollary 5 collapse, and Proposition B (`equil`).
9. [`SparingImpossibility.lean`](Papers/arxiv_2210_11315/SparingImpossibility.lean) — Amended Lemma 3, analytical impossibility of optimal sparing-first multi-switching ($n = 2$ and $n \ge 2$), amended Proposition A, killing threshold $\bar\theta_1$, and Lemma 5 (Lemma on killing).
10. [`Counterexamples.lean`](Papers/arxiv_2210_11315/Counterexamples.lean) — Compiling counterexamples for `(cond-π)`, Proposition 1 sufficiency, Theorem 2a existence bound, Theorem 3a/3b & Corollary 5 interior switches, Lemma 3 proof step, Proposition A unsatisfiability at $\bar\theta$, Example 3 parameter check, and non-vacuity witness for `propositionA_repaired`.

## Section-to-Module Mapping (`arXiv:2210.11315v2`)

| Paper Section / Result | Source Lines | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| §2, §3.4 Theorem 1 (Non-mixing) | `313–316` | `PontryaginAnalysis.lean`: `theorem1_nonmixing`, `theorem1_nonmixing_objective1` |
| §2, §5 Theorem 2a & Remark | `352–392, 1264–1310` | `SingleSwitch.lean`: `theorem2a_unique_location`, `theorem2a_switchingCurve_iff`, `theorem2a_existence_bounds_monotone`, `theorem2a_equilibrium_necessary`, `theorem2a_comparative_statics` |
| §2, §5 Theorem 2b (Sparing-first) | `406–441, 1404–1454` | `SingleSwitch.lean`: `theorem2b_unique_location`, `theorem2b_switchingCurve_iff`, `theorem2b_equilibrium_necessary`, `theorem2b_comparative_statics` |
| §2 Coexistence $\lambda_{\mathrm{crit}}$ | `444–464` | `SingleSwitch.lean`: `coexistence_lambda_crit` |
| §2, §5 Qualitative Corollary & Cor. 2 | `470–473, 1112–1139` | `BaselinePolicies.lean`: `qualitative_corollary_always_candid`, `corollary2_candid_optimal_small_lambda` |
| §2, App. B Theorems 3a/3b & Cor. 5 | `484–550, 2175–2422` | `MultiSwitch.lean`: `hasDerivAt_objective2_alternatingPolicy_update`, `theorem3_final_switch_iff`, `theorem3_piecewiseKappa_final_switch_iff`, `theorem3_local_stationarity`, `corollary5_local_collapse` |
| §3 (i)–(iii), §3.1–3.2 Dye & Black–Scholes | `588–733` | `DiscreteThreshold.lean`: `nonDisclosureVal`, `minimum_principle_nonDisclosureVal`, `strictMin_nonDisclosureVal`, `dyeThreshold_iff_put`, `dyeThreshold_eq_riskNeutral`, `lognormal_protectivePut_eq`, `tendsto_discreteLimit_protectivePut` |
| §3.3 Objectives `(obj-1)` & `(obj-2)` | `751–809` | `ControlModel.lean`: `controlState`, `sparingState`, `objective1`, `objective2`, `objective1_eq_objective2` |
| §3.4 Proposition 1 & Qualitative Cor. | `821–895` | `PontryaginAnalysis.lean`: `proposition1_necessary`, `proposition1_necessary_objective1`, `qualitative_corollary_threshold` |
| §4.1–4.3 Examples 1–3 & Cert. Eq. $\kappa$ | `914–1020` | `AlternatingPolicies.lean`: `certaintyEquivalent_kappa_exists`; `Counterexamples.lean`: `example3_sigma2_mismatch` (Examples 1–2 numerical plots noted in Scope) |
| §5 Proposition 2 & Corollary 1 | `1033–1111` | `BaselinePolicies.lean`: `proposition2_*`, `corollary1_final_*` |
| §5 Lemma 1, App. B.1 $g(t)$ | `1147–1164, 1910–1948` | `DiscountKernel.lean`: `lemma1_discountH`, `discountG_eq_closedForm`, `discountG_one_eq_closedForm` |
| §5 Lemmas 2a & 2b | `1177–1256, 1337–1398` | `SingleSwitch.lean`: `lemma2a_*`, `lemma2b_*` |
| §6, App. B Lemma 3 & Impossibility | `1480–1526, 2571–2624` | `SparingImpossibility.lean`: `lemma3_repaired`, `sparingFirst_two_switch_impossible`, `sparingFirst_multi_switch_impossible` |
| §6, App. B Proposition A | `1563–1577, 2626–2674` | `SparingImpossibility.lean`: `propositionA_repaired` |
| §6, App. B Proposition B (`equil`) | `1621–1629, 2676–2763` | `MultiSwitch.lean`: `propositionB_equil` |
| App. A Prop. 3, Cor. 4, Theorem 1S | `1745–1906` | `ControlModel.lean`: `proposition3_costate_nonpos`, `corollary4_costate_bound`; `PontryaginAnalysis.lean`: `theorem1S_*` |
| App. B Lemma 4 & Lemma 5 (killing) | `1985–2169, 2441–2569` | `AlternatingPolicies.lean`: `lemma4_*`; `SparingImpossibility.lean`: `existsUnique_killingThreshold`, `lemma5_killing` |
| Discrepancy witnesses & checks | `651–682, 869–885, 1009, ...` | `DiscreteThreshold.lean`: `printed_cond_eq_counterexample`; `Counterexamples.lean` |
