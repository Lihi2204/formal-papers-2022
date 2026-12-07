# Stochastic Economic Dispatch Considering Demand Response and Endogenous Uncertainty

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms) of Nasrin Bayat, Qifeng Li, and Joon-Hyuk
Park, *"Stochastic Economic Dispatch Considering Demand Response and Endogenous Uncertainty"*
(`arXiv:2212.09160v2`).

## Formalization Notes

The notes below record verified statement discrepancies between the compiled source preprint
`conference_101719.tex` (`arXiv:2212.09160v2`) and the
formalized statements in `Papers.arxiv_2212_09160`. Routine formalization hypotheses (such as
nonnegativity of fuel cost coefficients, strict positivity of inverse-cost denominators, finite
second moments for covariances, and positive predicted model decrease in trust-region ratios) are
treated as standard standing assumptions and are not listed below.

### 1. Free Generator Index in Participation-Factor Normalization (Section II, Equation (2))

- **Source location**: `conference_101719.tex`, lines
  128–133 (`arXiv:2212.09160v2`, Equation (2)):
  $$\alpha_i = \frac{1 / a_i}{\sum_{j=1}^{N_G} 1 / a_j}, \quad 0 \le \alpha_i \le 1, \quad
  \sum_{j=1}^{N_G} \alpha_i = 1, \quad i = 1, \dots, N_G.$$
- **Note**: In the normalization equality $\sum_{j=1}^{N_G} \alpha_i = 1$, the summand carries
  the free index $i$ rather than the summation index $j$. Because $\alpha_i$ is constant with
  respect to $j$, the literal left-hand side equals $N_G \alpha_i$, which equals $1$ only when
  $a_1 = \cdots = a_{N_G}$. Under unequal generator cost coefficients, $\alpha_i$ satisfies
  $\sum_{j=1}^{N_G} \alpha_j = 1$ rather than $\sum_{j=1}^{N_G} \alpha_i = 1$.
- **Counterexample (`DispatchModel.lean`)**: `exists_sum_const_participationFactor_ne_one` exhibits
  two generators with strictly positive quadratic cost coefficients $a = (1, 2)$ whose inverse-cost
  participation factors are $\alpha_0 = 2/3$ and $\alpha_1 = 1/3$, giving
  $\sum_{j=1}^2 \alpha_0 = 4/3 \neq 1$.
- **Amended statement (`DispatchModel.lean`)**: `sum_participationFactor` proves
  $\sum_{j=1}^{N_G} \alpha_j = 1$ for every $N_G \ge 1$ and positive cost profile $a > 0$, and
  `mem_stdSimplex_participationFactor` places $\alpha$ in the standard simplex.

### 2. Double-Counted RES Variance Term in Expected Supply-Side Cost (Section II, Equation (4))

- **Source location**: `conference_101719.tex`, lines
  142–146 (`arXiv:2212.09160v2`, Equation (4)):
  $$\min\ f(P^{\mathrm{rd}}) = \mathbb{E}\!\left[C_i(P_i^G) + \sum_{i=1}^{N_G} a_i' \alpha_i^2
  + \sum_{j=1}^{N_{\mathrm{DRP}}} P_{j,\mathrm{EnU}}^{\mathrm{rd}} \pi_j^{\mathrm{DR}}\right],$$
  where $P_i^G = P_{i(\mathrm{base})}^G - \alpha_i \sum_{j=1}^{N_R} \zeta_j$ and
  $a_i' = \left(\sum_{j,k=1}^{N_R} \lambda_{(j,k)}\right) a_i$ under zero-mean RES forecast errors
  $\zeta$ with covariance matrix $\lambda$. (In addition, the printed notation $C_i(P_i^G)$
  corresponds to the system-wide sum $\sum_{i=1}^{N_G} (a_i (P_i^G)^2 + b_i P_i^G)$ from Equation
  (1).)
- **Note**: Because $P_i^G(\omega)$ already contains the stochastic linear shift
  $-\alpha_i \sum_j \zeta_j(\omega)$, taking the expectation of the quadratic cost at random
  $P_i^G(\omega)$ already produces the covariance-recourse variance term:
  $$\mathbb{E}\!\left[\sum_{i=1}^{N_G} \bigl(a_i P_i^G(\omega)^2 + b_i P_i^G(\omega)\bigr)\right]
  = \sum_{i=1}^{N_G} \bigl(a_i (P_{i(\mathrm{base})}^G)^2 + b_i P_{i(\mathrm{base})}^G\bigr)
  + \sum_{i=1}^{N_G} a_i' \alpha_i^2.$$
  Consequently, keeping the random variable $P_i^G$ inside $C_i(P_i^G)$ while simultaneously adding
  $\sum_{i=1}^{N_G} a_i' \alpha_i^2$ inside $\mathbb{E}[\cdot]$ double-counts the positive RES
  variance penalty whenever $\sum_{i=1}^{N_G} a_i' \alpha_i^2 > 0$. Equivalently, the deterministic
  quadratic term inside `expectedSupplyCost` must be evaluated at the nominal base generation
  $P_{i(\mathrm{base})}^G$ rather than random $P_i^G(\omega)$.
- **Counterexample (`DispatchModel.lean`)**: `exists_doubleCounted_eq4_ne_integral_supplyCost`
  constructs a 2-bus, 1-line, 2-generator, 1-RES, 1-DRP dispatch instance over the uniform
  two-state probability space $\Omega = \mathrm{Bool}$ satisfying every standing and operational
  assumption of Section II (positive cost coefficients $a = (1, 3)$, inverse-cost participation
  factors $\alpha = (3/4, 1/4)$, RES forecast uncertainty $r = 20\%$, zero-mean $\zeta$, exact
  covariance $\lambda$, linear demand-curve cap with $\pi^{\mathrm{RR}} < \pi^{\max}$, and full
  statewise `IsSEDDREnUStateFeasible` feasibility), for which the literal double-counted integral
  strictly exceeds the true expected supply-side cost
  $\mathbb{E}[C(P^G(\omega)) + \sum_j P_{j,\mathrm{EnU}}^{\mathrm{rd}}(\omega) \pi_j^{\mathrm{DR}}]$
  by $\sum_{i=1}^{N_G} a_i' \alpha_i^2 > 0$.
- **Amended statements (`DispatchModel.lean` and `TrustRegionDispatch.lean`)**:
  `integral_totalGenCost_resAdjustedGen` proves the exact Bochner expectation identity for quadratic
  generation cost under affine recourse, and `integral_supplyCost_eq_expectedSupplyCost` proves that
  evaluating `expectedSupplyCost` at $P_{i(\mathrm{base})}^G$ matches the true expected supply-side
  expenditure. The same nominal-base generation convention is used in `cleoSubproblemObj`
  (`TrustRegionDispatch.lean`) for Section III Equation (17) (`conference_101719.tex`, lines
  263–267), which substitutes $m_{j,k}$ into Equation (4).

## Source & Attribution

- **Title**: *Stochastic Economic Dispatch Considering Demand Response and Endogenous Uncertainty*
- **Author(s)**: Nasrin Bayat, Qifeng Li, Joon-Hyuk Park
- **Copyright**: Copyright © 2022 Nasrin Bayat, Qifeng Li, Joon-Hyuk Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.09160 (`arXiv:2212.09160v2`, submitted 2022-12-18); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers all analytical models, optimization formulations, statistical regression
derivations, and theoretical comparative properties from Sections II–IV of `arXiv:2212.09160v2` in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or
`sorry`s.

Empirical case studies on the IEEE 14-bus and IEEE 39-bus systems and runtime / standard-deviation
comparisons among CLEO, Support Vector Regression (SVR), and global linear regression reported in
Tables I–II and Figures 1–5 of Section IV are numerical simulations outside the deductive scope of
the Lean formalization; in place of large-scale numerical solver trajectories, the formalization
proves the underlying three-case separation theorems and constructs explicit finite-bus joint
feasibility and step-acceptance witnesses (`exists_multiBus_sedDrEnu_cleo_joint_witness`).

See `## Formalization Notes` for two verified formula discrepancies in
Section II Equations (2) and (4) along with standing-assumption-compliant counterexamples and
amended theorems.

## Module Structure

| Paper section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Umbrella | [`Papers/arxiv_2212_09160.lean`](Papers/arxiv_2212_09160/) | Re-exports all modules of `Papers.arxiv_2212_09160` |
| Section II (Eqs. 1–11) | [`DispatchModel.lean`](Papers/arxiv_2212_09160/DispatchModel.lean) | Quadratic fuel cost, inverse-cost participation factors and simplex optimality, RES box & affine recourse, Bochner expectation of supply cost via `ProbabilityTheory.covariance`, chance-constrained adequacy, DC-PTDF line flows, robust box generator bounds, linear demand-curve DR cap, and Eq. (2)/(4) counterexamples |
| Section III part 1 (Eqs. 12–16) | [`LocalLinearRegression.lean`](Papers/arxiv_2212_09160/LocalLinearRegression.lean) | Affine endogenous response on `EuclideanSpace ℝ (Fin nDRP)`, multi-output LLR least-squares objective bridged to `ProbabilityTheory.olsObjective` and `multipleOlsEstimate`, unconditional normal equations and zero-mean residual sum, full-rank uniqueness and recovery, empirical residual measure via `empiricalFiniteMeasure`, random surrogate `llrSurrogate`, and 2-DRP witnesses |
| Section III part 2 & Section IV (Eqs. 17–25) | [`TrustRegionDispatch.lean`](Papers/arxiv_2212_09160/TrustRegionDispatch.lean) | Random/deterministic CLEO trust-region subproblem objectives, zero-mean collapse, Cauchy–Schwarz closed-form ball minimizer, surrogate/candidate compactness and Weierstrass attainment, two-sample estimators and guarded ratio acceptance, three-case comparative theorems, Section IV demand-curve evaluation, and 4-bus 3-line 2-gen 2-RES 2-DRP joint witness |
