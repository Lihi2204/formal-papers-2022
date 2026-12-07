# Online Saddle Point Tracking with Decision-Dependent Data (`arXiv:2212.02693v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of time-varying stochastic saddle point problems with decision-dependent distributions and online primal-dual equilibrium tracking algorithms.

## Formalization Notes

Source reference: Killian Wood and Emiliano Dall'Anese, *Online Saddle Point Tracking with Decision-Dependent Data*, `arXiv:2212.02693v1` (submitted 2022-12-05).

Each item below documents a discrepancy between the stated conditions or constants in the preprint and what holds universally, accompanied by a compiling Lean 4 counterexample on genuine mathematical objects satisfying all stated and standing hypotheses of the paper, together with an amended statement.

### 1. Theorem 2.1 — Missing $w$-regularity in Existence of Equilibrium Points

- **Source location**: Section 2, Theorem 2.1.
- **Note**: Theorem 2.1 assumes convexity in $x$, concavity in $y$, continuity of $(x,y) \mapsto f_t(x,y,w)$ for each fixed $w$, compact convex constraint sets $\mathcal{X}_t, \mathcal{Y}_t$, and $W_1$-continuity of $D_t : \mathcal{Z} \to (\mathcal{P}(M), W_1)$, with no continuity or growth condition on $w \mapsto f_t(x,y,w)$. Because $W_1$-convergence controls expectations only of Lipschitz (or linearly bounded) functions of $w$, a quadratic growth term in $w$ allows $\mathbb{E}_{w \sim D_t(z')}[f_t(x,y,w)]$ to be discontinuous in $z'$ even when $D_t$ is $W_1$-Lipschitz and every $D_t(z')$ has finite first moment. Consequently, the repeated retraining correspondence can have a non-closed graph and admit no equilibrium points.
- **Counterexample (`Equilibrium.lean`)**: `Papers.arxiv_2212_02693.exists_counterexample_thm_existence` constructs $\mathcal{X} = \mathcal{Y} = [0,1] \subseteq \mathbb{R}$, the $C^\infty$ $2$-strongly convex–concave kernel
  $$f(x, y, w) = x^2 - y^2 - x w^2,$$
  and the $3$-$W_1$-Lipschitz (hence $W_1$-continuous) finite-first-moment distributional map
  $$D(x, y) = \begin{cases} \delta_0, & r(x) = 0, \\ (1 - r(x)^2)\delta_0 + r(x)^2 \delta_{1/r(x)}, & r(x) > 0, \end{cases} \qquad r(x) := \min(|x - \tfrac{1}{2}|, \tfrac{1}{2}),$$
  for which $w \mapsto f(x, y, w)$ is integrable against every $D(z')$ and $\mathbb{E}_{w \sim D(x,y)}[w^2] = \mathbf{1}_{x \neq 1/2}$. At $x = 1/2$ the minimax optimum requires $x = 0$, while for $x \neq 1/2$ it requires $x = 1/2$, so no equilibrium point exists.
- **Amended statement (`Equilibrium.lean`)**: `Papers.arxiv_2212_02693.nonempty_and_isCompact_equilibriumPoints` adds a uniform $w$-Lipschitz bound $|f(x,y,w_1) - f(x,y,w_2)| \le L_w \, d(w_1, w_2)$ on $\mathcal{X} \times \mathcal{Y}$ (matching the Lipschitz-gradient philosophy of Assumption 2), under which $\mathbb{E}_{w \sim D(z')}[f(x,y,w)]$ is jointly continuous and Kakutani's fixed-point theorem yields a nonempty, compact set of equilibrium points.

### 2. Lemma 3.4 — Moment-to-Tail Constant `(2e/θ)^θ` for `θ > 2e log 2`

- **Source location**: Section 3.2, Lemma 3.4.
- **Note**: Lemma 3.4 states that if the moment condition (c2) $\|z\|_k \le \nu_2 k^\theta$ holds for all $k \ge 1$ and $\theta, \nu_2 > 0$, then the tail bound (c1) $\mathbb{P}(|z| \ge \epsilon) \le 2\exp(-(\epsilon/\nu_1)^{1/\theta})$ holds for all $\epsilon > 0$ with $\nu_1 = (2e/\theta)^\theta \nu_2$. Whenever $\theta > 2e\log 2$, one has $2\exp(-\theta/(2e)) < 1$. Testing a symmetric zero-mean Rademacher random variable $\xi \in \{\pm 1\}$ (for which $|\xi| \equiv 1$ and $\|\xi\|_p = 1 \le 1 \cdot p^\theta$ for all real $p \ge 1$, hence $\nu_2 = 1$) at $\epsilon = 1$ gives $\mathbb{P}(|\xi| \ge 1) = 1 > 2\exp(-\theta/(2e)) = 2\exp(-(1/\nu_1)^{1/\theta})$. (Minor notation note: in the printed statement of Lemma 3.4(c1), the closing parenthesis is placed inside the exponent, reading `(-\left(\epsilon/\nu_{1})\right)^{1/\theta}` instead of `(-(\epsilon/\nu_{1})^{1/\theta})`.)
- **Counterexample (`SubWeibull.lean`)**: `Papers.arxiv_2212_02693.exists_counterexample_subWeibull_tail_const` proves for every $\theta > 2e\log 2$ that a non-constant zero-mean Rademacher variable $\xi : \mathrm{Bool} \to \mathbb{R}$ under the fair-coin probability measure $\mu = \tfrac{1}{2}\delta_{\mathrm{true}} + \tfrac{1}{2}\delta_{\mathrm{false}}$ satisfies `IsSubWeibull ξ μ θ 1` while violating `IsSubWeibullTail ξ μ θ ((2 * Real.exp 1 / θ) ^ θ * 1)` at $\epsilon = 1$.
- **Amended statement (`SubWeibull.lean`)**: `Papers.arxiv_2212_02693.isSubWeibullTail_of_isSubWeibull_of_le` verifies the literal constant `(2e/θ)^θ` on the range $0 < \theta \le 2e\log 2$, while `Papers.arxiv_2212_02693.isSubWeibullTail_of_isSubWeibull` proves the sharp bound for all $\theta > 0$ using `Papers.arxiv_2212_02693.subWeibullConst θ := (max (2 * Real.exp 1 / θ) (1 / Real.log 2)) ^ θ`.

### 3. Theorem 3.3(2) — High-Probability Tracking Constant `c(θ) = (2e/θ)^θ` for `θ > 2e log 2`

- **Source location**: Section 3.2, Theorem 3.3(2) / Eq. (13).
- **Note**: Theorem 3.3(2) directly applies Lemma 3.4 with $c(\theta) = (2e/\theta)^\theta$ for arbitrary $\theta > 0$. Because $2e\log 2 / \theta < 1$ whenever $\theta > 2e\log 2$, choosing $\delta \in (0, 1)$ sufficiently close to $1$ makes $c(\theta) \log^\theta(2/\delta) < 1 - \alpha$ for an explicit step size $\eta = 1 - \alpha^2 \in (0, 1)$, causing the stated high-probability radius to drop strictly below the exact single-step error $\eta$ produced by an unbiased single-sample stochastic gradient estimator $H_t(\omega, z) = g_t(z, w_1(\omega))$ with symmetric Rademacher data $w_1 \sim D_t(z) = \tfrac{1}{2}\delta_1 + \tfrac{1}{2}\delta_{-1}$.
- **Counterexample (`StochasticTracking.lean`)**: `Papers.arxiv_2212_02693.exists_counterexample_thm_stochastic_high_prob` constructs for every $\theta > 2e\log 2$ a time-invariant strongly convex–concave quadratic problem $f_t(x, y, w) = \tfrac{1}{2}x^2 - \tfrac{1}{2}y^2 - x w$ ($\gamma = 1$, $L = 1$, $\varepsilon = 0$, $D_t(z) = \tfrac{1}{2}\delta_1 + \tfrac{1}{2}\delta_{-1}$, $\bar{z}_t = 0$, $z_0 = 0$) with the unbiased single-sample stochastic gradient oracle $H_t(\omega, z) = g_t(z, \pm 1)$ on the fair-coin space `Bool` (`ν = 1`) satisfying Assumptions 1–6 and a valid step size $\eta$ and $\delta \in (0, 1)$ such that the literal event from Theorem 3.3(2) / Eq. (13) at $t = 1$ is empty and hence has probability $0 < 1 - \delta$.
- **Amended statement (`StochasticTracking.lean`)**: `Papers.arxiv_2212_02693.measureReal_norm_stochasticPrimalDualSeq_sub_le_of_le` establishes the literal statement with $c(\theta) = (2e/\theta)^\theta$ for $0 < \theta \le 2e\log 2$, while `Papers.arxiv_2212_02693.measureReal_norm_stochasticPrimalDualSeq_sub_le` establishes the sharp high-probability bound for all $\theta > 0$ using `Papers.arxiv_2212_02693.subWeibullConst θ`.

## Source & Attribution

- **Title**: *Online Saddle Point Tracking with Decision-Dependent Data*
- **Authors**: Killian Wood, Emiliano Dall'Anese
- **Copyright**: Copyright © 2022 Killian Wood and Emiliano Dall'Anese (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2212.02693v1](https://arxiv.org/abs/2212.02693v1) (`arXiv:2212.02693v1`, submitted 2022-12-05)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint is provided without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2212_02693.lean`, `Papers/arxiv_2212_02693/*.lean`, and `README.md`) is an AI-generated adaptation translating the source definitions, theorems, and proofs into Lean 4, together with explicit counterexamples and sharp repairs for three statement discrepancies documented in [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Scope**: Covers all formalizable definitions, assumptions, lemmas, propositions, and theorems in `arXiv:2212.02693v1` (Sections 1–3, plus the EV charging market model of Sections 1 and 4), verified using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Statement Repairs**: Theorem 2.1 adds a uniform $w$-Lipschitz hypothesis to restore continuity of the expected objective under $W_1$ convergence; Lemma 3.4 and Theorem 3.3(2) use the sharp tail constant `Papers.arxiv_2212_02693.subWeibullConst θ = (max (2e/θ) (1 / log 2)) ^ θ` for all $\theta > 0$ and retain the paper's literal $(2e/\theta)^\theta$ bound on $0 < \theta \le 2e\log 2$. Each discrepancy has a compiling Lean counterexample in [Formalization Notes](#formalization-notes).
- **Section 4 Numerical Experiments**: Numerical simulations and plots driven by external NREL electricity-demand files are outside the formal scope; however, the general $n$-region EV charging market objective, location-scale distributional map, $W_1$-sensitivity, and a concrete $n = 3$ Section 4 instantiation are formalized in `ChargingMarket.lean` and shown to satisfy all hypotheses of Theorems 2.1, 2.2, 3.2, and 3.3 jointly. Note that in Eq. (2), unit charging rate matrices $\Gamma^1 = \Gamma^2 = I$ yield $\|\Gamma^1 x\|^2 - \|\Gamma^2 y\|^2 = \|x\|^2 - \|y\|^2$, which is $2$-strongly convex–concave ($\gamma = 2$) and has $2$-Lipschitz saddle gradient ($L = 2$), differing by a factor of $2$ from the Section 4 prose remark calling $G_t$ $1$-strongly monotone and $1$-Lipschitz.

## Module Structure & Result Mapping

| Source Item | Location | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Expected saddle objective (Eq. (1)) | Sec. 1 | `Basic.lean` | `Papers.arxiv_2212_02693.expectedObj`, `Papers.arxiv_2212_02693.saddleProdSet` |
| Definition 1 (Equilibrium Points, Eq. (5)) | Sec. 2 | `Basic.lean` | `Papers.arxiv_2212_02693.IsEquilibriumPoint`, `Papers.arxiv_2212_02693.IsEquilibriumSeq`, `Papers.arxiv_2212_02693.isEquilibriumPoint_iff_isSaddlePointOn`, `Papers.arxiv_2212_02693.isEquilibriumPoint_iff_isVariationalInequalitySol` |
| Theorem 2.1 (Existence of Equilibrium Points) | Sec. 2 | `Equilibrium.lean` | `Papers.arxiv_2212_02693.nonempty_and_isCompact_equilibriumPoints` (repaired), `Papers.arxiv_2212_02693.exists_counterexample_thm_existence` |
| Assumptions 1–3 | Sec. 2.1 | `Basic.lean` | `Papers.arxiv_2212_02693.IsStronglyConvexConcave`, `Papers.arxiv_2212_02693.IsJointlySmoothSaddleGrad`, `Performative.IsEpsilonSensitive` |
| Assumption 4 | Sec. 2.1 | `Basic.lean`, `Equilibrium.lean` | Compact convex sets `X`, `Y` (`IsCompact`, `Convex ℝ`, `.Nonempty`) |
| Assumption 5 (Bounded Drift) | Sec. 2.1 | `Tracking.lean` | `Papers.arxiv_2212_02693.BoundedDrift` |
| Theorem 2.2 (Equilibrium Point Uniqueness) | Sec. 2.1 | `Equilibrium.lean` | `Papers.arxiv_2212_02693.existsUnique_isEquilibriumPoint` |
| Decoupled gradient (Eq. (6)) & Lemma 2.3 | Sec. 2.1 | `Basic.lean` | `Papers.arxiv_2212_02693.saddleGrad`, `Papers.arxiv_2212_02693.decoupledGrad`, `Papers.arxiv_2212_02693.gradMap`, `Papers.arxiv_2212_02693.decoupledGrad_lipschitz_dist`, `Papers.arxiv_2212_02693.isStronglyMonotoneOperatorOn_gradMap`, `Papers.arxiv_2212_02693.gradMap_lipschitz` |
| Conceptual map (Eq. (7)) | Sec. 3.1 | `Tracking.lean` | `Papers.arxiv_2212_02693.primalDualMap`, `Papers.arxiv_2212_02693.primalDualSeq` |
| Proposition 3.1 (Fixed Point Characterization) | Sec. 3.1 | `Tracking.lean` | `Papers.arxiv_2212_02693.isEquilibriumPoint_iff_eq_primalDualMap` |
| Theorem 3.2 (Primal-Dual Tracking, Eqs. (8)–(9)) | Sec. 3.1 | `Tracking.lean` | `Papers.arxiv_2212_02693.norm_primalDualSeq_sub_le`, `Papers.arxiv_2212_02693.limsup_norm_primalDualSeq_sub_le` |
| Stochastic estimator (Eq. (10)) & algorithm (Eq. (11)) | Sec. 3.2 | `StochasticTracking.lean` | `Papers.arxiv_2212_02693.empiricalBatchGrad`, `Papers.arxiv_2212_02693.stochasticPrimalDualMap`, `Papers.arxiv_2212_02693.stochasticPrimalDualSeq`, `Papers.arxiv_2212_02693.measurable_stochasticPrimalDualSeq` |
| Definition 2 (Sub-Weibull Random Variable) | Sec. 3.2 | `SubWeibull.lean` | `Papers.arxiv_2212_02693.IsSubWeibull` |
| Assumption 6 (Stochastic Framework) | Sec. 3.2 | `StochasticTracking.lean` | `Papers.arxiv_2212_02693.IsSubWeibullGradError` |
| Theorem 3.3(1) (Expectation Bound, Eq. (12)) | Sec. 3.2 | `StochasticTracking.lean` | `Papers.arxiv_2212_02693.integral_norm_stochasticPrimalDualSeq_sub_le` |
| Theorem 3.3(2) (High-Probability Bound, Eq. (13)) | Sec. 3.2 | `StochasticTracking.lean` | `Papers.arxiv_2212_02693.measureReal_norm_stochasticPrimalDualSeq_sub_le` (repaired), `Papers.arxiv_2212_02693.measureReal_norm_stochasticPrimalDualSeq_sub_le_of_le` (`θ ≤ 2e log 2`), `Papers.arxiv_2212_02693.exists_counterexample_thm_stochastic_high_prob` |
| Lemma 3.4 (Equivalent Characterizations) | Sec. 3.2 | `SubWeibull.lean` | `Papers.arxiv_2212_02693.IsSubWeibullTail`, `Papers.arxiv_2212_02693.subWeibullConst`, `Papers.arxiv_2212_02693.isSubWeibullTail_of_isSubWeibull`, `Papers.arxiv_2212_02693.isSubWeibullTail_of_isSubWeibull_of_le`, `Papers.arxiv_2212_02693.isSubWeibull_of_isSubWeibullTail`, `Papers.arxiv_2212_02693.isSubWeibull_iff_isSubWeibullTail`, `Papers.arxiv_2212_02693.exists_counterexample_subWeibull_tail_const` |
| Lemma 3.5 (Sub-Weibull Inclusion) | Sec. 3.2 | `SubWeibull.lean` | `Papers.arxiv_2212_02693.IsSubWeibull.mono` |
| Lemma 3.6 (Sub-Weibull Closure) | Sec. 3.2 | `SubWeibull.lean` | `Papers.arxiv_2212_02693.IsSubWeibull.add`, `Papers.arxiv_2212_02693.psiSubWeibull`, `Papers.arxiv_2212_02693.IsSubWeibull.mul`, `Papers.arxiv_2212_02693.IsSubWeibull.const_mul`, `Papers.arxiv_2212_02693.IsSubWeibull.finset_sum_le` |
| EV charging market (Eq. (2)) & joint non-vacuity | Secs. 1, 4 | `ChargingMarket.lean` | `Papers.arxiv_2212_02693.chargingMarketObj`, `Papers.arxiv_2212_02693.chargingMarketShiftMap`, `Papers.arxiv_2212_02693.chargingMarketDist`, `Papers.arxiv_2212_02693.evMarket_nonempty_compact_equilibriumPoints`, `Papers.arxiv_2212_02693.evMarket_existsUnique_equilibriumSeq`, `Papers.arxiv_2212_02693.evMarket_primalDual_tracking`, `Papers.arxiv_2212_02693.evMarket_stochastic_tracking` |
