# Robust Risk Management via Multi-Marginal Optimal Transport (`arXiv:2211.07694v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, module system) formalization of:

> **Hamza Ennaji, Quentin Mérigot, Luca Nenna, and Brendan Pass**,
> *Robust risk management via multi-marginal optimal transport*, `arXiv:2211.07694v1` (2022).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of
Hamza Ennaji, Quentin Mérigot, Luca Nenna, and Brendan Pass, *Robust risk management via
multi-marginal optimal transport* (`arXiv:2211.07694v1`). Each entry cites the exact location in
the compiled source (`main.tex`), summarizes a machine-verified
counterexample on the canonical carriers of the paper, and states the sharp amended formulation.

---

### 1. Compatibility: 3-Cycle Product Condition vs. Index Partition (`Section 2, Definition 2`)

* **Source location**: Section 2, Definition 2 ("Compatibility", eqs. (5)–(6)) and the following
  paragraph (`main.tex` lines 168–179, `arXiv:2211.07694v1`).
* **Note**: Definition 2 states strict and weak compatibility via the 3-cycle product signs
  $\frac{\partial^2 s}{\partial x_i \partial x_j} \frac{\partial^2 s}{\partial x_k \partial x_j}
  \frac{\partial^2 s}{\partial x_k \partial x_i} > 0$ (resp. $\ge 0$ with constant pairwise
  signs) over distinct triples $i, j, k \in \{0, \dots, d\}$, and asserts in prose (line 179) that
  this allows partitioning $\{0, 1, \dots, d\} = S_+ \cup S_-$ with matching mixed-partial signs.
  * When $m = d + 1 = 2$ (two marginals), there are no triples of distinct indices, so the
    3-cycle strict compatibility condition is vacuously satisfied even by $s \equiv 0$, which
    neither induces a canonical partition nor yields a unique $s$-comonotone optimal plan.
  * When $m = d + 1 \ge 4$ in the weak case, an unbalanced signed interaction graph can satisfy
    constant pairwise signs and every 3-cycle inequality $\ge 0$ while admitting no consistent
    index partition $S_+ \cup S_-$.
* **Lean counterexamples** ([`CompatibilityReduction.lean`](Papers/arxiv_2211_07694/CompatibilityReduction.lean)):
  * For $m = 2$: `twoMarginal_zero_isTriangleStrictlyCompatibleOn` and
    `twoMarginal_zero_nonunique_sComonotoneCoupling`.
  * For $m = 4$ on $[-1, 1]^4$ with `fourCycleSurplus x = x 0 * x 1 + x 1 * x 2 + x 2 * x 3 - x 0 * x 3`:
    `isTriangleWeaklyCompatibleOn_fourCycleSurplus` (satisfies the 3-cycle weak condition),
    `not_isWeaklyCompatibleOn_fourCycleSurplus` (no compatible partition $S_+ \cup S_-$ exists),
    and `not_isOptimalMultiPlan_sComonotoneCoupling_fourCycle` (for the explicit 4-point marginal
    family `fourCycleWitnessMeasure`, `fourCyclePiStar` achieves value `2` while every
    `sComonotoneCoupling S_pos fourCycleWitnessMeasure` achieves at most `1`).
* **Formalization**: Define compatibility directly via the signed index partition $S_+ \cup S_-$
  (`IsCompatibleWrt`, `IsWeaklyCompatibleOn`, `IsStrictlyCompatibleOn` in `Defs.lean`). For
  $m \ge 3$, strict 3-cycle compatibility on a nonempty box is proved equivalent to
  `IsStrictlyCompatibleOn` (`isStrictlyCompatibleOn_iff_isTriangleStrictlyCompatibleOn`).

---

### 2. Active-Region Uniqueness in One Dimension (`Section 4, Lemma 21 and Theorem 22`)

* **Source location**: Section 4, Lemma 21 (`main.tex` lines 621–628) and Theorem 22
  (`main.tex` lines 671–673, `arXiv:2211.07694v1`).
* **Note**: Under strict coordinate monotonicity of $b$, Lemma 21 asserts that every optimal
  $(d + 1)$-marginal plan $\bar\pi$ coincides with the $s$-comonotone plan on
  $(0, \alpha(1)] \times \prod_{i=1}^d [\underline{x}_i, \overline{x}_i]$, and Theorem 22 asserts
  that every maximizing coupling $\gamma$ coincides with the $b$-comonotone coupling on
  $\prod_{i=1}^d G_i([a, 1])$, where $a = \mu_0(\{0\})$. Both uniqueness claims require two
  additional hypotheses that can fail under the stated assumptions:
  1. **Positive atoms of $\mu_0 = \alpha_\# \mathrm{Leb}_{[0,1]}$**: If $\mu_0$ has an atom at
     some $c > 0$ (e.g., $d = 2$, $\alpha \equiv 1$ so $\mu_0 = \delta_1$, $a = \mu_0(\{0\}) = 0$,
     $b(x_1, x_2) = x_1 + x_2$ on $[0, 1]^2$, and $\mu_1 = \mu_2 = \mathrm{Leb}_{[0,1]}$), then $b$
     is strictly coordinate-increasing and supermodular, yet both the comonotone coupling and the
     independent product coupling $\mu_1 \otimes \mu_2$ (and their $(d+1)$-marginal lifts) are
     optimal on all of $(0, 1] \times [0, 1]^2$.
  2. **Boundary quantile atoms of $\mu_j$ at $G_j(a)$**: Even when $\mu_0$ has no positive atoms
     (e.g., $\alpha(m) = \max(0, 2m - 1)$ with $a = \mu_0(\{0\}) = 1/2$, $d = 2$,
     $b(x_1, x_2) = x_1 + x_2$, and $\mu_1 = \mu_2 = \frac{1}{4}\delta_0 + \frac{3}{4}\delta_1$),
     we have $G_1(1/2) = G_2(1/2) = 1$ and $G_1([1/2, 1]) \times G_2([1/2, 1]) = \{(1, 1)\}$, yet
     $\gamma' = \frac{1}{4}\delta_{(0,1)} + \frac{1}{4}\delta_{(1,0)} + \frac{1}{2}\delta_{(1,1)}$
     is also optimal while placing mass $1/2 \neq 3/4$ on $\{(1, 1)\}$.
* **Lean counterexamples**:
  * Positive atom of $\mu_0$: `counterexample_positive_atom_nonunique_plan` in
    [`OneDimAssets.lean`](Papers/arxiv_2211_07694/OneDimAssets.lean).
  * Boundary quantile atom of $\mu_j$: `counterexample_boundary_atom_restrict_active` in
    [`OneDimRisk.lean`](Papers/arxiv_2211_07694/OneDimRisk.lean).
* **Formalization**: Add the hypothesis that `spectralMeasure α` has no positive atoms
  (`∀ c > 0, spectralMeasure α {c} = 0`), and restrict the active uniqueness domain either to the
  strict inequality region `(0, α 1] × ...` in `restrict_Ioi_eq_of_isOptimalMultiPlan_effectiveSurplus`
  and `activeTailBox` in `restrict_activeTailBox_eq_of_isOptimalRiskCoupling`, or equivalently
  assume the marginals have no atoms at the boundary quantiles $G_j(a)$. When `spectralMeasure α {0} = 0`
  as well, global uniqueness holds unconditionally (`eq_sComonotoneCoupling_of_isOptimalRiskCoupling`).

---

### 3. Expected Shortfall Case of Pairwise Squared Differences (`Section 4, Example 24`)

* **Source location**: Section 4, Example 24 (`main.tex` lines 694–699, `arXiv:2211.07694v1`).
* **Note**: For $b(x_1, \dots, x_d) = -\sum_{1 \le i < j \le d} (x_i - x_j)^2$, Example 24
  discusses both $\alpha \equiv 1$ (Wasserstein barycenter) and $\alpha = \alpha_{m_0}$ (Expected
  Shortfall / partial Wasserstein barycenter) and concludes: *"In both cases, since $b$ is
  supermodular the answer can be calculated explicitly by Theorem 22."* While $b$ is strictly
  supermodular so the comonotone coupling solves $\alpha \equiv 1$
  (`isOptimalRiskCoupling_const_one_negSqDiffSum`), $b$ is not coordinatewise monotone in each
  argument (for $d \ge 2$, $\partial_{x_i} b(x) = -2\sum_{j \neq i}(x_i - x_j)$ changes sign on
  any box), so Theorem 22 does not apply when $\alpha = \alpha_{m_0}$ ($0 < m_0 < 1$).
* **Lean counterexample** ([`OneDimExamples.lean`](Papers/arxiv_2211_07694/OneDimExamples.lean)):
  * `counterexample_example24_expectedShortfall_nonoptimal_comonotone`: for $d = 2$, $m_0 = 1/2$,
    `μ 0 = (1/2)(δ₀ + δ₁)` on `[0, 1]`, and `μ 1 = (1/2)(δ₁ + δ₂)` on `[1, 2]`, the
    comonotone coupling attains Expected Shortfall `-1` whereas the anti-comonotone coupling
    attains `0 > -1`, so the comonotone coupling is not optimal.
* **Formalization**: Restrict the application of Theorem 22 in Example 24 to $\alpha \equiv 1$
  (`isOptimalRiskCoupling_const_one_negSqDiffSum`), where the spectral measure is $\delta_1$ and
  the $\alpha$-integration reduces directly to $\int b\,\mathrm{d}\gamma$ without coordinatewise
  monotonicity.

---

### 4. Ray-Convexity in Higher-Dimensional Monge Concentration (`Section 5, Theorem 26`)

* **Source location**: Section 5, Theorem 26 (`main.tex` lines 739–788, `arXiv:2211.07694v1`).
* **Note**: Under compactness of $X_1, X_2 \subseteq \mathbb{R}^n$, $\mu_1 \ll \mathrm{Leb}$,
  the twist condition ($x_2 \mapsto D_{x_1} b(x_1, x_2)$ injective for each $x_1 \in X_1$),
  non-degeneracy ($\det D^2_{x_1 x_2} b \neq 0$), and the positive mixed differential condition
  $D_{x_2} b \cdot [D^2_{x_1 x_2} b]^{-1} D_{x_1} b > 0$, Theorem 26 claims that the optimal plan
  away from $\alpha = 0$ concentrates on a graph over $x_1$ and is unique when $|\{\alpha = 0\}| = 0$.
  The proof (lines 758–785) differentiates the implicit branch $\alpha \mapsto x_2(\alpha)$ solving
  $\alpha D_{x_1} b(x_1, x_2) = D u_1(x_1)$ along an interval between distinct positive active
  weights $\alpha_1 < \alpha_2$. However, even when $X_1, X_2 \subseteq \mathbb{R}^2$ are compact
  convex rectangles with nonempty interior, a smooth $b$ satisfying global twist and the positive
  mixed differential condition can map $X_2$ under $D_{x_1} b(x_1, \cdot)$ onto a curved annular
  sector whose radial rays cross an excluded gap, allowing two disconnected active branches at
  distinct spectral levels $\alpha_1 < \alpha_2$.
* **Lean counterexample** ([`HigherDimAssets.lean`](Papers/arxiv_2211_07694/HigherDimAssets.lean)):
  * `counterexample_unmodified_higherDimMonge`: constructs compact convex rectangles $X_1, X_2
    \subseteq \mathbb{R}^2$ with nonempty interior, a $C^2$ payoff $b$ satisfying global twist and
    `IsMixedDiffPos` everywhere on $X_1 \times X_2$, a strictly positive bounded normalized spectral
    function $\alpha$, marginals $\mu_1 \ll \mathrm{Leb}$ on $X_1$ and $\mu_2$ on $X_2$, and two
    distinct optimal risk couplings $\gamma_1 \neq \gamma_2$ (with $\pi_1$ putting zero mass on
    $\{\alpha = 0\}$ and $\gamma_1$ failing to concentrate on any graph over $x_1$).
* **Formalization**: Add ray-convexity of $D_{x_1} b(x_1, X_2)$ (`IsRayConvexSet (gradX1 b x₁ '' X₂)`,
  implied in particular by `Convex ℝ (gradX1 b x₁ '' X₂)`) for every $x_1 \in X_1$. Under this
  hypothesis, both graphical concentration away from $\alpha = 0$ and global uniqueness when
  `volume {m ∈ [0, 1] | α m = 0} = 0` hold (`existsUnique_isOptimalRiskCoupling_and_monge_of_isRayConvexSet`
  and `existsUnique_isOptimalRiskCoupling_and_monge_of_convex_gradImage` in
  [`HigherDimMonge.lean`](Papers/arxiv_2211_07694/HigherDimMonge.lean)).

---

### 5. Lower-Bound Integral Convergence in Weak Stability (`Section 6, Proposition 29`)

* **Source location**: Section 6, Proposition 29 (`main.tex` lines 809–814, `arXiv:2211.07694v1`).
* **Note**: Proposition 29 assumes weak convergence $\mu_i^k \to \mu_i$, uniform convergence
  $b^k \to b$ of continuous payoffs satisfying $b \le C$ and $b(x_1, \dots, x_d) \ge \sum_{i=1}^d u_i(x_i)$
  with $u_i \in L^1(\mu_i)$, and $\alpha^k \le M$ with $(\alpha^k)_\# \mathrm{Leb}_{[0,1]} \to
  \alpha_\# \mathrm{Leb}_{[0,1]}$ weakly. Weak convergence $\mu_i^k \to \mu_i$ and $u_i \in L^1(\mu_i)$
  alone do not prevent negative tail mass from escaping to infinity along the sequence $\mu_i^k$.
* **Lean counterexample** ([`StabilityWeak.lean`](Papers/arxiv_2211_07694/StabilityWeak.lean)):
  * `counterexample_prop29_unbounded_below_marginal` (using `prop29CounterexampleMarginal`):
    for $d = 1$, $X_1 = \mathbb{R}$, $b^k(x) = b(x) = u_1(x) = -|x|$, $\alpha^k = \alpha \equiv 1$,
    $\mu_1 = \delta_0$, and $\mu_1^k = (1 - (k + 2)^{-1})\delta_0 + (k + 2)^{-1}\delta_{k + 2} \to \delta_0$
    weakly, all hypotheses stated in Proposition 29 hold, yet the maximal spectral risk equals `-1`
    for every `k` and `0` in the limit.
* **Formalization**: Require each lower-bound potential $u_i$ to be continuous with convergent marginal
  integrals $\int u_i\,\mathrm{d}\mu_i^k \to \int u_i\,\mathrm{d}\mu_i$ (as in Villani, *Optimal
  Transport: Old and New*, Theorem 5.20), which holds automatically whenever $b$ is bounded below
  (`tendsto_maxSpectralRisk_and_isOptimalRiskCoupling_of_tendsto` and
  `tendsto_maxSpectralRisk_of_bddBelow` in [`StabilityWeak.lean`](Papers/arxiv_2211_07694/StabilityWeak.lean)).

---

### 6. Missing Inner Exponent in $W_p$-Lipschitz Bound (`Section 6, Proposition 32, eq. (21)`)

* **Source location**: Section 6, Proposition 32 (display equation (21),
  `main.tex` line 852, `arXiv:2211.07694v1`).
* **Note**: Display equation (21) writes the upper bound as
  $M K \bigl(\sum_i W_p(\mu_i, \nu_i)\bigr)^{1/p}$, omitting the inner exponent $p$ on each
  $W_p(\mu_i, \nu_i)$ that the authors' proof derives four lines later on line 862
  ($W_p^p(b_\# \gamma, b_\# \tilde\gamma) \le K^p \sum_i W_p(\mu_i, \nu_i)^p$).
* **Lean counterexample** ([`StabilityLipschitz.lean`](Papers/arxiv_2211_07694/StabilityLipschitz.lean)):
  * `counterexample_prop32_missing_inner_exponent`: for $d = 1$, $p = 2$, $b(x) = x_0$ on $[0, 4]$,
    $\alpha \equiv 1$ ($M = K = 1$), $\mu_0 = \delta_0$, and $\nu_0 = \delta_4$, the left-hand side
    equals `4` whereas the printed right-hand side is $4^{1/2} = 2 < 4$.
* **Formalization**: Restore the inner power $p$ on the summands, yielding the sharp Lipschitz bound
  $M K \bigl(\sum_i W_p(\mu_i, \nu_i)^p\bigr)^{1/p}$ for $1 \le p < \infty$
  (`abs_maxSpectralRisk_sub_le_wasserstein_lp` and `abs_maxSpectralRisk_sub_le_wasserstein_piLp`,
  matching eq. (21) verbatim when $p = 1$ in `abs_maxSpectralRisk_sub_le_wasserstein_one`).

---

### 7. Coordinatewise Monotonicity and $C^2$ Regularity in Convex Sum Portfolios (`Section 4, Example 25`)

* **Source location**: Section 4, Example 25 (`main.tex` lines 702–709, `arXiv:2211.07694v1`).
* **Note**: After noting that portfolio variance penalizes outcomes below as well as above
  the mean, Example 25 applies Theorem 22 (eq. (15)) to
  two classes of payoffs without assuming coordinatewise monotonicity or $C^2$ regularity:
  1. For $b(x) = \bigl|\sum_{i=1}^d x_i\bigr|^2$ and $\alpha = \alpha_{m_0}$, Example 25 asserts
     (line 706): *"Since the quadratic surplus is clearly supermodular, Theorem 22 implies that the
     worse case scenario can be computed explicitly."*
  2. More generally, Example 25 asserts (line 708): *"More generally, surplus functions of the
     form $b(x_1, \dots, x_d) = H(\sum_{i=1}^d x_i)$ for a convex function $H$ are supermodular so
     Theorem 22 applies in this setting as well"*, immediately specializing to the basket call
     option $H(z) = \max(z - K, 0)$.

  Two obstacles prevent Theorem 22 from applying directly as stated:
  * **Non-$C^2$ convex $H$**: General convex functions $H : \mathbb{R} \to \mathbb{R}$ (including
    $H(z) = \max(z - K, 0)$ whenever $K$ lies in the interior of $[\sum_i a_i, \sum_i b_i]$) need
    not be $C^2$, so $x \mapsto H(\sum_i x_i)$ need not satisfy the $C^2$ hypotheses of Definitions
    2–3 (`IsC2OnBox`).
  * **Lack of coordinatewise monotonicity on signed or non-monotone ranges**: Even when $H$ is
    $C^\infty$ and globally convex on $\mathbb{R}$, $x \mapsto H(\sum_i x_i)$ fails coordinatewise
    monotonicity whenever $H$ decreases somewhere on $[\sum_i a_i, \sum_i b_i]$ (e.g., $H(z) = z^2$
    with $\sum_i a_i < 0$, or $H(z) = -z$ on $[0, 1]^2$), so Theorem 22 does not apply and eq. (15)'s
    quantile-integral formula $\int_0^1 \alpha(m) H(\sum_{j=1}^d F_{\mu_j}^{-1}(m))\,\mathrm{d}m$
    breaks down.
* **Lean counterexamples** ([`OneDimExamples.lean`](Papers/arxiv_2211_07694/OneDimExamples.lean)):
  * `counterexample_example25_sq_sum_signed`: for $d = 2$, $m_0 = 1/2$, $\alpha = \mathrm{esSpectrum}(1/2)$,
    $X_0 = X_1 = [-2, 1]$, and $\mu_0 = \mu_1 = \frac{1}{2}(\delta_{-2} + \delta_1)$, $b(x) = (x_0 + x_1)^2$
    is strictly supermodular yet violates `IsCoordMonotoneWrt`; `sComonotoneCoupling Set.univ μ`
    remains optimal with `maxSpectralRisk = 16`, whereas eq. (15)'s quantile integral evaluates
    to `4 ≠ 16`.
  * `counterexample_example25_convex_nonmonotone`: for $d = 2$, $m_0 = 1/2$, $\alpha = \mathrm{esSpectrum}(1/2)$,
    $X_0 = X_1 = [0, 1]$, $\mu_0 = \mu_1 = \frac{1}{2}(\delta_0 + \delta_1)$, and $H(z) = -z$,
    $H$ is $C^2$ and globally convex and $x \mapsto H(x_0 + x_1)$ is supermodular yet violates
    `IsCoordMonotoneWrt`; `maxSpectralRisk = 0`, whereas eq. (15)'s quantile integral evaluates
    to `-2 ≠ 0`.
* **Formalization**:
  * **Unconditional comonotone optimality via convex order**: Since $\sum_{i=1}^d X_i$ is dominated
    in convex order by the comonotone sum $\sum_{i=1}^d F_{\mu_i}^{-1}(U)$ and convex order
    persists under composition with any convex $H : \mathbb{R} \to \mathbb{R}$ as an increasing
    convex order on $H(\sum_i X_i)$, `sComonotoneCoupling Set.univ μ` maximizes
    $\mathcal{R}_\alpha(b_\# \gamma)$ unconditionally for every `ConvexOn ℝ Set.univ H` (without
    $C^2$ regularity or monotonicity; see `spectralRiskMeasure_map_comp_sum_le`,
    `isOptimalRiskCoupling_comp_sum`, and `isOptimalRiskCoupling_sq_sum`).
  * **Sharp monotonicity condition for eq. (15)**: The explicit quantile-integral formula
    $\max_\gamma \mathcal{R}_\alpha(b_\# \gamma) = \int_0^1 \alpha(m) H(\sum_{j=1}^d F_{\mu_j}^{-1}(m))\,\mathrm{d}m$
    holds under the sharp box-range monotonicity assumption `MonotoneOn H (Set.Icc (∑ i, a i) (∑ i, b i))`
    (`maxSpectralRisk_comp_sum_eq_integral`), reducing to `0 ≤ ∑ i, a i` for $(\sum_i x_i)^2$
    (`maxSpectralRisk_sq_sum_eq_integral`) and holding unconditionally for $H(z) = \max(z - K, 0)$
    (`isOptimalRiskCoupling_basketCallOption`).

---

### 8. Integrability and Compactness Hypotheses (`Lemma 12, Proposition 15, Proposition 34`)

* **Lemma 12 (`Equivalence.lean`)**: The source paper assumes $\int_{\mathbb{R}} x\,\mathrm{d}\mu(x) > -\infty$. Since `ProbabilityTheory.spectralRiskMeasure` and `sSup` are $\mathbb{R}$-valued, the Lean formalization (`spectralRiskMeasure_eq_sSup_coupling`, `isGreatest_spectralRiskMeasure_coupling`, `integral_mul_eq_spectralRiskMeasure_iff_eq_quantileCoupling`) assumes `Integrable id μ`.
* **Proposition 15 (`Equivalence.lean`)**: The source paper assumes that the upper-semicontinuous output $b$ is bounded from below. To ensure finiteness of the real-valued spectral risk functional along mixtures, `spectralRiskMeasure_map_convex_comb_le_of_upperSemicontinuous` replaces this with explicit integrability `Integrable b γ₀` and `Integrable b γ₁` on second-countable Borel spaces.
* **Proposition 34 (`MultidimRisk.lean`)**: To ensure existence of optimal plans, boundedness of `multidimSurplus b`, and continuous Kantorovich dual potentials via `CompactDuality.lean`, `existsUnique_isOptimalMultiPlan_multidimSurplus` explicitly assumes compact supports $K_0 \subseteq \mathbb{R}^n$ for $\nu$ and $K_j \subseteq X_j$ for each marginal $\mu_j$, together with continuity of $b$, while weakening global invertibility of $b$ to `InjOn b (Set.univ.pi K)`.

## Source & Attribution

- **Title**: *Robust risk management via multi-marginal optimal transport*
- **Author(s)**: Hamza Ennaji, Quentin Mérigot, Luca Nenna, Brendan Pass
- **Copyright**: Copyright © 2022 Hamza Ennaji, Quentin Mérigot, Luca Nenna, Brendan Pass (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.07694 (`arXiv:2211.07694v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Target version**: `arXiv:2211.07694v1` (`main.tex`, compiled lines 1–1072; `%`-commented draft material on Value-at-Risk in lines 934–1072 lies outside the compiled document).
* **Namespace**: all declarations are contained strictly in `namespace Papers.arxiv_2211_07694` and exported via `Papers/arxiv-2211.07694.lean`.
* **Canonical carriers**: univariate spectral risk measures build directly on `PaperLib.Probability.Decision.SpectralRiskMeasure` (`ProbabilityTheory.spectralRiskMeasure`, `cvarSpectrum`, `expectedShortfall`); higher-dimensional Lipschitz submanifold extensions use `PaperLib.Analysis.InnerProductSpace.Kirszbraun`; multi-marginal optimal transport, gluing, measurable selection, Rademacher differentiability, weak convergence, and Wasserstein rearrangement distances build directly on `TauCeti` and `Mathlib`.
* **Repaired source claims**: seven discrepancies found in the literal text of `arXiv:2211.07694v1` are accompanied by explicit machine-verified counterexamples and sharp amended theorems; see `## Formalization Notes` for details.

## Module Map

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2211_07694`](Papers/arxiv_2211_07694/) | All | Public umbrella re-exporting all 17 leaf modules |
| [`Defs.lean`](Papers/arxiv_2211_07694/Defs.lean) | Sec. 2, 2.1, 3, 7 | Multi-marginal primal/dual OT, compatibility, supermodularity, $s$-comonotone coupling, `maxSpectralRisk`, `effectiveSurplus`, partial OT, `maximalCorrelationRisk` |
| [`CompatibilityReduction.lean`](Papers/arxiv_2211_07694/CompatibilityReduction.lean) | Sec. 2 (Def. 2, Rem. 4, 6) | Sign-flip involution to supermodularity, 3-cycle strict equivalence ($m \ge 3$), Discrepancy #1 counterexamples ($m = 2, 4$) |
| [`CompatibilityOptimality.lean`](Papers/arxiv_2211_07694/CompatibilityOptimality.lean) | Sec. 2 (Thm. 7, Rem. 8, Prop. 9, eq. (10)) | Monotone support uniqueness, twofold marginal characterization, optimality and uniqueness of `sComonotoneCoupling`, weak-compatibility limit, a.e. dual complementary slackness |
| [`Equivalence.lean`](Papers/arxiv_2211_07694/Equivalence.lean) | Sec. 2.1, 3 (Lem. 12–17, Cor. 13, Prop. 15, Thm. 18) | Variational OT representation and concavity of `spectralRiskMeasure`, monotone 2D support characterization, gluing lemma, equivalence of `maxSpectralRisk` and $(d+1)$-marginal OT |
| [`PartialOT.lean`](Papers/arxiv_2211_07694/PartialOT.lean) | Sec. 2.1, 3 (Rem. 14, 19, Cor. 20) | Expected Shortfall spectrum `esSpectrum`, equivalence with partial multi-marginal OT, existence of worst-case spectral risk optimizers on Polish spaces |
| [`CompactDuality.lean`](Papers/arxiv_2211_07694/CompactDuality.lean) | Sec. 2 (eqs. (9)–(10)) | Strong Kantorovich duality with continuous $s$-conjugate potentials on compact Polish spaces, support swap inequality, $d=2$ convex $u_0$ potentials |
| [`OneDimAssets.lean`](Papers/arxiv_2211_07694/OneDimAssets.lean) | Sec. 4 (Lem. 21) | Compatibility of `effectiveSurplus`, active-region optimality and uniqueness away from positive spectral atoms, positive-atom counterexample |
| [`OneDimRisk.lean`](Papers/arxiv_2211_07694/OneDimRisk.lean) | Sec. 4 (Thm. 22) | Optimal worst-case 1D spectral risk coupling, eq. (15) quantile-integral formula, low/active decomposition, `activeTailBox` uniqueness, boundary-atom counterexample |
| [`OneDimExamples.lean`](Papers/arxiv_2211_07694/OneDimExamples.lean) | Sec. 4 (Ex. 23–25) | Additive portfolio, pairwise squared differences ($\alpha \equiv 1$ vs. ES counterexample), general convex-sum optimality via convex order, signed/non-monotone Example 25 counterexamples, sharp eq. (15) formulas, basket call options |
| [`OneDimRiverFlow.lean`](Papers/arxiv_2211_07694/OneDimRiverFlow.lean) | Sec. 4.1 | Eight-variable maximal river overflow `riverOverflow`: $C^2$ compatibility, strict signed monotonicity, uniqueness, monotone/antitone branches, explicit witness |
| [`HigherDimAssets.lean`](Papers/arxiv_2211_07694/HigherDimAssets.lean) | Sec. 5 | Partial Euclidean gradients `gradX1`, `gradX2`, mixed Hessian `mixedHessian12`, `IsMixedDiffPos`, `IsRayConvexSet`, Lipschitz graph dimension carrier, non-ray-convex counterexample |
| [`HigherDimMonge.lean`](Papers/arxiv_2211_07694/HigherDimMonge.lean) | Sec. 5 (Thm. 26) | Repaired Monge graphical concentration and uniqueness under ray-convexity/convexity of `gradX1 b x₁ '' X₂`, explicit 2D intended-domain witness |
| [`HigherDimSubmanifold.lean`](Papers/arxiv_2211_07694/HigherDimSubmanifold.lean) | Sec. 5 (Prop. 28) | Local Lipschitz submanifold support dimension bounds ($\le n+1$ under invertible mixed Hessian, $\le n$ under `IsMixedDiffPos`) |
| [`StabilityWeak.lean`](Papers/arxiv_2211_07694/StabilityWeak.lean) | Sec. 6 (Prop. 29, Rem. 30) | Lower-bound escape counterexample and repaired weak-convergence stability + relative compactness of optimizers on Polish spaces |
| [`StabilityLipschitz.lean`](Papers/arxiv_2211_07694/StabilityLipschitz.lean) | Sec. 6 (Lem. 31, Prop. 32) | $W_p$-Lipschitz continuity of univariate spectral risk ($1 \le p \le \infty$), eq. (21) exponent counterexample, repaired $\ell^p$-Wasserstein Lipschitz bound |
| [`MultidimEquiv.lean`](Papers/arxiv_2211_07694/MultidimEquiv.lean) | Sec. 7 (eq. (22), Prop. 33) | Equivalence of `maximalCorrelationRisk` and $(d+1)$-marginal OT, comonotone curve pushforward optimizer on smooth monotone curves |
| [`MultidimRisk.lean`](Papers/arxiv_2211_07694/MultidimRisk.lean) | Sec. 7 (Prop. 34) | Existence, uniqueness, and Borel Monge graph concentration over $y$ for absolutely continuous $\nu \ll \mathrm{Leb}_n$ and injective continuous $b$, explicit 2D witness |

## Building & Checking

To compile and verify the entire formalization against standard Lean axioms:

* `lake build`
* `lake exe runLinter --no-build`
* `lake exe axioms --module 'Papers.arxiv_2211_07694'`
