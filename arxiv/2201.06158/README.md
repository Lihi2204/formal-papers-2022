# Uniform Boundedness for the Optimal Controls of a Discontinuous, Non-Convex Bolza Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper:

- **Authors**: Piernicola Bettiol, Carlo Mariconda
- **Title**: *Uniform boundedness for the optimal controls of a discontinuous, non-convex Bolza problem*
- **Preprint**: `arXiv:2201.06158v1` (https://arxiv.org/abs/2201.06158)
- **Namespace**: `namespace Papers.arxiv_2201_06158` (concrete modules under `Papers/arxiv_2201_06158/`)

## Source & Attribution

- **Title**: *Uniform boundedness for the optimal controls of a discontinuous, non-convex Bolza problem*
- **Author(s)**: Piernicola Bettiol, Carlo Mariconda
- **Copyright**: Copyright © 2022 Piernicola Bettiol, Carlo Mariconda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.06158 (`arXiv:2201.06158v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, remark, proposition, lemma, theorem, corollary, and proof argument in
`arXiv:2201.06158v1` is formalized in `namespace Papers.arxiv_2201_06158` on top of the shared
optimal-control definitions in `PaperLib/Optimization/Control/BolzaProblem.lean` and
`PaperLib/Optimization/Control/DuBoisReymond.lean`.

- **Standard Lean axioms**: Every theorem, proposition, lemma, witness, and counterexample in this
  formalization—including the shared Du Bois--Reymond--Erdmann necessary conditions in
  `PaperLib/Optimization/Control/DuBoisReymond.lean`
  (`OptimalControl.duBoisReymond_bolza`, `OptimalControl.duBoisReymond_bolza_of_finite`,
  relying on `RadialSubdiffExtension.lean`, `BolzaReparam.lean`, and
  `BolzaTimeVariation.lean`), the Section 4 uniform $L^\infty$ control bounds
  (`uniform_boundedness_finite_explicit`, `uniform_boundedness_finite_explicit_literal`,
  `uniform_boundedness_finite`, `uniform_boundedness_finite_literal`,
  `uniform_boundedness_extended`, `coro_uniform_boundedness_case1`,
  `coro_uniform_boundedness_case1_literal`, `coro_uniform_boundedness_case2`,
  `coro_uniform_boundedness_case2_literal`), the Section 5 local Lipschitz regularity of the value function
  (`locallyLipschitzOn_valueFunction`, `locallyLipschitzOn_valueFunction_literal`,
  `intended_domain_dim2_valueFunction_locallyLipschitz`), and
  the counterexamples in `ErrataWitnesses.lean` and `ControlErrataWitnesses.lean`—is proved
  solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Statement discrepancies uncovered during formalization, together with their sharp repairs and
self-contained counterexamples proved under standard Lean axioms, are documented in
[Formalization Notes](#formalization-notes).

## Module Map

### Shared Prerequisites (`PaperLib/Optimization/Control/`)

- `PaperLib/Optimization/Control/BolzaProblem.lean`: Extended-real set integrals
  (`OptimalControl.erealSetIntegral`), $W^{1,1}$ trajectories (`OptimalControl.MemW11`),
  controlled-linear Bolza admissibility and minimizers (`OptimalControl.bolzaCost`,
  `OptimalControl.IsBolzaAdmissible`, `OptimalControl.infBolza`,
  `OptimalControl.IsBolzaW11WeakMin`, `OptimalControl.IsBolzaMin`), Lebesgue--Borel measurability,
  cone control constraints, linear growth from below, Cesari--Clarke time-Lipschitz Condition `(S)`
  (`OptimalControl.ConditionSWitness`, `OptimalControl.ConditionSLiteralWitness`), and radial
  convex subdifferentials (`OptimalControl.radialMuSubdiff`, `OptimalControl.radialRSubdiff`,
  `OptimalControl.mem_radialMuSubdiff_iff_mem_radialRSubdiff`).
- `PaperLib/Optimization/Control/RadialSubdiffExtension.lean`: Radial perspective slopes,
  Suslin/Borel measurable selection of slope witnesses, and McShane--Whitney $W^{1,1}$ extension.
- `PaperLib/Optimization/Control/BolzaReparam.lean`: Condition `(S)` weight nonnegativity,
  optimal integrability, bi-Lipschitz time-reparametrization admissibility/cost formulas, and
  $W^{1,1}$ stability under small-mass reparametrizations.
- `PaperLib/Optimization/Control/BolzaTimeVariation.lean`: Two-set Condition `(S)`
  time-variation inequality on disjoint positive-measure Borel subsets.
- `PaperLib/Optimization/Control/DuBoisReymond.lean`: Full proofs under standard Lean axioms
  of the extended-real and finite-valued Du Bois--Reymond--Erdmann necessary conditions
  (`OptimalControl.duBoisReymond_bolza`, `OptimalControl.duBoisReymond_bolza_of_finite`),
  global-minimizer corollaries, and base-case / sharpness witnesses.

### Paper Formalization (`Papers/arxiv_2201_06158/`)

- `Papers/arxiv_2201_06158/GrowthDefs.lean` (Sections 2.1, 3.2--3.4):
  - Standing Bolza hypotheses (`BasicAssumptions`).
  - Growth condition `(G)` (`ConditionG`) and superlinearity `(G_\Theta)` (`IsSuperlinear`).
  - Effective domain $\mathrm{Dom}(\Lambda)$ (`domLambda`), star-shapedness (`IsStarShapedDom`),
    distances $\mathrm{dist}_e, \mathrm{dist}_u, \mathrm{dist}_\infty$ (`DistKind`, `distChiPair`,
    `distChi`), well-inside sets (`WellInsideDom`), and boundedness on bounded well-inside subsets
    (`IsBoundedOnWellInside`).
  - Constants $c_t(B)$ (`cParam`) and $\Phi(B)$ (`phiParam`), subgradient value sets
    (`highPValues`, `lowPValues`), and growth condition `(H_B^\delta(\chi))` (`ConditionHWitness`,
    `ConditionH`, `ConditionHLiteralWitness`, `ConditionHLiteral`,
    `conditionHWitness_iff_literal_of_finite`, `conditionH_iff_literal_of_finite`, plus
    monotonicity across $\chi \in \{\infty, u, e\}$).
- `Papers/arxiv_2201_06158/DomainGeometry.lean` (Section 3.3):
  - Properties of $\mathrm{dist}_\chi$, triangle and reverse-triangle inequalities
    (`distChiPair_euclid_triangle`, `distChiPair_control_triangle`, `distChi_le_add_distChiPair`,
    `distChi_half_of_perturbation`).
  - Neighborhood characterizations (`le_distChi_euclid_iff`, `le_distChi_control_iff`,
    `wellInsideDom_infty_iff`), inclusions $\mathcal{M}_e \subseteq \mathcal{M}_u \subseteq
    \mathcal{M}_\infty$ (`WellInsideDom.control_of_euclid`, `WellInsideDom.infty_of_control`), and
    Example 3.8 separating $\mathcal{M}_u$ from $\mathcal{M}_e$
    (`example_wellInside_control_not_euclid`).
- `Papers/arxiv_2201_06158/GrowthConditions.lean` (Sections 3.1, 3.2, 3.4):
  - Differentiable characterizations of radial subdifferentials
    (`mem_radialRSubdiff_of_convexOn_hasDerivAt`, `mem_radialMuSubdiff_of_convexOn_hasFDerivAt`,
    `eq_of_mem_radialMuSubdiff_of_hasFDerivAt`).
  - Proposition 3.3: superlinearity implies `(G)` (`conditionG_of_superlinear`,
    `conditionG_ae_of_isSuperlinear`).
  - Proposition 3.11: $L^1$ control bound, positive measure of $\{s \in [t, T] : \|u(s)\| < c\}$,
    and $\Phi(B)$ integral bound (`prop_role_phi_c`).
  - Remark 3.13, Proposition 3.15, Lemma 3.17, and Proposition 3.18: radial-subgradient bounds on
    bounded well-inside sets (`bound_radialRSubdiff_on_wellInside`), finiteness of the infimum and
    supremum in `(H)` (`inf_lowPValues_ne_bot_of_conditionHWitness`, `inf_lowPValues_gt_bot`,
    `sup_highPValues_lt_top`), and Condition `(G)` implies `(H_B^\delta(\chi))`
    (`conditionH_gap_of_conditionG_for_rho`, `conditionH_of_conditionG_of_uniform_dist`,
    `conditionH_of_conditionG_of_smallControl_finite`, `conditionH_of_conditionG_of_finite`,
    `conditionH_of_conditionG_of_finite_any`, `conditionHLiteral_of_conditionG_of_finite`).
- `Papers/arxiv_2201_06158/BoundedCost.lean` (Section 4):
  - Direct proofs of the uniform running-cost upper bounds across $(t, x) \in [t_0, \delta] \times
    \overline{B}_{\delta_*}^n(x_*)$ for global minimizers in Case 1 (calculus of variations) and
    Case 2 (real-valued locally bounded $g$ bounded from below, via arclength reparametrization):
    `integral_cost_uniform_bound_case1` and `integral_cost_uniform_bound_case2`.
- `Papers/arxiv_2201_06158/UniformBoundedness.lean` (Section 4):
  - Uniform Grönwall state bound (`gronwall_state_bound`), Theorem 4.1 (`uniform_boundedness_finite`,
    `uniform_boundedness_finite_literal`, `uniform_boundedness_extended`, which generalizes the
    extended-real case without requiring assumption `(a)`), Remark 4.2
    (`uniform_boundedness_indicator_of_bounded`), Remark 4.3
    (`wellInside_control_of_open_ray_dim_one`, `wellInside_infty_of_admissible`,
    `open_domLambda_implies_open_ray_and_wellInside_euclid`,
    `wellInside_of_tendsto_top_at_boundary`), Remark 4.4 (`uniform_boundedness_finite_explicit`,
    `uniform_boundedness_finite_explicit_literal`), and Corollary 4.5
    (`coro_uniform_boundedness_case1`, `coro_uniform_boundedness_case1_literal`,
    `coro_uniform_boundedness_case2`, `coro_uniform_boundedness_case2_literal`).
- `Papers/arxiv_2201_06158/ValueFunction.lean` (Section 5):
  - Value function $V(t, x)$ (`valueFunction`, `valueFunction_lt_top_of_finite`,
    `valueFunction_ne_bot`), Corollary 5.1 local Lipschitz continuity on $[t_0, T) \times
    \mathbb{R}^n$ (`locallyLipschitzOn_valueFunction`, `locallyLipschitzOn_valueFunction_literal`),
    and a non-autonomous two-dimensional joint non-vacuity witness
    (`intended_domain_dim2_quadratic_bolza_hypotheses`,
    `intended_domain_dim2_valueFunction_locallyLipschitz`).
- `Papers/arxiv_2201_06158/ErrataWitnesses.lean` and
  `Papers/arxiv_2201_06158/ControlErrataWitnesses.lean`:
  - Compiling counterexample theorems on `EuclideanSpace ℝ (Fin n)` corresponding to each item in
    [Formalization Notes](#formalization-notes) (including
    `errata_uniform_boundedness_extended_requires_domainPropagation` for extended-valued
    Theorem 4.1 without time-domain propagation).

## Formalization Notes

This document records statement discrepancies identified while formalizing Piernicola Bettiol and
Carlo Mariconda, *Uniform boundedness for the optimal controls of a discontinuous, non--convex
Bolza problem* (`arXiv:2201.06158v1`). Every
item below corresponds to a self-contained counterexample on `EuclideanSpace ℝ (Fin n)` proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers/arxiv_2201_06158/ErrataWitnesses.lean` or
`Papers/arxiv_2201_06158/ControlErrataWitnesses.lean`, together with the repaired theorem proved in
the main formalization.

---

### 1. Section 2.2, Condition `(S)` & Section 4, Extended-Valued Theorem 4.1

- **Compiled statement**: Condition `(S)` bounds $|\Lambda(s_2, y, u) - \Lambda(s_1, y, u)|$ only
  when both $(s_1, y, u)$ and $(s_2, y, u)$ already belong to $\mathrm{Dom}(\Lambda)$, without
  requiring local propagation of finiteness from $(s, y, u) \in \mathrm{Dom}(\Lambda)$ to nearby
  times $s' \in [s - \varepsilon_*, s + \varepsilon_*] \cap [t_0, T]$ (compare Hypothesis
  `(S^\infty_{(y_*, u_*)})` in P. Bettiol and C. Mariconda, *J. Math. Anal. Appl.* 489 (2020),
  no. 1, 124123, Section 3).
- **Discrepancy**: For extended-real Lagrangians whose effective domain varies with time, the
  implication $(s_1, y, u), (s_2, y, u) \in \mathrm{Dom}(\Lambda) \Rightarrow
  |\Lambda(s_2, y, u) - \Lambda(s_1, y, u)| \le (\kappa \Lambda(s, y, u) + A \|u\| + \gamma(s))
  |s_2 - s_1|$ holds vacuously whenever $\{s : (s, y, u) \in \mathrm{Dom}(\Lambda)\}$ is a
  moving domain, even when $(s, u) \mapsto \Lambda(s, y, u)$ is lower semicontinuous on
  $\mathrm{Dom}(\Lambda)$ and $\{r > 0 : \Lambda(s, y, r u) < +\infty\}$ is open. Under this
  literal formulation alone, both the $W^{1,1}$ Du Bois--Reymond--Erdmann multiplier inclusion and
  extended-valued Theorem 4.1 itself can fail.
- **Counterexamples**:
  - `Papers.arxiv_2201_06158.errata_conditionS_requires_domainPropagation` in
    `Papers/arxiv_2201_06158/ErrataWitnesses.lean` (also `OptimalControl.not_duBoisReymond_without_domainPropagation`
    in `PaperLib/Optimization/Control/DuBoisReymond.lean`), using a moving half-line domain in
    dimension $n = m = 1$ satisfying `BasicAssumptions`, `IsStarShapedDom`,
    `ConditionSLiteralWitness`, lower semicontinuity on `domLambda`, and open radial sections, whose
    unique global minimizer admits no $p \in W^{1,1}([0, 1]; \mathbb{R})$ with
    $p(s) \in \partial_\mu(\Lambda(s, y_*(s), u_*(s) / \mu)\mu)|_{\mu=1}$ a.e.
  - `Papers.arxiv_2201_06158.errata_uniform_boundedness_extended_requires_domainPropagation` in
    `Papers/arxiv_2201_06158/ControlErrataWitnesses.lean`, constructing an extended-real Bolza
    problem on $[0, 1]$ satisfying `BasicAssumptions`, `IsStarShapedDom`, `ConditionHLiteral`
    (with literal Condition `(S)`) for every $\chi \in \{e, u, \infty\}$ at $B = 110, \delta = 0$,
    lower semicontinuity `(a)`, open radial sections `(b)`, and `(c)` $\mathrm{dist}_\chi > 0$ a.e.
    along a sequence of global minimizers $(y_k, u_k)$ at $(0, 0)$ with running cost $100.8 \le 110$,
    yet having $\mathrm{ess\,sup} \|u_k\| = 100 + k \to +\infty$.
- **Formalization repair**: `OptimalControl.ConditionSWitness` includes local time-domain
  propagation $(s, y, u) \in \mathrm{Dom}(\Lambda) \Rightarrow (s_1, y, u) \in
  \mathrm{Dom}(\Lambda)$ for $|s_1 - s| \le \varepsilon_*$, while
  `OptimalControl.ConditionSLiteralWitness` retains the literal formulation and is shown equivalent
  whenever $\Lambda < +\infty$ everywhere (`OptimalControl.conditionS_iff_literal_of_finite`,
  `Papers.arxiv_2201_06158.conditionH_iff_literal_of_finite`). In the finite-valued setting,
  `uniform_boundedness_finite_literal`, `uniform_boundedness_finite_explicit_literal`,
  `coro_uniform_boundedness_case1_literal`, `coro_uniform_boundedness_case2_literal`, and
  `locallyLipschitzOn_valueFunction_literal` also directly accept the literal formulation without
  domain propagation.

---

### 2. Section 3.2, Proposition 3.3

- **Compiled statement**: If $\Lambda$ is superlinear (Condition `(G_\Theta)`, which holds
  for a.e. $s \in [t_0, T]$) and there exists $r_0 > 0$ such that $(s, y, u) \in
  \mathrm{Dom}(\Lambda)$ whenever $\|u\| = r_0$, then $\Lambda$ satisfies Growth Condition `(G)`
  (which quantifies over all $s \in [t_0, T]$ and requires no upper bound on
  $\Lambda(s, y, w)$ on the sphere $\|w\| = r_0$).
- **Discrepancy**:
  1. Because `(G_\Theta)` holds only for a.e. $s \in [t_0, T]$, everywhere-in-$s$ Condition `(G)`
     can fail on a null set of times $s \in [t_0, T]$.
  2. Even when `(G_\Theta)` and finiteness hold for every $s \in [t_0, T]$, finiteness at
     $\|w\| = r_0$ without a uniform upper bound on $[t_0, T] \times \overline{B}_K^n \times
     \{\|w\| = r_0\}$ does not bound the radial difference quotient
     $(\Lambda(s, y, r_0 u / \|u\|) - \Theta(\|u\|)) / (1 - r_0 / \|u\|)$, allowing
     $\partial_\mu$-subgradients to remain positive as $\|u\| \to \infty$ while $y \to 0$.
- **Counterexamples**:
  - `Papers.arxiv_2201_06158.errata_superlinear_ae_vs_everywhere` in
    `Papers/arxiv_2201_06158/ErrataWitnesses.lean`, exhibiting a finite-valued Lagrangian on
    $[0, 1]$ satisfying `BasicAssumptions` and `IsSuperlinear` for which `ConditionG` fails at
    $s = 0$.
  - `Papers.arxiv_2201_06158.errata_superlinear_without_upper_bound_fails_conditionG` in
    `Papers/arxiv_2201_06158/ErrataWitnesses.lean`, exhibiting an autonomous finite-valued Borel
    Lagrangian $\Lambda(s, y, u) = \|u\|^2 + \|y\|^{-1}$ ($y \neq 0$) and $\|u\|^2$ ($y = 0$),
    satisfying `BasicAssumptions`, `ConditionSWitness`, everywhere finiteness, and everywhere
    superlinearity $\Lambda(s, y, u) \ge \|u\|^2$, yet failing `ConditionG` at $K = 1, M = 0$ via
    $u = R, y = (R^2 + 1)^{-1}$ (where $1 \in \partial_\mu(\dots)$).
- **Formalization repair**: `Papers.arxiv_2201_06158.conditionG_of_superlinear` proves full
  `ConditionG` when the superlinear lower bound holds for all $s \in [t_0, T]$ alongside a uniform
  upper bound on $\|w\| = r_0$, $|y| \le K$; `Papers.arxiv_2201_06158.conditionG_ae_of_isSuperlinear`
  proves the corresponding a.e.-in-$s$ version directly from `IsSuperlinear` with the sphere upper
  bound.

---

### 3. Section 3.3, Definition 3.6, Second Bullet

- **Compiled statement**: For the $u$-distance $\mathrm{dist}_u$ (defined in Definition 3.4 by
  $\mathrm{dist}_u((s, z, v_1), (s, z, v_2)) = \|v_2 - v_1\|$, with a typographical subscript
  $\mathrm{dist}_\infty$ in the displayed formula), the second bullet of Definition 3.6 states that
  $\mathrm{dist}_u((s, y, u), \mathrm{Dom}(\Lambda)^c) \ge \rho$ means
  $(s, y, u) \in A,\; 0 < r < \rho \Rightarrow (s, y, u + r u) \in \mathrm{Dom}(\Lambda)$.
- **Discrepancy**: In control dimension $m \ge 2$ (and at $u = 0$ for any $m \ge 1$), radial
  containment $(s, y, u + r u) \in \mathrm{Dom}(\Lambda)$ only tests collinear perturbations of
  $u$, whereas $\mathrm{dist}_u((s, y, u), \mathrm{Dom}(\Lambda)^c) \ge \rho$ requires all control
  perturbations $(s, y, u + v) \in \mathrm{Dom}(\Lambda)$ with $\|v\| < \rho$.
- **Counterexample**: `Papers.arxiv_2201_06158.errata_def36_wellInside_control_radial_vs_ball` in
  `Papers/arxiv_2201_06158/ControlErrataWitnesses.lean`, on control space $\mathbb{R}^2$ with
  effective domain $\{u_2 = 0\}$, where $(0, 0, e_1)$ satisfies $(0, 0, e_1 + r e_1) \in
  \mathrm{Dom}(\Lambda)$ for all $r > 0$ yet $\mathrm{dist}_u((0, 0, e_1),
  \mathrm{Dom}(\Lambda)^c) = 0$.
- **Formalization repair**: `Papers.arxiv_2201_06158.le_distChi_control_iff` in
  `Papers/arxiv_2201_06158/DomainGeometry.lean` characterizes
  $\mathrm{ENNReal.ofReal}\;\rho \le \mathrm{distChi}\;\Lambda\;t_0\;T\;\mathrm{.control}\;(s, y, u)$
  by $\forall u', \|u - u'\| < \rho \Rightarrow (s, y, u') \in \mathrm{domLambda}\;t_0\;T\;\Lambda$.

---

### 4. Section 3.4, Proposition 3.15(2)

- **Compiled statement**: Under standing a.e.-in-$s$ star-shapedness of $\mathrm{Dom}(\Lambda)$
  (Section 3.3), if there exists $\nu > 0$ such that $\Lambda$ is
  bounded on $([t_0, T] \times B_K^n \times B_\nu^m) \cap \mathrm{Dom}(\Lambda)$, then
  $\sup \mathrm{highPValues}(K, \nu) < +\infty$. (Note that Proposition 3.15 omits Condition `(S)`
  from its explicit hypotheses.)
- **Discrepancy**: The proof evaluates $\Lambda(s, y, r u)$ at $r = \nu / \|u\|$
  and $r = \nu / (2 \|u\|)$ for arbitrary $(s, y, u) \in \mathrm{Dom}(\Lambda)$ with
  $\|u\| \ge \nu$. When star-shapedness only holds for a.e. $s \in [t_0, T]$ (and Condition `(S)`
  is not enforced to propagate effective domains across $s$), an isolated null time such as $s = 0$
  can satisfy $\mathrm{Dom}(\Lambda(0, y, \cdot)) = \{\|u\| = 2\}$, yielding
  $\partial_\mu(\Lambda(0, 0, u / \mu)\mu)|_{\mu=1} = \mathbb{R}$ and making the supremum
  $+\infty$.
- **Counterexample**: `Papers.arxiv_2201_06158.errata_sup_highPValues_requires_everywhere_starShaped`
  in `Papers/arxiv_2201_06158/ErrataWitnesses.lean`, with $\Lambda(s, y, u) = \|u\|^2$ for
  $s > 0$ and $\Lambda(0, y, u) = 2$ if $\|u\| = 2$ ($+\infty$ otherwise), satisfying
  `BasicAssumptions`, `IsStarShapedDom` (a.e.), everywhere linear growth below, and boundedness on
  $([0, 1] \times B_K^1 \times B_1^1) \cap \mathrm{Dom}(\Lambda)$, yet having
  `sSup (highPValues 0 1 Λ univ K 1) = ⊤` for all $K \ge 0$.
- **Formalization repair**: `Papers.arxiv_2201_06158.sup_highPValues_lt_top` in
  `Papers/arxiv_2201_06158/GrowthConditions.lean` enforces pointwise star-shapedness `hstar_all`
  for all $s \in [t_0, T]$ alongside uniform upper boundedness on $([t_0, T] \times
  \overline{B}_K^n \times \overline{B}_\nu^m) \cap \mathrm{Dom}(\Lambda)$ (and proves the upper
  bound directly without requiring additional linear-growth or cone hypotheses).

---

### 5. Section 3.4, Proposition 3.15(1), Lemma 3.17, and Proposition 3.18

- **Compiled statement**: Proposition 3.15(1), Lemma 3.17, and Proposition 3.18 allow
  $\chi \in \{e, u, \infty\}$, asserting that if $\Lambda$ is bounded on bounded subsets that are
  well-inside $\mathrm{Dom}(\Lambda)$ w.r.t. $\mathrm{dist}_\chi$, then radial subgradients
  $\partial_r \Lambda(s, y, r u)|_{r=1}$ are bounded on bounded $\mathrm{dist}_\chi$-well-inside
  subsets, the infimum in `(H_B^\delta(\chi))` exceeds $-\infty$, and Condition `(G)` implies
  Condition `(H_B^\delta(\chi))` for every $B \ge 0$ and $\delta \in [t_0, T)$.
- **Discrepancy**:
  1. For $\chi = \infty$, every point $\omega \in \mathrm{Dom}(\Lambda)$ satisfies
     $\mathrm{dist}_\infty(\omega, \mathrm{Dom}(\Lambda)^c) = +\infty \ge \rho$ for all $\rho > 0$
     (Definition 3.4 / Definition 3.6 bullet 3). In the proof of Lemma 3.17, when
     $\|u\|$ is arbitrarily close to the boundary of $\mathrm{Dom}(\Lambda)$, the radially
     perturbed point $(s, y, u + \frac{\rho}{2 C} u)$ can exit $\mathrm{Dom}(\Lambda)$ completely
     for fixed $\rho > 0$, so boundedness of $\Lambda$ on $\mathrm{Dom}(\Lambda)$ does not prevent
     $\partial_r \Lambda(s, y, r u)|_{r=1} \to +\infty$ and
     $\partial_\mu(\Lambda(s, y, u / \mu)\mu)|_{\mu=1} \to -\infty$ inside $\{|u| < c\}$.
  2. Even for $\chi \in \{e, u\}$ in the extended-valued case, Proposition 3.18 does not follow
     from Proposition 3.15(1) because Condition `(H_B^\delta(\chi))` chooses
     $\overline{\nu} > 0$ and $c > c_\delta(B)$ *before* quantifying over all $\rho > 0$. As
     $\rho \to 0^+$, the lower bound on `lowPValues(χ, K, c, ρ)` can tend to $-\infty$ while
     `IsBoundedOnWellInside` (for both $\chi = e$ and $\chi = u$) and Condition `(G)` remain
     satisfied, unless small-control points satisfy a $\rho$-uniform lower distance bound
     (for example, when $\Lambda < +\infty$ everywhere or on a small-control ball
     $[t_0, T] \times \overline{B}_K^n \times \overline{B}_{r_K}^m$).
- **Counterexamples**:
  - `Papers.arxiv_2201_06158.errata_conditionH_infty_fails_prop313_and_prop317` and
    `Papers.arxiv_2201_06158.errata_sInf_lowPValues_eq_bot_and_not_conditionH_infty` in
    `Papers/arxiv_2201_06158/ErrataWitnesses.lean`, using $\Lambda(s, y, u) = 1 -
    \sqrt{1 - \|u\|}$ for $\|u\| < 1$ ($+\infty$ for $\|u\| \ge 1$), which satisfies
    `BasicAssumptions`, `IsStarShapedDom`, `ConditionSWitness`, `ConditionG`, and
    `IsBoundedOnWellInside` for all $\chi \in \{e, u, \infty\}$, yet fails Lemma 3.17,
    Proposition 3.15(1), and Proposition 3.18 at $\chi = \infty$.
  - `Papers.arxiv_2201_06158.errata_conditionH_fails_prop318_euclid_control` in
    `Papers/arxiv_2201_06158/ErrataWitnesses.lean`, using $\Lambda(s, y, u) = u^2 + (1 + u)^{-1} -
    1$ for $u > -1$ ($+\infty$ for $u \le -1$), which satisfies `BasicAssumptions`,
    `IsStarShapedDom`, `ConditionSWitness`, `ConditionG`, `IsBoundedOnWellInside` for both
    $\chi = e$ and $\chi = u$, lower semicontinuity, and open positive rays, yet fails
    `ConditionH` for every $B \ge 0$, $\delta \in [0, 1)$, and every $\chi \in \{e, u, \infty\}$.
- **Formalization repair**: `Papers.arxiv_2201_06158.bound_radialRSubdiff_on_wellInside` and
  `Papers.arxiv_2201_06158.inf_lowPValues_gt_bot` restrict $\chi$ to $\{e, u\}$;
  `Papers.arxiv_2201_06158.conditionH_gap_of_conditionG_for_rho` proves the `(H)`-gap at any
  fixed $\rho > 0$ for $\chi \in \{e, u\}$; and full `ConditionHWitness` is proved under
  $\rho$-uniform small-control well-insideness
  (`Papers.arxiv_2201_06158.conditionH_of_conditionG_of_uniform_dist` for $\chi \in \{e, u\}$),
  small-control finiteness on $[t_0, T] \times \overline{B}_K^n \times \overline{B}_{r_K}^m$
  (`Papers.arxiv_2201_06158.conditionH_of_conditionG_of_smallControl_finite` for $\chi = u$),
  and everywhere finite locally bounded Lagrangians
  (`Papers.arxiv_2201_06158.conditionH_of_conditionG_of_finite` for $\chi \in \{e, u\}$, and
  `Papers.arxiv_2201_06158.conditionH_of_conditionG_of_finite_any` /
  `Papers.arxiv_2201_06158.conditionHLiteral_of_conditionG_of_finite` for all
  $\chi \in \{e, u, \infty\}$).

---

### 6. Section 4, Remark 4.3, First Bullet

- **Compiled statement**: In Theorem 4.1, if $\chi = u$, then Assumption `c)` ($\mathrm{dist}_u((s,
  y_*(s), u_*(s)), \mathrm{Dom}(\Lambda)^c) > 0$ a.e. on $[t, T]$) follows from Assumption `b)`
  (for every $(s, y, u) \in \mathrm{Dom}(\Lambda)$, $\{\lambda > 0 : \Lambda(s, y, \lambda u) <
  +\infty\}$ is open).
- **Discrepancy**: At $u_*(s) = 0$ (in any dimension $m \ge 1$), the ray set $\{\lambda > 0 :
  \Lambda(s, y, \lambda \cdot 0) < +\infty\} = (0, \infty)$ is always open even when
  $\{u : (s, y, u) \in \mathrm{Dom}(\Lambda)\} = \{0\}$, where $\mathrm{dist}_u((s, y, 0),
  \mathrm{Dom}(\Lambda)^c) = 0$. Similarly, for $m \ge 2$ and $u_*(s) \neq 0$, openness along the
  single ray $(0, \infty) u_*(s)$ does not imply openness of a full $m$-dimensional control ball
  around $u_*(s)$.
- **Counterexample**: `Papers.arxiv_2201_06158.errata_remark43_b_not_implies_c_control` in
  `Papers/arxiv_2201_06158/ControlErrataWitnesses.lean`, with $\mathrm{Dom}(\Lambda) = [0, 1]
  \times \mathbb{R} \times \{0\}$, satisfying `BasicAssumptions`, `IsStarShapedDom`, `ConditionH`
  for $\chi = u$, lower semicontinuity, and Assumption `b)`, while $\mathrm{dist}_u((s, y_*(s),
  u_*(s)), \mathrm{Dom}(\Lambda)^c) = 0$ identically on $[0, 1]$.
- **Formalization repair**: `Papers.arxiv_2201_06158.wellInside_control_of_open_ray_dim_one` in
  `Papers/arxiv_2201_06158/UniformBoundedness.lean` proves the implication in control dimension
  $m = 1$ at nonzero controls $u \neq 0$.

---

### 7. Section 4, Corollary 4.5, Case 1

- **Compiled statement**: Assume $\Lambda$ is finite-valued, satisfies `(S)`, is bounded on bounded
  sets, and satisfies `(H_B^\delta(\chi))` for every $B \ge 0$. Under Case 1 ($b \equiv 1$,
  $\mathcal{S}$ convex, $\mathcal{U} = \mathbb{R}^n$), optimal pairs for `(P_{t,x})` as $t \le
  \delta$ and $x \in \overline{B}_{\delta_*}^n(x_*)$ have uniformly bounded controls and uniformly
  Lipschitz trajectories.
- **Discrepancy**: Unlike Case 2, Case 1 does not assume that the endpoint cost $g$ is
  bounded from below on $\mathcal{S}$. Although connecting $x$ to a point $z_0 \in \mathcal{S}$
  with $g(z_0) < +\infty$ bounds the total Bolza cost $\inf (\mathrm{P}_{t,x}) \le C$ uniformly,
  passing from $\int_t^T \Lambda(s, y_*(s), u_*(s))\,ds + g(y_*(T)) \le C$ to an upper bound
  $\int_t^T \Lambda(s, y_*(s), u_*(s))\,ds \le B$ requires a lower bound on $g(y_*(T))$ (compare
  C. Mariconda, *Trans. Amer. Math. Soc.* 375 (2022), Lemma 5.3, where $g \ge 0$ or $g$ bounded
  below is standing). When $g$ is unbounded below at quadratic rate, a single initial state can
  admit global minimizers with arbitrarily large constant controls.
- **Counterexample**: `Papers.arxiv_2201_06158.errata_coro45_case1_requires_g_bddBelow` in
  `Papers/arxiv_2201_06158/ControlErrataWitnesses.lean`, taking $\Lambda(s, y, u) = \|u\|^2$ and
  $g(y) = -\|y\|^2$ on $[0, 1]$ with $\mathcal{S} = \mathcal{U} = \mathbb{R}$: all hypotheses of
  Corollary 4.5 Case 1 hold, yet at $(t, x) = (0, 0)$ every constant control $u_c(s) \equiv c$
  ($c \in \mathbb{R}$) is a global minimizer with zero Bolza cost and $\|u_c\|_\infty = |c|$
  unbounded.
- **Formalization repair**: `Papers.arxiv_2201_06158.integral_cost_uniform_bound_case1`,
  `Papers.arxiv_2201_06158.coro_uniform_boundedness_case1`, and
  `Papers.arxiv_2201_06158.coro_uniform_boundedness_case1_literal` add the hypothesis
  `hg_lb : ∃ m_g : ℝ, ∀ z ∈ S, (m_g : EReal) ≤ g z`.

---

### 8. Section 5, Corollary 5.1 under Case 2

- **Compiled statement**: In the calculus-of-variations setting ($b \equiv 1$), assume $\Lambda$ is
  finite-valued, satisfies `(S)`, is bounded on bounded sets, satisfies `1)` or `2)` of
  Corollary 4.5 and `(H_B^\delta(\chi))` for every $B$ and $\delta \in [t_0, T)$, and `(P_{t,x})`
  admits a solution for every $(t, x) \in [t_0, T] \times \mathbb{R}^n$. Then the value function
  $V(t, x)$ is locally Lipschitz on $[t_0, T) \times \mathbb{R}^n$.
- **Discrepancy**: Case 2 of Corollary 4.5 allows a proper control cone $\mathcal{U} \subsetneq
  \mathbb{R}^n$ with $0 \in \mathcal{U}$ and any continuous locally bounded endpoint cost $g \ge 0$
  (not necessarily locally Lipschitz). In the proof of Corollary 5.1, the
  competitor $z(s) = x_1 + (s - t_1) u$ on $[t_1, t_1 + \Delta]$ uses the velocity
  $u = (y_2(t_1 + \Delta) - x_1) / \Delta$, which can point in any direction of $\mathbb{R}^n$ and
  need not belong to $\mathcal{U}$ when $\mathcal{U} \neq \mathbb{R}^n$. Indeed, when
  $\mathcal{U} = [0, \infty)$, trajectories cannot move left, so $V(t, x)$ can inherit non-Lipschitz
  Hölder behavior directly from $g(x)$ on $[t_0, T) \times \mathbb{R}$.
- **Counterexample**: `Papers.arxiv_2201_06158.errata_coro51_case2_not_locally_lipschitz` in
  `Papers/arxiv_2201_06158/ControlErrataWitnesses.lean`, with $b \equiv \mathrm{id}$,
  $\Lambda(s, y, u) = \|u\|^2$, $\mathcal{U} = [0, \infty)$, $\mathcal{S} = \mathbb{R}$, and
  $g(y) = \sqrt{\max(y, 0)}$ on $[0, 1]$: all hypotheses of Corollary 4.5 Case 2 and global
  minimizer existence on $[0, 1] \times \mathbb{R}$ hold, yet $V(t, x) = \sqrt{\max(x, 0)}$ fails
  to be locally Lipschitz on $[0, 1) \times \mathbb{R}$ at $(0, 0)$.
- **Formalization repair**: `Papers.arxiv_2201_06158.locallyLipschitzOn_valueFunction` and
  `Papers.arxiv_2201_06158.locallyLipschitzOn_valueFunction_literal` in
  `Papers/arxiv_2201_06158/ValueFunction.lean` state Corollary 5.1 with $\mathcal{U} =
  \mathbb{R}^n$ (`univ`) and $g$ bounded from below on $\mathcal{S}$ (note that existence of a
  solution for every $(t, x) \in [t_0, T] \times \mathbb{R}^n$ automatically forces $\mathcal{S} =
  \mathbb{R}^n$, which is convex).
