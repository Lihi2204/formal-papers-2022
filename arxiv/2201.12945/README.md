# Formalization of `arXiv:2201.12945v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies and refinements identified during the Lean 4 formalization of Weijie Lu, Manuel Pinto, and Y-H Xia, *"Higher regularity of homeomorphisms in the Hartman-Grobman theorem and a conjecture on its sharpness"* (`arXiv:2201.12945v1`, 2022-01-30).

### 1. Global Lipschitz Continuity of `H(t, ·)` and Global Hölder Bound on `G(t, ·)` in Theorem 2.11 and Corollaries 2.13–2.14

- **Compiled Location (`arXiv:2201.12945v1`)**:
  - `main.tex`, Section 2, Theorem 2.11 (Eq. (2.16), lines 368–386), Corollary 2.13 (lines 402–418), and Corollary 2.14 (lines 442–452).
  - Section 4.2, proof of Theorem 2.11 (`Step 1-1`, lines 1174–1242; `Step 1-2`, lines 1243–1373).
- **Statement in Source**:
  Theorem 2.11 asserts that under its standing exponential-dichotomy and Lipschitz/bounded-integral hypotheses, there exist positive constants $p, q > 0$ and $0 < \beta < 1$ such that for all $t \in \mathbb{R}$ and **all** $x, \bar{x} \in \mathbb{R}^n$,
  $$\|H(t, x) - H(t, \bar{x})\| \le p \|x - \bar{x}\|, \qquad \|G(t, x) - G(t, \bar{x})\| \le q \|x - \bar{x}\|^\beta.$$
  Corollary 2.13 repeats these global conclusions for autonomous hyperbolic systems $x' = A x + f(x)$ on $\mathbb{R}^n$, and Corollary 2.14 extends Theorem 2.11 to nonuniform exponential dichotomies. In addition, `Step 1-2` (line 1273) uses a uniform bound $M = \sup_{t \in \mathbb{R}} \|A(t)\|$ that is omitted from the statement of Theorem 2.11.
- **Why Both Global Claims Require Adjustment**:
  1. In `Step 1-1` (lines 1204–1217), the proof applies the exponential decay estimates of Lemma 3.9 to arbitrary solutions $X(s, t, x)$ and $X(s, t, \bar{x})$ on $[t, \infty)$ and $(-\infty, t]$. Lemma 3.9 establishes those decay estimates only for solutions **bounded** on $[t, \infty)$ (lying on the stable invariant manifold) or bounded on $(-\infty, t]$ (lying on the unstable invariant manifold), not for arbitrary initial points $x, \bar{x} \in \mathbb{R}^n$. In general, $H(t, \cdot)$ fails to be Lipschitz even locally around $0$.
  2. In `Step 1-2` (lines 1243–1373), the proof establishes $\|G(t, y) - G(t, \bar{y})\| \le q \|y - \bar{y}\|^\beta$ on unit pairs $\|y - \bar{y}\| \le 1$, which cannot extend globally with $0 < \beta < 1$ on $\mathbb{R}^n$ ($n \ge 1$) alongside bounded displacement $\|G(t, y) - y\| \le K M_\mu$, since the latter forces $R - 2 K M_\mu \le q R^\beta$ for $R = \|y\| \to \infty$.
- **Counterexamples (`Papers/arxiv_2201_12945/Errata.lean`)**:
  Consider the 1-dimensional autonomous ODE on $\mathbb{R}^1$:
  $$x'(t) = -x(t) - \frac{1}{8} \mathrm{clamp}(x(t), -1, 1), \qquad \mathrm{clamp}(x, -1, 1) = \max(-1, \min(1, x)).$$
  - `Papers.arxiv_2201_12945.counterexample_satisfies_hypotheses` proves that this system satisfies every hypothesis of Theorem 2.5, Theorem 2.11, and Corollary 2.13 with $A(t) = -1$, $P(t) = I$, $K = 1$, $\alpha = 1$, $\alpha_1 = \alpha_2 = 1/2$, $r(t) \equiv 1/8$, $\mu(t) \equiv 1/8$, $M = 1$, $C_\mu = C_r = 1/8$, $\theta = 1/4 < 1$, and $\tilde{\theta} = 1/2 < 1$.
  - `counterexample_any_conjugacy_exact_formula` proves that **every** topological conjugacy $(H, G)$ between $x' = -x - \frac{1}{8}\mathrm{clamp}(x, -1, 1)$ and $y' = -y$ satisfies $H(0, 0) = 0$ and $H(0, \xi) = \frac{9}{8}\xi^{8/9}$ for all $\xi \in (0, 1)$.
  - `Papers.arxiv_2201_12945.counterexample_not_lipschitz` and `Papers.arxiv_2201_12945.counterexample_not_local_lipschitz` prove that for every $L \ge 0$ and every $\delta > 0$, $H(0, \cdot)$ fails to be $L$-Lipschitz on $\overline{B}_\delta(0)$ and globally on $\mathbb{R}^1$.
  - `Papers.arxiv_2201_12945.not_global_holder_of_bdd_disp` proves that for any $n \ge 1$, no bounded-displacement map $G : \mathbb{R}^n \to \mathbb{R}^n$ can satisfy a global Hölder bound $\|G(y) - G(\bar{y})\| \le q \|y - \bar{y}\|^\beta$ with $0 < \beta < 1$.
- **Adjusted Formulations Formalized & Downstream Results Not Formalized**:
  1. **Invariant-manifold Lipschitz regularity of `H(t, ·)`** (`Papers/arxiv_2201_12945/ManifoldRegularity.lean`, `conjH_unstable_component_lipschitz_on_stable`, `conjH_stable_component_lipschitz_on_unstable`, `conjH_lipschitz_on_globally_bounded_orbits`): Step 1-1's estimate holds unconditionally under `IsGlobalPerturbation` whenever $(x, \bar{x})$ lie on the stable manifold $[t, \infty)$ (controlling $(I - P(t))(H(t, x) - H(t, \bar{x}))$), on the unstable manifold $(-\infty, t]$ (controlling $P(t)(H(t, x) - H(t, \bar{x}))$), or on globally bounded trajectories.
  2. **Inverse Hölder regularity of `G(t, ·)`** (`Papers/arxiv_2201_12945/Regularity.lean`, `theorem_2_2_nonuniform_inverse_holder`, `theorem_2_2_inverse_holder`, `theorem_2_2_local_inverse_holder`): `conjG` satisfies `‖G(t, y) - G(t, y_bar)‖ ≤ q ‖y - y_bar‖^β` on unit-ball pairs `‖y - y_bar‖ ≤ 1` and `‖G(t, y) - G(t, y_bar)‖ ≤ ‖y - y_bar‖ + q ‖y - y_bar‖^β` globally on `ℝⁿ`, while `dispG` is globally `β`-Hölder (`‖dispG A P f t t y - dispG A P f t t y_bar‖ ≤ q ‖y - y_bar‖^β` for all `y, y_bar ∈ ℝⁿ`). These theorems include the proof-required coefficient bound `∀ t, ‖A t‖ ≤ M` (`main.tex:1273`), while deriving the unit-interval integral bounds on `μ` and `r` automatically from the standing `expKernelOp` hypotheses.
  3. **Corollary 2.13 and Corollary 2.14** (`Papers/arxiv_2201_12945/Corollaries.lean`, `corollary_global_hg`, `corollary_global_hg_of_isSpectrallyHyperbolic`, `corollary_nonuniform_dichotomy`): these corollaries establish topological conjugacy and the sharp unit-ball / linear-plus-Hölder regularity of `conjG`, while omitting the global Lipschitz claim on `H` and global sublinear Hölder bound on `G` in Corollary 2.13 (`main.tex:402–418`) and Corollary 2.14 (`main.tex:442–452`), which are not formalized.

### 2. Negative-Branch Exponent Typo and Parameter Range in Example 2.1

- **Compiled Location (`arXiv:2201.12945v1`)**:
  - `main.tex`, Section 2.4, Example 2.1 (lines 494–681; negative-branch inverse formulas at lines 654 and 676).
- **Description & Repair**:
  For $H_1(x_1) = -(1 - \varepsilon)^{3/2} ((-x_1)^{-2} - \varepsilon)^{-1/2}$ on $-1 \le x_1 < 0$ (and $H_2 = H_1$), the inverse map on $-(1 - \varepsilon) \le y_1 < 0$ is $G_1(y_1) = -((1 - \varepsilon)^3 (-y_1)^{-2} + \varepsilon)^{-1/2}$; lines 654 and 676 print the exponent on $(1 - \varepsilon)$ as $-4/3$ instead of $3$. `Papers/arxiv_2201_12945/Examples.lean` formalizes the exact inverse with $(1 - \varepsilon)^3$ under the natural parameter range $0 < \varepsilon < 1/3$ (ensuring $1 - \varepsilon x^2 > 0$ on $[-1, 1]$ and contraction bounds) and proves `example22G1_holderOnWith` with explicit Hölder constant `(1 - ε)^(-(1 - ε)) + 2`.

### 3. Pointwise Inverse Hölder Claim in Example 2.2

- **Compiled Location (`arXiv:2201.12945v1`)**:
  - `main.tex`, Section 2.4, Example 2.2 (lines 684–715; Hölder inequality at lines 713–714).
- **Description & Counterexample**:
  While `example23G t y = 2 / (exp t + 2 y)` indeed fails to be uniformly Lipschitz on $(0, 1/\delta]$ as $t \to -\infty$ (`example23G_not_uniform_lipschitz`), lines 713–714 further claim that whenever $\|y_1 - y_2\| < 1$, there exists $0 < q < 1$ with $\|G(t, y_1) - G(t, y_2)\| \le \|y_1 - y_2\|^q$. That inequality fails even pointwise: at $t = -2$, $y_1 = 1/2$, $y_2 = 1/4$, one has $|y_1 - y_2| = 1/4 < 1$ and $|G(-2, 1/2) - G(-2, 1/4)| > 1 > (1/4)^q$ for every $0 < q < 1$ (`Papers.arxiv_2201_12945.example23G_pointwise_holder_fails` in `Papers/arxiv_2201_12945/Examples.lean`).

### 4. Euclidean Norm Bound in Example 2.3

- **Compiled Location (`arXiv:2201.12945v1`)**:
  - `main.tex`, Section 2.4, Example 2.3 (lines 717–750; norm estimate at line 744).
- **Description & Repair**:
  For $f(t, x) = (\mu(t)\sin x_1, \mu(t)\sin x_2)$ on $\mathbb{R} \times \mathbb{R}^2$ equipped with the Euclidean norm, $\|f(t, x) - f(t, \bar{x})\| \le \mu(t) \|x - \bar{x}\|$ holds literally (`example21F_lipschitz`), whereas $\|f(t, x)\| = \mu(t)\sqrt{\sin^2 x_1 + \sin^2 x_2}$ attains $\sqrt{2}\,\mu(t) > \mu(t)$ (e.g., at $x = (\pi/2, \pi/2)$). `Examples.lean` proves the valid bound `‖example21F c t x‖ ≤ 2 * example21Mu c t` (`example21F_norm_le`).

### 5. Local Linearization Lipschitz Weight in Theorem 2.7 (`main.tex:315–321`)

- **Compiled Location (`arXiv:2201.12945v1`)**:
  - `main.tex`, Section 2.3, Theorem 2.7 (lines 315–321).
- **Clarification**:
  Theorem 2.7 (`main.tex:318`) states $\|f(t, x) - f(t, \bar{x})\| \le 2 r(t) \|x - \bar{x}\|$ on $\overline{B}_\varepsilon(0)$ with $2 \sup_t \mathcal{L}_\alpha(r)(t) = 2\theta < K^{-1}$. On the real inner-product space `EuclideanSpace ℝ (Fin n)`, the radial retraction `TauCeti.radialRetraction ε` is $1$-Lipschitz (`ODE.norm_radialBallExtend_sub_le_of_inner`), so extending $f$ radially via `ODE.radialBallExtend ε f` preserves the Lipschitz weight $2 r(t)$ globally and bounds $\|f_{\mathrm{ext}}(t, x)\| \le 2 r(t) \varepsilon$. Accordingly, `theorem_local` and `corollary_2_6_local` (`Linearization.lean`), `theorem_2_4_nonuniform` (`Regularity.lean`), and `theorem_2_2_local_inverse_holder` (`Regularity.lean`) use the literal `2 * r(t)` local Lipschitz weight.

### 6. Open Sharpness Conjectures (Section 2.4.2, `main.tex:754–759`)

- **Compiled Location (`arXiv:2201.12945v1`)**:
  - `main.tex`, Section 2.4.2, *Open conjecture* (lines 754–759).
- **Formulation Note**:
  Section 2.4.2 poses the sharpness conjecture informally based on Example 2.1 (asserting that $H$ is Lipschitz but not $C^1$ and $G$ is Hölder continuous but not Lipschitz, without proving uniqueness of $H$) and derives no conditional theorems from it. Because Example 2.1's perturbation $f$ is piecewise linear/cubic (continuous and Lipschitz rather than $C^1$) and global $G$ cannot satisfy global sublinear Hölder continuity alongside bounded displacement, `Papers/arxiv_2201_12945/Examples.lean` defines the paper-local `Prop` predicates `GlobalSharpnessConjecture` and `LocalSharpnessConjecture` with continuous perturbations `f` and unit-ball / linear-plus-Hölder inverse regularity for global `G₀` (rather than the upstream predicates `ODE.HartmanGrobmanGlobalSharpnessConjecture` and `ODE.HartmanGrobmanLocalSharpnessConjecture`, which require `ContDiff ℝ 1 f` / `ContDiffOn ℝ 1 f`, and in the global case global `HolderWith` on `G₀`), together with the unconditional origin fixed-point theorems `isTopConjugate_eq_zero_at_zero` and `isLocalTopConjugate_eq_zero_at_zero` and the bridge theorems `globalSharpnessConjecture_implies_isTopConjugate` and `localSharpnessConjecture_implies_isLocalTopConjugate`. Note that for continuous piecewise-smooth perturbations (such as a clamped Example 2.1 perturbation), failure of $C^1$ and Lipschitz regularity follows from directional derivatives along explicit trajectories without uniqueness of $H$, whereas the genuinely open sharpness question concerns $C^1$ perturbations.

### 7. Nonnegativity Condition `0 ≤ α₂` in Lemmas 2.3–2.4 and Lemma 3.9

- **Compiled Location (`arXiv:2201.12945v1`)**:
  - `main.tex`, Section 2.2, Lemma 2.3 (lines 217–223) and Lemma 2.4 (lines 225–245; sign typo at line 233).
  - `main.tex`, Section 3.3, Lemma 3.9 (lines 940–950).
- **Description & Repair**:
  Lemmas 2.3, 2.4, and 3.9 quantify over all $\alpha_2 < \alpha = \alpha_1 + \alpha_2$ without explicitly assuming $0 \le \alpha_2$. In the proof of Lemma 2.4 (`main.tex:233`), the step asserting $\alpha_2(s-t) - \alpha_2(t-\tau) - \alpha_2(s-\tau) = 2\alpha_2(t-\tau) \le 0$ for $t \ge \tau$ contains a sign typo: the left-hand side equals $-2\alpha_2(t-\tau)$, which is $\le 0$ for $t \ge \tau$ only when $0 \le \alpha_2$. For $\alpha_2 < 0$, the dichotomy inequalities fail (`ODE.not_firstDichotomyInequality_of_neg_alpha₂` in `PaperLib/Analysis/ODE/DichotomyInequality.lean`). Accordingly, `first_dichotomy_ineq_finite`, `first_dichotomy_ineq_infinite`, `second_dichotomy_ineq_finite`, and `second_dichotomy_ineq_infinite` (`Papers/arxiv_2201_12945/Defs.lean`), `lemma_3_10_stable_decay` and `lemma_3_10_unstable_decay` (`Papers/arxiv_2201_12945/InvariantManifold.lean`), and `conjH_unstable_component_lipschitz_on_stable` and `conjH_stable_component_lipschitz_on_unstable` (`Papers/arxiv_2201_12945/ManifoldRegularity.lean`) include the mathematically necessary hypothesis `(hα₂ : 0 ≤ α₂)`.

## Conditional Hypotheses

None — every theorem and counterexample in this package is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 2.4.2 (`main.tex:754–759`) poses its sharpness conjecture without deriving conditional theorems from it; its `Prop` predicates `GlobalSharpnessConjecture` and `LocalSharpnessConjecture` and their bridges (`globalSharpnessConjecture_implies_isTopConjugate`, `localSharpnessConjecture_implies_isLocalTopConjugate`) are formalized in `Papers/arxiv_2201_12945/Examples.lean`.

## Source & Attribution

- **Title**: *Higher regularity of homeomorphisms in the Hartman-Grobman theorem and a conjecture on its sharpness*
- **Author(s)**: Weijie Lu, Manuel Pinto, Y-H Xia
- **Copyright**: Copyright © 2022 Weijie Lu, Manuel Pinto, Y-H Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.12945 (`arXiv:2201.12945v1`, 2022-01-30); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a `sorry`-free Lean 4 formalization of the sound mathematical definitions, lemmas, propositions, theorems, corollaries, examples, open-conjecture formulations, and verified counterexamples corresponding to Weijie Lu, Manuel Pinto, and Y-H Xia (`arXiv:2201.12945v1`), built on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`EuclideanSpace ℝ (Fin n)`, `ODE.HasUniformExpDichotomy`, `ODE.HasNonuniformExpDichotomy`, `ODE.nonautSemilinearSol`, `ODE.nonautGreenOp`, and `ODE.expKernelOp`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Topological conjugacy & bounded-unit-integral corollaries**: Global topological conjugacy (Theorem 2.5), local topological conjugacy on `Metric.closedBall 0 ε` (Theorem 2.7), and bounded-unit-integral linearization (Corollary 2.10) are proved unconditionally in `Linearization.lean` via Lemmas 3.1–3.7.
- **Invariant manifolds & manifold Lipschitz regularity**: Forward and backward half-line variation-of-constants characterizations (Lemma 3.8), existence, uniqueness, and exponential decay along the stable and unstable invariant manifolds (Lemma 3.9), the planar diagonal specialization (Example 3.1), and Lipschitz regularity of the linearization `conjH` along the invariant manifolds and globally bounded orbits are proved in `InvariantManifold.lean` and `ManifoldRegularity.lean`.
- **Inverse Hölder regularity & autonomous / nonuniform corollaries**: Picard successive approximations (Lemma 3.2), local (`‖y - y_bar‖ ≤ 1`) and linear-plus-Hölder global bounds on the inverse conjugacy `conjG` (Theorem 2.11 Step 1–2), the autonomous hyperbolic corollary (Corollary 2.13), and the nonuniform exponential dichotomy corollary (Corollary 2.14) are proved in `Regularity.lean` and `Corollaries.lean`.
- **Counterexamples & formalization notes**: As documented in `## Formalization Notes` and formalized in `Errata.lean`, the global Lipschitz bound `‖H(t, x) - H(t, x̄)‖ ≤ p ‖x - x̄‖` on all of `ℝⁿ` asserted in Theorem 2.11 and Corollary 2.13 does not hold even locally around `0` (`x' = -x - (1/8) clamp(x, -1, 1)` on `ℝ` satisfies every hypothesis of Theorems 2.5 and 2.11 and Corollary 2.13 while admitting no locally or globally Lipschitz conjugacy), and a bounded-displacement conjugacy `G` cannot be globally `β`-Hölder with `0 < β < 1`. Both the sharp invariant-manifold Lipschitz regularity of `conjH` (`ManifoldRegularity.lean`) and the inverse Hölder regularity of `conjG` (`Regularity.lean`) are formalized unconditionally.
- **Explicit examples & Section 2.4.2 predicates**: Examples 2.1, 2.2, and 2.3 (together with `example23G_pointwise_holder_fails`), the two sharpness conjecture predicates `GlobalSharpnessConjecture` and `LocalSharpnessConjecture` from Section 2.4.2, the unconditional origin fixed-point theorems `isTopConjugate_eq_zero_at_zero` and `isLocalTopConjugate_eq_zero_at_zero`, and the bridges `globalSharpnessConjecture_implies_isTopConjugate` and `localSharpnessConjecture_implies_isLocalTopConjugate` are formalized in `Examples.lean`.

## Module Map

| File | Role | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2201_12945/Defs.lean` | Standing definitions & kernels | `isTopConjugate`, `isLocalTopConjugate`, `HasMatrixExpDichotomy`, `IsGlobalPerturbation`, `solX`, `solY`, `dispH`, `dispG`, `conjH`, `conjG` |
| `Papers/arxiv_2201_12945/Linearization.lean` | Global & local topological conjugacy | `lemma_3_2`–`lemma_3_8`, `theorem_2_1`, `theorem_local`, `corollary_2_6_global`, `corollary_2_6_local` |
| `Papers/arxiv_2201_12945/InvariantManifold.lean` | Half-line Green equations & invariant manifolds | `lemma_3_9_forward`, `lemma_3_9_backward`, `lemma_3_10_stable_manifold`, `lemma_3_10_stable_decay`, `lemma_3_10_unstable_manifold`, `lemma_3_10_unstable_decay` |
| `Papers/arxiv_2201_12945/ManifoldRegularity.lean` | Planar specialization & manifold Lipschitz bounds | `example_2_0_planar_manifold`, `conjH_unstable_component_lipschitz_on_stable`, `conjH_stable_component_lipschitz_on_unstable`, `conjH_lipschitz_on_globally_bounded_orbits` |
| `Papers/arxiv_2201_12945/Regularity.lean` | Picard convergence & inverse Hölder regularity | `IsNonuniformPerturbation`, `picardG`, `tendsto_picardG_dispG`, `theorem_2_1_nonuniform`, `theorem_2_4_nonuniform`, `theorem_2_2_nonuniform_inverse_holder`, `theorem_2_2_inverse_holder`, `theorem_2_2_local_inverse_holder` |
| `Papers/arxiv_2201_12945/Corollaries.lean` | Autonomous & nonuniform corollaries | `exists_uniformExpDichotomy_of_isSpectrallyHyperbolic`, `corollary_global_hg`, `corollary_global_hg_of_isSpectrallyHyperbolic`, `integral_exp_nonuniform_mul_damped_eq_expKernelOp`, `corollary_nonuniform_dichotomy` |
| `Papers/arxiv_2201_12945/Examples.lean` | Explicit examples & Section 2.4.2 predicates | `example21F`, `example22F`, `example23H`, `example23G_pointwise_holder_fails`, `GlobalSharpnessConjecture`, `LocalSharpnessConjecture`, `globalSharpnessConjecture_implies_isTopConjugate`, `localSharpnessConjecture_implies_isLocalTopConjugate` |
| `Papers/arxiv_2201_12945/Errata.lean` | Counterexamples to global `H`-Lipschitz & global `G`-Hölder | `counterexampleA`, `counterexampleF`, `counterexample_satisfies_hypotheses`, `counterexample_any_conjugacy_exact_formula`, `counterexample_not_lipschitz`, `counterexample_not_local_lipschitz`, `not_global_holder_of_bdd_disp` |
