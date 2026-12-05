# Formalization of `arXiv:2201.12945v1`

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of Weijie Lu, Manuel Pinto, and Y-H Xia, *"Higher regularity of homeomorphisms in the Hartman-Grobman theorem and a conjecture on its sharpness"* (`arXiv:2201.12945v1`, 2022-01-30).

### 1. Global Lipschitz Continuity of `H(t, ·)` in Theorem 2.11 and Corollary 2.13

- **Compiled Location (`arXiv:2201.12945v1`)**:
  - `main.tex`, Section 2, Theorem 2.11 (Eq. (2.7), lines 313–347), Corollary 2.13 (lines 402–418), and Corollary 2.14 (lines 442–452).
  - Section 3.3, proof of Theorem 2.11 (`Step 1-1`, lines 1134–1204).
- **Statement in Source**:
  Theorem 2.11 asserts that under its standing exponential-dichotomy and Lipschitz/bounded-integral hypotheses, there exists a constant $p > 0$ such that for all $t \in \mathbb{R}$ and **all** $x, \bar{x} \in \mathbb{R}^n$,
  $$\|H(t, x) - H(t, \bar{x})\| \le p \|x - \bar{x}\|.$$
  Corollary 2.13 repeats this global Lipschitz conclusion for autonomous hyperbolic systems $x' = A x + f(x)$ on $\mathbb{R}^n$, and Corollary 2.14 extends Theorem 2.11 to nonuniform exponential dichotomies.
- **Why the Global Claim Is False**:
  In `Step 1-1` of the proof of Theorem 2.11 (lines 1166–1177), the text applies the exponential decay estimates of Lemma 3.9 to arbitrary solutions $X(s, t, x)$ and $X(s, t, \bar{x})$ on $[t, \infty)$ and $(-\infty, t]$. Lemma 3.9 establishes those decay estimates only for solutions **bounded** on $[t, \infty)$ (lying on the stable invariant manifold) or bounded on $(-\infty, t]$ (lying on the unstable invariant manifold), not for arbitrary initial points $x, \bar{x} \in \mathbb{R}^n$. In general, the linearizing homeomorphism $H(t, \cdot)$ is only Hölder continuous on $\mathbb{R}^n$.
- **Counterexample (`Papers/arxiv_2201_12945/Errata.lean`)**:
  Consider the 1-dimensional autonomous ODE on $\mathbb{R}^1$:
  $$x'(t) = -x(t) - \frac{1}{8} \mathrm{clamp}(x(t), -1, 1), \qquad \mathrm{clamp}(x, -1, 1) = \max(-1, \min(1, x)).$$
  - `counterexample_satisfies_hypotheses` proves that this system satisfies every hypothesis of Theorem 2.5, Theorem 2.11, and Corollary 2.13 with $A(t) = -1$, $P(t) = I$, $K = 1$, $\alpha = 1$, $\alpha_1 = \alpha_2 = 1/2$, $r(t) \equiv 1/8$, $\mu(t) \equiv 1/8$, $M = 1$, $C_\mu = C_r = 1/8$, $\theta = 1/4 < 1$, and $\tilde{\theta} = 1/2 < 1$.
  - `counterexample_any_conjugacy_exact_formula` proves that **every** topological conjugacy $(H, G)$ between $x' = -x - \frac{1}{8}\mathrm{clamp}(x, -1, 1)$ and $y' = -y$ satisfies $H(0, 0) = 0$ and $H(0, \xi) = \frac{9}{8}\xi^{8/9}$ for all $\xi \in (0, 1)$.
  - `counterexample_not_lipschitz` proves that for every $L \ge 0$, there exists $\xi \in (0, 1)$ with $\|H(0, \xi) - H(0, 0)\| > L \|\xi - 0\|$.
- **Adjusted Formulations Formalized**:
  1. **Invariant-manifold Lipschitz regularity of `H(t, ·)`** (`Papers/arxiv_2201_12945/ManifoldRegularity.lean`, `conjH_unstable_component_lipschitz_on_stable`, `conjH_stable_component_lipschitz_on_unstable`, `conjH_lipschitz_on_globally_bounded_orbits`): Step 1-1's estimate holds unconditionally under `IsGlobalPerturbation` whenever $(x, \bar{x})$ lie on the stable manifold $[t, \infty)$ (controlling $(I - P(t))(H(t, x) - H(t, \bar{x}))$), on the unstable manifold $(-\infty, t]$ (controlling $P(t)(H(t, x) - H(t, \bar{x}))$), or on globally bounded trajectories.
  2. **Inverse Hölder regularity of `G(t, ·)`** (`Papers/arxiv_2201_12945/Regularity.lean`, `theorem_2_2_nonuniform_inverse_holder`, `theorem_2_2_inverse_holder`, `theorem_2_2_local_inverse_holder`): `conjG` satisfies `‖G(t, y) - G(t, y_bar)‖ ≤ q ‖y - y_bar‖^β` on unit-ball pairs `‖y - y_bar‖ ≤ 1`, and satisfies `‖G(t, y) - G(t, y_bar)‖ ≤ ‖y - y_bar‖ + q ‖y - y_bar‖^β` globally on `ℝⁿ`, while `dispG` is globally `β`-Hölder (`‖dispG A P f t t y - dispG A P f t t y_bar‖ ≤ q ‖y - y_bar‖^β` for all `y, y_bar ∈ ℝⁿ`). Note that `theorem_2_2_inverse_holder` (and `theorem_2_2_nonuniform_inverse_holder`, `theorem_2_2_local_inverse_holder`) explicitly includes the bounded-coefficient and unit-integral hypotheses `0 < M`, `∀ t, ‖A t‖ ≤ M`, `0 ≤ C_μ`, `∀ t, ∫_t^{t+1} μ(s) ds ≤ C_μ`, `0 ≤ C_r`, and `∀ t, ∫_t^{t+1} r(s) ds ≤ C_r` used in Step 1-2 of the source proof.
  3. **Omission of the false `H`-Lipschitz claim in Corollary 2.14** (`Papers/arxiv_2201_12945/Corollaries.lean`, `corollary_nonuniform_dichotomy`): `corollary_nonuniform_dichotomy` proves the convolution cancellation identity, global and local topological conjugacy, and inverse Hölder regularity of `conjG`, while omitting the false global Lipschitz claim on `H` inherited from Theorem 2.11.

### 2. Negative-Branch Exponent Typo in Example 2.1

- **Compiled Location (`arXiv:2201.12945v1`)**:
  - `main.tex`, Section 2, Example 2.1 (lines 654 and 676).
- **Description & Repair**:
  For $H_1(x_1) = -(1 - \varepsilon)^{-3} |x_1|^{1 - \varepsilon}$ on $x_1 < 0$ (and $H_2(x_2) = -(1 - \varepsilon)^{-3} |x_2|^{1 - \varepsilon}$ on $x_2 < 0$), the inverse map on $y_1 < 0$ (resp. $y_2 < 0$) is $G_1(y_1) = -(1 - \varepsilon)^3 |y_1|^{1/(1 - \varepsilon)}$; lines 654 and 676 print the exponent on $(1 - \varepsilon)$ as $-4/3$ instead of $3$. `Papers/arxiv_2201_12945/Examples.lean` (`example22G1`, `example22G2`, `example22G1_left_inv`, `example22G1_right_inv`) formalizes the exact inverse with $(1 - \varepsilon)^3$.

### 3. Local Lipschitz Constant Typo in Theorem 2.7 (`theorem_local`)

- **Compiled Location (`arXiv:2201.12945v1`)**:
  - `main.tex`, Section 2, Theorem 2.7 (lines 257–265).
- **Description & Repair**:
  The source statement of Theorem 2.7 writes $\|f(t, x) - f(t, \bar{x})\| \le 2 r(t) \|x - \bar{x}\|$ on $\overline{B}_\varepsilon(0)$, whereas Lemma 2.6 and Remark 2.8 only double $r(t)$ when extending $f$ radially from $\overline{B}_\varepsilon(0)$ to $\mathbb{R}^n$. `Papers/arxiv_2201_12945/Linearization.lean` (`theorem_local`) clarifies this convention by assuming $\|f(t, x) - f(t, \bar{x})\| \le r(t) \|x - \bar{x}\|$ on `Metric.closedBall 0 ε` and applying `2 * r(t)` to the radial extension `ODE.radialBallExtend ε f`.

## Source & Attribution

- **Title**: *Higher regularity of homeomorphisms in the Hartman-Grobman theorem and a conjecture on its sharpness*
- **Author(s)**: Weijie Lu, Manuel Pinto, Y-H Xia
- **Copyright**: Copyright © 2022 Weijie Lu, Manuel Pinto, Y-H Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.12945 (`arXiv:2201.12945v1`, 2022-01-30); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries, examples, and open-conjecture formulations in Weijie Lu, Manuel Pinto, and Y-H Xia (`arXiv:2201.12945v1`), built on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`EuclideanSpace ℝ (Fin n)`, `ODE.HasUniformExpDichotomy`, `ODE.HasNonuniformExpDichotomy`, `ODE.nonautSemilinearSol`, `ODE.nonautGreenOp`, and `ODE.expKernelOp`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Topological conjugacy & bounded-unit-integral corollaries**: Global topological conjugacy (Theorem 2.5), local topological conjugacy on `Metric.closedBall 0 ε` (Theorem 2.7), and bounded-unit-integral linearization (Corollary 2.10) are proved unconditionally in `Linearization.lean` via Lemmas 3.1–3.7.
- **Invariant manifolds & manifold Lipschitz regularity**: Forward and backward half-line variation-of-constants characterizations (Lemma 3.8), existence, uniqueness, and exponential decay along the stable and unstable invariant manifolds (Lemma 3.9), the planar diagonal specialization (Example 3.1), and Lipschitz regularity of the linearization `conjH` along the invariant manifolds and globally bounded orbits are proved in `InvariantManifold.lean` and `ManifoldRegularity.lean`.
- **Inverse Hölder regularity & autonomous / nonuniform corollaries**: Picard successive approximations (Lemma 3.2), global and local Hölder continuity of the inverse conjugacy `conjG` on unit-ball pairs `‖y - y_bar‖ ≤ 1` and linear-plus-Hölder bounds globally (Theorem 2.11 Step 1–2), the autonomous hyperbolic corollary (Corollary 2.13), and the nonuniform exponential dichotomy corollary (Corollary 2.14) are proved in `Regularity.lean` and `Corollaries.lean`.
- **Counterexample & formalization notes**: As documented in `## Formalization Notes` and formalized in `Errata.lean`, the global Lipschitz bound `‖H(t, x) - H(t, x̄)‖ ≤ p ‖x - x̄‖` on all of `ℝⁿ` asserted in Theorem 2.11 and Corollary 2.13 does not hold for general off-manifold initial conditions (`x' = -x - (1/8) clamp(x, -1, 1)` on `ℝ` satisfies every hypothesis of Theorems 2.5 and 2.11 and Corollary 2.13 while admitting no Lipschitz conjugacy). Both the sharp invariant-manifold Lipschitz regularity of `conjH` (`ManifoldRegularity.lean`) and the inverse Hölder regularity of `conjG` (`Regularity.lean`) are formalized unconditionally.
- **Explicit examples & open sharpness conjectures**: Examples 2.1, 2.2, and 2.3 are formalized in `Examples.lean`. The two open sharpness conjectures posed at the end of Section 2.4.2 (asking whether the regularity of `H` and `G` is sharp) are defined as canonical `Prop` predicates (`ODE.HartmanGrobmanGlobalSharpnessConjecture` and `ODE.HartmanGrobmanLocalSharpnessConjecture`) in `PaperLib.Analysis.ODE.NonautonomousDichotomy.Conjecture` and bridged to `Papers.arxiv_2201_12945` in `Examples.lean`.

## Module Map

| File | Role | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv-2201.12945.lean` | Root umbrella | Re-exports all eight modules below |
| `Papers/arxiv-2201.12945/Defs.lean` | Standing definitions & kernels | `isTopConjugate`, `isLocalTopConjugate`, `HasMatrixExpDichotomy`, `IsGlobalPerturbation`, `solX`, `solY`, `dispH`, `dispG`, `conjH`, `conjG` |
| `Papers/arxiv-2201.12945/Linearization.lean` | Global & local topological conjugacy | `lemma_3_2`–`lemma_3_8`, `theorem_2_1`, `theorem_local`, `corollary_2_6_global`, `corollary_2_6_local` |
| `Papers/arxiv-2201.12945/InvariantManifold.lean` | Half-line Green equations & invariant manifolds | `lemma_3_9_forward`, `lemma_3_9_backward`, `lemma_3_10_stable_manifold`, `lemma_3_10_stable_decay`, `lemma_3_10_unstable_manifold`, `lemma_3_10_unstable_decay` |
| `Papers/arxiv-2201.12945/ManifoldRegularity.lean` | Planar specialization & manifold Lipschitz bounds | `example_2_0_planar_manifold`, `conjH_unstable_component_lipschitz_on_stable`, `conjH_stable_component_lipschitz_on_unstable`, `conjH_lipschitz_on_globally_bounded_orbits` |
| `Papers/arxiv-2201.12945/Regularity.lean` | Picard convergence & inverse Hölder regularity | `IsNonuniformPerturbation`, `picardG`, `tendsto_picardG_dispG`, `theorem_2_1_nonuniform`, `theorem_2_4_nonuniform`, `theorem_2_2_nonuniform_inverse_holder`, `theorem_2_2_inverse_holder`, `theorem_2_2_local_inverse_holder` |
| `Papers/arxiv-2201.12945/Corollaries.lean` | Autonomous & nonuniform corollaries | `exists_uniformExpDichotomy_of_isSpectrallyHyperbolic`, `corollary_global_hg`, `corollary_global_hg_of_isSpectrallyHyperbolic`, `integral_exp_nonuniform_mul_damped_eq_expKernelOp`, `corollary_nonuniform_dichotomy` |
| `Papers/arxiv-2201.12945/Examples.lean` | Explicit examples & sharpness conjecture bridges | `example21F`, `example22F`, `example23H`, `globalSharpnessConjecture_implies_isTopConjugate`, `localSharpnessConjecture_implies_isLocalTopConjugate` |
| `Papers/arxiv-2201.12945/Errata.lean` | Counterexample to global Lipschitz bound on `conjH` | `counterexampleA`, `counterexampleF`, `counterexample_satisfies_hypotheses`, `counterexample_any_conjugacy_exact_formula`, `counterexample_not_lipschitz` |
| `## Formalization Notes` | Formalization notes documentation | Formal formalization notes for `arXiv:2201.12945v1` |
