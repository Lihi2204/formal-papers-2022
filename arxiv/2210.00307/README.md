# Primal Characterizations of Error Bounds for Composite-convex Inequalities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zhou Wei, Michel Théra, and Jen-Chih Yao, *Primal Characterizations of Error Bounds for Composite-convex Inequalities* (`arXiv:2210.00307v1`).

## Formalization Notes

The notes below record statement discrepancies identified in the source preprint (`arXiv:2210.00307v1`) during formalization in Lean 4, together with compiling counterexamples and amended statements inside `namespace Papers.arxiv_2210_00307`.

### 1. Proposition 2.1 at $C = D = \emptyset$

- **Source location**: Section 2, Equations (2.1)–(2.2) and Proposition 2.1 (Equation (2.3)).
- **Note**: Equation (2.2) explicitly defines the Hausdorff-Pompeiu excess at empty sets by $\mathbf{e}(\emptyset, \emptyset) := \infty$ (and $\mathbf{e}(\emptyset, D) := 0$ when $D \neq \emptyset$). Proposition 2.1 states unconditionally for arbitrary subsets $C, D \subseteq \mathbb{X}$ that
  $$\mathbf{e}(C, D) = \inf\{\tau \ge 0 : C \subseteq D + \tau \mathbf{B}_{\mathbb{X}}\}.$$
  When $C = D = \emptyset$, the inclusion $\emptyset \subseteq \emptyset + \tau \mathbf{B}_{\mathbb{X}} = \emptyset$ holds for every $\tau \ge 0$, so the right-hand infimum equals $0$, whereas $\mathbf{e}(\emptyset, \emptyset) = \infty$.
- **Counterexample**: `Papers.arxiv_2210_00307.excess_empty_empty_ne_sInf_closedBall` (`Papers/arxiv_2210_00307/Preliminaries.lean`) proves on every real seminormed space $X$ that `excess (∅ : Set X) (∅ : Set X) = ⊤` while the closed-ball inclusion infimum equals `0`.
- **Formalized statement**: `Papers.arxiv_2210_00307.excess_eq_sInf_closedBall` (`Papers/arxiv_2210_00307/Preliminaries.lean`) establishes the closed-unit-ball characterization under the sharp nonemptiness condition `C.Nonempty ∨ D.Nonempty` (with `excess_eq_sInf_closedBall_of_right_nonempty` covering `D.Nonempty`).

### 2. Lemma 3.2: Pointwise vs. Neighborhood Fréchet Differentiability

- **Source location**: Section 3, Lemma 3.2 (Equation (3.20)).
- **Note**: Lemma 3.2 assumes that $\varphi : \mathbb{X} \to \mathbb{Y}$ is Fréchet differentiable *at* $\bar{x}$ and metrically regular around $\bar{x}$, and concludes that there exists $\delta > 0$ such that
  $$\mathbf{T}^{\mathbf{B}}(\varphi^{-1}(A), x) = \nabla\varphi(x)^{-1}(\mathbf{T}^{\mathbf{B}}(A, \varphi(x)))$$
  for all $x \in \mathbf{B}(\bar{x}, \delta) \cap \varphi^{-1}(A)$. The proof applies Fréchet differentiability of $\varphi$ at $x$ across the neighborhood $\mathbf{B}(\bar{x}, \delta) \cap \varphi^{-1}(A)$, which does not follow from differentiability at $\bar{x}$ alone.
- **Counterexample**: `Papers.arxiv_2210_00307.exists_counterexample_posTangentConeAt_preimage_pointwise_diff` (`Papers/arxiv_2210_00307/ShapiroContact.lean`) constructs on $\mathbb{X} = \mathbb{Y} = \mathbb{R} \times \mathbb{R}$ the globally bi-Lipschitz shear $\varphi(x_1, x_2) = (x_1, x_2 - \mathrm{dist}(x_1, S))$ with $S = (-\infty, 0] \cup \{1/(k+1) : k \in \mathbb{N}\} \cup [1, \infty)$ and the closed half-space $A = \{(y_1, y_2) \in \mathbb{R}^2 : y_1 \le y_2\}$ at $\bar{x} = (0, 0)$. Here $\varphi$ is Fréchet differentiable at $(0, 0)$ (with $\nabla\varphi(0, 0) = I_2$) and metrically regular around $(0, 0)$, yet every neighborhood of $(0, 0)$ contains points $x_k = (1/(k+2), 1/(k+2)) \in \varphi^{-1}(A)$ where $\mathbf{T}^{\mathbf{B}}(\varphi^{-1}(A), x_k) = \{(w_1, w_2) : w_1 + |w_1| \le w_2\}$ is non-convex and therefore cannot equal $L^{-1}(\mathbf{T}^{\mathbf{B}}(A, \varphi(x_k)))$ for any continuous linear map $L$.
- **Formalized statement**: `Papers.arxiv_2210_00307.eventually_posTangentConeAt_preimage_eq` (`Papers/arxiv_2210_00307/ShapiroContact.lean`) proves the neighborhood preimage tangent cone identity under neighborhood Fréchet differentiability (`∀ᶠ x in 𝓝 xBar, DifferentiableAt ℝ φ x`), which holds automatically wherever Lemma 3.2 is invoked for $C^1$ mappings in Proposition 3.4 (`hasFirstOrderShapiroContactAt_preimage_of_isMetricallyRegularSingleAt`).

### 3. Theorem 4.3 and Corollary 4.1(ii): Fixed-Constant Sufficiency

- **Source location**: Section 4, Theorem 4.3 and Corollary 4.1(ii).
- **Note**: Theorem 4.3 fixes $\tau > 0$ up front and asserts equivalence between:
  - `(i)` $\varphi(x) \le 0$ has a local error bound at $\bar{x}$ with constant $\tau > 0$;
  - `(ii)` there exists $\delta > 0$ such that $\mathbf{e}(\varphi'_H(x, \cdot)^{-1}(-\infty, 1], \mathbf{T}^{\mathbf{B}}(\mathbf{S}_\varphi, x)) \le \tau$ for all $x \in \mathrm{bd}(\mathbf{S}_\varphi) \cap \mathbf{B}(\bar{x}, \delta)$;
  - `(iii)` there exists $\delta > 0$ such that $\mathbf{d}(h, \mathbf{T}^{\mathbf{B}}(\mathbf{S}_\varphi, x)) \le \tau \max\{\varphi'_H(x, h), 0\}$ for all $h \in \mathbb{X}$ and all $x \in \mathrm{bd}(\mathbf{S}_\varphi) \cap \mathbf{B}(\bar{x}, \delta)$.
  Corollary 4.1(ii) similarly asserts equivalence with $\varphi'_H(x, \cdot) \le 0$ having a global error bound with the same constant $\tau$ on $\mathrm{bd}(\mathbf{S}_\varphi) \cap \mathbf{B}(\bar{x}, \delta)$. While `(i) → (ii)` and `(ii) ↔ (iii)` hold with the exact constant $\tau$, deriving `(i)` from Theorem 4.1(ii) yields the perturbed constant $(\tau + \varepsilon + \tau\varepsilon)/(1 - \varepsilon - \tau\varepsilon) > \tau$, so `(ii)` implies a local error bound for every $\tau' > \tau$ (equivalently $\tau(\mathbf{S}_\varphi, \bar{x}) \le \tau$) rather than attainment of the exact constant $\tau$.
- **Counterexample**: Using the smooth quadratic function $\varphi(x) = x - x^2$ (`quadTestFun`) on $\mathbb{X} = \mathbb{R}$ at $\bar{x} = 0$ with $\tau = 1$, `Papers.arxiv_2210_00307.counterexample_theorem_four_three_same_constant` and `Papers.arxiv_2210_00307.counterexample_corollary_four_one_same_constant` (`Papers/arxiv_2210_00307/ErrorBoundModulus.lean`) prove that all standing and local assumptions hold together with `(ii)`, `(iii)`, and the global directional error bound at $\tau = 1$, while $\mathbf{d}(x, \mathbf{S}_\varphi) = x > x - x^2 = 1 \cdot [\varphi(x)]_+$ for every $x \in (0, 1/2)$, so `HasLocalErrorBoundWith quadTestFun 0 1` fails.
- **Amended statements**: `Papers.arxiv_2210_00307.hasLocalErrorBoundWith_of_exists_ball_primalExcessAt_le` and `hasLocalErrorBoundWith_of_exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv` prove the reverse implications for every $\tau' > \tau$; `localErrorBoundModulus_le_iff_forall_gt_exists_ball` and `localErrorBoundModulus_le_iff_forall_gt_exists_ball_infEDist` give exact modulus-level equivalences ($\tau(\mathbf{S}_\varphi, \bar{x}) \le \tau$); and `tfae_hasLocalErrorBoundAt_primalExcessAt_infEDist` and `hasLocalErrorBoundAt_iff_exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv` establish the full existential equivalences.

## Source & Attribution

- **Title**: *Primal Characterizations of Error Bounds for Composite-convex Inequalities*
- **Author(s)**: Zhou Wei, Michel Théra, Jen-Chih Yao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2210.00307 (`arXiv:2210.00307v1`, submitted 2022-10-01; arXiv math.OC).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, intermediate lemmas, propositions, theorems, corollaries, and worked examples in Sections 2–4 of `arXiv:2210.00307v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with adjusted formulations and compiling counterexamples for three boundary/regularity discrepancies recorded in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2210_00307.lean` — Top-level umbrella module re-exporting all submodules under `namespace Papers.arxiv_2210_00307`.
- `Papers/arxiv_2210_00307/Preliminaries.lean` — Section 2 preliminaries (Bouligand tangent cone sequential and scaling lemmas, Hausdorff-Pompeiu excess and Proposition 2.1, lower Hadamard directional derivative and epigraphical tangent cone identity, Shen–Yao–Zheng variational boundary projection Lemma 2.1) and Section 3 core definitions (Definitions 3.1, 3.2, and 3.3).
- `Papers/arxiv_2210_00307/MetricRegularity.lean` — Derivative range closedness under directional preimage subregularity (Proposition 3.1), derivative surjectivity, openness of metric regularity, product metric regularity, and linearized preimage distance bounds under non-meagre derivative range (Lemma 3.1).
- `Papers/arxiv_2210_00307/ShapiroContact.lean` — Epigraphical Shapiro graph-approximation and Hadamard characterizations (Proposition 3.2), preimage Bouligand tangent cone representation (Lemma 3.2), and a 2D bi-Lipschitz shear counterexample demonstrating the necessity of neighborhood Fréchet differentiability.
- `Papers/arxiv_2210_00307/SmoothPreimageShapiro.lean` — Preservation of the Shapiro first-order contact property under Robinson qualification for closed convex cones (Proposition 3.3) and under metrically regular $C^1$ mappings between Banach spaces (Proposition 3.4).
- `Papers/arxiv_2210_00307/GeneralErrorBounds.lean` — Local error bounds, local error bound modulus, primal excess, global directional error bounds, pointwise directional characterization (Proposition 4.1), and necessary and sufficient primal excess conditions (Theorem 4.1).
- `Papers/arxiv_2210_00307/ErrorBoundModulus.lean` — Exact boundary-limsup local error bound modulus formula (Theorem 4.2), three-way primal error bound equivalences (Theorem 4.3), global directional error bound equivalences (Corollary 4.1), and smooth quadratic counterexamples for fixed-constant sufficiency.
- `Papers/arxiv_2210_00307/CompositeConvex.lean` — Right-hand lower Dini directional derivatives, Phelps's local Lipschitz theorem on `interior (effDom f)` in Banach spaces, composite lower Hadamard directional derivative identity (Lemma 4.1), composite-convex error bound characterizations and exact modulus formulas (Theorems 4.4 and 4.5), Examples 4.1 and 4.2, and a 2D Euclidean unit-disk witness.

## Key Theorem Correspondence

| Paper Item | Lean Declaration(s) in `Papers.arxiv_2210_00307` |
|:--- |:--- |
| Proposition 2.1 (Equation (2.3)) | `excess_eq_sInf_closedBall`, `excess_eq_sInf_closedBall_of_right_nonempty`, `excess_empty_empty_ne_sInf_closedBall` |
| Lemma 2.1 | `exists_frontier_lt_infDist_and_posTangentConeAt`, `exists_mem_lt_infDist_and_posTangentConeAt`, `exists_proj_lt_infDist_and_posTangentConeAt` |
| Definition 3.1 (Equation (3.1)) | `IsMetricallyRegularMultifunctionAt`, `IsMetricallyRegularSingleAt`, `isMetricallyRegularSingleAt_iff_isMetricallyRegularAt` |
| Definition 3.2 (Equation (3.10)) | `HasShapiroContactOrderAt`, `HasFirstOrderShapiroContactAt`, `HasFirstOrderShapiroContactAround` |
| Definition 3.3 | `HasEpiShapiroContactAt` |
| Proposition 3.1 (Equation (3.2)) | `isClosed_range_fderiv_of_infEDist_preimage_le`, `surjective_fderiv_of_isMetricallyRegularSingleAt` |
| Proposition 3.2 (Equations (3.11)–(3.12)) | `hasEpiShapiroGraphApproxAt_of_hasEpiShapiroContactAt`, `hasEpiShapiroGraphApproxAt_of_hasHadamardShapiroUpperAt`, `hasEpiShapiroContactAt_iff_hasEpiShapiroGraphApproxAt_of_continuousOn` |
| Proposition 3.3 | `hasFirstOrderShapiroContactAt_preimage_of_robinson` |
| Proposition 3.4 | `hasFirstOrderShapiroContactAt_preimage_of_isMetricallyRegularSingleAt` |
| Lemma 3.1 (Equations (3.13)–(3.14)) | `exists_infEDist_preimage_fderiv_le_of_not_isMeagre`, `exists_ball_infEDist_preimage_fderiv_le_of_contDiffAt` |
| Lemma 3.2 (Equation (3.20)) | `posTangentConeAt_preimage_eq_of_isMetricallyRegularSingleAt`, `eventually_posTangentConeAt_preimage_eq`, `exists_counterexample_posTangentConeAt_preimage_pointwise_diff` |
| Theorem 4.1 (Equation (4.4)) | `exists_radius_primalExcessAt_le_of_hasLocalErrorBoundWith`, `exists_primalExcessAt_le_of_hasLocalErrorBoundAt`, `hasLocalErrorBoundWith_eps_of_primalExcessAt_le`, `hasLocalErrorBoundWith_of_primalExcessAt_le`, `hasLocalErrorBoundAt_of_primalExcessAt_le` |
| Theorem 4.2 (Equation (4.13)) | `hasLocalErrorBoundAt_iff_limsup_primalExcessAt_lt_top`, `localErrorBoundModulus_eq_limsup_primalExcessAt` |
| Proposition 4.1 (Equation (4.14)) | `primalExcessAt_le_iff_forall_infEDist_le` |
| Theorem 4.3 | `tfae_hasLocalErrorBoundAt_primalExcessAt_infEDist`, `localErrorBoundModulus_le_iff_forall_gt_exists_ball`, `localErrorBoundModulus_le_iff_forall_gt_exists_ball_infEDist`, `counterexample_theorem_four_three_same_constant` |
| Corollary 4.1 | `exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv`, `hasLocalErrorBoundWith_of_exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv`, `hasLocalErrorBoundAt_iff_exists_ball_hasGlobalErrorBoundWith_hadamardLowerDeriv`, `counterexample_corollary_four_one_same_constant` |
| Theorem 4.4 | `localErrorBoundModulus_comp_eq_limsup`, `hasLocalErrorBoundAt_comp_iff_limsup_lt_top` |
| Lemma 4.1 | `eventually_hadamardLowerDeriv_comp_eq_rightDirDeriv` |
| Theorem 4.5 | `localErrorBoundModulus_comp_eq_limsup_of_continuous`, `hasLocalErrorBoundAt_comp_iff_limsup_lt_top_of_continuous` |
| Examples 4.1 & 4.2 | `example_four_one`, `example_four_two` |
