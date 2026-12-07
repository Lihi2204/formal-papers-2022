# Global Rigidity of Vertex Scaling on Polyhedral Surfaces (`arXiv:2204.08172v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xu Xu and Chao Zheng, *A new proof for global rigidity of vertex scaling on polyhedral surfaces* (`arXiv:2204.08172v1`).

## Formalization Notes

The following discrepancies in display formulas were identified while formalizing Xu Xu and Chao Zheng, *A new proof for global rigidity of vertex scaling on polyhedral surfaces* (`arXiv:2204.08172v1`, `main.tex`). Neither discrepancy affects the validity of the main global rigidity theorems.

### 1. Numerical Denominator Constant in Vinberg's Hyperbolic Area Formula

- **Source location**: Section 2, proof of Lemma 2.5 (, `main.tex`, line 335).
- **Note**: The source displays the hyperbolic triangle area $S$ in terms of the half-perimeter $p = \frac{1}{2}(l_i + l_j + l_k)$ and quadratic form $Q$ as
  $$\tan^2\frac{S}{4} = \tanh\frac{p}{2}\tanh\frac{p-l_i}{2}\tanh\frac{p-l_j}{2}\tanh\frac{p-l_k}{2} = \frac{\xi_i^{-2}\xi_j^{-2}\xi_k^{-2} Q}{64 \cosh^2\frac{p}{2}\cosh^2\frac{p-l_i}{2}\cosh^2\frac{p-l_j}{2}\cosh^2\frac{p-l_k}{2}}.$$
  Because $\sinh x = 2\sinh(x/2)\cosh(x/2)$ introduces a factor of $2^4 = 16$ (rather than $64$) across the four half-perimeter factors, the exact denominator constant is $16$:
  $$\tan^2\frac{S}{4} = \frac{\xi_i^{-2}\xi_j^{-2}\xi_k^{-2} Q}{16 \cosh^2\frac{p}{2}\cosh^2\frac{p-l_i}{2}\cosh^2\frac{p-l_j}{2}\cosh^2\frac{p-l_k}{2}}.$$
  This constant factor does not affect the boundary limit $Q \to 0 \implies S \to 0$.
- **Lean counterexample & amended theorem**: Formalized in [`HyperbolicAdmissible.lean`](Papers/arxiv_2204_08172/HyperbolicAdmissible.lean) by `Papers.arxiv_2204_08172.not_tan_quarter_hyperArea_sq_eq_div_64_witness` (evaluating at the nondegenerate equilateral triangle $\widetilde{l} = (1, 1, 1)$ and $u = (0, 0, 0)$) and `Papers.arxiv_2204_08172.tan_quarter_hyperArea_sq_eq_hyperQuadraticQ_div` (proving the exact identity with denominator $16$).

### 2. Omitted Cross Term in the Euclidean Degenerate-Region Threshold Formula

- **Source location**: Section 5, Theorem 5.3 (, `main.tex`, line 643).
- **Note**: The source displays the closed degenerate region $V_i \subseteq \mathbb{R}^3 \setminus \Omega^E_{ijk}(\widetilde{l})$ as
  $$V_i = \left\{(u_i, u_j, u_k) \in \mathbb{R}^3 \;\middle|\; u_i \le -\ln\left(\widetilde{l}_j^2 e^{-u_j} + \widetilde{l}_k^2 e^{-u_k}\right) + 2\ln\widetilde{l}_i\right\},$$
  omitting the cross term $2\widetilde{l}_j\widetilde{l}_k e^{-(u_j+u_k)/2}$ inside the logarithm. Solving the triangle-inequality failure $l_j + l_k \le l_i$ under $l_m = \widetilde{l}_m e^{(u_{m+1}+u_{m+2})/2}$ yields
  $$e^{-u_i/2} \ge \frac{\widetilde{l}_j e^{-u_j/2} + \widetilde{l}_k e^{-u_k/2}}{\widetilde{l}_i},$$
  so the exact boundary is
  $$u_i \le -2\ln\left(\widetilde{l}_j e^{-u_j/2} + \widetilde{l}_k e^{-u_k/2}\right) + 2\ln\widetilde{l}_i = -\ln\left(\left(\widetilde{l}_j e^{-u_j/2} + \widetilde{l}_k e^{-u_k/2}\right)^2\right) + 2\ln\widetilde{l}_i.$$
  The printed inequality instead characterizes the non-acute locus $h_i^E \le 0$ (`euclidSignH_nonpos_iff_le_printed_bound`), which intersects the open admissible space $\Omega^E_{ijk}(\widetilde{l})$.
- **Lean counterexample & amended theorem**: Formalized in [`EuclideanAdmissible.lean`](Papers/arxiv_2204_08172/EuclideanAdmissible.lean) by `Papers.arxiv_2204_08172.not_compl_euclidAdmissibleSpace_eq_printed_formula_witness` (showing that for $\widetilde{l} = (1, 1, 1)$, the admissible point $u = (-\ln 2, 0, 0) \in \Omega^E_{ijk}(\widetilde{l})$ satisfies the printed inequality) and `Papers.arxiv_2204_08172.mem_euclidDegenRegionV_iff_le_threshU` (proving the exact characterization of $V_i$).

## Source & Attribution

- **Title**: *A new proof for global rigidity of vertex scaling on polyhedral surfaces*
- **Author(s)**: Xu Xu, Chao Zheng
- **Copyright**: Copyright © 2022 Xu Xu, Chao Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.08172 (`arXiv:2204.08172v1`); arXiv math.GT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of `main.tex` (`arXiv:2204.08172v1`) across Sections 1–5, including the variational global rigidity theorem (Theorem 1.2) for both piecewise hyperbolic (PH) and piecewise linear (PL) vertex scaling on closed connected triangulated surfaces $(M, \mathcal{T})$, without invoking $3$-dimensional hyperbolic polyhedral volumes.

All declarations are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor typographical slips in display formulas in `arXiv:2204.08172v1` (the denominator constant `64` vs. `16` in the proof of Lemma 2.5 and the omitted cross term in the threshold formula of Theorem 5.3) are documented with Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

All project declarations reside in `namespace Papers.arxiv_2204_08172` and are exported by [`Papers/arxiv_2204_08172.lean`](Papers/arxiv_2204_08172/).

| Source Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Section 1 (`main.tex:46-127`) | [`SurfaceMetrics.lean`](Papers/arxiv_2204_08172/SurfaceMetrics.lean) | Discrete metrics (`IsDiscreteMetric`), PL and PH inner angles (`euclidCornerAngle`, `hyperCornerAngle`), combinatorial curvatures (`plCurvature`, `phCurvature`), discrete Gauss–Bonnet relations, and Euclidean/hyperbolic vertex scaling (`IsEuclidVertexScaling`, `IsHyperVertexScaling`, Definition 1.1). |
| Section 2 (`main.tex:128-371`) | [`HyperbolicAdmissible.lean`](Papers/arxiv_2204_08172/HyperbolicAdmissible.lean) | Single-triangle and parameterized hyperbolic admissible spaces $\Omega^H_{ijk}(\widetilde{l})$ and $\Omega^H_{ijk}$, quadratic criterion $Q > 0$ (Lemma 2.1), sign decomposition $h_i, h_j, h_k$ (Lemma 2.2), simple connectedness and real-analytic boundary submanifolds $\partial V_\alpha$ (Theorem 2.3), connectedness of $\Omega^H_{ijk}$ (Corollary 2.4), continuous angle extension $\widetilde{\alpha}_i$ (Lemma 2.5), Vinberg area formula, and boundary derivative blowup. |
| Section 3 (`main.tex:374-535`) | [`HyperbolicJacobian.lean`](Papers/arxiv_2204_08172/HyperbolicJacobian.lean) | Hyperbolic derivative cosine law, explicit diagonal/off-diagonal entries and symmetry of $\Lambda^H_{ijk}$ (Lemma 3.1), chain-rule matrix factorization $\Lambda^H_{ijk} = J_\alpha J_l$ with $\det \Phi > 0$ and $\det \mathcal{R} = 2$, equilateral basepoint evaluation, and strict negative definiteness (`neg_hyperScalingJacobian_posDef`, Theorem 3.2). |
| Section 4, Part 1 (`main.tex:548-558`) | [`LuoExtension.lean`](Papers/arxiv_2204_08172/LuoExtension.lean) | Coordinate differential `1`-forms, closed continuous `1`-forms (`IsClosedContinuous1Form`, Definition 4.1), Poincaré lemma, and Luo's $C^1$ convex/concave extension theorems across real-analytic codimension-$1$ submanifolds (`luo_convex_extension_analytic`, `luo_concave_extension_analytic`, Theorem 4.2). |
| Section 4, Part 2 & Theorem 1.2 (`main.tex:91-93`, `541-579`) | [`HyperbolicRigidity.lean`](Papers/arxiv_2204_08172/HyperbolicRigidity.lean) | Single-triangle potential $F^H_{ijk}$ and $C^1$ concave extension $\widetilde{F}^H_{ijk}$, global $C^1$ convex surface energy $\widetilde{F}^H$, strict monotonicity of hyperbolic combinatorial curvature, and global rigidity of hyperbolic vertex scaling (`hyperbolic_vertex_scaling_global_rigidity`, `hyperbolic_vertex_scaling_metric_unique`). |
| Section 5, Part 1 (`main.tex:581-647`, `688-691`) | [`EuclideanAdmissible.lean`](Papers/arxiv_2204_08172/EuclideanAdmissible.lean) | Single-triangle and parameterized Euclidean admissible spaces $\Omega^E_{ijk}(\widetilde{l})$ and $\Omega^E_{ijk}$, Heron quadratic criterion $Q^E > 0$ (Lemma 5.1), sign trichotomy $h^E_i$ (Lemma 5.2), planar circumcenter signed-distance identity (Remark 1), simple connectedness and real-analytic boundaries (Theorem 5.3), and continuous angle extension (Lemma 5.5). |
| Section 5, Part 2 (`main.tex:651-686`) | [`EuclideanJacobian.lean`](Papers/arxiv_2204_08172/EuclideanJacobian.lean) | Euclidean derivative cosine law, explicit entries and symmetry of $\Lambda^E_{ijk}$, equilateral basepoint spectrum, negative semi-definiteness (`neg_euclidScalingJacobian_posSemidef`), and exact constant-vector null space $\{(t, t, t) \mid t \in \mathbb{R}\}$ (`ker_toLin'_euclidScalingJacobian`, Theorem 5.4). |
| Section 5, Part 3 & Theorem 1.2 (`main.tex:91-93`, `692-705`) | [`EuclideanRigidity.lean`](Papers/arxiv_2204_08172/EuclideanRigidity.lean) | Single-triangle Euclidean potential $F^E_{ijk}$ and $C^1$ concave extension $\widetilde{F}^E_{ijk}$ with $+t\pi$ shift equivariance, global $C^1$ convex surface energy $\widetilde{F}^E$, strict monotonicity modulo constants, and global rigidity of Euclidean vertex scaling up to global constant shifts (`euclidean_vertex_scaling_global_rigidity`, `euclidean_vertex_scaling_metric_unique_up_to_homothety`). |
