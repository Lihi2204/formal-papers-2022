# An error estimate for the Gauss-Jacobi-Lobatto quadrature rule

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Concetta Laurita, *"An error estimate for the Gauss-Jacobi-Lobatto quadrature rule"* (`arXiv:2201.08454v1`).

All definitions, intermediate inequalities, node–weight comparisons, quadrature error estimates, and sharpness counterexamples in this formalization are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero unproved axioms.

## Source & Attribution

- **Title**: *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*
- **Author(s)**: Concetta Laurita
- **Copyright**: Copyright © 2022 Concetta Laurita (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.08454 (`arXiv:2201.08454`, version `arXiv:2201.08454v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Formalized Results

This repository formalizes the compiled LaTeX source (`Laurita.tex`, `arXiv:2201.08454v1`) inside `namespace Papers.arxiv_2201_08454` on shared orthogonal-polynomial and weighted Jacobi approximation carriers:

- **Section 1 (Setup & Uniform Estimate)**: The $(n+2)$-point Gauss–Jacobi–Lobatto quadrature decomposition (`lobatto_quadrature_decomposition`), exactness on algebraic polynomials of degree at most $2n + 1$ (`lobatto_exactness`), and the uniform-norm error estimate on $C([-1, 1])$ (`lobatto_uniform_error_estimate`).
- **Section 2.2 (Jacobi Asymptotics & Favard Inequalities)**:
  - Weighted Jacobi Favard inequalities in $L^p_{w^{\alpha,\beta}}([-1, 1])$ (`jacobi_favard_step`, `jacobi_favard_iterated`), proved from scratch under the sharp admissibility conditions $1 \le p$, $p\alpha > -1$, and $p\beta > -1$ (together with the natural domain bound $r \le n$).
  - Gauss–Jacobi node spacing (`gauss_jacobi_node_spacing`), Christoffel number asymptotics (`gauss_jacobi_christoffel_bounds`), orthonormal leading-coefficient ratio bounds (`orthonormal_jacobi_leadingCoeff_pos`, `orthonormal_jacobi_leadingCoeff_ratio_bounds`), Nevai's zero identity (`nevai_jacobi_zero_identity`), and the repaired $(\gamma, \delta)$ endpoint and near-endpoint asymptotics (`orthonormal_jacobi_endpoint_bounds_repaired`, `orthonormal_jacobi_near_one_bounds_repaired`, `orthonormal_jacobi_near_neg_one_bounds_repaired`).
- **Section 3 Lemma 3.1 (Node–Weight Equivalence and Bounds)**: Alternative integral formulas (`lobatto_weight_zero_alt_integral`, `lobatto_weight_interior_alt_integral`, `lobatto_weight_interior_eq_christoffel_div`, `lobatto_weight_last_alt_integral`) and the uniform node–weight comparisons $w_0 \le C\,\Delta t_0\,w^{\alpha,\beta}(t_1)$, $w_k \sim \Delta t_k\,w^{\alpha,\beta}(t_k)$ ($1 \le k < n$), $w_n \sim \Delta t_{n-1}\,w^{\alpha,\beta}(t_n)$, and $w_{n+1} \le C\,\Delta t_n\,w^{\alpha,\beta}(t_n)$ for all $n \ge 1$ (`lobatto_node_weight_relations`).
- **Section 3 Theorem 3.1 (Weighted $L^1$ Sobolev Quadrature Error Estimate)**: Interior factor comparability (`lobatto_interior_factor_equiv`), nodal sum trace estimates (`lobatto_nodal_sum_bound_repaired`, `lobatto_nodal_sum_bound_r1`), Mastroianni–Russo derivative bounds (`mastroianni_russo_derivative_bound`, `mastroianni_russo_iteratedDeriv_bound`), and the repaired quadrature error estimates `quadr_error_estimate` (and its $r = 1$ specialization `quadr_error_estimate_r1`) and `quadr_error_estimate_canonical_trace`:
  $$|e_n(f)| \le \frac{C}{(2n)^r}\,E_{2n+1-r}\bigl(f^{(r)}\bigr)_{\varphi^r w^{\alpha,\beta}, 1}$$
  under the sharp conditions $\alpha, \beta > -1$, $r \ge 1$, $r \ge 2\alpha + 2$, $r \ge 2\beta + 2$, continuity on $[-1, 1]$ (or via the unique continuous Sobolev trace representative on $(-1, 1)$), and the domain bounds $n \ge 1$, $r \le 2n + 1$.
- **Statement Discrepancies & Witnesses**: As detailed in [Formalization Notes](#formalization-notes), the compiled preprint states the main quadrature error estimate without the endpoint trace thresholds $r \ge 2\alpha + 2$ and $r \ge 2\beta + 2$ or boundary continuity specification, and contains typos in Section 2.2 Eqs. (9)–(11), the Favard hypotheses, and the proofs of Lemma 3.1 and Theorem 3.1. Every mathematical discrepancy is backed by explicit compiling counterexamples in `ErrataWitnesses.lean`.

## Repository Layout

### Paper Formalization (`Papers/arxiv_2201_08454/`)

| File | Contents |
| :--- | :--- |
| [`Papers/arxiv_2201_08454.lean`](Papers/arxiv_2201_08454/) | Public root module re-exporting all paper sub-modules |
| [`WeightBounds.lean`](Papers/arxiv_2201_08454/WeightBounds.lean) | Section 1 quadrature setup and uniform bound, Section 2.2 Jacobi/Gauss–Jacobi bounds, and Section 3 Lemma 3.1 |
| [`ErrorEstimate.lean`](Papers/arxiv_2201_08454/ErrorEstimate.lean) | Section 2.2 weighted Jacobi Favard bounds, Section 3 nodal sum and Mastroianni–Russo estimates, and Theorem 3.1 (`quadr_error_estimate`, `quadr_error_estimate_canonical_trace`) plus concrete non-$C^2$ witness |
| [`ErrataWitnesses.lean`](Papers/arxiv_2201_08454/ErrataWitnesses.lean) | Concrete counterexamples backing [Formalization Notes](#formalization-notes) |
| [Formalization Notes](#formalization-notes) | Statement discrepancies and threshold notes for `arXiv:2201.08454v1` |

### Shared Library Foundations (`PaperLib/`)

- **Gauss–Jacobi–Lobatto Quadrature & Asymptotics**:
  - [`PaperLib/Analysis/OrthogonalPolynomials/JacobiLobatto.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/JacobiLobatto.lean): nodes, weights, polynomial exactness, symmetry, Gamma closed forms, and uniform quadrature error bound.
  - `PaperLib/Analysis/OrthogonalPolynomials/JacobiAsymptotics/{Basic,ZeroWeightBounds,SoninGronwall,MarkovStieltjes,WeightUpperBound,WeightBounds}.lean`: orthonormal Jacobi asymptotics, node spacing, Christoffel number estimates, and Lobatto node–weight asymptotics.
- **Weighted $L^p$ Jacobi Sobolev Spaces, Hardy & Favard Theory**:
  - `PaperLib/Analysis/Approximation/WeightedJacobiL1/{Defs,BestApprox,TrigWeight,FejerKernel,RegTrigWeight,Bernstein,EndpointTrace,Hardy,HardyLp,FejerConvolution,ContinuousTrace,Favard}.lean`: weighted $L^p_{w}$ and Sobolev $W_r^p(w)$ spaces, best polynomial approximation error, trigonometric Bernstein and Fejér convolution bounds, endpoint trace inequalities, unique continuous boundary modification, and general $1 \le p < \infty$ weighted Jacobi Favard and Mastroianni–Russo inequalities.

## Formalization Notes

### Statement Notes and Errata (`arXiv:2201.08454v1`)

This document records mathematical discrepancies, omitted sharpness hypotheses, and boundary regularity clarifications identified while formalizing Concetta Laurita, *"An error estimate for the Gauss-Jacobi-Lobatto quadrature rule"* (`arXiv:2201.08454v1`, compiled source `Laurita.tex`) under standard Lean axioms. Every discrepancy listed below is paired with a compiling counterexample on canonical carriers in [`ErrataWitnesses.lean`](Papers/arxiv_2201_08454/ErrataWitnesses.lean) and a verified repaired statement in [`WeightBounds.lean`](Papers/arxiv_2201_08454/WeightBounds.lean) or [`ErrorEstimate.lean`](Papers/arxiv_2201_08454/ErrorEstimate.lean).

### Summary

1. **Endpoint trace threshold `r ≥ max (2α + 2) (2β + 2)` and boundary continuity (`Laurita.tex:321-387`)**: Theorem 3.1 (Eq. (16)), the intermediate inequality Eq. (17), and the $r = 1$ bound Eq. (19) omit the conditions $r \ge 2\alpha + 2$, $r \ge 2\beta + 2$ and a continuous endpoint specification on $[-1, 1]$. For $r < 2\alpha + 2$ or $r < 2\beta + 2$, the inequalities fail even for polynomials (`erratum_first_inequality_r1`, `erratum_quadr_error_est_r1`, `erratum_estimater1_bound`, `erratum_quadr_error_est_r2`, `erratum_quadr_error_est_left_r2`). Under `1 ≤ r`, `2 * α + 2 ≤ r`, `2 * β + 2 ≤ r`, together with the natural index-domain bounds `1 ≤ n` and `r ≤ 2 * n + 1`, Theorem 3.1 holds both for `ContinuousOn f (Icc (-1) 1)` (`quadr_error_estimate`) and unconditionally via the unique continuous Sobolev trace representative on `[-1, 1]` (`quadr_error_estimate_canonical_trace`).
2. **Outer-interval factor equivalence and endpoint step bounds (`Laurita.tex:351-359`)**: The proof of Theorem 3.1 asserts Eq. (18) ($1 \pm t_k \sim 1 \pm t \sim 1 \pm t_{k+1}$) for $k = 0, \ldots, n$ and $\Delta t_0, \Delta t_n \sim \sqrt{1 - t^2}/n$ on $(-1, t_1]$ and $[t_n, 1)$, which fail as $t \to \mp 1$ (`erratum_boundary_factor_left_zero`, `erratum_boundary_factor_right_zero`, `erratum_delta_left_not_le_phi`, `erratum_delta_right_not_le_phi`). On interior subintervals $[t_k, t_{k+1}]$ ($1 \le k < n$), these comparisons hold uniformly (`lobatto_interior_factor_equiv`), while the boundary nodes $t_0 = -1$ and $t_{n+1} = 1$ are controlled via weighted Sobolev endpoint traces when $r \ge 2\alpha + 2$ and $r \ge 2\beta + 2$.
3. **Parameter labels in Section 2.2 Eqs. (9)–(11) (`Laurita.tex:233-241`)**: Eqs. (9), (10), and (11) state bounds for $p_n^{\gamma,\delta}$ with exponents $\alpha + \frac{1}{2}$ and $\beta + \frac{1}{2}$ instead of $\gamma + \frac{1}{2}$ and $\delta + \frac{1}{2}$ (`erratum_endpoint_one_param_mismatch`, `erratum_near_one_param_mismatch`, `erratum_endpoint_neg_one_param_mismatch`, `erratum_near_neg_one_param_mismatch`); Section 3 uses the $(\gamma, \delta)$ form instantiated at $\gamma = \alpha + 1$, $\delta = \beta + 1$ (`WeightBounds.lean`).
4. **Singular rational bounds in the proof of Lemma 3.1 (`Laurita.tex:284, 308`)**: The proof claims $(t - t_1)^2 / (1 + t) \le C$ and $(t - t_n)^2 / (1 - t) \le C$ on $(-1, 1)$, whereas both ratios are unbounded near $t = \mp 1$ (`erratum_lemma_ratio_left_unbounded`, `erratum_lemma_ratio_right_unbounded`). The conclusion of Lemma 3.1 (Eqs. (12a)–(12c)) holds unconditionally for all $\alpha, \beta > -1$ and $n \ge 1$ (`lobatto_node_weight_relations`).
5. **Admissibility conditions in the Section 2.2 Favard inequalities (`Laurita.tex:204-212`)**: Eqs. (3)–(4) are phrased for a general weight $w$ without positivity/doubling assumptions (`erratum_favard_general_weight`) and omit $p\alpha > -1$, $p\beta > -1$ for Jacobi weights (`erratum_favard_jacobi_lp_nonintegrable`); both hold for Jacobi weights $w^{\alpha,\beta}$ under $1 \le p$, $p\alpha > -1$, $p\beta > -1$ (together with the natural index-domain guard $r \le n$ in `jacobi_favard_step`, `jacobi_favard_iterated`).
6. **Non-mathematical minor typos in `Laurita.tex`**: Lines 304–305 write $w_{m+1}$ instead of $w_{n+1}$, and line 367 writes $(n+1)$ quadrature formula for the $(n+2)$-point rule (Eq. (1)).

### Detailed Discrepancy Log

### 1. Endpoint Trace Threshold and Boundary Continuity (`Laurita.tex:321-387`)
- **Compiled source**: `Laurita.tex:321-387`, Theorem 3.1, Eqs. (16), (17), and (19).
- **Issue**: Evaluating the Lobatto rule $e_n(f)$ involves pointwise endpoint values $f(\pm 1)$, and the weights satisfy $w_0 \sim n^{-(2\beta+2)}$ and $w_{n+1} \sim n^{-(2\alpha+2)}$. For a general function $f \in W_r^1(w^{\alpha,\beta})$ without $r \ge 2\alpha + 2$ and $r \ge 2\beta + 2$ (and without specifying continuous boundary values on $[-1, 1]$), $w_0|f(-1)| + w_{n+1}|f(1)|$ cannot be bounded by $\|f\|_{L^1(w^{\alpha,\beta})} + n^{-r}\|f^{(r)}\|_{L^1(\varphi^r w^{\alpha,\beta})}$. In fact, even for the smooth family $f_m(t) = ((1 + t)/2)^m$, taking $m \to \infty$ gives $E_{2n+1-r}(f_m^{(r)})_{\varphi^r w^{\alpha,\beta}, 1} \sim m^{(r - (2\alpha + 2))/2}$ (up to bounded degree-0/1 comparisons), whereas $|e_n(f_m)| \ge w_{n+1} - O(m^{-(\alpha + 1)}) \sim 1$ when $r < 2\alpha + 2$ (and symmetrically at $t = -1$ via $g_m(t) = f_m(-t)$ when $r < 2\beta + 2$).
- **Counterexamples**:
  - `erratum_first_inequality_r1`, `erratum_quadr_error_est_r1`, `erratum_estimater1_bound` (`α = 0, β = 0, n = 1, r = 1`, where $1 < 2\alpha + 2 = 2$).
  - `erratum_quadr_error_est_r2` (`α = 1, β = 0, n = 1, r = 2`, where $2 < 2\alpha + 2 = 4$).
  - `erratum_quadr_error_est_left_r2` (`α = 0, β = 1, n = 1, r = 2`, where $2\alpha + 2 \le 2$ holds but $2 < 2\beta + 2 = 4$).
- **Repaired formalization**: `lobatto_nodal_sum_bound_repaired`, `lobatto_nodal_sum_bound_r1`, `quadr_error_estimate_r1`, `quadr_error_estimate`, and `quadr_error_estimate_canonical_trace` in [`ErrorEstimate.lean`](Papers/arxiv_2201_08454/ErrorEstimate.lean). Note that for $r = 1$, the repaired bound holds in the regime $-1 < \alpha \le -\frac{1}{2}$ and $-1 < \beta \le -\frac{1}{2}$ (which includes Chebyshev weights of the first kind $\alpha = \beta = -\frac{1}{2}$).

### 2. Outer-Interval Factor Equivalence and Endpoint Step Bounds (`Laurita.tex:351-359`)
- **Compiled source**: `Laurita.tex:353`, Eq. (18), and `Laurita.tex:357-358`.
- **Issue**: On $[t_0, t_1] = [-1, t_1]$, $1 + t \to 0$ as $t \to -1^+$, whereas $1 + t_1 > 0$ and $\Delta t_0 = 1 + t_1 > 0$ are fixed strictly positive quantities for each $n$, so $1 + t_1 \le C(1 + t)$ and $\Delta t_0 \le C\sqrt{1 - t^2}/n$ fail near $t = -1$; symmetrically on $[t_n, 1]$, $1 - t_n \le C(1 - t)$ and $\Delta t_n \le C\sqrt{1 - t^2}/n$ fail near $t = 1$.
- **Counterexamples**: `erratum_boundary_factor_left_zero`, `erratum_boundary_factor_right_zero`, `erratum_delta_left_not_le_phi`, and `erratum_delta_right_not_le_phi` in [`ErrataWitnesses.lean`](Papers/arxiv_2201_08454/ErrataWitnesses.lean).
- **Repaired formalization**: Restricted Eq. (18) and mesh equivalence to interior intervals $[t_k, t_{k+1}]$ ($1 \le k < n$, `lobatto_interior_factor_equiv`), and replaced the boundary interval estimates by the weighted Sobolev endpoint trace bounds in [`ErrorEstimate.lean`](Papers/arxiv_2201_08454/ErrorEstimate.lean).

### 3. Endpoint Asymptotics Parameter Mismatch (`Laurita.tex:233-241`)
- **Compiled source**: `Laurita.tex:233-241`, Eqs. (9)–(11).
- **Issue**: These three equations bound $p_n^{\gamma,\delta}(t)$ near $t = 1$ and $t = -1$ using $n^{\alpha + 1/2}$ and $n^{\beta + 1/2}$ instead of $n^{\gamma + 1/2}$ and $n^{\delta + 1/2}$.
- **Counterexamples**: `erratum_endpoint_one_param_mismatch`, `erratum_near_one_param_mismatch`, `erratum_endpoint_neg_one_param_mismatch`, and `erratum_near_neg_one_param_mismatch` in [`ErrataWitnesses.lean`](Papers/arxiv_2201_08454/ErrataWitnesses.lean).
- **Repaired formalization**: `orthonormal_jacobi_endpoint_bounds_repaired`, `orthonormal_jacobi_near_one_bounds_repaired`, and `orthonormal_jacobi_near_neg_one_bounds_repaired` in [`WeightBounds.lean`](Papers/arxiv_2201_08454/WeightBounds.lean).

### 4. Singular Rational Factors in the Proof of Lemma 3.1 (`Laurita.tex:284, 308`)
- **Compiled source**: `Laurita.tex:284` and `Laurita.tex:308`.
- **Issue**: While $(t - t_1)^2 / (1 + t)$ and $(t - t_n)^2 / (1 - t)$ diverge as $t \to -1^+$ and $t \to 1^-$ respectively, the statement of Lemma 3.1 (Eqs. (12a)–(12c)) remains true for every $\alpha, \beta > -1$ and $n \ge 1$.
- **Counterexamples**: `erratum_lemma_ratio_left_unbounded` and `erratum_lemma_ratio_right_unbounded` in [`ErrataWitnesses.lean`](Papers/arxiv_2201_08454/ErrataWitnesses.lean).
- **Repaired formalization**: Proved unconditionally via explicit Gamma function expressions for $w_0$ and $w_{n+1}$ in [`WeightBounds.lean`](Papers/arxiv_2201_08454/WeightBounds.lean) (`lobatto_weight_zero_asymptotics`, `lobatto_node_weight_relations`).

### 5. Favard Inequality Hypotheses (`Laurita.tex:204-212`)
- **Compiled source**: `Laurita.tex:204-212`, Eqs. (3)–(4).
- **Issue**: Eqs. (3)–(4) are stated for "a general weight function $w(t)$" without restricting to doubling/Jacobi weights and without requiring $p\alpha, p\beta > -1$ in $L^p_{w^{\alpha,\beta}}$.
- **Counterexamples**: `erratum_favard_general_weight` (integrable nonnegative weight vanishing on $(-1/2, 1/2)$) and `erratum_favard_jacobi_lp_nonintegrable` ($1 \notin L^2_{w^{-1/2, 0}}$) in [`ErrataWitnesses.lean`](Papers/arxiv_2201_08454/ErrataWitnesses.lean).
- **Repaired formalization**: `jacobi_favard_step` and `jacobi_favard_iterated` in [`ErrorEstimate.lean`](Papers/arxiv_2201_08454/ErrorEstimate.lean).
