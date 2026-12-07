# Discrete Sectional Curvature for Graphs (`arxiv-2212.04406`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Cosine Rule-Based Discrete Sectional Curvature for Graphs* by J. F. Du Plessis and Xerxes D. Arsiwalla (`arXiv:2212.04406v1`).

## Source & Attribution

- **Title**: *A Cosine Rule-Based Discrete Sectional Curvature for Graphs*
- **Author(s)**: J. F. Du Plessis, Xerxes D. Arsiwalla
- **Copyright**: Copyright © 2022 J. F. Du Plessis, Xerxes D. Arsiwalla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.04406 (`arXiv:2212.04406v1`); DOI: https://doi.org/10.1093/comnet/cnad022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Foundations

- **Source version**: Formalized against `main.tex` (`arXiv:2212.04406v1`, dated 2 December 2022).
- **Verification**: Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Namespace**: All paper-specific definitions, lemmas, theorems, and witnesses live inside `namespace Papers.arxiv_2212_04406` and are exported via [`Papers/arxiv_2212_04406.lean`](Papers/arxiv_2212_04406/).
- **Coverage**: Formalizes all mathematical definitions, identities, root existence and uniqueness proofs, geometric bisection recovery theorems, asymptotic expansions, continuum convergence guarantees, and repaired statements from `arXiv:2212.04406v1`. Section 2.1.1 (Eqs. (1)–(7)) is formalized for positive-definite Riemannian manifolds (matching the paper's Riemannian hypersphere-average formulation; Lorentzian extensions are noted in the paper as future work). Empirical Monte Carlo random geometric graph sampling runs, numerical plots, and nonlinear least-squares curve-fitting visualizations (Figures 4–15, 17–22, 24–27) are backed by the formalized analytic, metric, and combinatorial theorems.

---

## Section-to-Module Mapping

| Paper Section (`main.tex`) | Content | Lean Module(s) |
| --- | --- | --- |
| Section 2.1.1 (`\label{sec:Riem}`, Eqs. (1)–(7)) | Riemannian sectional curvature and spherical-average Ricci/scalar/Einstein tensor formulas ($G_{uu} = -(n-1)(n-2)/2\,\bar{K}_{u^\perp}$ on Riemannian manifolds) | [`PaperLib.Geometry.Riemannian.EinsteinTensor`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/EinsteinTensor.lean) |
| Section 2.1.1 (`\label{sec:Riem}`, Eqs. (8)–(12)) | Unified cosine rule, spherical/Euclidean/hyperbolic specializations, complex continuation, $K \to 0$ limits, Note 1 hyperbolic sign counterexample & repair | [`UnifiedCosineRule.lean`](Papers/arxiv_2212_04406/UnifiedCosineRule.lean) |
| Section 2.1.2, Appendix A | Master residual monotonicity, global root existence & uniqueness on $(-\infty, \pi^2/\max(a,b,c)^2]$ for both $x < 0$ and $x > 0$, Notes 4–5 counterexamples & repairs, `discreteSectionalCurvature` API | [`MasterEquation.lean`](Papers/arxiv_2212_04406/MasterEquation.lean) |
| Sections 2.1.1–2.1.2 (Figs. `\ref{fig:tikzTriang}` & `\ref{fig:embedded}`) | Geometric laws of cosines and exact geodesic cut-and-bisect curvature recovery on `SphereSpace`, `EuclideanSpace`, and `HyperbolicSpace` | [`ConstantCurvatureRecovery.lean`](Papers/arxiv_2212_04406/ConstantCurvatureRecovery.lean) |
| Section 2.1.2 (Fig. `\ref{fig:curv}`), Sections 3–4, Section 5 | Unit-leg `(1, 1, c)` curve asymptotics, continuity of `discreteSectionalCurvature`, sample mean & MAE convergence, and `vertexSectionalCurvature` estimator | [`ConvergenceAndVertexCurvature.lean`](Papers/arxiv_2212_04406/ConvergenceAndVertexCurvature.lean) |
| Sections 2.2–2.4 (`\label{sec:distortion}`, Eqs. (13)–(15)) & Section 6.2 | All-pairs log-ratio metric distortion, Note 2 diagonal-convention counterexamples, repaired off-diagonal `metricDistortion`, graph effective edge lengths, and Hard Annulus RGGs | [`MetricDistortion.lean`](Papers/arxiv_2212_04406/MetricDistortion.lean) |
| Section 6 & Section 6.1 (`\label{sec:compare}`, Eqs. (16)–(17)) | Forman–Ricci negative average bound for $\bar{d} > 2$, Wolfram–Ricci space-form ball volume expansions, and Note 3 2D coefficient counterexample & repair ($-K/48$ vs $-K/12$) | [`CurvatureComparisons.lean`](Papers/arxiv_2212_04406/CurvatureComparisons.lean) |
| Section 7.1 (Eq. (18)) | Oblate spheroid first/second fundamental forms, Gaussian curvature, curvature-radius density, and Earth radius bounds | [`OblateSpheroid.lean`](Papers/arxiv_2212_04406/OblateSpheroid.lean) |
| Section 7.2 (Table 1) | Sierpinski triangle graphs $\hat{S}_3^n$, vertex/edge counts, corner distances, and empirical curvature scaling law asymptotics | [`SierpinskiGraphs.lean`](Papers/arxiv_2212_04406/SierpinskiGraphs.lean) |

---

## Formalization Notes

Five minor mathematical discrepancies in `main.tex` (`arXiv:2212.04406v1`) are resolved below. Each note records the exact compiled source location, a concrete counterexample proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and the sharp repaired theorems proved for all downstream results.

### Note 1: Sign in the Hyperbolic Law of Cosines (`main.tex:140-143`, `arXiv:2212.04406v1`)

1. **Source location**: `main.tex` (`arXiv:2212.04406v1`), Section 2.1.1, Eq. (10), lines 140–143:
   $$\cosh\left(\frac{c}{k}\right) = \cosh\left(\frac{a}{k}\right)\cosh\left(\frac{b}{k}\right) + \sinh\left(\frac{a}{k}\right)\sinh\left(\frac{b}{k}\right)\cos(\gamma).$$
2. **Mathematical explanation & counterexample**: Under the complex substitution $K = -1 / k^2$ ($\sqrt{K} = i / k$) linking Eq. (10) to the unified cosine rule Eq. (11), we have $\cos(i x) = \cosh(x)$ and $\sin(i a / k)\sin(i b / k) = (i \sinh(a / k))(i \sinh(b / k)) = -\sinh(a / k)\sinh(b / k)$, so the sign before $\sinh(a/k)\sinh(b/k)\cos(\gamma)$ is $-$ rather than $+$. On the unit hyperbolic plane `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))` ($k = 1$, $K = -1$), the noncollinear geodesic triangle with vertices $p = \mathrm{parametrization}(0)$, $q = \mathrm{parametrization}(1, 0)$, and $r = \mathrm{parametrization}(1, 1)$ has $\cosh d(p, q) = \sqrt{2}$, $\cosh d(p, r) = \sqrt{3}$, $\cosh d(q, r) = \sqrt{6} - 1$, and $\sinh d(p, q)\sinh d(p, r)\cos\gamma = 1 \ne 0$, refuting the plus-sign equation $\sqrt{6} - 1 = \sqrt{6} + 1$.
3. **Compiling Lean disproofs** (`Papers/arxiv_2212_04406/UnifiedCosineRule.lean`):
   - `Papers.arxiv_2212_04406.erratum_hyperbolic_law_of_cosines_sign_false`
   - `Papers.arxiv_2212_04406.complex_cosRule_at_imag_eq_hyperbolic_minus`
4. **Sharp repaired theorems**:
   - `Papers.arxiv_2212_04406.unifiedCosRuleResidual_hyperbolic_eq_zero_iff` and `Papers.arxiv_2212_04406.unifiedCosRuleResidual_eq_complex` (`Papers/arxiv_2212_04406/UnifiedCosineRule.lean`)
   - `Papers.arxiv_2212_04406.hyperbolicSpace_law_of_cosines` and `Papers.arxiv_2212_04406.hyperbolicSpace_unifiedCosRuleResidual_eq_zero` on `SpaceForm.HyperbolicSpace n K` (`Papers/arxiv_2212_04406/ConstantCurvatureRecovery.lean`)

### Note 2: Diagonal Convention $\rho_f(v, v) = 1$ in All-Pairs Metric Distortion (`main.tex:225-234`, `arXiv:2212.04406v1`)

1. **Source location**: `main.tex` (`arXiv:2212.04406v1`), Section 2.2, Eqs. (13)–(15), lines 225–234:
   $$\mathrm{dist}(f) = \frac{1}{|G|^2} \sum_{u, v \in G} \left|\log(\rho_f(u, v)) - \log(\overline{\rho_f}_{\mathrm{geom}})\right|, \qquad \overline{\rho_f}_{\mathrm{geom}} = \left[\prod_{u, v \in G} \rho_f(u, v)\right]^{|G|^{-2}},$$
   with $\rho_f(v, v) = 1$, together with the claims that $\mathrm{dist}(f)$ is invariant under constant metric rescaling and reduces to Eq. (15) $\frac{1}{|G|^2} \sum_{u, v \in G} |\log(\rho'_f(u, v))|$ when $d_G$ is rescaled to $d'_G = \overline{\rho_f}_{\mathrm{geom}}\, d_G$.
2. **Mathematical explanation & counterexample**: Pinning the $|G|$ diagonal terms to $\rho_f(v, v) = 1$ while summing and taking products over all $|G|^2$ ordered pairs $(u, v) \in G \times G$ dilutes $\log \overline{\rho_f}_{\mathrm{geom}}$ by the factor $(|G| - 1)/|G|$ under metric rescaling and leaves $\rho'_f(v, v) = 1 \ne 1 / \overline{\rho_f}_{\mathrm{geom}}$ on the diagonal. On the two-point metric subspace $G = \{0, 1\} \subset \mathbb{R}$, the isometric inclusion $f_1(x) = x$ has literal all-pairs distortion $0$, whereas the $2$-scaled similarity $f_2(x) = 2x$ has $\overline{\rho_{f_2}}_{\mathrm{geom}} = \sqrt{2}$, Eq. (14) distortion $\frac{\ln 2}{2} \ne 0$ (violating scale invariance), and rescaled Eq. (15) distortion $\frac{\ln 2}{4} \ne \frac{\ln 2}{2}$ (violating the claimed reduction).
3. **Compiling Lean disproofs** (`Papers/arxiv_2212_04406/MetricDistortion.lean`):
   - `Papers.arxiv_2212_04406.erratum_allPairsDistortion_not_scale_invariant`
   - `Papers.arxiv_2212_04406.erratum_allPairsDistortion_ne_rescaled`
4. **Sharp repaired theorems** (`Papers/arxiv_2212_04406/MetricDistortion.lean`): Restricting the product and sum to distinct ordered pairs `Finset.univ.offDiag` (of cardinality $|G|(|G| - 1)$ for $|G| \ge 2$):
   - `Papers.arxiv_2212_04406.rawMetricDistortion_smul` (exact rescaling invariance)
   - `Papers.arxiv_2212_04406.metricDistortion_symm` (exact inverse-ratio symmetry)
   - `Papers.arxiv_2212_04406.metricDistortion_eq_rescaled` (exact Eq. (15) reduction)
   - `Papers.arxiv_2212_04406.metricDistortion_eq_zero_iff_similarity` (zero distortion iff metric similarity)

### Note 3: Coefficient in the 2D Wolfram–Ricci Ball Area Expansion (`main.tex:388-391`, `arXiv:2212.04406v1`)

1. **Source location**: `main.tex` (`arXiv:2212.04406v1`), Section 6.1 (*Wolfram-Ricci Curvature*), Eq. (17), lines 388–391:
   $$V_r = a r^2 \left(1 - \frac{K}{48} r^2\right).$$
2. **Mathematical explanation & counterexample**: In dimension $d = 2$, sectional curvature and Ricci scalar satisfy $K = R / 2$, i.e., $R = 2 K$. Substituting $d = 2$ and $R = 2 K$ into Eq. (16) $V_r = a r^d \bigl(1 - \frac{R}{6(d + 2)} r^2\bigr)$ gives $\frac{R}{6(2 + 2)} = \frac{2 K}{24} = \frac{K}{12}$, not $\frac{K}{48}$ (which results from substituting $R = K / 2$ instead of $R = 2 K$). On the unit $2$-sphere ($K = 1$), a geodesic disc of radius $r$ has exact area $2\pi(1 - \cos r) = \pi r^2 \bigl(1 - \frac{1}{12} r^2 + O(r^4)\bigr)$, so $(V_{2,1}(r)/(\pi r^2) - 1)/r^2 \to -1/12 \ne -1/48$ as $r \to 0^+$.
3. **Compiling Lean disproofs** (`Papers/arxiv_2212_04406/CurvatureComparisons.lean`):
   - `Papers.arxiv_2212_04406.erratum_wolfram_ricci_2d_coeff_false`
   - `Papers.arxiv_2212_04406.erratum_wolfram_ricci_unit_sphere_false`
4. **Sharp repaired theorems** (`Papers/arxiv_2212_04406/CurvatureComparisons.lean`):
   - `Papers.arxiv_2212_04406.tendsto_spaceFormBallVolume_second_order` and `Papers.arxiv_2212_04406.isLittleO_spaceFormBallVolume_second_order` (general $d \ge 1$)
   - `Papers.arxiv_2212_04406.tendsto_spaceFormBallVolume_two_second_order` (repaired 2D coefficient $-K / 12$)

### Note 4: Degenerate Boundary Triangles in Master-Equation Root Uniqueness (`main.tex:562`, `arXiv:2212.04406v1`)

1. **Source location**: `main.tex` (`arXiv:2212.04406v1`), Appendix A, line 562:
   > If $a, b, c$ satisfy the triangle inequalities, then we need to show that $f(x) = \cos(c\sqrt{x}) - \cos(a\sqrt{x})\cos(b\sqrt{x})$ has exactly two zeroes in $x \in \bigl(-\infty, \frac{\pi^2}{\max(a,b,c)^2}\bigr]$ (one being the trivial $x = 0$ root), unless $a^2 + b^2 = c^2$ in which case $x = 0$ is the only (double) root.
2. **Mathematical explanation & counterexamples**: Non-strict triangle inequalities permit degenerate triples where both existence and uniqueness fail:
   - Collinear triple $(a, b, c) = (1, 1, 2)$ satisfies $a, b, c > 0$, all non-strict triangle inequalities, and $1^2 + 1^2 = 2 \ne 4 = 2^2$, yet $f(-t^2) = \cosh(2t) - \cosh^2 t = \sinh^2 t > 0$ for all $t > 0$ and $f(t^2) = \cos(2t) - \cos^2 t = -\sin^2 t < 0$ for all $t \in (0, \pi/2]$, so $x = 0$ is the *only* root in $(-\infty, \pi^2/4]$ (no nonzero root exists).
   - Zero-leg triple $(a, b, c) = (0, 1, 1)$ satisfies all non-strict triangle inequalities and $0^2 + 1^2 = 1^2$, yet $f(x) = \cos(\sqrt{x}) - 1 \cdot \cos(\sqrt{x}) = 0$ identically for *all* $x \in \mathbb{R}$.
3. **Compiling Lean disproofs** (`Papers/arxiv_2212_04406/MasterEquation.lean`):
   - `Papers.arxiv_2212_04406.erratum_degenerate_sum_no_nonzero_root`
   - `Papers.arxiv_2212_04406.erratum_zero_leg_infinitely_many_roots`
4. **Sharp repaired theorems** (`Papers/arxiv_2212_04406/MasterEquation.lean`): Imposing strict triangle inequalities `Papers.arxiv_2212_04406.IsStrictTriangle a b c` ($0 < a, b, c$ and $c < a + b$, $b < a + c$, $a < b + c$):
   - `Papers.arxiv_2212_04406.existsUnique_nonzero_root_masterResidual` (unique nonzero root in $(-\infty, \pi^2 / \max(a,b,c)^2]$ when $c^2 \ne a^2 + b^2$, proved unconditionally under standard Lean axioms across both $x < 0$ and $x > 0$)
   - `Papers.arxiv_2212_04406.unique_root_masterResidual_of_pythagorean` ($x = 0$ is the unique root in $(-\infty, \pi^2 / \max(a,b,c)^2]$ when $c^2 = a^2 + b^2$)

### Note 5: Inverted Positive-Root Parity Statement in Appendix A.2 (`main.tex:579`, `arXiv:2212.04406v1`)

1. **Source location**: `main.tex` (`arXiv:2212.04406v1`), Appendix A.2 (*For Positive Arguments: $x > 0$*), line 579:
   > So if $a^2 + b^2 > c^2$ then there has to be an even amount of roots in the interval $(0, \frac{\pi}{\max(a,b,c)}]$, and conversely if $a^2 + b^2 < c^2$ then there has to be an odd amount of roots in the same interval.
2. **Mathematical explanation & counterexamples**: Near $t = 0^+$, $g(t) = f(t^2) = \frac{1}{2}(a^2 + b^2 - c^2)t^2 + O(t^4)$, while at the right endpoint $t_{\max} = \pi / \max(a, b, c)$ a strict triangle satisfies $g(t_{\max}) < 0$. Hence for $a^2 + b^2 > c^2$ the endpoint signs are opposite (giving an *odd* number of roots, specifically $1$), whereas for $a^2 + b^2 < c^2$ both endpoint signs are negative (giving an *even* number of roots, specifically $0$). Concretely:
   - Strict equilateral triangle $(a, b, c) = (1, 1, 1)$ satisfies $1^2 + 1^2 = 2 > 1^2$, and its positive root set in $(0, \pi^2]$ is $\{(\pi/2)^2\}$ (cardinality $1$, odd).
   - Strict obtuse triangle $(a, b, c) = (3, 3, 5)$ satisfies $3^2 + 3^2 = 18 < 25 = 5^2$, and its positive root set in $(0, (\pi/5)^2]$ is $\emptyset$ (cardinality $0$, even).
3. **Compiling Lean disproof** (`Papers/arxiv_2212_04406/MasterEquation.lean`):
   - `Papers.arxiv_2212_04406.erratum_positive_root_parity_inverted`
4. **Sharp repaired theorems** (`Papers/arxiv_2212_04406/MasterEquation.lean`):
   - `Papers.arxiv_2212_04406.existsUnique_pos_root_masterResidual` (for `IsStrictTriangle a b c` with $c^2 < a^2 + b^2$, there is a unique root in $(0, \pi^2 / \max(a,b,c)^2]$)
   - `Papers.arxiv_2212_04406.masterResidual_neg_of_pos_of_add_sq_le` (for $a, b, c > 0$ with $a^2 + b^2 \le c^2$, $f(x) < 0$ on all of $(0, \pi^2 / \max(a,b,c)^2]$, so the root set is empty)
