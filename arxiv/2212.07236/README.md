# Hardy Inequalities on Metric Measure Spaces, IV: The Case $p = 1$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Ruzhansky, Anjali Shriwastawa, and Bankteshwar Tiwari, *Hardy inequalities on metric measure spaces, IV: The case $p = 1$* (`arXiv:2212.07236v1`, Forum Mathematicum, 2024).

## Source & Attribution

- **Title**: *Hardy inequalities on metric measure spaces, IV: The case $p=1$*
- **Author(s)**: Michael Ruzhansky, Anjali Shriwastawa, Bankteshwar Tiwari
- **Copyright**: Copyright © 2024 Michael Ruzhansky, Anjali Shriwastawa, Bankteshwar Tiwari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07236 (`arXiv:2212.07236v1`); DOI: https://doi.org/10.1515/forum-2023-0319; Forum Mathematicum
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable mathematical definition, lemma, theorem, corollary, and proof in the compiled source (`main.tex`, lines 1–645) is formalized inside `namespace Papers.arxiv_2212_07236` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- In Corollary 3.4 (hyperbolic spaces $\mathbb{H}^n$, $n = m + 1 \ge 1$), the formalization establishes the exact necessary and sufficient parameter conditions (`HyperbolicHardyCond`) and provides compiling counterexamples on `TauCeti.Mostow.HypSpace` at the two boundary loci $(\alpha, \beta) = (0, \frac{n-1}{q})$ and $(\alpha, \beta) = (0, \frac{n}{q})$; see [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2212_07236/PolarHardy.lean`](Papers/arxiv_2212_07236/PolarHardy.lean):
  - **Section 1**: Classical $L^p$ Hardy inequality on $(b, \infty)$ (`classical_hardy_lintegral`, `classical_hardy_integral`), metric-measure polar decomposition (`polar_lintegral_formula`), Bradley's $1 < p \le q < \infty$ two-weight characterization (`theorem1_1_lintegral_iff`, `theorem1_1_complex_iff`), and the $p = 1$ announcement (`theorem1_2_announcement`).
  - **Section 2(i)–(iv)**: Canonical polar decomposition realizations on Euclidean spaces (`euclidean_polar_example`), homogeneous Lie groups with arbitrary quasi-norms (`homogeneous_group_polar_example`), hyperbolic spaces (`hyperbolic_space_polar_example`), and Cartan–Hadamard manifolds (`cartan_hadamard_polar_example`).
  - **Section 3.1**: Endpoint $p = 1$, $1 \le q < \infty$ two-weight radial Hardy characterization and sharp best constant $C = A$ (`theorem3_1_lintegral_iff`, `theorem3_1_complex_iff`, `theorem3_1_bestConstant`, `theorem3_1_bestConstant_complex`, `theorem3_1_bochner`), concrete unit-constant Euclidean witness (`euclidean_endpoint_witness_unit_const`), and complete formal proof of the conjugate $p = 1$ radial Hardy theorem with sharp best constant (`theorem3_2_lintegral_iff`, `theorem3_2_complex_iff`, `theorem3_2_bestConstant`, `theorem3_2_bestConstant_complex`, `theorem3_2_bochner`).
- [`Papers/arxiv_2212_07236/HomogeneousApplications.lean`](Papers/arxiv_2212_07236/HomogeneousApplications.lean):
  - **Section 2.1**: Homogeneous Lie group dilations, homogeneous dimension $Q$, Haar dilation scaling (`homogeneous_group_haar_dilation_measure`, `homogeneous_group_lintegral_dilation`, `homogeneous_group_integral_dilation`), uniqueness of the Radon surface measure on the unit quasi-sphere (`homogeneous_group_quasiSphereMeasure_unique`), and polar integration (`homogeneous_group_polar_lintegral`, `homogeneous_group_polar_integral`).
  - **Section 3.2(a)**: Power-weight radial endpoint constant evaluation and Corollary 3.3 (`corollary3_3_complex_iff`, `corollary3_3_lintegral_iff`, `corollary3_3_bestConstant_complex`, `corollary3_3_bestConstant`) with sharp constant $|\mathfrak{S}|^{1/q} |\beta q - Q|^{-1/q}$, together with concrete instantiations on Euclidean space (`euclidean_corollary3_3`) and the Heisenberg group with Korányi quasi-norm (`heisenberg_corollary3_3`).
- [`Papers/arxiv_2212_07236/HyperbolicCartanHadamard.lean`](Papers/arxiv_2212_07236/HyperbolicCartanHadamard.lean):
  - **Section 3.2(b)**: Hyperbolic space $\mathbb{H}^n$ (`TauCeti.Mostow.HypSpace m`, $n = m + 1 \ge 1$) power-$\sinh$ weights, sharp repaired Corollary 3.4 (`HyperbolicHardyCond`, `hyperbolic_radialHardyOp_iff_and_best_const`, `hyperbolic_complex_hardy_iff_and_best_const`), and boundary counterexamples (`hyperbolic_counterexample_lower_boundary`, `hyperbolic_counterexample_upper_boundary`).
  - **Section 3.2(c)**: Cartan–Hadamard manifolds of constant sectional curvature $-b$ ($b \ge 0$, dimension $n \ge 1$), covering both the flat case $b = 0$ (`flatCartanHadamard_hardy_iff_and_best_const`, instantiated on `EuclideanSpace ℝ (Fin (d + 1))` in `euclideanSpace_power_hardy_iff_and_best_const`) and the negatively curved case $b > 0$ (`negCurvCartanHadamard_hardy_iff_and_best_const`, instantiated on the hyperbolic model metric in `hyperbolicModel_hardy_iff_and_best_const`).
- [Formalization Notes](#formalization-notes): Mathematical discrepancies and typographical notes identified during formalization.

## Formalization Notes

Source: Michael Ruzhansky, Anjali Shriwastawa, and Bankteshwar Tiwari, *Hardy inequalities on metric measure spaces, IV: The case $p = 1$*, `arXiv:2212.07236v1` (`main.tex`, lines 1–645).

### 1. Boundary Regimes in Corollary 3.4 (`main.tex:411-421`)

### Statement in Source

For hyperbolic space $\mathbb{H}^n$ ($n \ge 1$; `TauCeti.Mostow.HypSpace m` with $n = m + 1$), $1 \le q < \infty$, and $\alpha, \beta \in \mathbb{R}$, Corollary 3.4 (`main.tex:416-420`) states that the weighted $p = 1$ radial Hardy inequality
$$
\left(\int_{\mathbb{H}^n} \left(\int_{\mathbb{B}(a, |x|_a)} |f(y)|\,dy\right)^q (\sinh |x|_a)^{-\beta q}\,dx\right)^{1/q}
\le C \int_{\mathbb{H}^n} |f(x)| (\sinh |x|_a)^{\alpha}\,dx
$$
holds for all measurable $f : \mathbb{H}^n \to \mathbb{C}$ if and only if:
- **(a)** for $-\beta q + n \ge 0$: $\alpha \le 0$ and $\alpha + \beta \ge \frac{n-1}{q}$;
- **(b)** for $-\beta q + n < 0$: $\alpha \le 0$ and $\frac{n-1}{q} \le \alpha + \beta \le \frac{n}{q}$.

### Mathematical Discrepancy & Compiling Counterexamples

Two boundary lines allowed by condition **(a)** cause the radial endpoint constant
$$
A = |\mathbb{S}^{n-1}|^{1/q} \sup_{R > 0} \left(\int_R^{\infty} (\sinh \rho)^{-\beta q + n - 1}\,d\rho\right)^{1/q} \left(\operatorname*{ess\,sup}_{0 < r \le R} (\sinh r)^{-\alpha}\right)
$$
to diverge ($A = \infty$), so no finite constant $C < \infty$ exists:

1. **Upper-tail boundary $\beta = \frac{n-1}{q}$ (in particular $(\alpha, \beta) = (0, \frac{n-1}{q})$)**:
   In the large-$R$ asymptotic (`main.tex:398`), the source writes $\beta \ge \frac{n-1}{q}$ rather than $\beta > \frac{n-1}{q}$. When $\beta = \frac{n-1}{q}$, the integrand $(\sinh \rho)^{-\beta q + n - 1} = 1$ is not integrable on $(R, \infty)$ for any $R > 0$. Testing $f = \mathbf{1}_{\overline{\mathbb{B}}(a, 1)}$ yields $+\infty$ on the left-hand side while the right-hand side is $\operatorname{vol}(\overline{\mathbb{B}}(a, 1)) < \infty$.
   Formalized disproof: `Papers.arxiv_2212_07236.hyperbolic_counterexample_lower_boundary` in [`HyperbolicCartanHadamard.lean`](Papers/arxiv_2212_07236/HyperbolicCartanHadamard.lean).

2. **Small-radius logarithmic boundary $-\beta q + n = 0$ with $\alpha = 0$, i.e., $(\alpha, \beta) = (0, \frac{n}{q})$**:
   In the small-$R$ asymptotic (`main.tex:404-408`), integrating $\rho^{-\beta q + n - 1}$ via the power rule $\frac{1}{-\beta q + n}\rho^{-\beta q + n}$ omits the logarithmic case $-\beta q + n = 0$ ($\beta = \frac{n}{q}$), where $\int_R^L (\sinh \rho)^{-1}\,d\rho \sim \ln(L/R) \to +\infty$ as $R \to 0^+$. When $\alpha = 0$, the inner weight factor $\sup_{0 < r \le R} (\sinh r)^{-\alpha} = 1$ does not damp this logarithmic divergence. Testing $f = \mathbf{1}_{\overline{\mathbb{B}}(a, R)}$ as $R \to 0^+$ shows that the ratio of left-hand side to right-hand side grows without bound.
   Formalized disproof: `Papers.arxiv_2212_07236.hyperbolic_counterexample_upper_boundary` in [`HyperbolicCartanHadamard.lean`](Papers/arxiv_2212_07236/HyperbolicCartanHadamard.lean).

### Sharp Repair

Splitting $-\beta q + n \ge 0$ into $-\beta q + n > 0$ and $-\beta q + n = 0$ and requiring strict inequality $\beta > \frac{n-1}{q}$ gives the exact necessary and sufficient characterization (`Papers.arxiv_2212_07236.HyperbolicHardyCond`):
- **(a)** when $-\beta q + n > 0$: $\alpha \le 0$, $\beta > \frac{n-1}{q}$, and $\alpha + \beta \ge \frac{n-1}{q}$;
- **(b)** when $-\beta q + n = 0$: $\alpha < 0$ and $\alpha + \beta \ge \frac{n-1}{q}$ (equivalently $-\frac{1}{q} \le \alpha < 0$, with $\beta = \frac{n}{q} > \frac{n-1}{q}$);
- **(c)** when $-\beta q + n < 0$: $\alpha \le 0$ and $\frac{n-1}{q} \le \alpha + \beta \le \frac{n}{q}$.

Proved in `Papers.arxiv_2212_07236.hyperbolic_complex_hardy_iff_and_best_const` and `Papers.arxiv_2212_07236.hyperbolic_radialHardyOp_iff_and_best_const` in [`HyperbolicCartanHadamard.lean`](Papers/arxiv_2212_07236/HyperbolicCartanHadamard.lean).

### 2. Minor Typographical & Convention Notes

- **Essential supremum in Theorems 1.2, 3.1, and 3.2 (`main.tex:152, 266, 298-299, 339`)**: In the weight condition $A < \infty$, the paper writes pointwise $\sup_{y \in \mathbb{B}(a, R)} v^{-1}(y)$ (and $\sup_{y \in \mathbb{X} \setminus \mathbb{B}(a, R)} v^{-1}(y)$ in Theorem 3.2), while the necessity proof relies on the positive-measure superlevel sets $|\widetilde{P}_n| > 0$ (`main.tex:298-299`). The formalization uses the measure-theoretic essential supremum `essSup`, which is invariant under modifying $v$ on null sets and matches the necessity argument directly.
- **Inner modulus in Corollary 3.3 (Eq. (3.16), `main.tex:370`)**: Theorems 1.1, 1.2, 3.1, 3.2, Corollary 3.4, and Section 3.2(c) place the modulus inside the inner integral (`∫⁻ z in ..., ‖f z‖ₑ` and `∫ z in ..., ‖f z‖`), matching `main.tex:131, 148, 262, 335, 414`. Equation (3.16) (`main.tex:370`) writes $\int_{\mathbb{B}(0, |x|)} f(y)\,dy$ without absolute value bars around $f(y)$; [`HomogeneousApplications.lean`](Papers/arxiv_2212_07236/HomogeneousApplications.lean) formalizes both the `ℝ≥0∞` form (`corollary3_3_lintegral_iff`, `corollary3_3_bestConstant`) and the complex Bochner form (`corollary3_3_complex_iff`, `corollary3_3_bestConstant_complex`, which places `‖·‖ₑ` outside the inner integral `‖∫ z in ..., f z‖ₑ`, mathematically equivalent when universally quantified over all measurable $f : \mathbb{G} \to \mathbb{C}$).
- **Implicit nontriviality and dimension conditions (`main.tex:218-224, 367-378, 422-443`)**: Homogeneous Lie group polar decompositions and Corollary 3.3 explicitly take `[Nontrivial G]` ($Q > 0$, corresponding to $\mathbb{R}^N$ with $N \ge 1$ in `main.tex:218-224`), since a trivial group $G = \{1\}$ has $Q = 0$, empty unit sphere, and satisfies the Corollary 3.3 inequality at $(\alpha, \beta) = (0, 0)$ with $C = 1$ while failing $\beta q > Q$ and $\alpha < 0$. In Section 3.2(c) (`main.tex:422-443`), `1 ≤ Module.finrank ℝ E` ($n \ge 1$) is explicit (constant sectional curvature $\mathbb{K}_M = -b$ is non-vacuous for $n \ge 2$ and holds vacuously for $n = 1$, where the radial area density reduces to $1$).
- **Curvature scale factor in Section 3.2(c) (`main.tex:439`)**: The intermediate display writes $\sinh(b\mu)$ in the numerator of the Jacobian factor, which is a typographical slip for $\sinh(\sqrt{b}\mu)$ as stated in `main.tex:424` and `main.tex:440`.
