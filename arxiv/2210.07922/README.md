# Constructing $K$-Optimal Designs for Different Scheffé Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Haosheng Jiang, Jiali Chen, and Chongqi Zhang, *"Constructing $K$-optimal
designs for different Scheffé models"*, `arXiv:2210.07922v1` (`template.tex`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Haosheng Jiang, Jiali Chen, and Chongqi Zhang, *"Constructing $K$-optimal designs for different
Scheffé models"*, `arXiv:2210.07922v1` (`template.tex`).

---

### 1. Second-Order Scheffé Reparametrization Formulas in Equation (7)

- **Source location (`arXiv:2210.07922v1`)**:
  Section 2, Equation (7) (, `template.tex` lines 241–245).
- **Mathematical note**:
  Substituting $x_i^2 = x_i - \sum_{j \neq i} x_i x_j$ (Equation (6)) and $\sum_{i=1}^q x_i = 1$
  into the full second-degree mixture polynomial
  \[
    y = \beta_0 + \sum_{i=1}^q \beta_i x_i + \sum_{i=1}^q \beta_{ii} x_i^2
        + \sum_{1 \le i < j \le q} \beta_{ij} x_i x_j
  \]
  yields
  \[
    y = \sum_{i=1}^q (\beta_0 + \beta_i + \beta_{ii}) x_i
        + \sum_{1 \le i < j \le q} (\beta_{ij} - \beta_{ii} - \beta_{jj}) x_i x_j.
  \]
  In `template.tex`, line 242 accidentally repeats the $+\sum_{i=1}^q \beta_i x_i$ term, and line
  245 writes $\beta_0^* = \beta_0 + \beta_i + \beta_{ii}$ (for $\beta_i^*$) and
  $\beta_{ij}^* = \beta_{ij} - 2\beta_{ii}$ instead of $\beta_{ij}^* = \beta_{ij} - \beta_{ii} - \beta_{jj}$.
- **Concrete counterexample on $S^{2-1}$**:
  Take $q = 2$, $\beta_0 = 0$, $\beta = (0, 0)$, $(\beta_{11}, \beta_{22}) = (1, 0)$,
  $\beta_{12} = 0$, and $x = (1/2, 1/2) \in S^{2-1}$. Then the full second-degree polynomial
  evaluates to $1 \cdot (1/2)^2 + 0 \cdot (1/2)^2 = 1/4$, whereas the printed formula
  $\beta_{12}^* = \beta_{12} - 2\beta_{11} = -2$ gives
  $1 \cdot (1/2) + 0 \cdot (1/2) + (-2) \cdot (1/4) = 0 \ne 1/4$.
- **Lean declarations**:
  - Counterexample: [`Papers.arxiv_2210_07922.secondOrderScheffe_paper_coeff_counterexample`](Papers/arxiv_2210_07922/ScheffeModels.lean)
  - Amended identity: [`Papers.arxiv_2210_07922.secondOrderPoly_eq_secondOrderScheffe`](Papers/arxiv_2210_07922/ScheffeModels.lean)

---

### 2. Support Restriction in Lemma 3.5 and Theorem 3.6 for $q \ge 3$

- **Source location (`arXiv:2210.07922v1`)**:
  Section 3, Lemma 3.5 (, `template.tex` lines 371–393) and Theorem 3.6
  (, `template.tex` lines 395–451).
- **Mathematical note**:
  Lemma 3.5 states that for the second-order Scheffé regression function
  $\mathbf{f}(\mathbf{x}) = (x_1, \dots, x_q, x_1 x_2, \dots, x_{q-1} x_q)^{\top}$, the $q$ vertices
  and $\binom{q}{2}$ edge midpoints (the $\{q, 2\}$ simplex-lattice) constitute the support of a
  $K$-optimal design over the entire regular simplex $S^{q-1}$ with equal vertex weights and equal
  edge-midpoint weights. However, the proof of Lemma 3.5 only checks permutation symmetry of the
  weights on the $\{q, 2\}$ simplex-lattice and does not exclude support points in the interior of
  higher-dimensional faces of $S^{q-1}$.

  When $q = 1$ or $q = 2$, the $\{q, 2\}$ simplex-lattice exhausts the extreme points of the
  Rayleigh-quotient duality certificate, so the design $\xi^*$ with weights
  $r_1^* = \frac{8q - 7}{q(16q - 15)}$ and $r_2^* = \frac{16}{q(16q - 15)}$ is indeed globally
  and uniquely locally $K$-optimal over the full simplex $S^{q-1}$. For every $q \ge 1$, $\xi^*$ is
  also globally and uniquely locally $K$-optimal among all approximate designs supported on the
  $\{q, 2\}$ simplex-lattice. When $q \ge 3$, however, adding positive weight at the overall
  centroid $(1/q, \dots, 1/q) \in S^{q-1}$ strictly decreases the Euclidean spectral condition
  number $\kappa_2(M(\xi))$ below $\kappa_2(M(\xi^*))$.
- **Concrete counterexample on $S^{3-1}$**:
  For $q = 3$, let $\xi^*$ be the $\{3, 2\}$-lattice design assigning weight $17/99$ to each of the
  three vertices $(1,0,0), (0,1,0), (0,0,1)$ and weight $16/99$ to each of the three edge
  midpoints $(1/2,1/2,0), (1/2,0,1/2), (0,1/2,1/2)$, which has
  $\kappa_2(M(\xi^*)) = (\sqrt{17} + 4)/(\sqrt{17} - 4) = 33 + \sqrt{1088} \approx 65.9848$.
  Forming the convex mixture $\xi_{\mathrm{cent}} = \frac{99}{100}\xi^* + \frac{1}{100}\delta_{(1/3, 1/3, 1/3)}$
  on $S^{3-1}$ yields a positive-definite Fisher information matrix with
  $\kappa_2(M(\xi_{\mathrm{cent}})) < 65 < 33 + \sqrt{1088}$, giving a counterexample to full-simplex $K$-optimality
  of $\xi^*$ on $S^{3-1}$.
- **Lean declarations**:
  - Counterexample on $S^{3-1}$: [`Papers.arxiv_2210_07922.scheffe2OptimalDesign_three_not_kOptimal_on_full_simplex`](Papers/arxiv_2210_07922/PseudoComponentsAndEfficiency.lean)
  - Repaired $\{q, 2\}$-lattice $K$-optimality and uniqueness for all $q \ge 1$:
    [`Papers.arxiv_2210_07922.isLocallyKOptimal_scheffe2LatticeOptimalDesign`](Papers/arxiv_2210_07922/SecondOrderKOptimal.lean),
    [`Papers.arxiv_2210_07922.isLocallyKOptimal_scheffe2Lattice_iff`](Papers/arxiv_2210_07922/SecondOrderKOptimal.lean)
  - Full-simplex $K$-optimality for $q = 1, 2$:
    [`Papers.arxiv_2210_07922.isLocallyKOptimal_scheffe2OptimalDesign_one`](Papers/arxiv_2210_07922/SecondOrderKOptimal.lean),
    [`Papers.arxiv_2210_07922.isLocallyKOptimal_scheffe2_two_iff`](Papers/arxiv_2210_07922/SecondOrderKOptimal.lean)

---

### 3. Point Count of the $\{3, 3\}$ Simplex-Lattice in Section 2

- **Source location (`arXiv:2210.07922v1`)**:
  Section 2 (`template.tex` lines 192–193).
- **Mathematical note**:
  Lines 192–193 refer to *"the seven points of a $\{3,3\}$ simplex-lattice"* (illustrated in
  Figure 1). By the definition on lines 188–191, a $\{q, m\}$ simplex-lattice consists of all
  mixtures with coordinates in $\{0, 1/m, \dots, 1\}$, which has $\binom{q + m - 1}{m}$ points; for
  $(q, m) = (3, 3)$, $\binom{5}{3} = 10$ points (whereas the $3$-component simplex-centroid
  design on lines 248–252 has $2^3 - 1 = 7$ points).
- **Lean declarations**:
  [`Papers.arxiv_2210_07922.ncard_simplexLattice_three_three`](Papers/arxiv_2210_07922/ScheffeModels.lean) and
  [`Papers.arxiv_2210_07922.ncard_simplexCentroidPoints`](Papers/arxiv_2210_07922/ScheffeModels.lean).

---

### 4. Discriminant Coefficient in Section 4 (Example 4.1)

- **Source location (`arXiv:2210.07922v1`)**:
  Section 4, Example 4.1 (, `template.tex` line 590).
- **Mathematical note**:
  Specializing the general discriminant $\frac{q^2(32q - 31)}{4} r_2^2 - 8 q r_2 + 64$ from
  Section 3 (line 426) to $q = 3$ gives $\frac{9 \cdot 65}{4} = \frac{585}{4}$ for the quadratic
  coefficient, i.e., $\frac{585}{4} r_2^2 - 24 r_2 + 64$. Line 590 prints $\frac{2313}{4} r_2^2 - 24 r_2 + 64$,
  while lines 598–599 state the exact minimizer $r_1 = 17/99$, $r_2 = 16/99$ obtained from the
  true discriminant $\frac{585}{4} r_2^2 - 24 r_2 + 64$.
- **Lean declaration**:
  [`Papers.arxiv_2210_07922.photoDispersion_disc_erratum`](Papers/arxiv_2210_07922/PseudoComponentsAndEfficiency.lean).

## Source & Attribution

- **Title**: *Constructing $K-$optimal designs for different Scheff\'{e} models*
- **Author(s)**: Hao-sheng Jiang, Jia-li Chen, Chong-qi Zhang (spelled Haosheng Jiang, Jiali Chen,
  and Chongqi Zhang in `template.tex`)
- **Copyright**: Copyright © 2022 Hao-sheng Jiang, Jia-li Chen, Chong-qi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.07922 (`arXiv:2210.07922v1`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, definition, example, and numerical efficiency comparison in Sections 1–5 of
`arXiv:2210.07922v1` (`template.tex`) is proved in Lean 4 **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external theorem
assumptions:

- **First-order Scheffé models (Section 3, Theorem 3.3 / )**: the equal-weight pure
  vertex design $\xi^* = \frac{1}{q}\sum_{i=1}^q \delta_{e_i}$ is proved globally and uniquely
  locally $K$-optimal over all approximate designs on the regular simplex $S^{q-1}$ for every
  $q \ge 1$ (`Papers.arxiv_2210_07922.isLocallyKOptimal_scheffe1OptimalDesign`,
  `Papers.arxiv_2210_07922.isLocallyKOptimal_scheffe1_iff`).
- **Second-order Scheffé models (Section 3, Lemma 3.5 /  and Theorem 3.6 /
  )**: the symmetric $\{q, 2\}$-lattice design assigning weight
  $r_1^* = \frac{8q - 7}{q(16q - 15)}$ to each of the $q$ vertices and weight
  $r_2^* = \frac{16}{q(16q - 15)}$ to each of the $\binom{q}{2}$ edge midpoints is proved globally
  and uniquely locally $K$-optimal over all approximate designs supported on the $\{q, 2\}$
  simplex-lattice for every $q \ge 1$ (`isLocallyKOptimal_scheffe2LatticeOptimalDesign`,
  `isLocallyKOptimal_scheffe2Lattice_iff`), as well as over the entire simplex $S^{q-1}$ for
  $q = 1, 2$ (`isLocallyKOptimal_scheffe2OptimalDesign_one`, `isLocallyKOptimal_scheffe2_two_iff`).
  For $q = 3$, mixing positive mass at the overall centroid $(1/3, 1/3, 1/3) \in S^2$ strictly
  reduces $\kappa_2(M(\xi))$, showing that the full-simplex claim in Lemma 3.5 / Theorem 3.6
  requires restricting candidate supports to the $\{q, 2\}$ simplex-lattice when $q \ge 3$
  (`scheffe2OptimalDesign_three_not_kOptimal_on_full_simplex`; see `## Formalization Notes`).
- **Asymptotics, pseudo-component transformations, and efficiencies (Sections 3–5)**: exact
  monotonicity and $1/2$-limits of the total vertex and edge-midpoint weights, Table 1 rational
  entries ($q = 3, \dots, 10$), lower- and upper-bound pseudo-component bijections and Fisher
  information matrix congruences, the three-component color photographic dispersion design
  (Example 4.1 / ), and the $q = 3$ $D$- and $K$-efficiency comparisons
  ($0.9995 < \mathrm{Eff}_D < 0.9996$ and $0.9998 < \mathrm{Eff}_K < 0.9999$) are all proved
  unconditionally under standard Lean axioms.

## Module Map

| Module | Source Section (`template.tex`) | Main Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2210_07922.lean`](Papers/arxiv_2210_07922/) | Umbrella export | Re-exports all modules in `Papers.arxiv_2210_07922` |
| [`ScheffeModels.lean`](Papers/arxiv_2210_07922/ScheffeModels.lean) | Sections 1–2 | Regular simplex `stdSimplexSet`, vertices/midpoints/centroids, $\{q,m\}$-lattices `simplexLattice`, simplex-centroid points, first- and second-order Scheffé reparametrizations, and second-order coefficient formalization note counterexample |
| [`FirstOrderKOptimal.lean`](Papers/arxiv_2210_07922/FirstOrderKOptimal.lean) | Section 3 | Nonsingularity vs. `PosDef` of `infoMatrix`, $S_q$-symmetry reduction on $S^{q-1}$, global $K$-optimality and uniqueness of `scheffe1OptimalDesign`, and the $q = 4$ tetrahedron example |
| [`SecondOrderBlock.lean`](Papers/arxiv_2210_07922/SecondOrderBlock.lean) | Section 3 (, lines 401–432) | Symmetric $\{q, 2\}$-lattice designs `scheffe2SymmDesign`, block information matrix `scheffe2InfoBlockMatrix`, exact eigenvalues $\lambda_{\max}, \lambda_{\min}$, unit eigenvectors $u_{\max}, u_{\min}$, global Rayleigh sandwich, and exact $\kappa_2(M(w))$ |
| [`SecondOrderKOptimal.lean`](Papers/arxiv_2210_07922/SecondOrderKOptimal.lean) | Section 3 (, , Table 1, ) | Global minimization of $\kappa_2(M(w))$ over symmetric weights $(r_1, r_2)$, Rayleigh certificate and uniqueness on the $\{q, 2\}$-lattice (and on $S^{q-1}$ for $q = 1, 2$), monotonicity and $1/2$-limits of total weights, Table 1 values, and the $q = 3$ equilateral triangle design |
| [`PseudoComponentsAndEfficiency.lean`](Papers/arxiv_2210_07922/PseudoComponentsAndEfficiency.lean) | Sections 4–5 (, , Table 2, ) | Lower- and upper-bound pseudo-component equivalences and information-matrix congruences, color photographic dispersion design (Example 4.1), $D$- and $K$-efficiency bounds for $q = 3$, and the $q = 3$ full-simplex counterexample |

General background on pushforward designs, extended `WithTop ℝ`-valued design condition numbers,
Rayleigh-quotient $K$-optimality certificates, and orthogonal-group symmetrization is formalized in
[`PaperLib/Statistics/OptimalDesign/KOptimality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/OptimalDesign/KOptimality.lean).
See `## Formalization Notes` for source statement discrepancies and counterexamples.
