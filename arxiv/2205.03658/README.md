# Formalization of `arxiv-2205.03658`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mikhail Nevskii, *On Some Estimate for the Norm of an Interpolation
Projector* (`arXiv:2205.03658`, published in *Modeling and Analysis of Information Systems*,
29:2 (2022), pp. 92–103).

All declarations live in `namespace Papers.arxiv_2205_03658` and are exported via the root
umbrella `Papers/arxiv_2205_03658.lean`. Every theorem, corollary, cited determinant/volume
inequality, exact ball norm formula, and erratum disproof is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Completeness

This formalization covers all definitions, theorems (Theorems 1–2), corollaries (Corollaries 1–5),
numbered equations (Equations 1–14), and cited structural results in `main.tex`
(whose compiled LaTeX text is in English, adapted from the Russian journal publication):

- **Section 1 (Introduction)**: Cubes $Q_n = [0, 1]^n$, $Q_n' = [-1, 1]^n$, Euclidean balls
  $B(x^{(0)}; R)$ and $B_n$, convex-body predicates (`Convex.IsConvexBody`), vertex matrix
  $\mathbf{S}$, basic Lagrange polynomials $\lambda_j$ with barycentric and Cramer's-rule
  formulas, interpolation projector $P : C(K) \to C(K)$ (Eq. 1), operator norm formula
  $\|P\|_K = \max_{x \in K} \sum_j |\lambda_j(x)|$ (Eq. 2), polytope vertex-maximum theorem,
  Hadamard matrices and Hadamard order divisibility ($m \in \{1, 2\}$ or $4 \mid m$).
- **Section 2 (Making Use of the Numbers $h_n$)**: $h_n = n! \nu_n$, existence of a
  maximum-volume simplex in $Q_n$ with a vertex at $0$, Theorem 1 (Eq. 3), Corollary 1 (Eq. 4),
  Nevskii's lower bound $\theta_n > \sqrt{n - 1} / e$, Corollary 2 (Eq. 5) and its explicit forms,
  Hadamard's inequality (Eq. 6) with equality characterization, Barba's inequality for even orders
  (Eq. 7), volume maximality of regular simplices in $Q_n$, Corollary 3, and Corollary 4.
- **Section 3 (The Proof Based on Hadamard Matrices)**: Regular-simplex circumradius–edge-length
  formula (Eq. 8), bijection between Hadamard matrices with last column $1$ and regular simplices
  with vertices in $\mathrm{ver}(Q_n')$, Equation (9), Theorem 2 (Eq. 10) on $Q_n'$ and $Q_n$,
  sum-of-squares identity (Eq. 11), Corollary 5, $\mu$-vertices and absorption index $\xi(K; S)$
  (Eq. 12), $1$-vertex characterization of the upper bound (unconditionally on $Q_n$ and $Q_n'$
  for $n \ge 2$, and on general polytopes under $\|P\|_K > 1$), invariance under orthogonal
  symmetries of $Q_n'$, and sharpness attaining $\|P\|_{Q_n'} = \sqrt{n + 1}$ for all regular
  simplices in $Q_3'$ and an explicit regular simplex in $Q_{15}'$.
- **Section 4 (Connection with Interpolation on a Ball)**: Maximal volume and uniqueness of
  regular simplices inscribed in a Euclidean ball (Fejes Tóth / Slepian / Vandev), auxiliary
  function $\psi(t)$ (Eq. 13), exact ball projector norm $\|P\|_B = \max\{\psi(a), \psi(a + 1)\}$
  (Nevskii–Ukhalov), Equation (14) with both equality characterizations
  ($\|P\|_B = \sqrt{n} \iff n = 1$ and $\|P\|_B = \sqrt{n + 1} \iff \exists m, n + 1 = m^2$), and
  the repaired second proof of Theorem 2 via the circumscribed ball $B(0; \sqrt{n})$.

Three minor local discrepancies in the compiled preprint — the $n = 1$ boundary case of the
$1$-vertex characterization in Equation (12) (`main.tex:556`), the remark claiming
$\|P\|_{Q_1'} = \sqrt{2}$ at $n = 1$ (`main.tex:616, 687`), and writing $B_n = B(0; 1)$ instead of
$B(0; \sqrt{n})$ for the ball circumscribing $Q_n'$ in Section 4 (`main.tex:671-676`) — are
formally disproved and repaired; see [Formalization Notes](#formalization-notes). Background historical counts of
Hadamard matrix equivalence classes (`main.tex:179-183`) and cited numerical tabulations for the
5 Hadamard classes of order 16 (Table 1, `main.tex:574-608`) and 60 classes of order 24
(`main.tex:610-613`) are external computational citations rather than proved theorems of this paper,
while the general symmetry invariance principle
(`orthogonal_cube_equiv_preserves_norm_and_muVertices`) and sharpness at $n = 3, 15$ are fully
proved.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2205_03658.lean` | Public umbrella re-exporting all six modules. |
| `Papers/arxiv_2205_03658/Defs.lean` | Cubes, balls, convex-body theorems, vertex matrix, Lagrange polynomials, Hadamard numbers, regular simplices, $h_n$, $\nu_n$, $\xi(K; S)$, $\psi(t)$ (Eq. 13), and $a$. |
| `Papers/arxiv_2205_03658/Projector.lean` | Interpolation projector `interpProjector` (Eq. 1), operator norm formula (Eq. 2), polytope vertex maximum, affine invariance, $\theta_n$, $\mu$-vertices, and simplex volume formula. |
| `Papers/arxiv_2205_03658/HadamardBarba.lean` | Multilinear entry bounds, $h_n = n! \nu_n$, max-volume simplex at $0$, Hadamard order divisibility, Hadamard bound (Eq. 6) + equality iff, and Barba bound (Eq. 7). |
| `Papers/arxiv_2205_03658/Section2.lean` | Theorem 1 (Eq. 3), Corollaries 1–4 (Eqs. 4–5), Nevskii's lower bound $\theta_n > \sqrt{n - 1}/e$, explicit ratio bounds, and volume maximality of regular simplices in $Q_n$. |
| `Papers/arxiv_2205_03658/Section3.lean` | Circumradius formula (Eq. 8), Hadamard–simplex correspondence (Eq. 9), Theorem 2 (Eq. 10), Eq. (11), Corollary 5, absorption-index bounds (Eq. 12), $1$-vertex iff (for $n \ge 2$ cubes, general $\|P\| > 1$, and $n = 1$ disproof), orthogonal symmetry invariance, sharpness at $n = 3, 15$, and $n = 1$ sharpness disproof. |
| `Papers/arxiv_2205_03658/Section4.lean` | Ball max-volume & uniqueness, exact ball norm $\|P\|_B = \max\{\psi(a), \psi(a+1)\}$, Eq. (14) + equality iff's, repaired second proof of Theorem 2 via $B(0; \sqrt{n})$, and $Q_n' \not\subseteq B_n$ erratum disproof. |

## Source & Attribution

- **Title**: *On Some Estimate for the Norm of an Interpolation Projector*
- **Author(s)**: Mikhail Nevskii
- **Copyright**: Copyright © 2022 Mikhail Nevskii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.03658 (`arXiv:2205.03658v1`); DOI: https://doi.org/10.18255/1818-1015-2022-2-92-103; Modeling and Analysis of Information Systems, 29:2 (2022), pp. 92-103 (In Russian)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Mikhail Nevskii, *On Some Estimate for the Norm of an Interpolation Projector* (`arXiv:2205.03658`,
source file `main.tex`).

The following three minor local discrepancies in the compiled preprint were identified, formally
disproved under standard Lean axioms, and repaired while preserving all main theorems and
corollaries.

### 1. Dimension-$1$ boundary case of the $1$-vertex characterization in Equation (12) (`main.tex:556`)

- **Compiled claim** (`main.tex:556`): *"The right-hand equality in (12) takes place if and only
  if there exists an $1$-vertex of $Q$ with respect to $S$."*
- **Mathematical discrepancy**: In dimension $n = 1$, when $S = Q_1 = [0, 1]$ (the $1$-simplex
  coinciding with the unit interval), every point $x \in Q_1$ has nonnegative barycentric
  coordinates $\lambda_1(x), \lambda_2(x) \ge 0$ summing to $1$. Therefore $\|P\|_{Q_1} = 1$ and
  $\xi(Q_1; S) = 1$, so the right-hand equality
  $$\xi(Q_1; S) = \frac{1 + 1}{2}\bigl(\|P\|_{Q_1} - 1\bigr) + 1 = 1$$
  holds, yet neither vertex of $Q_1$ has a negative barycentric coordinate, so no $1$-vertex
  exists. The equivalence requires $\|P\|_Q > 1$, which holds automatically for every $n$-simplex
  $S \subset Q$ whenever $n \ge 2$ (since an $n$-cube has $2^n > n + 1$ extreme vertices).
- **Formal disproof & repair**:
  - Disproof: `Papers.arxiv_2205_03658.errata_dim_one_absorptionIndex_eq_upper_no_oneVertex` in
    `Papers/arxiv_2205_03658/Section3.lean` constructs $S = Q_1$ (`stdCornerSimplex 1`) and proves
    that equality holds in the upper bound of Equation (12) while no $1$-vertex exists.
  - Sharp repairs: `absorptionIndex_eq_upper_iff_exists_oneVertex` proves the equivalence for any
    polytope $K$ with $\|P\|_K > 1$, and `absorptionIndex_unitCube_eq_upper_iff_exists_oneVertex`
    / `absorptionIndex_symmCube_eq_upper_iff_exists_oneVertex` prove it unconditionally for every
    $n$-simplex in $Q_n$ or $Q_n'$ whenever $n \ge 2$.

### 2. Sharpness of $\|P\|_{Q_n'} = \sqrt{n + 1}$ at $n = 1$ (`main.tex:616`, `main.tex:687`)

- **Compiled claim**:
  - `main.tex:616`: *"The inscribed regular simplices satisfying $\|P\|_{Q_n^\prime}=\sqrt{n+1}$
    exist at least for $n=1$, $n=3$, and $n=15.$"*
  - `main.tex:687`: *"the equality $\|P\|_{Q_n^\prime}=\sqrt{n+1}$ may hold as for all regular
    simplices having vertices at vertices of the cube $(n=1, n=3)$, as for some of them
    $(n=15),$"*
- **Mathematical discrepancy**: In dimension $n = 1$, the cube $Q_1' = [-1, 1]$ has only two
  vertices $\mathrm{ver}(Q_1') = \{-1, 1\}$, and every regular $1$-simplex inscribed in $Q_1'$
  with vertices in $\mathrm{ver}(Q_1')$ coincides with $Q_1'$ itself. Consequently, its basic
  Lagrange polynomials are nonnegative on $Q_1'$ and sum to $1$, giving
  $$\|P\|_{Q_1'} = 1 < \sqrt{2} = \sqrt{1 + 1}.$$
  (Note that $1 + 1 = 2$ is not a perfect square, whereas Section 4 correctly notes that even on
  the ball $B_1 = Q_1'$, equality $\|P\|_{B_n} = \sqrt{n + 1}$ holds if and only if
  $\sqrt{n + 1}$ is an integer.)
- **Formal disproof & repair**:
  - Disproof + non-vacuity witness:
    `Papers.arxiv_2205_03658.errata_dim_one_regularSimplex_norm_lt_sqrt` in
    `Papers/arxiv_2205_03658/Section3.lean` proves that regular $1$-simplices with vertices in
    $\mathrm{ver}(Q_1')$ exist and that every such simplex satisfies
    $\|P\|_{Q_1'} = 1 < \sqrt{1 + 1}$.
  - Verified sharpness cases: `forall_regularSimplex_symmCube_norm_eq_sqrt_three` (all regular
    simplices in $Q_3'$), `exists_regularSimplex_symmCube_norm_eq_sqrt_three` ($n = 3$), and
    `exists_regularSimplex_symmCube_norm_eq_sqrt_fifteen` ($n = 15$) in
    `Papers/arxiv_2205_03658/Section3.lean` confirm the sharpness claim at $n = 3$ and $n = 15$.

### 3. Circumscribed ball of $Q_n'$ in the second proof of Theorem 2 (`main.tex:671-676`)

- **Compiled claim** (`main.tex:671-676`): *"Since $Q_n^\prime$ is inscribed into the unit ball
  $B_n$, simplex $S$ is also inscribed into $B_n$. It remains to apply formula (2) for the
  projector's norm both on the cube and on the ball and also inequality (14) in the case
  $B=B_n$: $\|P\|_{Q_n^\prime}=\max_{x\in Q_n^\prime}\sum_{j=1}^{n+1} |\lambda_j(x)| \le
  \max_{x\in B_n}\sum_{j=1}^{n+1} |\lambda_j(x)| = \|P\|_{B_n} \le \sqrt{n+1}$."*
- **Mathematical discrepancy**: By definition (`main.tex:111`), $B_n := B(0; 1)$ is the closed
  unit ball and $Q_n' := [-1, 1]^n$. Every vertex $x \in \mathrm{ver}(Q_n')$ has Euclidean norm
  $\|x\| = \sqrt{n}$, so for every $n \ge 2$ we have $Q_n' \not\subseteq B_n$ (the vertices of
  $Q_n'$ lie outside $B_n$, as indeed noted in Section 3 at `main.tex:427`: *"Equalities
  $\|x^{(j)}\| = \sqrt{n}$ mean that simplex $S$ is inscribed into an $n$-dimensional ball of
  radius $\sqrt{n}$"*).
- **Formal disproof & repair**:
  - Disproof + exact circumsphere:
    `Papers.arxiv_2205_03658.errata_symmCube_not_subset_unitBall` in
    `Papers/arxiv_2205_03658/Section4.lean` proves that for all $n \ge 2$,
    $\neg(Q_n' \subseteq B_n)$, while $Q_n' \subseteq B(0; \sqrt{n})$ and every vertex of $Q_n'$
    lies on the sphere of radius $\sqrt{n}$.
  - Repaired proof of Theorem 2: Because $\|P\|_B$ is independent of the ball radius $R > 0$
    (`norm_interpProjector_ball_bounds`), replacing $B_n$ with $B(0; \sqrt{n})$ yields the valid
    chain $\|P\|_{Q_n'} \le \|P\|_{B(0; \sqrt{n})} \le \sqrt{n + 1}$, formalized in
    `Papers.arxiv_2205_03658.theorem2_norm_le_sqrt_via_ball` in
    `Papers/arxiv_2205_03658/Section4.lean`.
