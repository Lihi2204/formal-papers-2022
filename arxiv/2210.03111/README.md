# Commutativity Equations and Their Trigonometric Solutions (`arXiv:2210.03111`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maali Alkadhem and Misha Feigin, *"Commutativity equations and their
trigonometric solutions"* (*Proceedings of the Royal Society A*, Vol. 480, 20240168, DOI
`10.1098/rspa.2024.0168`, preprint `arXiv:2210.03111v1`).

---

## Formalization Notes

This document records two hypothesis refinements identified while formalizing Maali Alkadhem and
Misha Feigin, *"Commutativity equations and their trigonometric solutions"* (*Proceedings of the
Royal Society A*, DOI `10.1098/rspa.2024.0168`, preprint `arXiv:2210.03111v1`) in Lean 4 under
standard Lean axioms. In both cases, the geometric and algebraic arguments in the paper are sound,
and restoring the natural non-tangential or non-degeneracy hypothesis yields both the stated result
and all downstream theorems in Sections 5–8.

---

### 1. Lemma 5.2 (`\label{the limit of * for FF}`, `main.tex:1190-1199`): Tangential vs. Non-Tangential Approach to Mirrors

### Source Statement
Let $W_{\mathcal{B}} = \{x \in V \mid (\beta, x) = 0 \ \forall \beta \in \mathcal{B}\}$ be the mirror
intersection associated with a subsystem $\mathcal{B} \subset \mathcal{A}$, and let $u, v \in
\Gamma(TV)$ be holomorphic vector fields whose restrictions to $W_{\mathcal{B}}$ are tangent to
$W_{\mathcal{B}}$, i.e., $(\beta, u(x_0)) = (\beta, v(x_0)) = 0$ for all $x_0 \in W_{\mathcal{B}}$
and $\beta \in \mathcal{B}$. Lemma 5.2 states that as $x \to x_0 \in M_{\mathcal{B}}$, the product
$$u(x) \ast_x v(x) = \sum_{\alpha \in \mathcal{A}} c_\alpha (\alpha, u(x))(\alpha, v(x)) \cot(\alpha, x)\,\alpha$$
converges to $\sum_{\alpha \in \mathcal{A} \setminus \mathcal{B}} c_\alpha (\alpha, u(x_0))(\alpha,
v(x_0))\cot(\alpha, x_0)\,\alpha$.

### Boundary Analysis
In the proof (`main.tex:1196-1199`), the authors note that for $\beta \in \mathcal{B}$, both
$(\beta, u(x))$ and $(\beta, v(x))$ vanish at $x_0$ while $\cot(\beta, x)$ has a first-order pole
along $(\beta, x) = 0$. Along a non-tangential ray $x = x_0 + \varepsilon \eta$ with $(\beta, \eta)
\neq 0$, this gives $O(\varepsilon) \cdot O(\varepsilon) \cdot O(\varepsilon^{-1}) = O(\varepsilon)
\to 0$. However, for an unrestricted multi-variable limit $x \to x_0$ in the complement of the
mirrors, $x$ may approach $x_0$ parabolically tangentially to $(\beta, x) = 0$ while moving linearly
along $W_{\mathcal{B}}$:

- Take $V = \mathbb{C}^3$, $\mathcal{A} = \{e_1, e_2, e_3\}$ with $c_\alpha = 1$, subsystem
  $\mathcal{B} = \{e_2, e_3\}$ so $W_{\mathcal{B}} = \mathbb{C} e_1$, regular point
  $x_0 = (\frac{\pi}{4}, 0, 0) \in M_{\mathcal{B}}$, and polynomial vector field
  $u(x) = v(x) = x_3 e_2$. Then $u|_{W_{\mathcal{B}}} = 0 \in \Gamma(TW_{\mathcal{B}})$.
- Along the curves $\gamma_a(t) = (\frac{\pi}{4}, a t^2, t)$ ($a > 0$, $t \to 0^+$), every point lies
  in `TrigAnalyticDomain`, yet the $\beta = e_2$ summand equals $t^2 \cot(a t^2)\, e_2 \to a^{-1}
  e_2$, which depends on $a$. Thus the unrestricted limit as $x \to x_0$ does not exist.

### Formal Counterexample and Adjusted formulations
- **Counterexample & standing hypotheses** (`Papers/arxiv-2210.03111/RestrictedSystems.lean`):
  - `Papers.arxiv_2210_03111.lemma52CounterHypotheses`
  - `Papers.arxiv_2210_03111.not_exists_tendsto_lemma52Counter`
- **Adjusted formulations** (`Papers/arxiv-2210.03111/RestrictedSystems.lean`):
  1. `Papers.arxiv_2210_03111.tendsto_tangentMul_const_orthogonal`: when $u_0, v_0 \in
     W_{\mathcal{B}}$ are constant (or orthogonal to $\mathcal{B}$ near $x_0$), every $\beta \in
     \mathcal{B}$ summand vanishes identically, so the unrestricted limit across `TrigAnalyticDomain`
     exists and equals the restricted sum. This establishes Lemma 5.3
     (`restrictedAmbientMul_mem_orthogonalSubspace`) and Theorem 5.1
     (`satisfiesCommutativityOn_restrictedConfig`).
  2. `Papers.arxiv_2210_03111.tendsto_tangentMul_ray_of_differentiableAt`: for arbitrary
     differentiable vector fields $u, v$ satisfying $u(x_0), v(x_0) \in W_{\mathcal{B}}$, the limit
     exists along every non-tangential ray $x_0 + \varepsilon \eta$ with $(\beta, \eta) \neq 0$ for
     all $\beta \in \mathcal{B}$. This non-tangential ray limit also establishes Proposition 8.2
     (`isIdentityFieldAt_restrictedConfig_of_tangent` in `RestrictionIdentityField.lean`).

---

### 2. Theorems 7.2 & 7.3 (`\label{generalised Th for FF with e}`, `main.tex:2064-2070`; `\label{Theorem of unity field}`, `main.tex:2087-2092`): Non-Vanishing of the Proportionality Scalar $h$

### Source Statement
Given a solution $F$ of the commutativity equations $F_i F_j = F_j F_i$ on $\mathbb{C}^N$ such that
the $(N - 1) \times N$ submatrix $P$ of third partial derivatives has rank $N - 1$, Section 6 defines
the signed maximal minors $A^k$ of $P$ and proves in Theorem 6.5 (`main.tex:1699-1703`) that
$B = \sum_{k=1}^N A^k F_k = h I_N$ for a scalar $h$. In Proposition 6.6 (`main.tex:1895-1898`) and
Theorem 6.7 (`main.tex:1902-1906`), the authors explicitly assume that some linear combination of
$F_1, \dots, F_N$ is non-degenerate in order to conclude $h \neq 0$.

In Section 7, Theorem 7.2 (`main.tex:2064-2070`) and Theorem 7.3 (`main.tex:2087-2092`) state that an
identity vector field $e$ and a constant invertible metric exist and are unique under the
commutativity equations and $\operatorname{rank} P = N - 1$ alone, without repeating the Section 6
non-degeneracy hypothesis.

### Boundary Analysis
Over $\mathbb{C}$, the isotropic cubic prepotential on $\mathbb{C}^2$ ($N = 2$),
$$F(x_1, x_2) = \frac{1}{6}(x_1 + i x_2)^3,$$
has third-derivative matrices
$$F_1 = \begin{pmatrix} 1 & i \\ i & -1 \end{pmatrix}, \qquad
  F_2 = \begin{pmatrix} i & -1 \\ -1 & -i \end{pmatrix} = i F_1.$$
Since $F_2 = i F_1$, the commutativity equation $F_1 F_2 = F_2 F_1$ holds everywhere, and the
$1 \times 2$ submatrix $P = (F_{121}, F_{122}) = (i, -1)$ has maximal rank $1 = N - 1$. However,
every linear combination $\eta^1 F_1 + \eta^2 F_2 = (\eta^1 + i \eta^2) F_1$ has rank at most $1 < 2$,
so $h = 0$ identically and neither an identity vector field nor an invertible linear combination of
$F_1, F_2$ exists.

### Formal Counterexample and Adjusted formulations
- **Counterexample & standing hypotheses** (`Papers/arxiv-2210.03111/IdentityField.lean`):
  - `Papers.arxiv_2210_03111.isotropicCubicPrepotential`
  - `Papers.arxiv_2210_03111.isotropicCubicPrepotential_hypotheses`
  - `Papers.arxiv_2210_03111.not_exists_isIdentityFieldAt_isotropicCubicPrepotential`
  - `Papers.arxiv_2210_03111.not_exists_constMetricIdentity_isotropicCubicPrepotential`
- **Adjusted formulations & non-vacuity** (`Papers/arxiv-2210.03111/IdentityField.lean`):
  - `Papers.arxiv_2210_03111.existsUnique_isIdentityFieldAt`: under the commutativity equations,
    $\operatorname{rank} P = N - 1$, and existence of an invertible linear combination
    $\sum_{k=1}^N \eta^k F_k(x)$ (equivalently $h(x) \neq 0$), there exists a unique identity vector
    field at $x$, given explicitly by $e = h^{-1} \sum_{k=1}^N A^k \partial_k$.
  - `Papers.arxiv_2210_03111.existsUnique_constMetric_identityVec`: under the same hypotheses, for
    every invertible constant symmetric matrix $B_0$ in the span of $F_1(x), \dots, F_N(x)$, $B_0$ is
    a non-zero scalar multiple of $I_N$ and admits a unique vector $e$ with $\sum_k e^k F_k(x) = B_0$.
  - `Papers.arxiv_2210_03111.repairedIdentityField_nonvacuous`: explicit non-vacuity witness on
    $\mathbb{C}^2$.

Two subtle boundary hypotheses in `arXiv:2210.03111v1` are documented in detail in
`README.md` (`## Formalization Notes`) together with formal counterexamples and sharp amended theorems:

1. **Lemma 5.2 (`main.tex:1190-1199`)**: Non-tangential vs. tangential approach to mirror
   hyperplanes (`not_exists_tendsto_lemma52Counter`, repaired by
   `tendsto_tangentMul_const_orthogonal` and `tendsto_tangentMul_ray_of_differentiableAt`).
2. **Theorems 7.2 & 7.3 (`main.tex:2064-2092`)**: Non-vanishing of the proportionality scalar
   $h(x) \neq 0$ (`not_exists_isIdentityFieldAt_isotropicCubicPrepotential`, repaired by
   `existsUnique_isIdentityFieldAt` and `existsUnique_constMetric_identityVec`).

In Theorem 8.5 Cases (5) and (6) (`main.tex:2668-2676`), the denominator $H(x)$ and auxiliary
weights $\bar{c}_\alpha$ carry an overall factor of $r$ (and $c_0, H_0$ in Case 6 divide by
$r + 8s$); accordingly, `isIdentityFieldAt_universal_deformedBC_case5` and
`isIdentityFieldAt_universal_bc1Pos_case6` include the natural non-zero parameter conditions
$r \neq 0$ (and $r + 8s \neq 0$ in Case 6), under which the open regular locus $\{H(x) \neq 0\}$ is
proved non-empty.

---

## Source & Attribution

- **Title**: *"Commutativity equations and their trigonometric solutions"*
- **Authors / Creators**: Maali Alkadhem and Misha Feigin
- **Copyright**: Copyright © 2022 Maali Alkadhem, Misha Feigin
- **Source**: Preprint `arXiv:2210.03111v1` (`https://arxiv.org/abs/2210.03111`); published in
  *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences*, 480 (2286),
  20240168 (2024), DOI `https://doi.org/10.1098/rspa.2024.0168`
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  - Canonical license summary: `https://creativecommons.org/licenses/by/4.0/`
  - Full legal code: `https://creativecommons.org/licenses/by/4.0/legalcode`
- **Disclaimer of Warranties**: The original work is licensed "as-is" without warranties or
  representations of any kind, as set forth in Section 5 of CC BY 4.0
  (`https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Adaptation Notice**: This directory and the umbrella module `Papers/arxiv-2210.03111.lean`
  constitute an adapted work consisting of an AI-generated Lean 4 formalization and accompanying
  mathematical documentation translated and adapted from the `arXiv:2210.03111v1` preprint.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies permission to assert
  that the original authors or publisher endorse this adaptation or its use.

---

## Mathematical Overview

The commutativity equations (also known as the Witten–Dijkgraaf–Verlinde–Verlinde equations without
a fixed metric, or $dB \wedge dB = 0$) for a holomorphic prepotential $F: U \subseteq \mathbb{C}^N
\to \mathbb{C}$ require its symmetric third-derivative matrices
$(F_i)_{ab} = \frac{\partial^3 F}{\partial x^i \partial x^a \partial x^b}$ to pairwise commute:
$$F_i(x) F_j(x) = F_j(x) F_i(x) \qquad (1 \le i, j \le N).$$
Equivalently, the commutative multiplication $\partial_i \ast_x \partial_j = \sum_k F_{ijk}(x)
\partial_k$ on each tangent space $T_x \mathbb{C}^N$ is associative.

Alkadhem and Feigin (`arXiv:2210.03111v1`) develop the geometry and classification of trigonometric
solutions of the form
$$F(x) = \sum_{\alpha \in \mathcal{A}} c_\alpha f((\alpha, x)), \qquad f'''(z) = \cot z,$$
organized around four main themes:

1. **Euclidean Trigonometric $\vee$-Systems and Commutativity (Sections 2–4)**:
   - Characterization of trigonometric solutions of the commutativity equations in a full-rank
     lattice via the Euclidean trigonometric $\vee$-system condition together with vanishing of the
     positive-half exterior bivector sum (Definition 2.1, Proposition 2.2, Lemmas 2.3–2.4,
     Theorem 2.5, Proposition 2.6).
   - Subsystem preservation, spectral decomposition of the canonical operator, equivalence with
     trigonometric $\vee$-systems via dual bilinear forms, and rational logarithmic limits to
     complex Euclidean $\vee$-systems (Definition 3.1, Theorem 3.2, Lemmas 4.1–4.3, Proposition 4.4,
     Lemma 4.5, Theorem 4.6, Propositions 4.7–4.10).
2. **Mirror Restrictions and New Exceptional / Deformed Families (Section 5)**:
   - Restriction of trigonometric solutions to regular intersections of mirrors $W_{\mathcal{B}}$
     (Theorem 5.1, Lemmas 5.2–5.3).
   - Explicit commutativity proofs for the deformed configuration $BC_n(q, r, s; \underline{m})$
     under $r = -8s - 2q(\sum_{i=1}^n m_i - 2)$, the exceptional root system $F_4^+$ on its two
     commuting branches $r = -2q$ and $r = -4q$, and all six orthogonal projections of $F_4^+$
     ($(F_4, A_1)_1$, $(F_4, A_1)_2$ in $\mathbb{C}^3$ and $(F_4, A_2)_1$, $(F_4, A_2)_2$,
     $(F_4, B_2)$, $(F_4, A_1^2)$ in $\mathbb{C}^2$; Theorem 5.4).
3. **From Commutativity Equations to Metric WDVV Equations and Identity Fields (Sections 6–7)**:
   - Under the rank-$(N - 1)$ condition on the $(N - 1) \times N$ third-derivative submatrix $P$,
     the signed-minor combination $B = \sum_{k=1}^N A^k F_k$ satisfies $B = h I_N$, yielding
     solutions of the metric and generalized WDVV equations whenever $h \neq 0$ (Lemmas 6.1–6.2,
     Propositions 6.3–6.4, Theorem 6.5, Proposition 6.6, Theorem 6.7, Remark 6.8).
   - Equivalence of $e(F_{ij}) = \delta_{ij}$ with `IsIdentityFieldAt`, existence and uniqueness of
     the identity vector field $e = h^{-1} \sum_k A^k \partial_k$ when $h \neq 0$, and Frobenius
     manifold examples in two dimensions (Proposition 7.1, Theorems 7.2–7.3, Remarks 7.4–7.5).
4. **Explicit Universal Identity Vector Fields (Section 8)**:
   - Orthogonal invariance and mirror-restriction theorem for identity vector fields (Lemma 8.1,
     Proposition 8.2).
   - Explicit trigonometric identity vector fields and metric WDVV equations for $F_4^+$, all six
     projections of $F_4^+$, $G_2^+$, $BC_n(q, r, s; \underline{m})$, and $BC_1^+$ via the universal
     formula $e = c_0 H^{-1} \sum_{\alpha \in \mathcal{A}} \bar{c}_\alpha \sin(2(\alpha, x))
     \partial_\alpha$ and the bilinear cotangent-sine identity `(8.5)` (Proposition 8.3,
     Theorems 8.4–8.5).

---

## Module Architecture

- `Papers/arxiv-2210.03111.lean`: Root umbrella re-exporting all eighteen modules below.
- `Papers/arxiv-2210.03111/PrepotentialDefs.lean`: Coordinate partial derivatives, commutativity
  equations, metric/constant-metric/generalized WDVV equations, tangent multiplication, identity
  vector fields, and polylogarithmic trigonometric kernel `trigKernel` ($f'''(z) = \cot z$).
- `Papers/arxiv-2210.03111/VSystemDefs.lean`: Definitions of Euclidean trigonometric $\vee$-systems
  (Definition 2.1), trigonometric $\vee$-systems (Definition 3.1), rational $\vee$-systems,
  $\alpha$-strings, subsystems, and full-rank lattices.
- `Papers/arxiv-2210.03111/SubsystemsAndRoots.lean`: Weyl-invariant crystallographic root systems as
  Euclidean trigonometric $\vee$-systems (Proposition 2.6) and restriction to non-isotropic
  subsystems (Theorem 3.2).
- `Papers/arxiv-2210.03111/VSystemRelations.lean`: Spectral decomposition of Euclidean trigonometric
  $\vee$-systems and duality with trigonometric $\vee$-systems (Section 4.1: Lemmas 4.1–4.3,
  Proposition 4.4, Lemma 4.5, Theorem 4.6, Propositions 4.7–4.8).
- `Papers/arxiv-2210.03111/RationalVSystems.lean`: Logarithmic rational prepotentials, two-plane
  reducible orthogonality, and $\sqrt{c_\alpha}$ rescaling to complex Euclidean $\vee$-systems
  (Section 4.2: Propositions 4.9–4.10).
- `Papers/arxiv-2210.03111/EuclideanTrigVSystems.lean`: Holomorphic calculus of `trigKernel`,
  $O(N, \mathbb{C})$ invariance of commutativity (Proposition 2.2), cotangent bivector reformulation
  (Lemma 2.3), and analytic continuation to `TrigRegDomain`.
- `Papers/arxiv-2210.03111/EuclideanTrigLemma24.lean`: Complex cotangent mirror-residue calculus and
  Lemma 2.4 (`isEuclideanTrigVSystem_of_cotangentBivectorSum`).
- `Papers/arxiv-2210.03111/EuclideanTrigCharacterization.lean`: Boundedness on vertical strips,
  Liouville constancy of the cotangent bivector sum, asymptotic ray limits, and Theorem 2.5
  (`satisfiesCommutativityOn_coordTrigPrepotential_iff`).
- `Papers/arxiv-2210.03111/RestrictedSystems.lean`: Mirror-subspace restriction geometry, Lemma 5.2
  counterexample and adjusted formulations, Lemma 5.3, and Theorem 5.1.
- `Papers/arxiv-2210.03111/DeformedBC.lean`: Deformed configuration $BC_n(q, r, s; \underline{m})$,
  its commutativity equations (`satisfiesCommutativityOn_deformedBC`), and identity `(8.5)`
  (`deformedBC_universal_identity_sum`).
- `Papers/arxiv-2210.03111/F4RootSystem.lean`: Half-integer model of $F_4$ and $F_4^+$, Euclidean
  trigonometric $\vee$-system proof, and sharp commutativity equivalence $r = -2q \vee r = -4q$
  (`satisfiesCommutativityOn_f4Pos_iff`).
- `Papers/arxiv-2210.03111/F4Projections.lean`: All six projections of $F_4^+$, Theorem 5.4
  (`satisfiesCommutativityOn_f4Projections`), and explicit projected multiplicity tables
  (`f4ProjA11_multiplicities`, `f4ProjA12_multiplicities`, `f4ProjA21_multiplicities`,
  `f4ProjA1Sq_multiplicities`).
- `Papers/arxiv-2210.03111/CommutativityWDVV.lean`: Determinant identities, cofactor metric
  $B = h I_N$, and metric/generalized WDVV theorems (Section 6: Lemmas 6.1–6.2, Propositions 6.3–6.4,
  Theorem 6.5, Proposition 6.6, Theorem 6.7, Remark 6.8).
- `Papers/arxiv-2210.03111/IdentityField.lean`: Identity vector field characterization, isotropic
  cubic counterexample and adjusted formulations for Theorems 7.2–7.3, and 2D Frobenius manifold examples
  (Section 7: Proposition 7.1, Theorems 7.2–7.3, Remarks 7.4–7.5).
- `Papers/arxiv-2210.03111/RestrictionIdentityField.lean`: Universal identity-field architecture,
  orthogonal invariance (Lemma 8.1), mirror restriction of identity vector fields (Proposition 8.2),
  and mirror-tangency on $F_4^+$ subsystems.
- `Papers/arxiv-2210.03111/F4IdentityAndWDVV.lean`: Weyl-reflection cosine Fourier proof of `(8.5)`
  for $F_4^+$, Proposition 8.3, and Theorem 8.4 (with non-vacuity witnesses).
- `Papers/arxiv-2210.03111/G2RootSystem.lean`: Positive root system $G_2^+$, commutativity for
  $p = -3q$ and $p = -9q$, Weyl-reflection cosine Fourier proof of `(8.5)`, and Theorem 8.5
  Cases (3)–(4).
- `Papers/arxiv-2210.03111/UniversalIdentityField.lean`: Theorem 8.5 Cases (1)–(2) across $F_4^+$
  and all six projections, Theorem 8.5 Case (5) for $BC_n(q, r, s; \underline{m})$, and Theorem 8.5
  Case (6) for $BC_1^+$.

---

## TeX-to-Lean Correspondence

| Paper Item (`arXiv:2210.03111v1`) | Lean Declaration(s) (`Papers.arxiv_2210_03111`) | Module |
|---|---|---|
| Sec. 1, Eqs. `(1.1)–(1.6)` | `SatisfiesCommutativityAt`, `SatisfiesMetricWDVVAt`, `SatisfiesConstMetricWDVVAt`, `SatisfiesGeneralizedWDVVAt`, `coordTrigPrepotential`, `rationalLogPrepotential` | `PrepotentialDefs` |
| Def. 2.1 (`\label{Euclidean trig.V-sys defintion}`) | `IsEuclideanTrigVSystem` | `VSystemDefs` |
| Prop. 2.2 (`\label{FF under orthogonal transformation}`) | `satisfiesCommutativityAt_comp_orthogonal` | `EuclideanTrigVSystems` |
| Lemma 2.3 (`\label{main 1.FF}`) | `satisfiesCommutativityAt_coordTrigPrepotential_iff` | `EuclideanTrigVSystems` |
| Lemma 2.4 (`\label{iden 2.FF.with collinear vectors}`) | `isEuclideanTrigVSystem_of_cotangentBivectorSum`, `isEuclideanTrigVSystem_of_satisfiesCommutativityOn` | `EuclideanTrigLemma24` |
| Thm. 2.5 (`\label{FF and Euclidean trig}`) | `satisfiesCommutativityOn_coordTrigPrepotential_iff` | `EuclideanTrigCharacterization` |
| Prop. 2.6 (`\label{root system is Euclidean}`) | `isEuclideanTrigVSystem_of_weylInvariant`, `isEuclideanTrigVSystem_f4Config` | `SubsystemsAndRoots`, `F4RootSystem` |
| Def. 3.1 (`Trigonometric V-system`) | `IsTrigVSystem` | `VSystemDefs` |
| Thm. 3.2 (`\label{isotropic Euclid v-sys. is v-sys.}`) | `IsNonIsotropicSubsystem.isEuclideanTrigVSystem` | `SubsystemsAndRoots` |
| Lemmas 4.1–4.3, Prop. 4.4, Lemma 4.5 | `canonicalOp_eigenvector`, `alphaString_subset_eigenspace_or_pair`, `canonicalOp_eigenspace_orthogonal`, `directSum_isInternal_canonicalOp_eigenspace`, `isWellDistributedOn_eigenspace_subsystem` | `VSystemRelations` |
| Thm. 4.6, Props. 4.7–4.8 | `isTrigVSystem_of_isEuclideanTrigVSystem`, `isWellDistributedOn_or_isReducibleSubsystem`, `isEuclideanTrigVSystem_dualBilinForm` | `VSystemRelations` |
| Props. 4.9–4.10 | `hasNonzeroCollinearWeights_const_one_of_belongsToFullRankLattice`, `isRationalVSystem_of_satisfiesCommutativityOn_rationalLogPrepotential`, `isRationalVSystem_rescaled_of_isEuclideanTrigVSystem` | `RationalVSystems` |
| Thm. 5.1 (`\label{restricted system and commutativity equations}`) | `satisfiesCommutativityOn_restrictedConfig` | `RestrictedSystems` |
| Lemma 5.2 (`\label{the limit of * for FF}`) | `not_exists_tendsto_lemma52Counter` (counterexample), `tendsto_tangentMul_const_orthogonal`, `tendsto_tangentMul_ray_of_differentiableAt` (repairs) | `RestrictedSystems` |
| Lemma 5.3 (`\label{closedalgebra FF}`) | `restrictedAmbientMul_mem_orthogonalSubspace` | `RestrictedSystems` |
| Sec. 5, $BC_n(q, r, s; \underline{m})$ commutativity | `satisfiesCommutativityOn_deformedBC` | `DeformedBC` |
| Sec. 5, $F_4^+$ commutativity ($r = -2q \vee r = -4q$) | `satisfiesCommutativityOn_f4Pos`, `satisfiesCommutativityOn_f4Pos_iff` | `F4RootSystem` |
| Thm. 5.4 (`\label{commutativity for rest.of F4}`) & tables | `satisfiesCommutativityOn_f4Projections`, `f4ProjA11_multiplicities`, `f4ProjA12_multiplicities`, `f4ProjA21_multiplicities`, `f4ProjA1Sq_multiplicities` | `F4Projections` |
| Lemmas 6.1–6.2 | `det_threeByThree_thirdPartial_eq_neg_sum`, `det_insertThirdDerivRow_eq_zero` | `CommutativityWDVV` |
| Props. 6.3–6.4, Thm. 6.5 (`\label{metric proportiona to idenity}`) | `constructedMetricMatrix_offDiag_eq_zero`, `constructedMetricMatrix_diag_eq`, `constructedMetricMatrix_eq_smul_one` | `CommutativityWDVV` |
| Prop. 6.6, Thm. 6.7 (`\label{F solves WDVV and FF}`), Rem. 6.8 | `constructedMetricMatrix_eq_smul_one_ne_zero`, `satisfiesMetricWDVVAt_constructedMetricMatrix`, `satisfiesGeneralizedWDVVAt_of_commutativity` | `CommutativityWDVV` |
| Prop. 7.1 (`\label{B matrix and e.2}`) | `identityBMatrix_eq_one_iff_isIdentityFieldAt`, `directionalSecondPartial_eq_one_iff_isIdentityFieldAt` | `IdentityField` |
| Thms. 7.2 & 7.3 (`\label{generalised Th for FF with e}`, `\label{Theorem of unity field}`) | `not_exists_isIdentityFieldAt_isotropicCubicPrepotential` (counterexample), `existsUnique_isIdentityFieldAt`, `existsUnique_constMetric_identityVec` (repairs) | `IdentityField` |
| Remarks 7.4 & 7.5 | `rank_reducedThirdDerivMatrix_twoDimFrobenius_eq_zero`, `exists_nilpotent_tangentMul_of_full_rank` | `IdentityField` |
| Lemma 8.1 (`\label{e under orthogonal transformation}`) | `isIdentityFieldAt_comp_orthogonal` | `RestrictionIdentityField` |
| Prop. 8.2 (`\label{identity of rest F.1}`) | `isIdentityFieldAt_comp_embedCoord`, `isIdentityFieldAt_restrictedConfig_of_tangent` | `RestrictionIdentityField` |
| Prop. 8.3 (`\label{e for F4.new formula}`) | `f4IdentityMatrix_eq_one_r_eq_neg_two_q`, `f4IdentityMatrix_eq_one_r_eq_neg_four_q` | `F4IdentityAndWDVV` |
| Thm. 8.4 (`\label{WDVV and comm for F4 and restrictions}`) | `satisfiesMetricWDVVAt_f4Pos_and_dim3_projections`, `f4IdentityAndWDVV_nonvacuous` | `F4IdentityAndWDVV` |
| Thm. 8.5 (`\label{universal e}`), Cases (1)–(2) | `isIdentityFieldAt_universal_f4_and_projections_case1`, `isIdentityFieldAt_universal_f4_and_projections_case2`, `f4Proj2D_universalDenominator_nonvacuous` | `UniversalIdentityField` |
| Thm. 8.5 (`\label{universal e}`), Cases (3)–(4) | `isIdentityFieldAt_universal_g2Pos_case3`, `isIdentityFieldAt_universal_g2Pos_case4`, `g2Pos_universal_identity_sum_case3`, `g2Pos_universal_identity_sum_case4` | `G2RootSystem` |
| Thm. 8.5 (`\label{universal e}`), Case (5) | `isIdentityFieldAt_universal_deformedBC_case5`, `deformedBC_universal_identity_sum` | `UniversalIdentityField`, `DeformedBC` |
| Thm. 8.5 (`\label{universal e}`), Case (6) | `isIdentityFieldAt_universal_bc1Pos_case6`, `bc1Pos_universal_identity_sum` | `UniversalIdentityField` |

---
