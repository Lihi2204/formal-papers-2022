# Formalization of `arXiv:2210.16759`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below document minor side-hypothesis omissions and scope clarifications observed
while formalizing the compiled source `main.tex`
(`arXiv:2210.16759v4`, ending at `\end{document}` on line 953; commented blocks such as lines
686–690 are excluded). Every item is accompanied by a Lean 4 counterexample satisfying all
standing hypotheses of the paper and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Rank assumption for orthogonal lightlike pairs (Remark, `main.tex` lines 896–898)

- **Source statement**: The final remark states that when $\dim(K) > 1$, there exist non-trivial
  orthogonal vectors amongst and between the collections of timelike and lightlike vectors
  (illustrating with $H = K = \mathbb{C}^2$ and lightlike orthogonal pairs $(e_1, e_1)$, $(e_2, e_2)$).
- **Note**: For a lightlike vector $(h, k)$, $\langle (h, k), (h, k) \rangle_{\mathcal{S}} = 0$
  gives $\|h\| = \|k\|$, and $\mathcal{S}$-orthogonality of $(h_1, k_1)$ and $(h_2, k_2)$ yields
  $\langle h_1, h_2 \rangle = \langle k_1, k_2 \rangle$. When $\dim_{\mathbb{C}} H = 1$, any two
  nonzero vectors $h_1, h_2 \in H$ are scalar multiples $h_2 = c h_1$; combined with
  $\|h_i\| = \|k_i\|$ and $\langle h_1, h_2 \rangle = \langle k_1, k_2 \rangle$, this forces
  $\|k_2 - c k_1\|^2 = 0$, hence $(h_2, k_2) = c (h_1, k_1)$. Thus linear independence of two
  $\mathcal{S}$-orthogonal lightlike vectors requires $\mathrm{rank}_{\mathbb{C}}(H) > 1$ in
  addition to $\dim_{\mathbb{C}}(K) > 1$.
- **Formalization & counterexample (`PseudoUnitaryGroup.lean`)**:
  - Positive result under both hypotheses: `exists_orthogonal_lightlike_of_rank_gt_one`.
  - Disproof when $\dim_{\mathbb{C}} H = 1$:
    `not_linearIndependent_lightlike_orthogonal_of_finrank_eq_one`.

---

### 2. Nontriviality of $H$ in $\ker(\psi) = Z(\mathcal{G})$ (Remark 3, `main.tex` lines 249–251)

- **Source statement**: Under the standing assumption that $H$ and $K$ have different Hilbert
  dimensions, Remark 3 concludes that $\ker(\psi) = Z(\mathcal{G})$ and
  $\widetilde{\psi} : \mathcal{G} / Z(\mathcal{G}) \to \operatorname{Aut}(\mathcal{B})$ is a
  surjective isomorphism.
- **Note**: When $H = \{0\}$ (so $\dim H = 0$) and $\dim K \ge 2$, the spaces $H$ and $K$
  still have different Hilbert dimensions, yet $B(K, H) = \{0\}$ is a singleton, so
  $\operatorname{Aut}(\mathcal{B})$ is trivial and $\ker(\psi) = \mathcal{G}$. Meanwhile,
  $\mathrm{diag}(1, V) \in \mathcal{G}$ with $V \in \mathcal{U}(K)$ non-scalar does not lie in
  $Z(\mathcal{G})$. The equality $\ker(\psi) = Z(\mathcal{G})$ therefore requires both
  `[Nontrivial H]` and `[Nontrivial K]`.
- **Formalization & counterexample (`AutomorphismGroup.lean`)**:
  - Corrected isomorphism: `ker_moebiusHom_eq_center` and `pseudoUnitaryQuotientEquivAut` under
    `[Nontrivial H] [Nontrivial K]`.
  - Counterexample on $H = \mathbb{C}^0, K = \mathbb{C}^2$:
    `exists_ker_moebiusHom_ne_center_of_subsingleton`.

---

### 3. Non-unitarity guard $C \ne 0$ in Proposition 1.3 (`main.tex` lines 119–128)

- **Source statement**: Proposition 1.3 lists the eigenblock invariance and intertwining
  conditions (equation (1.1) and the two preceding unnumbered equations) as characterizing when
  $T \in \mathcal{G}$ is non-unitary normal.
- **Note**: When $T \in \mathcal{G}$ is unitary (equivalently $C = 0$), there are no
  eigenvalues $a_i > 1$ of $E$, so the quantified eigenblock condition over $i \in \{1, \dots, l\}$
  holds vacuously even though $T$ is not non-unitary normal. The eigenblock characterization
  applies to normality (`IsStarNormal T`) and characterizes `IsNonUnitaryNormal T` precisely
  together with `polarC T ≠ 0`.
- **Formalization & counterexample (`FiniteDimDecomposition.lean`)**:
  - Separated characterizations: `IsPseudoUnitary.isStarNormal_iff_eigenblock_intertwining` and
    `IsPseudoUnitary.isNonUnitaryNormal_iff_eigenblock_intertwining` (adding `polarC T ≠ 0`).
  - Counterexample at $T = 1$ on $H \oplus_2 \mathbb{C}^1$:
    `isNonUnitaryNormal_eigenblock_counterexample`.

---

### 4. Non-unitarity $0 < k$ in Theorem 1.4 (`main.tex` lines 153–158)

- **Source statement**: Theorem 1.4 states without an explicit $k > 0$ guard that
  $T \in \mathcal{G}$ is non-unitary normal if and only if $T$ possesses exactly $2^k$ fixed points
  of the generic type lying on $\partial \mathcal{B}$, where $k = \dim(\mathrm{ran}\,C)$.
- **Note**: If $k = 0$ (i.e., $C = 0$, so $T = \mathrm{diag}(U, V)$ is unitary), then an
  empty tuple (`Fin 0`) gives $2^0 = 1$ generic fixed point $F = 0$, because `T (0, z) = μ (0, z)`
  holds whenever `V z = μ z`. Here $T$ satisfies `IsGenericFixedPointFamily` with $q = 0$, yet
  $T$ is unitary and $0 \notin \partial\mathcal{B}$. Adding `0 < k` makes the equivalence exact.
- **Formalization & counterexample (`FixedPoints.lean`, `FixedPointsErrata.lean`)**:
  - Corrected theorem: `IsPseudoUnitary.isNonUnitaryNormal_iff_genericFixedPointFamily`.
  - Counterexample on $\mathbb{C}^2 \oplus_2 \mathbb{C}^1$ with
    $T = \mathrm{diag}(i I_2, I_1)$: `fixedPoints_unitary_zero_counterexample`.

---

### 5. Distinctness of pair eigenvalues in Lemma 5.7 and Theorem 1.4 (`main.tex` lines 153–158, 815–888)

- **Source statement**: In the proof of Lemma 5.7 (`main.tex` lines 844 and 863, equation
  (5.5)), given a generic fixed-point family $F_\theta$ with eigenvectors
  $T(y_m, z_m) = \lambda_m (y_m, z_m)$ and $T(-y_m, z_m) = \lambda_m' (-y_m, z_m)$, the argument
  claims $\lambda_m \ne \pm \lambda_m'$ and inverts
  $(\lambda_m + \lambda_m') C E^{-1} z_m = (\lambda_m - \lambda_m') y_m$ to deduce
  $z_m \in K'$, $y_m \in \mathrm{ran}\,C$, and $q = \dim(\mathrm{ran}\,C)$.
- **Note**: A generic fixed-point family only requires the vectors $(y_m, z_m)$ and
  $(-y_m, z_m)$ to be eigenvectors of $T$, without prohibiting $\lambda_m = \lambda_m'$. When
  $U|_{(\mathrm{ran}\,C)^\perp}$ and $V|_{K'^\perp}$ share an eigenvalue (e.g. both act as $I$ with
  shared eigenvalue $1$), any unit vector $y_1 \in (\mathrm{ran}\,C)^\perp$ and $z_1 \in K'^\perp$
  satisfies $T(\pm y_1, z_1) = 1 \cdot (\pm y_1, z_1)$ with $\lambda_1 = \lambda_1' = 1$, producing
  a $2^q$-element generic fixed-point family with $q > \dim(\mathrm{ran}\,C)$ and
  $y_1 \notin \mathrm{ran}\,C$. This matches the forward direction (whose non-unitary normal
  eigenblock pairs satisfy $\lambda_m = a_i + \delta_i \ne a_i - \delta_i = \lambda_m'$) once the
  separation condition `HasDistinctGenericEigenvalues` ($\lambda_m \ne \lambda_m'$) is included.
- **Formalization & counterexample (`GenericFixedPoints.lean`, `FixedPoints.lean`, `FixedPointsErrata.lean`)**:
  - Corrected statements: `IsPseudoUnitary.eq_finrank_and_mem_finDimEigSpaceK_of_generic` and
    `IsPseudoUnitary.isNonUnitaryNormal_iff_genericFixedPointFamily` with
    `HasDistinctGenericEigenvalues`.
  - Counterexample on $\mathbb{C}^3 \oplus_2 \mathbb{C}^2$ with $k = 1$, $q = 2$:
    `fixedPoints_shared_eigenvalue_counterexample`.

---

### 6. Per-eigenbasis vs. global uniqueness when $k \ge 2$ (Theorems 5.6 and 1.4, `main.tex` lines 153–158, 791–807)

- **Source statement**: Theorems 5.6 and 1.4 state that a non-unitary normal
  $T \in \mathcal{G}$ with $k = \dim(\mathrm{ran}\,C)$ has / possesses `"exactly $2^k$ fixed points of
  the generic type"`.
- **Note**: For a fixed separated orthonormal eigenbasis `(z, y)` of the active blocks
  $(K_i, M_i)$, the $2^k$ operators `genericFixedPointMap z y θ` ($\theta \in \{\pm 1\}^k$) are
  pairwise distinct (`ncard_range_genericFixedPointMap`). However, when some active block $K_i$
  has multiplicity $k_i \ge 2$ and degenerate unitary restriction $V|_{K_i}$ (or even when $k \ge 2$
  with a scalar block $V|_{K_i} = \alpha I$), continuously varying the orthonormal eigenbasis of
  $K_i$ and matching $y_m$ in $M_i$ yields infinitely many distinct separated generic fixed points on
  $\partial\mathcal{B}$. The exact count $2^k$ therefore holds per fixed family `(z, y)` rather
  than globally across all eigenbases.
- **Formalization & counterexample (`GenericFixedPoints.lean`, `FixedPoints.lean`, `FixedPointsErrata.lean`)**:
  - Exact cardinality per family: `ncard_range_genericFixedPointMap` and
    `IsPseudoUnitary.isNonUnitaryNormal_iff_genericFixedPointFamily`.
  - Infinite-family counterexample on $\mathbb{C}^3 \oplus_2 \mathbb{C}^2$ with $k = 2$:
    `fixedPoints_infinite_generic_counterexample`.

## Source & Attribution

- **Title**: *Fixed points and normal automorphisms of the unit ball of bounded operators on $\mathbb{C}^n$*
- **Author(s)**: Rachna Aggarwal, Krishnendu Gongopadhyay, Mukund Madhav Mishra
- **Copyright**: Copyright © 2022 Rachna Aggarwal, Krishnendu Gongopadhyay, Mukund Madhav Mishra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.16759 (`arXiv:2210.16759v4`); DOI: https://doi.org/10.1007/s43037-023-00255-4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, corollaries, remarks, and counterexamples in
`Papers/arxiv_2210_16759.lean` and `Papers/arxiv_2210_16759/*.lean` live strictly inside
`namespace Papers.arxiv_2210_16759` and are proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

The formalization covers the compiled source text `main.tex`
(`arXiv:2210.16759v4`) up to `\end{document}` (line 953); commented-out blocks (such as
lines 686–690) are excluded. Every main statement is stated on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers (`K →L[ℂ] H`, `WithLp 2 (H × K)`, `EuclideanSpace ℂ (Fin n)`,
`unitary (E →L[ℂ] E)`, `IsStarNormal`, `spectrum ℂ T`, `Module.End.eigenspace`, `WeakDual ℂ H`,
`Submodule.IsReducing`, `ContinuousLinearMap.posSqrt`, `Complex.IsBiholomorphicOn`).

## Module Architecture

| Module | Topic |
|:--- |:--- |
| [Papers/arxiv_2210_16759.lean](Papers/arxiv_2210_16759/) | Root re-export of all 16 leaf modules |
| [BallAndBlock.lean](Papers/arxiv_2210_16759/BallAndBlock.lean) | Operator unit balls, $2 \times 2$ block calculus, defect intertwining (Remark 1) |
| [PseudoUnitaryGroup.lean](Papers/arxiv_2210_16759/PseudoUnitaryGroup.lean) | Krein indefinite form, $\mathcal{G}$, block equations (2.3), causal geometry |
| [MoebiusTransforms.lean](Papers/arxiv_2210_16759/MoebiusTransforms.lean) | `moebiusAction`, `operatorMoebius` (2.1), biholomorphicity, `caratheodoryDist` |
| [PolarNormal.lean](Papers/arxiv_2210_16759/PolarNormal.lean) | Polar decomposition (Proposition 3.1, (3.1)), normality and unitarity (Propositions 1.1, 3.2, 1.2, Corollary 1) |
| [BanachCartanRigidity.lean](Papers/arxiv_2210_16759/BanachCartanRigidity.lean) | Cartan uniqueness and origin-fixing biholomorphic rigidity on complex Banach balls |
| [HilbertDimension.lean](Papers/arxiv_2210_16759/HilbertDimension.lean) | Unequal Hilbert dimension predicate `HasDifferentHilbertDim` |
| [DiscAlgebraExample.lean](Papers/arxiv_2210_16759/DiscAlgebraExample.lean) | Franzoni's fixed-point-free automorphism on `C(closedBall 0 1, ℂ)` |
| [RankOneTriplePreserve.lean](Papers/arxiv_2210_16759/RankOneTriplePreserve.lean) | `InnerProductSpace.rankOne` and Jordan triple preservation of linear isometries of `K →L[ℂ] H` |
| [TripleIsometries.lean](Papers/arxiv_2210_16759/TripleIsometries.lean) | Classification of surjective linear isometries `L A = U ∘L A ∘L V` (2.2) |
| [AutomorphismGroup.lean](Papers/arxiv_2210_16759/AutomorphismGroup.lean) | Aut-group presentation (Theorem 2.1), surjectivity (Theorem 2.2), quotient (Remark 3) |
| [FiniteDimDecomposition.lean](Papers/arxiv_2210_16759/FiniteDimDecomposition.lean) | Finite-dim eigenblock characterization (Proposition 1.3), orthogonal blocks (Corollary 3), matrices (Corollary 4) |
| [SpectralFormula.lean](Papers/arxiv_2210_16759/SpectralFormula.lean) | Block-matrix spectrum (Lemma 5.4), spectral decomposition (Proposition 5.5), remainder criterion (Remark 5) |
| [WeakCompactFixedPoint.lean](Papers/arxiv_2210_16759/WeakCompactFixedPoint.lean) | Weak-$*$ closed-ball fixed points, eigenvector fixed points (Definition 1, Proposition 5.3), non-generic examples |
| [GenericFixedPoints.lean](Papers/arxiv_2210_16759/GenericFixedPoints.lean) | Generic fixed-point families (Definition 2) and forward existence theorem (Theorem 5.6) |
| [FixedPoints.lean](Papers/arxiv_2210_16759/FixedPoints.lean) | Dimension matching (Lemma 5.7) and main characterization theorem (Theorem 1.4) |
| [FixedPointsErrata.lean](Papers/arxiv_2210_16759/FixedPointsErrata.lean) | Explicit Euclidean counterexamples for `k = 0`, shared eigenvalues, and `k ≥ 2` |

## Source-to-Lean Correspondence

* **Section 2 (Automorphism group & polar structure)**:
  * Remark 1 (`main.tex` L163–168): `comp_posSqrt_one_sub_adjoint_comp`, `comp_posSqrt_one_sub_star_mul` (`BallAndBlock.lean`)
  * Equation (2.1) (`main.tex` L169–173): `operatorMoebius`, `moebiusAction`, `isBiholomorphicOn_operatorMoebius` (`MoebiusTransforms.lean`)
  * Theorem 2.1 (`main.tex` L184–188): `cartan_uniqueness_unitBall`, `exists_linearIsometryEquiv_of_isBiholomorphicOn_unitBall_zero` (`BanachCartanRigidity.lean`), `eq_operatorMoebius_comp_linearIsometryEquiv_of_isBiholomorphicOn` (`AutomorphismGroup.lean`)
  * Equation (2.2) (`main.tex` L192–196): `preserves_triple_of_linearIsometryEquiv` (`RankOneTriplePreserve.lean`), `exists_unitary_comp_of_linearIsometryEquiv` (`TripleIsometries.lean`)
  * Equation (2.3) (`main.tex` L202–228): `isPseudoUnitary_iff_block_relations`, `IsPseudoUnitary.inverse_eq` (`PseudoUnitaryGroup.lean`)
  * Theorem 2.2, Remark 3 (`main.tex` L231–251): `surjective_moebiusHom`, `ker_moebiusHom_eq_center`, `pseudoUnitaryQuotientEquivAut` (`AutomorphismGroup.lean`)
* **Section 3 (Polar decomposition & normal elements of $\mathcal{G}$)**:
  * Proposition 3.1, equation (3.1): `IsPseudoUnitary.polar_eq`, `IsPseudoUnitary.polarB_sq_sub_polarC_adj`, `IsPseudoUnitary.polarE_sq_sub_adj_polarC`, `isPseudoUnitary_iff_exists_contraction_rep` (`PolarNormal.lean`)
  * Proposition 1.1, Corollary 1, Proposition 3.2, Proposition 1.2: `IsPseudoUnitary.isStarNormal_iff`, `IsPseudoUnitary.isSelfAdjoint_iff_of_isStarNormal`, `IsPseudoUnitary.mem_unitary_iff_polarC_eq_zero`, `isPseudoUnitary_and_mem_unitary_iff` (`PolarNormal.lean`)
* **Section 4 (Finite-dimensional domain $K = \mathbb{C}^n$ & spectral decomposition)**:
  * Proposition 1.3, Corollary 3, Corollary 4: `IsPseudoUnitary.isNonUnitaryNormal_iff_eigenblock_intertwining`, `IsPseudoUnitary.iSup_finDimBlockSubmodule_sup_rem_eq_top`, `IsPseudoUnitary.toMatrix_restrict_finDimBlockSubmodule` (`FiniteDimDecomposition.lean`)
  * Lemma 5.4, Proposition 5.5, Remark 5: `spectrum_blockScaleMatrix_toEuclideanCLM`, `IsPseudoUnitary.spectrum_eq_union`, `IsPseudoUnitary.hasEigenvector_toLp_iff_of_mem_orthogonal_rem` (`SpectralFormula.lean`)
* **Section 5 (Fixed points, generic families, and causal remarks)**:
  * Theorem 5.1 (Franzoni Corollary 2.4, `main.tex` L619–621): `exists_fixedPt_closedBall_of_isBiholomorphicOn_unitBall`, `IsPseudoUnitary.exists_fixedPt_moebiusAction_closedBall` (`WeakCompactFixedPoint.lean`)
  * Definition 1, Proposition 5.3, non-generic remark (`main.tex` L129–137, 623–682, 809–813): `IsEigenvectorFixedPoint`, `IsEigenvectorFixedPoint.isFixedPt_moebiusAction`, `isEigenvectorFixedPoint_of_isFixedPt_moebiusAction`, `IsPseudoUnitary.exists_nonGeneric_eigenvectorFixedPoint_of_common_eigenvalue` (`WeakCompactFixedPoint.lean`)
  * Definition 2, Theorem 5.6 (`main.tex` L138–151, 791–807): `genericFixedPointMap`, `IsGenericFixedPointFamily`, `IsGenericFixedPoint`, `IsPseudoUnitary.exists_genericFixedPointFamily_of_isNonUnitaryNormal` (`GenericFixedPoints.lean`)
  * Lemma 5.7, Theorem 1.4 (`main.tex` L153–158, 815–895): `IsPseudoUnitary.eq_finrank_and_mem_finDimEigSpaceK_of_generic`, `IsPseudoUnitary.norm_genericFixedPointMap_eq_one_of_distinct`, `IsPseudoUnitary.isNonUnitaryNormal_of_genericFixedPointFamily`, `IsPseudoUnitary.isNonUnitaryNormal_iff_genericFixedPointFamily` (`FixedPoints.lean`)
  * Remark 6 (`main.tex` L896–898) and Franzoni disc-algebra example (`main.tex` L899–900): `exists_orthogonal_lightlike_of_rank_gt_one` (`PseudoUnitaryGroup.lean`), `discAlgebraMoebius_no_fixedPoint_closedBall` (`DiscAlgebraExample.lean`)
