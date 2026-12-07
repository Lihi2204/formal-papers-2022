# Elements of Higher Homotopy Groups Undetectable by Polyhedral Approximation (`arXiv:2208.06645v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor statement-level discrepancies in the compiled source
`Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v2`),
together with their Lean counterexamples on path-connected compact Hausdorff $LC^\infty$ spaces and
the corresponding amended statements proved in `Papers/arxiv_2208_06645/`.

### 1. Domain of test maps in Definition 3.7(2) (, line 329 of `arXiv:2208.06645v2`)

- **Source location**: Section 3, Definition 3.7, item 2, line 329 of
  `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v2`).
- **Note**: Item 1 (line 328) defines a space $X$ to be semilocally $\pi_n$-trivial at $x$ if
  there exists an open neighborhood $U$ of $x$ in $X$ such that every map $S^n \to U$ is
  null-homotopic in $X$. Item 2 (line 329) defines $X$ to be semilocally $n$-connected at $x$ by
  requiring an open neighborhood $U$ of $x$ in $X$ such that *"every map $S^k \to X$,
  $0 \le k \le n$ is null-homotopic in $X$,"* writing $S^k \to X$ in place of $S^k \to U$. Both the
  immediately following sentence on line 334 (equivalence with being semilocally $\pi_k$-trivial at
  $x$ for all $0 \le k \le n$) and line 395 confirm that $S^k \to U$ is intended; under the literal
  wording $S^k \to X$, the identity map $\mathrm{id}_X : S^1 \to S^1$ would have to be
  null-homotopic for $X = S^1$ and $n = 1$.
- **Lean counterexample**: `Papers.arxiv_2208_06645.not_exists_open_nhds_forall_sphere_to_space_nullhomotopic_circle`
  (`Papers/arxiv_2208_06645/SpanierGroup.lean`), proved alongside
  `Papers.arxiv_2208_06645.isSemilocallyPiTrivialAt_circle_northPole` showing that the path-connected,
  compact, paracompact, Hausdorff, $LC^\infty$ circle $S^1$ satisfies item 1 at its basepoint for
  all $k \le 1$ while no open neighborhood $U$ of the basepoint makes every continuous map
  $S^k \to S^1$ ($k \le 1$) null-homotopic in $S^1$.
- **Formalized statement**: `Papers.arxiv_2208_06645.IsSemilocallyNConnectedAt` and
  `Papers.arxiv_2208_06645.IsSemilocallyNConnected` (`Papers/arxiv_2208_06645/SpanierDefs.lean`)
  quantify over continuous maps $S^k \to U$ for $0 \le k \le n$, establishing the equivalence
  `Papers.arxiv_2208_06645.isSemilocallyNConnected_iff_forall_le` and the Spanier-group
  characterization `Papers.arxiv_2208_06645.isSemilocallyNConnected_iff_exists_forall_relSpanierGroup_eq_bot`
  (`Papers/arxiv_2208_06645/SpanierGroup.lean`).

### 2. Purity of $K$ in Lemmas 4.6 and 4.7 (, , lines 418–440 of `arXiv:2208.06645v2`)

- **Source location**: Section 4, standing setup on line 418, Lemma 4.6 (,
  lines 420–432), and Lemma 4.7 (, lines 436–440) of
  `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v2`).
- **Note**: Line 418 assumes $K$ is a simplicial complex of dimension $n + 1$ with subcomplex
  $L \subseteq K$ and $M[k] = L \cup K_k$. In the proof of Lemma 4.6 (line 425), for an arbitrary
  $k$-simplex $\tau$ of $K$ not in $M[k - 1]$, the argument sets $S_\tau$ to be the collection of
  $(n + 1)$-simplices of $K$ containing $\tau$ and picks an $(n + 1)$-simplex $\sigma \in S_\tau$
  on line 426 so that $f(\partial \tau)$ lands in a member of $\mathcal{W}$. If $K$ has dimension
  $n + 1$ without being pure of dimension $n + 1$ (every simplex contained in an $(n + 1)$-simplex),
  a maximal $k$-simplex $\tau$ with $k \le n$ has $S_\tau = \emptyset$, so the hypothesis controlling
  $f$ only on $(n + 1)$-simplices imposes no restriction on $f(\partial \tau)$ and no extension to
  $\tau$ need exist. Every complex to which Lemmas 4.6 and 4.7 are applied in the paper
  ($\mathrm{sd}^m \Delta_{n+1}$ in Lemma 5.1 and $\mathrm{sd}^m \partial \Delta_{n+1}$ in Lemma 6.1)
  is pure.
- **Lean counterexample**: `Papers.arxiv_2208_06645.not_exists_extension_without_isPure`
  (`Papers/arxiv_2208_06645/RecursiveExtension.lean`), constructing a finite complex $K$ on
  $\mathrm{Fin}\,6$ with path-connected (contractible) realization and exact dimension $n + 1 = 3$
  (formed by a $3$-simplex $\{0, 1, 2, 3\}$ and a $2$-simplex $\{0, 4, 5\}$ sharing vertex $0$), a
  $1$-dimensional subcomplex $L = \partial \{0, 4, 5\} \le K$, a $2$-step refinement cover chain on
  the path-connected, compact, paracompact, Hausdorff, $LC^\infty$ circle $X = S^1$, and maps
  $f_0 : |M[0]| \to S^1$ and $f_1 : |M[1]| \to S^1$ mapping every $3$-simplex of $K$ to a single
  point (hence into members of the cover chain) such that neither $f_1$ extends continuously to
  $|M[2]|$ nor $f_0$ extends continuously to $|K_2|$.
- **Formalized statement**: `Papers.arxiv_2208_06645.exists_extension_supSkeleton`,
  `Papers.arxiv_2208_06645.exists_extension_supSkeleton_of_isPure_succ`,
  `Papers.arxiv_2208_06645.exists_extension_skeleton_of_isPure_succ`, and
  `Papers.arxiv_2208_06645.exists_extension_realization_of_isPure`
  (`Papers/arxiv_2208_06645/RecursiveExtension.lean`) assume
  `K.toPreAbstractSimplicialComplex.IsPure (n + 1)` (or `IsPure d` in general), and
  `Papers/arxiv_2208_06645/IteratedSubdivision.lean` proves purity preservation under iterated
  barycentric subdivision (`isPure_iteratedBarycentricSubdivision`) so that Lemmas 5.1 and 6.1 and
  Theorems 1.1 and 1.2 apply with no change to their hypotheses.

## Source & Attribution

- **Title**: *Elements of higher homotopy groups undetectable by polyhedral approximation*
- **Author(s)**: John K. Aceti, Jeremy Brazas
- **Copyright**: Copyright © 2022 John K. Aceti, Jeremy Brazas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06645 (`arXiv:2208.06645v2`); DOI: https://doi.org/10.2140/pjm.2023.322.221; Pacific J. Math. 322 (2023) 221-242
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, lemmas, theorems, corollaries, remarks, and
self-contained example proofs of `arXiv:2208.06645v2` in Lean 4 inside
`namespace Papers.arxiv_2208_06645` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorems or conditional hypotheses. Prose literature
illustrations that cite external homotopy/shape computations without standalone proofs in the
source — specifically Examples 3.9, 3.13, 5.3, 7.1, 7.2, 7.3, and 7.5, together with the externally
cited connectivity/shape-injectivity/wedge-decomposition properties in Examples 3.12 and 7.4 — are
narrative commentary rather than formalized theorems.

1. **Equality of higher Spanier groups and Čech shape kernels (Theorem 1.1, )**:
   For every $n \ge 1$ and every pointed paracompact Hausdorff $LC^{n-1}$ space $(X, x_0)$,
   `spanierGroup_eq_shapeKernel` proves $\pi_n^{\mathrm{Sp}}(X, x_0) = \ker(\Psi_n)$, combining the
   unconditional inclusion $\pi_n^{\mathrm{Sp}}(X, x_0) \le \ker(\Psi_n)$
   (`spanierGroup_le_shapeKernel`) with the $LC^{n-1}$ nerve-kernel refinement inclusion
   $\ker(p_{\mathcal{V}\#}) \le \pi_n^{\mathrm{Sp}}(\mathcal{U}, x_0)$
   (`exists_normalCover_canonicalHom_ker_le_relSpanierGroup`), the recursive simplicial extension
   lemmas on pure complexes (`exists_extension_skeleton_of_isPure_succ`), and the Empty Room Lemma
   on $|\mathrm{sd}^m \Delta_{n+1}|_n$ (`range_mapHom_skeleton_iteratedStandardSimplex_le_relSpanierGroup`).
   Via Milnor locally finite partitions of unity on weak simplicial realizations
   (`exists_partitionOfUnity_openStarRealization`), `mem_shapeKernel_iff_forall_realization` holds
   on arbitrary topological spaces and `mem_spanierGroup_iff_forall_realization` characterizes
   elements of $\pi_n^{\mathrm{Sp}}(X, x_0)$ on paracompact Hausdorff $LC^{n-1}$ spaces as those
   killed by every based continuous map into the weak realization of an abstract simplicial complex.
2. **Čech shape homotopy isomorphism (Theorem 1.2, )**:
   For every $n \ge 1$ and every pointed paracompact Hausdorff $LC^{n-1}$ space $(X, x_0)$ that is
   semilocally $\pi_n$-trivial, `bijective_shapeHomotopyHom` and `shapeHomotopyMulEquiv` prove that
   $\Psi_n : \pi_n(X, x_0) \to \check{\pi}_n(X, x_0)$ is a group isomorphism, generalizing the
   Kozlowski–Segal isomorphism for paracompact Hausdorff $LC^n$ spaces
   (`bijective_shapeHomotopyHom_of_isLC`, `shapeHomotopyMulEquivOfIsLC`).
3. **Local connectivity hierarchy, $n$-homotopically Hausdorff spaces, and topologies on $\pi_n(X, x_0)$ (Sections 4 & 5)**:
   `IsLocallyNConnectedAt.isLCAt`, `IsLocallyNConnected.isLC`, `IsLCAt.isSemilocallyNConnectedAt`,
   and `IsLC.isSemilocallyNConnected` establish both pointwise and global implications
   $\text{locally } n\text{-connected} \Rightarrow LC^n \Rightarrow \text{semilocally } n\text{-connected}$;
   `IsPiShapeInjective.isHomotopicallyHausdorff` proves that $\pi_n$-shape injectivity implies
   $n$-homotopical Hausdorffness on path-connected spaces;
   `shapeKernel_le_range_and_isPiShapeInjective_of_compact_isolated` proves the partial converse on
   simply connected $LC^{n-1}$ compact Hausdorff spaces with at most one non-semilocally-$\pi_n$-trivial
   point (Corollary 5.4); and `spanierTopology`, `shapeTopology`, `hasBasis_nhds_shapeTopology`,
   `shapeTopology_eq_generateFrom_leftCosets`, `shapeTopology_eq_induced_shapeHomotopyHom`,
   `spanierTopology_le_shapeTopology`, `spanierTopology_eq_shapeTopology`, and
   `t2Space_shapeTopology_iff_isPiShapeInjective` formalize the subgroup-coset topologies of
   Remark 5.5 on general and paracompact Hausdorff $LC^{n-1}$ spaces.
4. **Concrete geometric examples and sharpness witnesses (Sections 3, 4, 6, and 7)**:
   - Euclidean unit spheres $S^n$ ($n \ge 1$) jointly inhabit all hypotheses of Theorems 1.1, 1.2,
     and Corollary 5.4 ($n \ge 2$) with nontrivial $\pi_n(S^n, d_0)$ and $\check{\pi}_n(S^n, d_0)$
     (`sphere_theorems_nonvacuous`, `sphere_isolated_corollary_nonvacuous`).
   - Higher Hawaiian earring spaces $\mathbb{E}_n \subseteq \mathbb{R}^{n+1}$ (`HawaiianEarring n`,
     self-contained portion of Example 3.12) are compact and path-connected (for $n \ge 1$) while
     failing semilocally $\pi_n$-triviality at the origin (`not_isSemilocallyPiTrivialAt_hawaiianEarring`)
     and having $\pi_n^{\mathrm{Sp}}(\mathcal{U}, \mathbf{o}) \ne \bot$ for every open cover
     (`relSpanierGroup_hawaiianEarring_ne_bot`).
   - The algebraic direct-sum inverse-limit pigeonhole argument of Example 7.4 is proved in `directSum_inverseLimit_not_surjective` from
     non-surjectivity on the index inverse system (`finite_setOf_eq_of_not_exists_forall_eq`) and
     instantiated on the iterated commutator thread $x_k = \prod_{m=1}^k [\beta_0, \beta_m]$ of
     free-group truncations in `exists_freeGroup_directSum_inverseLimit_witness`.

### Convention and Typographical Notes

- **Paracompactness and Hausdorff separation**: Following Willard (*General Topology*), the paper
  uses *"paracompact"* to include the Hausdorff axiom in Lemma 4.2,
  whereas Mathlib's `ParacompactSpace` is separation-free. Both
  `paracompactSpace_iff_forall_exists_isBarycentricStarRefinement` (on `[RegularSpace X]`) and
  `paracompactSpace_and_t2Space_iff_forall_exists_isBarycentricStarRefinement` (on `[T1Space X]`)
  are proved in `StarRefinement.lean` alongside the cofinite-$T_1$ comparison witness `CofiniteNat`.
- **Minor typographical slips**: In Lemma 6.1 (, line 526), $\check{\pi}_1(X, x_0)$
  and $\pi_n(X, x)$ are clear typographical slips for $\check{\pi}_n(X, x_0)$ and $\pi_n(X, x_0)$;
  in Example 7.4 (line 575), $n_\beta$ and $y_j \in \pi_n(X)$ are typographical for $m_\beta$ and
  $y_j \in \pi_n(X_j)$. Statement-level repairs with counterexamples are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2208_06645.lean` | Public re-export of all paper modules |
| §2.1 | `Papers/arxiv_2208_06645/IteratedSubdivision.lean` | Iterated barycentric subdivision $\mathrm{sd}^m K$, purity preservation, subcomplex transport |
| §2.1 | `Papers/arxiv_2208_06645/SimplicialApproximation.lean` | Open-star covers, coordinate mesh contraction, unpointed & pointed Simplicial Approximation Theorems |
| §2.2 | `Papers/arxiv_2208_06645/OpenCover.lean` | Open covers `OpenCover X`, pointed open covers `PointedOpenCover X x₀`, refinements, pullbacks |
| §2.2 | `Papers/arxiv_2208_06645/NerveCanonicalMap.lean` | Cover nerves $N(\mathcal{U})$, contiguity homotopies, `bondingHom`, partitions of unity, `canonicalHom` |
| §2.2 | `Papers/arxiv_2208_06645/RealizationPartition.lean` | Milnor locally finite partitions of unity on weak realizations, unconditional `IsNormal` partition characterization & binary intersections |
| §1, §2.2 | `Papers/arxiv_2208_06645/CechShapeGroup.lean` | Normal covers $\Lambda$, $\check{\pi}_n(X, x_0)$, $\Psi_n$, `shapeKernel`, general-space polyhedral characterization, `IsPiShapeInjective`, functoriality |
| §2.1, §3 | `Papers/arxiv_2208_06645/SpanierDefs.lean` | Pointed $|\partial \Delta_{n+1}| \simeq S^n$ bridge, `pathConjugateEquiv`, `relSpanierGroup`, `spanierGroup`, `IsSemilocallyPiTrivial` |
| §3 | `Papers/arxiv_2208_06645/SpanierGroup.lean` | Normality, functoriality, basepoint invariance, Remark 3.8, Lemma 3.10, Corollary 3.11 (`spanierGroup_le_shapeKernel`) |
| §3 | `Papers/arxiv_2208_06645/EmptyRoom.lean` | Lemma 3.6 for all $m \ge 0$ and $n \ge 1$ via Seifert–van Kampen ($n = 1$) and Hurewicz + simplicial homology ($n \ge 2$) |
| §4 | `Papers/arxiv_2208_06645/StarRefinement.lean` | Cover stars, barycentric-star & star refinements, Stone's Lemma 4.2, $LC^n$ (`IsLCAt`, `IsLC`) |
| §1, §4 | `Papers/arxiv_2208_06645/LocalNConnected.lean` | Pointwise & global local $n$-connectedness (`IsLocallyNConnectedAt`, `IsLocallyNConnected`) and implications to $LC^n$ and semilocal $n$-connectedness |
| §4 | `Papers/arxiv_2208_06645/RecursiveExtension.lean` | `IsNBarycentricStarRefinement`, Lemma 4.5, relative skeleta `supSkeleton`, Lemmas 4.6 & 4.7 + purity counterexample on $S^1$ |
| §1, §5 | `Papers/arxiv_2208_06645/ShapeKernel.lean` | Lemma 5.1, Theorem 1.1 (`spanierGroup_eq_shapeKernel`), polyhedral characterization |
| §5 | `Papers/arxiv_2208_06645/HomotopicallyHausdorff.lean` | Definition 5.2 (`IsHomotopicallyHausdorff`), Spanier-group core of Corollary 5.4, Remark 5.5 general-space group topologies |
| §3, §6, §7 | `Papers/arxiv_2208_06645/OntoLemma.lean` | Lemma 6.1 (`exists_canonicalHom_eq_shapeHomotopyProj`), higher Hawaiian earrings `HawaiianEarring n`, Example 7.4 iterated-commutator direct-sum limit obstruction |
| §1, §5, §6 | `Papers/arxiv_2208_06645/ShapeIsomorphism.lean` | Corollary 5.4 on `shapeKernel`, Remark 5.5 topology equality, Theorem 1.2 (`shapeHomotopyMulEquiv`), Kozlowski–Segal corollary, $S^n$ witnesses |
