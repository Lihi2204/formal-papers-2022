# Formalization of `arXiv:2202.05837`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference source: `main.tex` (`arXiv:2202.05837`, Shangyou Zhang, *The nodal basis of $C^m$-$P_{k}^{(3)}$ and $C^m$-$P_{k}^{(4)}$ finite elements on tetrahedral and 4D simplicial grids*).

### Section 3, Face-Tetrahedron Degree-of-Freedom Formula (Eq. `(3.4)`, `main.tex` lines 457–461)

In the compiled Section 3 display Eq. `(3.4)` (`main.tex` lines 457–461), the degree-of-freedom count inside one 4D face-tetrahedron is printed as:

```latex
\operatorname{dof}_{4,3} =
  \sum_{i=0}^{m} \Big( \dim P_{k-8m-4+3i}^{(3)} - 4 \dim P_{i-1}^{(3)} \Big)
  - 6 \sum_{i=2}^{m} \sum_{j=2}^{i} (i-j+1)(4m+2-j)
  = (m+1) \Big( \frac{m(2945 m^2 - 491 m + 6)}{24}
    + \frac{(546 m^2 - 105 m + 4) k_1}{12}
    + \frac{(19 m - 2) k_1^2}{4} + \frac{k_1^3}{6} \Big).
```

Three discrepancies occur relative to the general $k = 16m + 1 + k_1 \ge 16m + 1$ construction, the dimension identity $\sum_{j=0}^4 \binom{5}{j+1} \operatorname{dof}_{4,j} = \dim P_k^{(4)}$, and the greedy barycentric index partition (`card_nodalIndexSet_dim4_l3` in `BarycentricPartition.lean`, matching the Maple computation in `main.tex` lines 360–364 and 383–387):

1. **Vertex-overlap term in the first sum (`main.tex` line 458)**: `4 \dim P_{i-1}^{(3)}` appears instead of `4 \dim P_{2m + 2i - 3}^{(3)}` (note also that the compiled prose at `main.tex` lines 449–450 prints `\dim P_{m+2i-2}^{(3)}` instead of `\dim P_{2m+2i-3}^{(3)}`, where $0 \le i \le m$ is the index range of $i$). At $(m, k) = (1, 17)$ ($k_1 = 0$), the unedited display sum (`dof4FaceTetPaperSum 1 17`) equals `217`, whereas the actual face-tetrahedron DOF count (`dof4FaceTet 1 17`) is `205`; this concrete counterexample is formalized in `dof4FaceTetPaperSum_one_seventeen_ne` (`Papers/arxiv_2202_05837/PolyDimFormulas.lean`).
2. **Edge-wedge term in the double sum (`main.tex` line 459)**: `(i - j + 1)(4m + 2 - j)` omits `+ k_1` (the prose example in `main.tex` lines 453–455 illustrates the $k_1 = 0$ case) and should read `(i - j + 1)(4m + 2 - j + k_1)` for general $k = 16m + 1 + k_1$.
3. **Closed-form linear-$k_1$ coefficient (`main.tex` line 461)**: the polynomial writes `(546 m^2 - 105 m + 4) k_1 / 12` instead of `(534 m^2 - 93 m + 4) k_1 / 12`. Thus `dof4FaceTetPaperPoly m k₁` exceeds the repaired face-tetrahedron count `dof4FaceTet m (16 * m + 1 + k₁)` by `(m - 1) m (m + 1) k_1` per face-tetrahedron (`dof4FaceTetPaperPoly_sub_dof4FaceTet`), and substituting it into the 4D simplex sum (`dof4TotalPaper m k₁`) exceeds $\dim P_k^{(4)}$ by `5 (m - 1) m (m + 1) k₁` (`dof4TotalPaper_sub_dimPoly`). In particular, at $(m, k_1) = (2, 1)$ ($k = 34$), `dof4TotalPaper 2 1 = dimPoly 4 34 + 30` (`dof4TotalPaper_two_one_excess` and `dimPoly_lt_dof4TotalPaper`). Consequently, no linear functional family indexed by `dof4TotalPaper m k₁` can be unisolvent on `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) (16 * m + 1 + k₁)` for $m \ge 2$ and $k_1 \ge 1$ (`not_isUnisolvent_of_card_dof4TotalPaper` in `Papers/arxiv_2202_05837/Element4DLocal.lean`).

**Repair formalized in Lean**:
Replacing those three terms yields `dof4FaceTet` (`Papers/arxiv_2202_05837/PolyDimFormulas.lean`), which satisfies the exact closed-form identity `twentyfour_mul_dof4FaceTet`, matches the cardinality of the 4D face-tetrahedron DOF index block (`card_dof4D_faceTet` in `Element4DLocal.lean`) and level-3 greedy barycentric partition (`card_nodalIndexSet_dim4_l3` in `BarycentricPartition.lean`), sums to $\dim P_k^{(4)}$ for all $k \ge 16m + 1$ (`dof4Total_eq_dimPoly`), and gives unisolvency in Theorem 3.1 (`theorem3_1_isUnisolvent_4D`).

### Sections 2–3, Global Finite Element Spaces and Bounded-Domain $L^2(\Omega)$ Membership (`main.tex` lines 323–328, 571–579)

In `main.tex`, Theorems 2.2 and 3.2 define $V_h = \{v \in L^2(\Omega) : v|_K = \sum_i f_i(v)\phi_i,\ K \in \mathcal{T}_h\} \subset C^m(\Omega)$ on a finite-element mesh $\mathcal{T}_h$ over a domain $\Omega$. In Lean, `feSpace3D` and `feSpace4D` capture the locally finite piecewise-polynomial gluing space without embedding $v \in L^2(\Omega)$ in the subspace predicate, so `theorem2_3_contDiffOn` and `theorem3_2_contDiffOn` establish $C^m(\Omega)$ regularity on arbitrary locally finite conforming simplicial grids (`IsSimplicialGrid Ω T`), even over unbounded $\Omega$. Membership in $L^2(\Omega)$ (`MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict Ω)`) is proved separately under the implicit bounded-domain guard `Bornology.IsBounded Ω` (`theorem2_3_memLp_of_isBounded`, `theorem3_2_memLp_of_isBounded`) and its finite-grid specialization `[Finite ι]` (`theorem2_3_memLp`, `theorem3_2_memLp`), matching the paper's bounded-domain finite-mesh setting (whereas on an unbounded grid such as $\Omega = \mathbb{R}^3$, a constant function $v \equiv 1$ belongs to `feSpace3D` and $C^m(\Omega)$ but not to $L^2(\Omega)$).

### Sections 2–3, Realization of Unspecified Interior Truncated-Lattice Nodes (`truncWeights2D`, `truncWeights3D`, `truncWeights4D`)

In Sections 2–3 of `main.tex`, the interior face and cell degrees of freedom `(2.3)`–`(2.4)` and `(3.3)`–`(3.5)` prescribe the cardinalities and truncated barycentric index patterns of "internal points" without specifying explicit Euclidean or barycentric coordinates. Using raw normalized integer weights $b / d$ for $b \in \mathrm{TruncSet}$ does not place all nodes strictly inside the sub-simplex because truncated indices may still have zero entries (for instance, $(2, 1, 0) \in \mathrm{TruncSet2D}\ 3\ 1$ lies on an edge). The formalization constructs concrete strictly interior, $S_{d+1}$-equivariant, unisolvent barycentric weights `truncWeights2D`, `truncWeights3D`, and `truncWeights4D` (`TruncatedLattice2D.lean`, `TruncatedLattice3D.lean`, `TruncatedLattice4D.lean`) by inductive lifting from lower-dimensional faces combined with barycentric contraction via `polyDetParam` ($t^* \in (0, 1)$).

### Section 2, Theorem Numbering Alignment (`main.tex` lines 7–13, 280–339)

In `main.tex`, `\newtheorem{lemma}{Lemma}[section]` and `\newtheorem{theorem}{Theorem}[section]` use independent counters, so Section 2 consists of **Lemma 2.1**, **Theorem 2.1** (3D unisolvency), and **Theorem 2.2** (3D global $C^m$ conformity). The Lean identifiers `theorem2_2_isUnisolvent_3D`, `theorem2_3_contDiffOn`, and `theorem2_3_memLp` (together with `theorem2_3_memLp_of_isBounded`) were named using sequential numbering after Lemma 2.1; their signatures and names are preserved for stability and cross-referenced to `main.tex` Theorems 2.1 and 2.2 in the docstrings and below.

## Source & Attribution

- **Title**: *The nodal basis of $C^m$-$P_{k}^{(3)}$ and $C^m$-$P_{k}^{(4)}$ finite elements on tetrahedral and 4D simplicial grids*
- **Author(s)**: Shangyou Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2202.05837 (`arXiv:2202.05837v1`); arXiv math.NA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers every mathematical result, degree-of-freedom identity, local unisolvency theorem, global $C^m(\Omega)$ / $L^2(\Omega)$ conformity theorem, and general-$n$ greedy barycentric nodal index partition in `main.tex` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

- **Section 1**: 2D $C^r$-$P_k^{(2)}$ ($k \ge 4r+1$) DOF identities and Bramble–Zlámal / Ženíšek unisolvency (`dof2Total_eq_dimPoly`, `isUnisolvent_dof2D`).
- **Section 2**: 3D $C^m$-$P_k^{(3)}$ ($1 \le m$, $k \ge 8m+1$) vertex/edge/face/tetrahedron DOF functionals and exact block/total counts (`(2.1)`–`(2.5)`), Lemma 2.1 (`lemma2_1_isUnisolvent_face2D`, `lemma2_1_face2D_vanish`), Theorem 2.1 (`(2.7)` bubble factorization `bubble_factor_of_dof3D_boundary_zero`, `theorem2_2_isUnisolvent_3D`, `nodalBasis3D`), Theorem 2.2 (`theorem2_3_contDiffOn`, `theorem2_3_memLp_of_isBounded`, `theorem2_3_memLp`), and a non-polynomial witness on two shared-face tetrahedra (`exists_nonpoly_mem_feSpace3D`).
- **Section 3**: 4D $C^m$-$P_k^{(4)}$ ($1 \le m$, $k \ge 16m+1$) 5-block DOF functionals and exact block/total counts (`(3.1)`–`(3.6)`), repair of the face-tetrahedron display Eq. `(3.4)` (see `## Formalization Notes`), Theorem 3.1 (`(3.10)` bubble factorization `bubble_factor_of_dof4D_boundary_zero`, `theorem3_1_isUnisolvent_4D`, `nodalBasis4D`), Theorem 3.2 (`theorem3_2_contDiffOn`, `theorem3_2_memLp_of_isBounded`, `theorem3_2_memLp`), and a non-polynomial witness on two shared-facet 4-simplices (`exists_nonpoly_mem_feSpace4D`).
- **Section 4 & Appendix A**: General-$n$ greedy barycentric nodal index partition (`nodalIndexSet`), order-independence, disjointness and completeness (`disjiUnion_nodalIndexSet_eq_univ`), $S_{n+1}$-equivariance (`card_nodalIndexSet_perm`), exact 3D/4D per-subsimplex block-count identifications, and the $(n, m, k_1) = (3, 3, 2)$ benchmark (`benchmark_dim3_m3_k27`, dimension `4060`). The Fortran source code listing in Appendix A itself is mathematical/combinatorial algorithm documentation rather than a compiled theorem; its mathematical partition, order-independence, equivariance, and $(3, 3, 2)$ output counts are formalized in `BarycentricPartition.lean`.

All declarations live strictly in `namespace Papers.arxiv_2202_05837` and build on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Module.polyFunSubmodule`, `Submodule.IsUnisolvent`, `Submodule.IsUnisolvent.nodalBasis`, `Affine.Simplex`, `FiniteElement.barycentricCoord`, `TauCeti.iteratedFDerivAlong`, and `EuclideanSpace ℝ (Fin d)`).

## Module Map

| Module | Summary |
|:--- |:--- |
| [`PolyDimFormulas.lean`](Papers/arxiv_2202_05837/PolyDimFormulas.lean) | Signed polynomial space dimension `dimPoly`, 2D/3D/4D DOF sum and polynomial identities, `(3.4)` discrepancy counterexamples and repair, and `SimplexBaryIndex` |
| [`BarycentricPartition.lean`](Papers/arxiv_2202_05837/BarycentricPartition.lean) | Greedy barycentric nodal index partition `nodalIndexSet`, order-independence, disjointness/completeness, $S_{n+1}$-equivariance, 3D/4D block counts, and the `(3, 3, 2)` benchmark (`4060`) |
| [`JetCalculus.lean`](Papers/arxiv_2202_05837/JetCalculus.lean) | Smooth directional jet linear maps, span-based jet vanishing, Leibniz bubble vanishing, `MvPolynomial.hasseDeriv` peeling, 1D Hermite–Lagrange unisolvency, and hyperplane division |
| [`SimplicialGluing.lean`](Papers/arxiv_2202_05837/SimplicialGluing.lean) | Intrinsic barycentric coordinates `baryCoord`, `simplexParamMap`, simplicial bubble factorization, `IsSimplicialGrid`, locally finite $C^m$ gluing, bounded-domain/finite $L^p(\Omega)$ membership, and 3D witness `witnessTet` |
| [`PolyDetTransport.lean`](Papers/arxiv_2202_05837/PolyDetTransport.lean) | Univariate polynomial determinant transport for `Submodule.IsUnisolvent`, reference simplex `stdSimplex`, `baryPoint`, and $S_{n+1}$-equivariant sub-simplex weight lifting |
| [`SimplexJetPeeling.lean`](Papers/arxiv_2202_05837/SimplexJetPeeling.lean) | Basis-axis direction lists, vertex jet vanishing `VanishesAtVertices`, and `MvPolynomial.hasseDeriv` bubble peeling at vertices and along edges |
| [`SimplexJetKernel.lean`](Papers/arxiv_2202_05837/SimplexJetKernel.lean) | Edge-normal subspaces and bases, symmetric 1D edge weights `edgeWeights1D`, general-$n$ jet constraints `simplexJetLM`, rank-nullity lower bounds, facet restriction, and bubble peeling |
| [`TruncatedLattice2D.lean`](Papers/arxiv_2202_05837/TruncatedLattice2D.lean) | Corner-truncated 2D simplicial lattice `TruncSet2D`, $S_3$-equivariant weights `truncWeights2D`, and vertex+edge-peeled 2D kernel unisolvency `isUnisolvent_ker2D_edge` |
| [`TruncatedLattice3D.lean`](Papers/arxiv_2202_05837/TruncatedLattice3D.lean) | Vertex/edge-wedge-truncated 3D lattice `TruncSet3D`, $S_4$-equivariant weights `truncWeights3D`, and 3D kernel unisolvency `isUnisolvent_ker3D_truncWeights3D` |
| [`TruncatedLattice4D.lean`](Papers/arxiv_2202_05837/TruncatedLattice4D.lean) | Vertex/edge-wedge-truncated 4D lattice `TruncSet4D`, $S_5$-equivariant weights `truncWeights4D`, and 4D kernel unisolvency `isUnisolvent_ker4D_truncWeights4D` |
| [`EuclideanSubsimplex.lean`](Papers/arxiv_2202_05837/EuclideanSubsimplex.lean) | Intrinsic Euclidean normal subspaces `subsimplexNormalSubspace` and `subsimplexNormalBasis`, `EdgeInteriorIdx`, edge jet vanishing, `sharedFacePerm`, and 4D witness `witnessSimplex4D` |
| [`Element3DLocal.lean`](Papers/arxiv_2202_05837/Element3DLocal.lean) | 2D $C^r$-$P_k^{(2)}$ unisolvency, Lemma 2.1, 3D DOFs `DofIdx3D`/`dof3DLM`, exact block counts, 3D bubble factorization (`(2.7)`), Theorem 2.1 (`theorem2_2_isUnisolvent_3D`), and `nodalBasis3D` |
| [`Element4DLocal.lean`](Papers/arxiv_2202_05837/Element4DLocal.lean) | 4D DOFs `DofIdx4D`/`dof4DLM`, exact block counts, `(3.4)` non-unisolvency disproof, 4D bubble factorization (`(3.10)`), Theorem 3.1, and `nodalBasis4D` |
| [`Element3DGlobal.lean`](Papers/arxiv_2202_05837/Element3DGlobal.lean) | Inter-element 3D DOF compatibility `IsDofCompatible3D`, global finite element space `feSpace3D`, Theorem 2.2 (`theorem2_3_*`, $C^m(\Omega)$ and $L^2(\Omega)$), and non-polynomial witness |
| [`Element4DGlobal.lean`](Papers/arxiv_2202_05837/Element4DGlobal.lean) | Inter-element 4D DOF compatibility `IsDofCompatible4D`, global finite element space `feSpace4D`, Theorem 3.2 ($C^m(\Omega)$ and $L^2(\Omega)$), and non-polynomial witness |
