# `nlfem`: A Flexible 2d FEM Code for Nonlocal Convection--Diffusion and Mechanics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, finite element discretization identities,
interaction-ball geometry, breadth-first neighborhood traversal, and analytical manufactured-solution
benchmarks presented in `arXiv:2207.03921v1`.

## Source & Attribution

- **Title**: `nlfem`: A flexible 2d FEM Code for Nonlocal Convection--Diffusion and Mechanics
- **Authors**: Manuel Klar, Christian Vollmann, and Volker Schulz (Universität Trier)
- **Copyright**: Copyright © 2022 Manuel Klar, Christian Vollmann, and Volker Schulz, retained
  under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2207.03921 (`arXiv:2207.03921v1`, submitted 2022-07-08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary: https://creativecommons.org/licenses/by/4.0/ ;
  full legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as
  detailed in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files in `Papers/arxiv-2207.03921/`,
  `Papers/arxiv-2207.03921.lean`, and `README.md` constitute an AI-generated Lean 4 formalization
  adapted from `arXiv:2207.03921v1` by translating and formalizing its mathematical definitions,
  statements, and proofs in Lean 4. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Mathematical Scope

Every Lean theorem in this formalization is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), using zero external megatheorem axioms and zero open-conjecture
hypotheses.

- **Included mathematical content**:
  - **Section 2.1 (Problem Formulation)**: seminorm interaction balls $B_\delta(\mathbf{x})$,
    truncated matrix-valued kernels $\mathbf{C}_\delta$, the weak-singularity condition
    (Assumption 1) and its satisfaction by bounded kernels, Cauchy principal-value and Bochner
    strong operators $-\mathcal{L}_\delta$, and Fubini equivalence between the strong-form pairing
    and the double-integral weak bilinear form $A(\mathbf{u}, \mathbf{v})$.
  - **Section 2.2 (Finite Dimensional Approximation)**: Euclidean balls $B_\delta^2(\mathbf{x})$,
    polyhedral `nocaps` ($B_\delta^{ncp}$) and `approxcaps` ($B_\delta^{acp}$) convex-hull ball
    approximations, infinity-norm balls $B_\delta^\infty(\mathbf{x})$, nested containment chains,
    the six-point / three-cap chord-sphere intersection bound on planar triangles, explicit planar
    mesh witnesses of indicator asymmetry for `nocaps` and `approxcaps`, measure-disjoint polyhedral
    subdivisions (Assumption 2), element-pair summation of $A$ and $A_h^\#$, CG and DG ansatz
    subspaces, and the symmetrified approximate indicator reformulation $\mathbb{1}_{B_\delta^\#}^S$.
  - **Sections 2.3--2.4 (Population of the Stiffness Matrix & Quadrature)**: four-term local
    stiffness factorization $A_{k\ell}^\# = A_{k\ell}^1 + A_{k\ell}^2 + A_{k\ell}^3 + A_{k\ell}^4$
    and basis-support sparsity rules, symmetrization across $(k, \ell)$ and $(\ell, k)$, vertex and
    basis-pair counts (`5, 4, 3` and `25, 16, 9`) for vertex-touching, edge-touching, and identical
    planar triangles, full-interaction simplification (Assumption 3), reference-simplex affine
    pullbacks $\chi_k : \widehat{\mathcal{E}} \to \mathcal{E}_k$, exact symmetry and
    constant-vector Neumann null-space invariance of both local and global discrete stiffness
    matrices under asymmetric per-quadrature-point retriangulations (Remark 2), and degree-3
    polynomial exactness of the 7-point reference triangle quadrature rule.
  - **Section 2.5 (Traversal of the Interaction Neighborhood)**: element adjacency graph
    $\mathbb{T}_{adj}$ and interaction graph $\mathbb{T}_S$, spanning-subgraph inclusion,
    Algorithm 2 (truncated FIFO breadth-first search), first-layer identification of intersecting
    pairs, soundness and completeness under connectedness of the induced adjacency subgraph, a
    planar U-shaped polyhedral subdivision witness of disconnected interaction sets, and
    connectedness of induced adjacency subgraphs on convex hold-all domains $\widehat{\Omega}$.
  - **Section 3 (Analytical Benchmarks & Dirichlet Splitting)**: nonlocal energy norm
    $\|\cdot\|_V$, energy and volume-constrained spaces $V(\widetilde{\Omega}, \mathbb{R}^n)$ and
    $V_c(\widetilde{\Omega}, \mathbb{R}^n)$, weak nonlocal Dirichlet problem, inhomogeneous
    volume-constraint splitting $A_{\Omega\Omega}(\mathbf{u}, \mathbf{v}) = (\mathbf{f}, \mathbf{v}) -
    A_{\Omega\Omega_D}(\mathbf{g}, \mathbf{v})$, exact polar-annulus Cauchy principal-value
    evaluation of the 2D truncated fractional diffusion operator (on $u(\mathbf{x}) = x_1^2 x_2 +
    x_2^2$ and on arbitrary cubic polynomials), exact polar evaluation of the 2D bond-based
    peridynamic operator on $\mathbf{u}(\mathbf{x}) = (x_2^2, x_1^2 x_2)$, the exact
    closed-form integral and vanishing-horizon local limit ($\delta \to 0^+$) of the 2D
    infinity-ball diffusion operator on $u(\mathbf{x}) = \sin(4\pi x_1)\sin(4\pi x_2)$, and
    weak-singularity, strong-operator, and peridynamic weak-form bridges on
    $[-\delta, 1/2 + \delta]^2$.
- **Empirical experiments and externally cited background**: floating-point $L^2$ error tables
  from mesh refinement runs (Tables 2--7), externally cited $O(h^2)$ geometric
  ball-approximation error bounds and nonlocal PDE well-posedness / convergence references
  (Sections 2.2 and 3), externally cited four-dimensional Sauter--Schwab / Duffy coordinate
  pullback formulas (Section 2.4.2), and OpenMP/METIS multi-threaded C++/Python wall-clock
  scaling measurements (Section 3.4, Table 8, Figure 3.1).

## Formalization Notes

Two minor statement discrepancies were noted while formalizing `arXiv:2207.03921v1`; in both cases
we prove a concrete Lean 4 counterexample to the literal display under standard Lean axioms
together with the sharpened / repaired theorem.

1. **Per-element subgraph edge set in Assumption 4 (`main.tex:571-580`, `main.tex:605-607`,
   `arXiv:2207.03921v1`)**:
   - For a fixed element $\mathcal{E}_k$ with interacting set
     $\mathcal{T}_k^h := \{\mathcal{E}_\ell \in \mathcal{T}^h \mid (\mathcal{E}_k, \mathcal{E}_\ell)
     \in E_S\}$, the displayed edge set
     $E_{S_k} := \{(\mathcal{E}_k, \mathcal{E}_\ell) \in \mathcal{T}^h \times \mathcal{T}^h \mid
     (\mathcal{E}_k, \mathcal{E}_\ell) \in E_S\}$ makes $\mathbb{T}_{S_k} := (\mathcal{T}_k^h,
     E_{S_k})$ a star centered at $\mathcal{E}_k$, which is automatically connected whenever
     $(\mathcal{E}_k, \mathcal{E}_k) \in E_S$
     (`Papers.arxiv_2207_03921.connected_literalStarGraph`), even on U-shaped planar polyhedral
     domains where the opposite arm of $\mathcal{T}_k^h$ is separated along $\mathbb{T}_{adj}$ by
     non-interacting elements so that Algorithm 2 stops before reaching it.
   - **Counterexample witnesses**: `Papers.arxiv_2207_03921.uShapedElem_assumption4_star_vs_bfs`
     and `Papers.arxiv_2207_03921.uShapedSubdivision_assumption4_star_vs_bfs`
     (`Papers/arxiv-2207.03921/Traversal.lean`) construct a five-rectangle planar U-shaped
     polyhedral subdivision in `EuclideanSpace ℝ (Fin 2)` with Euclidean horizon $\delta = 9/10 > 0$
     for which $\mathbb{T}_{adj}$, $\mathbb{T}_S$, and every literal star graph
     $(\mathcal{T}_k^h, E_{S_k})$ are connected, yet element `4` interacts with element `0` while
     `truncatedBfs` starting from `0` terminates without visiting `4`.
   - **Repaired statement**: `Papers.arxiv_2207_03921.truncatedBfs_complete`
     (`Papers/arxiv-2207.03921/Traversal.lean`) proves that Algorithm 2 recovers the exact
     interacting set $\mathcal{T}_k^h$ whenever the **induced adjacency subgraph**
     $\mathbb{T}_{adj}[\mathcal{T}_k^h]$ (`G_adj.induce {w | isInteracting w = true}`) is connected.

2. **Omitted leading factor of `2` in the Section 3 benchmark operator displays
   (`main.tex:700-715`, `main.tex:744-758`, `main.tex:774-786`, compared against `main.tex:138`,
   `arXiv:2207.03921v1`)**:
   - The general nonlocal operator in Section 2.1 (eq. (4), `main.tex:138`)
     carries a leading factor of `2`:
     $-\mathcal{L}_\delta \mathbf{u}(\mathbf{x}) := \mathrm{p.v.}\, 2 \int_{\widetilde{\Omega}}
     (\mathbf{C}_\delta(\mathbf{x}, \mathbf{y})\mathbf{u}(\mathbf{x}) -
     \mathbf{C}_\delta(\mathbf{y}, \mathbf{x})\mathbf{u}(\mathbf{y}))\,d\mathbf{y}$.
     The Section 3 scaling constants $c_{s,\delta} = \frac{2 - 2s}{\pi \delta^{2 - 2s}}$,
     $c_\delta = \frac{3}{\delta^3}$, and $c_\delta^\infty = \frac{3}{4\delta^4}$ are calibrated to
     that factor-of-`2` convention, whereas the three Section 3 operator displays
     eq. (25) (truncated fractional diffusion), eq. (27) (bond-based peridynamics), and
     eq. (29) (infinity-ball diffusion) omit the leading factor of `2`, yielding half of the stated
     local operators (`-\frac{1}{2}\Delta u` and `-\frac{1}{2}\mathcal{P}_0 \mathbf{u}`).
     (Separately, prose on `main.tex:787` writes $h = \sqrt{2}\delta$ for the coupled
     vanishing-horizon regime whose Table 7 caption and data on `main.tex:798` use
     $\delta = \sqrt{2}h$.)
   - **Counterexample witnesses on $\Omega = (0, 1/2)^2$**:
     - `Papers.arxiv_2207_03921.tendsto_fracDiff_manufacturedSol_eq_half` and
       `Papers.arxiv_2207_03921.fracDiff_limit_ne_rhs_of_mem_unitHalfSquare`
       (`Papers/arxiv-2207.03921/ManufacturedExamples.lean`);
     - `Papers.arxiv_2207_03921.integral_peridynamic_manufacturedSol_eq_half` and
       `Papers.arxiv_2207_03921.integral_peridynamic_manufacturedSol_ne_rhs_of_mem_unitHalfSquare`
       (`Papers/arxiv-2207.03921/ManufacturedExamples.lean`);
     - `Papers.arxiv_2207_03921.tendsto_inftyDiff_manufacturedSol_eq_half` and
       `Papers.arxiv_2207_03921.inftyDiff_limit_ne_rhs_at_eighth`
       (`Papers/arxiv-2207.03921/InfinityBallLimit.lean`).
   - **Repaired statements (restoring the factor of `2` from Section 2.1, eq. (4))**:
     - `Papers.arxiv_2207_03921.tendsto_two_mul_fracDiff_manufacturedSol`,
       `Papers.arxiv_2207_03921.tendsto_two_mul_fracDiff_cubic`,
       `Papers.arxiv_2207_03921.nonlocalOpPV_fracMatrixKernel_manufacturedSol_eq`,
       `Papers.arxiv_2207_03921.weakBilinearForm_fracMatrixKernel_manufacturedSol_eq`, and
       `Papers.arxiv_2207_03921.isWeakNonlocalDirichletSol_fracMatrixKernel_manufacturedSol`;
     - `Papers.arxiv_2207_03921.two_mul_integral_peridynamic_manufacturedSol`,
       `Papers.arxiv_2207_03921.nonlocalOp_peridynamicKernel_manufacturedSol_eq`,
       `Papers.arxiv_2207_03921.weakBilinearForm_peridynamicKernel_manufacturedSol_eq`, and
       `Papers.arxiv_2207_03921.isWeakNonlocalDirichletSol_peridynamicKernel_manufacturedSol`;
     - `Papers.arxiv_2207_03921.tendsto_two_mul_inftyDiff_manufacturedSol` and
       `Papers.arxiv_2207_03921.tendsto_nonlocalOp_inftyDiff_manufacturedSol`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2207.03921v1`) | Lean Module | Key Declarations (`Papers.arxiv_2207_03921.*`) |
| :--- | :--- | :--- |
| §2.1 Problem Formulation, §2.2 Symmetrified Weak Form, §3 Weak Dirichlet & Splitting | `Papers/arxiv-2207.03921/NonlocalOperator.lean` | `interactionBall`, `truncatedKernel`, `HasWeakSingularity`, `nonlocalOpPV_eq_nonlocalOp`, `weakBilinearForm_eq_strong_pairing`, `weakBilinearForm_eq_strong_pairing_pv`, `weakBilinearForm_truncatedKernel_interactionBall`, `approxBilinearForm_eq_symmetrified_strong`, `approxBilinearForm_symm`, `approxBilinearForm_const_left`, `nonlocalEnergySpace`, `nonlocalConstrainedSpace`, `IsWeakNonlocalDirichletSol`, `weakBilinearForm_eq_dirichlet_split` |
| §2.2 Interaction Ball Approximations (Defs. 2.1--2.3) | `Papers/arxiv-2207.03921/BallApproximations.lean` | `euclideanBall`, `euclideanBall_eq_interactionBall`, `noCapsBall`, `approxCapsBall`, `inftyBall`, `inftyBall_eq_interactionBall`, `noCapsBall_subset_approxCapsBall`, `approxCapsBall_geometricCapCenters_subset_euclideanBall`, `ncard_triangleBoundary_inter_sphere_le_six`, `exists_noCapsBall_not_symm`, `exists_approxCapsBall_not_symm` |
| §2.2 Subdivisions & §2.3 Stiffness Population | `Papers/arxiv-2207.03921/MeshAssembly.lean` | `PolyhedralSubdivision`, `PolyhedralSubdivision.IsFullyInteracting`, `weakBilinearForm_eq_sum_localStiffness`, `approxBilinearForm_eq_sum_localStiffness`, `localStiffness_eq_four_terms`, `localStiffness_add_swap_eq_symmetrified`, `card_union_of_triangles_vertex_touching`, `unitSquareTwoTriangles_isDomainSplit`, `unitSquareTwoTriangles_isFullyInteracting` |
| §2.4 Quadrature, Reference Pullbacks & Remark 2 | `Papers/arxiv-2207.03921/Quadrature.lean` | `refSimplex`, `volume_refSimplex_two`, `localStiffness_affine_pullback_eq`, `localStiffness_affine_pullback_of_isFullyInteracting`, `discreteStiffnessEntry_symm`, `discreteStiffnessEntry_const_left`, `discreteStiffnessMatrix`, `discreteStiffnessMatrix_isSymm`, `discreteStiffnessMatrix_mulVec_const_eq_zero`, `sevenPointTriangleRule_exact_cubic` |
| §2.5 Traversal of the Interaction Neighborhood (Algorithm 2) | `Papers/arxiv-2207.03921/Traversal.lean` | `adjacencyGraph`, `interactionGraph`, `adjacencyGraph_le_interactionGraph`, `adjacencyGraph_le_euclideanInteractionGraph`, `truncatedBfs`, `truncatedBfs_first_layer`, `truncatedBfs_first_layer_intersecting`, `truncatedBfs_sound`, `truncatedBfs_complete`, `uShapedSubdivision`, `uShapedSubdivision_assumption4_star_vs_bfs`, `uShapedElem_assumption4_star_vs_bfs`, `connected_induced_adjacencyGraph_of_convex_cover`, `unitSquareTwoTriangles_connected_induced_adjacencyGraph` |
| §3.1 Truncated Fractional Diffusion & §3.2 Bond-Based Peridynamics | `Papers/arxiv-2207.03921/ManufacturedExamples.lean` | `fracScalingConst`, `fracKernel`, `integral_fracKernel_annulus_manufacturedSol`, `tendsto_two_mul_fracDiff_manufacturedSol`, `tendsto_two_mul_fracDiff_cubic`, `peridynamicTensor`, `two_mul_integral_peridynamic_manufacturedSol` |
| §3.3 Diffusion with Infinity-Ball Truncation ($\delta \to 0^+$) | `Papers/arxiv-2207.03921/InfinityBallLimit.lean` | `inftyScalingConst`, `inftyBox`, `integral_inftyDiff_manufacturedSol`, `tendsto_two_mul_inftyDiff_manufacturedSol`, `two_mul_inftyDiff_manufacturedSol_ne_rhs_at_quarter` |
| §2.1--§2.2 to §3 Strong-Operator, Weak-Form & Weak-Singularity Bridges | `Papers/arxiv-2207.03921/NonlocalBenchmarks.lean` | `benchmarkBaseRect`, `hasWeakSingularity_fracMatrixKernel`, `nonlocalOpPV_fracMatrixKernel_manufacturedSol_eq`, `weakBilinearForm_fracMatrixKernel_manufacturedSol_eq`, `isWeakNonlocalDirichletSol_fracMatrixKernel_manufacturedSol`, `hasWeakSingularity_peridynamicKernel`, `nonlocalOp_peridynamicKernel_manufacturedSol_eq`, `weakBilinearForm_peridynamicKernel_manufacturedSol_eq`, `isWeakNonlocalDirichletSol_peridynamicKernel_manufacturedSol`, `inftyBox_eq_inftyBall`, `hasWeakSingularity_inftyMatrixKernel`, `tendsto_nonlocalOp_inftyDiff_manufacturedSol` |
| Umbrella Re-export | `Papers/arxiv-2207.03921.lean` | Re-exports all eight modules above |
