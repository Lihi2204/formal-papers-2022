# Evaluating Accuracy and Efficiency of HPC Solvers for Sparse Linear Systems with Applications to PDEs (`arXiv:2201.05413v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
the mathematical operators, sparse direct and preconditioned iterative solver algorithms, error and
conditioning bounds, and multiple right-hand side (RHS) crossover models from `arXiv:2201.05413v1`.

## Formalization Notes

The notes below record statement discrepancies encountered when formalizing Antonella Galizia, Simone
Cammarasana, Andrea Clematis, and Giuseppe Patanè, *Evaluating Accuracy and Efficiency of HPC
Solvers for Sparse Linear Systems with Applications to PDEs* (`arXiv:2201.05413v1`,
`HPC-PDE-PAPER.tex`).

### 1. Section 2.2 (lines 109–121) — Sign Convention and $\mathbf{B}$-Weighted Inner Product for Discrete Laplace–Beltrami Operators

#### Compiled Source Statement (`arXiv:2201.05413v1`)

In Section 2.2 (`HPC-PDE-PAPER.tex`, lines 109–121), for tetrahedral
meshes with positive vertex-volume diagonal matrix $\mathbf{B}$ and cotangent edge weights
$w(i, j) := \frac{1}{6}\sum_{k=1}^{n} l_k \cot \alpha_k$ (citing G. Patanè, *Star-Laplacian
spectral kernels and distances for geometry processing and shape analysis*, Computer Graphics Forum
35(2), 599–624, 2016) and for regular grids with $w(i, j) := 1$, the paper defines
$\mathbf{A} := \mathbf{B}^{-1}\mathbf{L}$ and writes the unified $n \times n$ Laplacian matrix

$$
A(i, j) := \begin{cases}
w(i, j) & (i, j) \text{ edge}, \\
-\sum_k w(i, k) & i = j,
\end{cases}
$$

stating on line 121 that this matrix *"is sparse and positive semi-definite, but not necessarily
symmetric"*.

#### Note

Two standard sign and inner-product conventions are conflated in lines 109–121:

1. **Diagonal sign convention**: With nonnegative off-diagonal edge weights $w(i, j) \ge 0$ (such as
   $w(i, j) = 1$ on regular grids, line 109) and negative diagonal $A(i, i) = -\sum_{k \neq i}
   w(i, k)$, the quadratic form of the symmetric matrix $A$ satisfies
   $u^\top A u = -\frac{1}{2} \sum_{i} \sum_{j \neq i} w(i, j) (u_i - u_j)^2 \le 0$. Thus $A$ is
   *negative* semi-definite, whereas its positive-diagonal negation $-A$ (representing $-\Delta_h$)
   is positive semi-definite.
2. **$\mathbf{B}$-weighted vs. unweighted Euclidean inner product on irregular tetrahedral meshes**:
   Even after passing to the positive-diagonal stiffness matrix $-\mathbf{L}$, when the diagonal
   lumped-mass matrix $\mathbf{B} = \mathrm{diag}(b_i)$ has unequal positive vertex volumes
   $b_i \neq b_j$ across an active edge, the non-symmetric Star-Laplacian
   $\mathbf{B}^{-1}(-\mathbf{L})$ need not satisfy $u^\top \mathbf{B}^{-1}(-\mathbf{L}) u \ge 0$ in
   the unweighted Euclidean inner product. As in Patanè (2016), $\mathbf{B}^{-1}(-\mathbf{L})$ is
   instead self-adjoint and positive semi-definite with respect to the $\mathbf{B}$-weighted inner
   product $\langle u, v \rangle_{\mathbf{B}} = \sum_i b_i u_i v_i$ and is similar via
   $\mathbf{B}^{1/2}$ to the symmetric positive semi-definite matrix
   $\mathbf{B}^{-1/2}(-\mathbf{L})\mathbf{B}^{-1/2}$, so all of its real eigenvalues are
   nonnegative.

#### Compiling Counterexamples and Amended Statements (`Papers/arxiv_2201_05413/DiscreteLaplacian.lean`)

- **Sign counterexample on unit-weight regular edge**: On `Fin 2` with `unitEdgeWeights` ($w(0, 1) =
  w(1, 0) = 1$, matching line 109),
  `Papers.arxiv_2201_05413.not_posSemidef_meshLaplacian_unitEdge` disproves
  `(meshLaplacian unitEdgeWeights).PosSemidef`, while
  `Papers.arxiv_2201_05413.posSemidef_neg_meshLaplacian` and
  `Papers.arxiv_2201_05413.posSemidef_neg_meshLaplacian_unitEdge` prove positive
  semi-definiteness of `-meshLaplacian w` for all symmetric nonnegative edge weights.
- **Unweighted Euclidean counterexample for non-symmetric $\mathbf{B}^{-1}(-\mathbf{L})$**: On
  `Fin 2` with strictly positive incident vertex volumes `unequalVertexVolumes = ![1, 4]` and
  `unitEdgeWeights`,
  `Papers.arxiv_2201_05413.exists_dotProduct_lumpedInvStiffness_neg_meshLaplacian_lt_zero`
  proves that $u = ![1, 2]$ yields
  $u^\top \mathbf{B}^{-1}(-\mathbf{L}) u = -\frac{1}{2} < 0$ (so unweighted Euclidean
  `Matrix.PosSemidef` does not hold), whereas $\langle u, \mathbf{B}^{-1}(-\mathbf{L}) u
  \rangle_{\mathbf{B}} = 1 > 0$.
- **Sharp repaired $\mathbf{B}$-weighted and spectral statements**:
  `Papers.arxiv_2201_05413.lumpedMassInner_lumpedInvStiffness_neg_meshLaplacian_symm`,
  `Papers.arxiv_2201_05413.lumpedMassInner_self_lumpedInvStiffness_neg_meshLaplacian_nonneg`,
  `Papers.arxiv_2201_05413.diagonal_sqrt_mul_lumpedInvStiffness_mul_diagonal_invSqrt`,
  `Papers.arxiv_2201_05413.posSemidef_invSqrt_conj_neg_meshLaplacian`, and
  `Papers.arxiv_2201_05413.eigenvalue_nonneg_of_lumpedInvStiffness_neg_meshLaplacian`.

### 2. Section 5 (`HPC-PDE-PAPER.tex`, lines 503–506) — Dimensional Normalization in the Preconditioned Multi-RHS Operation-Count Shift

#### Compiled Source Statement (`arXiv:2201.05413v1`)

In Section 5 (`HPC-PDE-PAPER.tex`, lines 503–506), modeling $t$ right-hand side systems of dimension
$n$ with $m$ nonzeros, the paper sets the direct-solver operation count to
$\mathcal{C}_{ds} := \mathcal{O}(m + tn)$, the iterative-solver operation count to
$\mathcal{C}_{is} := \mathcal{O}(k_{\max} t n)$, and the unpreconditioned break-even threshold to
$t_0 := m / (n (k_{\max} - 1))$. On line 505, it states that preconditioning of cost $\varphi(n)$
*"will affect the value $t_0$ of a factor $\varphi(n)/(k_{\max}-1)$, where $\varphi(n)$ is the cost
of the preconditioning step (e.g., $\varphi(n)=\mathcal{O}(n)$, for most of the preconditioners)"*.

#### Note

Equating the direct cost $\mathcal{C}_{\mathrm{ds}}(t) = m + t n$ with the preconditioned
iterative cost $\mathcal{C}_{\mathrm{is,pc}}(t) = \varphi(n) + k_{\max} t n$ (where the setup
cost $\varphi(n)$ is amortized across the $t$ right-hand sides, matching Section 4.3, lines
407–417) gives

$$
t_{0,\mathrm{pc}} = \frac{m - \varphi(n)}{n (k_{\max} - 1)}
= t_0 - \frac{\varphi(n)}{n (k_{\max} - 1)}.
$$

The displayed term $\varphi(n) / (k_{\max} - 1)$ on line 505 omits the factor $n$ in the
denominator: it carries units of operations rather than right-hand side count for general
$\varphi(n)$ when $n \neq 1$, and reduces to $-c / (k_{\max} - 1)$ only when $\varphi(n) = c \cdot n$
is normalized per component $n$.

#### Compiling Counterexamples and Amended Statements (`Papers/arxiv_2201_05413/MetricsMultipleRhs.lean`)

- **Discrepancy witnesses for the unnormalized shift**:
  `Papers.arxiv_2201_05413.precondOpCostBreakEven_ne_literal_shift` proves that
  `precondOpCostBreakEven m phi n kMax ≠ opCostBreakEven m n kMax - phi / (kMax - 1)` whenever
  $\varphi \neq 0$, $n \notin \{0, 1\}$, and $k_{\max} \neq 1$;
  `Papers.arxiv_2201_05413.precondOpCostBreakEven_literal_shift_counterexample` gives the concrete
  counterexample $(m, n, \varphi, k_{\max}) = (64, 10, 4, 3)$ (a valid $10 \times 10$ matrix with
  $m = 64 \le 10^2$ nonzeros), where the unnormalized shift yields $t_{\mathrm{lit}} = 6/5$ (with
  iterative cost $40 < 76$ still strictly cheaper than direct solving), whereas exact break-even
  occurs at $t_{0,\mathrm{pc}} = 3$ ($94 = 94$).
- **Normalized threshold and linear-cost specialization**:
  `Papers.arxiv_2201_05413.precondOpCostBreakEven`,
  `Papers.arxiv_2201_05413.precondOpCostBreakEven_eq_sub`,
  `Papers.arxiv_2201_05413.precondOpCostBreakEven_linear_phi` (showing the shift $-c / (k_{\max} - 1)$
  when $\varphi = c \cdot n$), `Papers.arxiv_2201_05413.directOpCost_lt_precondIterOpCost_iff`,
  `Papers.arxiv_2201_05413.directOpCost_eq_precondIterOpCost_iff`, and
  `Papers.arxiv_2201_05413.precondOpCostBreakEven_eq_multiRhsBreakEvenTime`.

## Source & Attribution

- **Title**: *Evaluating Accuracy and Efficiency of HPC Solvers for Sparse Linear Systems with
  Applications to PDEs*
- **Authors**: Antonella Galizia, Simone Cammarasana, Andrea Clematis, and Giuseppe Patanè
  (CNR-IMATI, Genova, Italy)
- **Copyright**: Copyright © 2022 Antonella Galizia, Simone Cammarasana, Andrea Clematis, and
  Giuseppe Patanè (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2201.05413v1 (`arXiv:2201.05413v1`, submitted 14 January 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties
  of any kind (see Section 5 of `CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules in
  `Papers/arxiv_2201_05413/`, together with this `README.md` and `## Formalization Notes`, are an
  AI-generated formalization adapted from `arXiv:2201.05413v1` by translating and formalizing its
  mathematical definitions, analytical models, and proofs in Lean 4. No endorsement by, or
  affiliation with, the original authors or licensors is implied.

## Mathematical Scope & Verification Summary

- **Axioms & Assumptions**: Proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero open-conjecture hypotheses.
- **Formalized vs. Hardware-Empirical Content**: `arXiv:2201.05413v1` combines mathematical models
  of PDE discretizations, sparse LU and preconditioned Krylov solvers, relative error and residual
  stopping criteria, and multiple-RHS crossover thresholds with empirical supercomputing benchmarks
  on the CINECA Marconi Broadwell cluster using `SuperLU_DIST 5.2.0`, `MUMPS`, and `PETSc`
  (wall-clock execution times, GFLOPS measurements, MPI message histograms, and per-process RAM
  usage in Tables 2–8 and Figures 1–10). Every mathematical definition, operator, algorithmic
  identity, conditioning inequality, and break-even crossover formula in Sections 2–5—including the
  exact row and nonzero counts of `Cube 1`–`Cube 3` in Table 1 (`HPC-PDE-PAPER.tex:143-145`), the
  global 2D triangular $P_1$–$P_4$ Lagrange matrix dimensions `(86425, 344697, 774817, 1376785)`
  and `P1` nonzero count `602969` in Table 7 (`HPC-PDE-PAPER.tex:374-377`, on a planar mesh with
  $V = 86425$ vertices, $E = 258272$ edges, and $F = 171848$ triangles), and the local 2D
  triangular `(3, 6, 10, 15)` and 3D tetrahedral `(4, 10, 20, 35)` simplicial Lagrange DOF
  counts—is formalized; cluster-specific runtime, MPI communication, and RAM telemetry are
  empirical benchmark measurements outside formal mathematical scope.

## Section-to-Module Mapping

| Paper Section (`arXiv:2201.05413v1`) | Mathematical Content | Lean 4 Module |
|:--- |:--- |:--- |
| Section 2.1, Section 3.1 (Table 2), Section 3.2 | LU factorization, forward/backward substitution, 5-step column-permuted SuperLU solve, symbolic fill-in pattern and star-graph reordering ($\Theta(m^2)$ vs. zero fill-in), Block-Jacobi right preconditioning, sparsity preservation, BiCGSTAB polynomial residual action, and $\kappa_2(A M^{-1}) < \kappa_2(A)$ | `Papers/arxiv_2201_05413/DirectPreconditioning.lean` |
| Section 2.2 (Table 1), Section 4.2 (Table 7) | Weighted discrete Laplace–Beltrami matrices, cotangent tetrahedral edge weights, lumped-mass tetrahedral Star-Laplacian $\mathbf{B}^{-1}\mathbf{L}$ ($\mathbf{B}$-weighted self-adjointness and spectral similarity), 3D regular cube Dirichlet stencils (`Cube 1`–`Cube 3` exact dimensions and `nnz`), non-zero density, global 2D triangular $P_1$–$P_4$ DOF counts matching Table 7, local 2D/3D simplicial Lagrange DOF counts, and simplicial Lagrange $P_1 \subset \dots \subset P_4$ FEM hierarchy | `Papers/arxiv_2201_05413/DiscreteLaplacian.lean` |
| Section 2.3 (Eqs. 1–2), Sections 3.1–3.2 (Tables 3–4), Section 4.2, Section 4.3 (Eq. 3, Table 8), Section 5 | Parallel speedup and FLOPS efficiency, iteration-inflation efficiency coupling, SuperLU sequential Amdahl bottleneck, Euclidean relative error vs. relative residual $\kappa_2(A)$ conditioning sandwich and right-preconditioning invariance, single-factorization block LU multiple-RHS solver, affine execution-time break-even $t_0$, and asymptotic operation-count crossover with normalized preconditioning shift | `Papers/arxiv_2201_05413/MetricsMultipleRhs.lean` |

## Statement Notes

See `## Formalization Notes` for detailed notes on (1) the sign convention and $\mathbf{B}$-weighted
inner-product formulation of the discrete Laplace–Beltrami and lumped-mass tetrahedral operators in
Section 2.2 (`HPC-PDE-PAPER.tex:109-121`), with compiling counterexamples and amended theorems in
`DiscreteLaplacian.lean`, and (2) the dimensional normalization of the preconditioned multi-RHS
operation-count break-even shift in Section 5 (`HPC-PDE-PAPER.tex:503-506`), with compiling
counterexamples and normalized theorems in `MetricsMultipleRhs.lean`. Also note that in Table 7
(`HPC-PDE-PAPER.tex:373-378`), the column labeled `Elem.` reports the global matrix dimension / DOF
count on a 2D triangular mesh (`table7_2d_lagrange_dof_exact`) rather than local simplex DOF counts
(`triangularLagrange_dof_p1_to_p4` in 2D and `tetrahedralLagrange_dof_p1_to_p4` in 3D).
