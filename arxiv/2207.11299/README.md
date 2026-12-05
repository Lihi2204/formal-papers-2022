# Rank-Constrained Hyperbolic Programming (`arXiv:2207.11299v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of Zhen Dai and Lek-Heng Lim,
*"Rank-Constrained Hyperbolic Programming"* (`arXiv:2207.11299v1`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Rank-Constrained Hyperbolic Programming*
- **Author(s)**: Zhen Dai, Lek-Heng Lim
- **Copyright**: Copyright © 2022 Zhen Dai, Lek-Heng Lim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11299 (`arXiv:2207.11299v1`, submitted 2022-07-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All public declarations live under `namespace Papers.arxiv_2207_11299` and are re-exported by
`Papers/arxiv_2207_11299.lean`:

| Module | Scope in `main.tex` |
| --- | --- |
| `MaxCutBasis.lean` | Weighted Max-Cut carrier, sign-vector bijection, and canonical PSD basis of $\mathbb{S}^n$ |
| `MaxCutComplexity.lean` | Upstream `CslibFrontier` $\mathrm{NP}$-completeness recall for Max-Cut and real weight-matrix bridge |
| `RankSDP.lean` | Sections 2 & 2.1: SDP definitions, PSD rank-1 factorization, Section 2.1 examples (Max-Cut, clique number via `CslibFrontier` Motzkin–Straus, stability number), rank-increment block embedding, and $\tilde{r}$/$\phi(m)$ discrete IVT |
| `RankSDPComplexity.lean` | Section 2.2: Theorem 2.1 ($\mathrm{NP}$-hardness of rank-constrained SDP) and Corollary 2.2 ($\mathrm{NP}$-Turing-hardness of equality-only feasibility via disjunctive truth-table reduction) |
| `SparseLPComplexity.lean` | Section 3 preamble: standard LP attainment (via `CslibFrontier` LP duality), sparsity-constrained LP subproblem decomposition |
| `SparseLPOracle.lean` | Section 3: Theorem 3.1 (polynomial-time Turing reducibility of sparsity-constrained LP to an LP oracle) |
| `Sparsity.lean` | Section 3: Lemma 3.2 (LP sparsification to cardinality $\le m$) |
| `QCQPSparsity.lean` | Section 3.1: self-contained convex QCQP attainment, Theorem 3.3, and the Section 3.1 tightness example |
| `SOCPSparsity.lean` | Section 3.2: Theorem 3.4, attainment counterexample, and the Section 3.2 tightness example |
| `HyperbolicProg.lean` | Section 4 preamble & 4.1.1: hyperbolic polynomials, characteristic roots/eigenvalues, open/closed hyperbolicity cones, hyperbolic rank, LP/SDP specializations, inhomogeneous SOCP polynomial counterexample, and homogeneous Lorentz product `lorentzProdPoly` |
| `HyperbolicSOCP.lean` | Section 4.1: SOCP hyperbolic rank bridge to `lorentzProdPoly`, Theorem 4.1, and the Section 4.1.2 example (QCLP / Max-Cut $\leftrightarrow$ rank-$k$ SOCP) |
| `HyperbolicSOCPComplexity.lean` | Section 4.1.2: Theorem 4.2 ($\mathrm{NP}$-hardness of rank-constrained SOCP for $\mathrm{rank}(x) \le k + s$) |
| `HyperbolicQCQP.lean` | Section 4.2: epigraph SOCP translation, Theorem 4.3 (QCQP rank reduction), and Theorem 4.4 ($\mathrm{NP}$-hardness of rank-constrained QCQP for $\mathrm{rank}(x) \le k + s$, $s \ge 1$) |

## Source Correspondence

| Paper Item | Source Location (`main.tex`) | Lean Declaration(s) |
| --- | --- | --- |
| Section 2.1 Example (Weighted Max-Cut, Eq. (2)) | L125–L154 | `isLeast_maxCut_rank1_sdp` |
| Section 2.1 Example (Clique number) | L159–L207 | `cliqueHomogQP_equiv_simplexQP`, `isLeast_clique_rank1_sdp` |
| Section 2.1 Example (Stability number) | L209–L245 | `isLeast_stability_rank1_sdp` |
| Theorem 2.1 | L261–L515 | `rankSDP_npHard` |
| Corollary 2.2 | L565–L601 | `rankSDPFeas_npTuringHard` |
| Theorem 3.1 | L621–L707 | `sparseLP_optimal_iff_exists_subproblem`, `polyTimeTuringReducible_ratSparseLP_ratLP` |
| Lemma 3.2 | L719–L768 | `exists_isEqLPOptimal_vecCard_le_of_optimal`, `exists_isEqLPOptimal_vecCard_le` |
| Theorem 3.3 | L770–L856 | `exists_isQCQPOptimal_vecCard_le_of_optimal`, `exists_isQCQPOptimal_vecCard_le_of_bddBelow` |
| Section 3.1 Example (QCQP sparsity tightness) | L858–L923 | `qcqpSparsityTightness` |
| Theorem 3.4 | L926–L1002 | `exists_isSOCPOptimal_vecCard_le_of_optimal` |
| Section 3.2 Example (SOCP sparsity tightness) | L1004–L1035 | `socpSparsityTightness` |
| Section 4 Definitions & LP/SDP Rank | L1037–L1093 | `IsHyperbolicInDir`, `hpCharPoly`, `hyperbolicConeOpen`, `hyperbolicConeClosed`, `hpRank`, `hpRank_coordProdPoly`, `hpRank_symmDetPoly` |
| Section 4.1.1 SOCP HP & Rank | L1097–L1163 | `lorentzProdPoly`, `isHyperbolicInDir_lorentzProdPoly`, `hpRank_lorentzProdPoly`, `hpRank_socpLorentzPoint` |
| Theorem 4.1 | L1176–L1287 | `exists_isSOCPOptimal_socpRank_le_of_optimal` |
| Section 4.1.2 Example (QCLP & Max-Cut SOCP) | L1294–L1391 | `canonicalPSDBasis_socp_rank_le_iff`, `qclp_equiv_rankSOCP` |
| Theorem 4.2 | L1405–L1459 | `rankSOCP_npHard` |
| Theorem 4.3 | L1524–L1554 | `exists_isQCQPOptimal_qcqpRank_le_of_optimal`, `exists_isQCQPOptimal_qcqpRank_le_of_bddBelow` |
| Theorem 4.4 (Rank-constrained QCQP) | L1563–L1617 | `rankQCQP_npHard` |

## Upstream Library Reuse

- **`CslibFrontier`**:
  - `CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple` (`SimpleMaxCut_npComplete`) and `MaxCut` (`MaxCut_npComplete`)
  - `CslibFrontier.Computability.Complexity.Reduction` & `Reduction.Turing` (`NPHard`, `NPTuringHard`, `PolyTimeTuringReducible`, `PolyTimeDTTReducible`, `computableInPolyTimeWithOracle_map_mem`)
  - `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MotzkinStraus` (`SimpleGraph.isGreatest_quadraticForm_adjMatrix`, `SimpleGraph.quadraticForm_adjMatrix_le_stdSimplex`)
  - `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming` (`Matrix.exists_isGreatest_of_bddAbove`)
  - `CslibFrontier.Computability.Machines.Turing.MultiTape.*` (`enc_structure`, `ComputableInPolyTime`)

## Formalization Notes

1. **Feasibility vs. existence of an optimal solution in Theorems 3.3, 3.4, 4.1, and 4.3**
   (`main.tex:770-856`, `main.tex:926-1002`, `main.tex:1176-1287`, `main.tex:1524-1554`, `arXiv:2207.11299v1`):
   The source statements assume only that the optimization problem is feasible, and each proof begins
   by taking an optimal solution ("Let $y$ be a solution..."). Feasibility alone does not imply
   existence of an optimal solution:
   - `qcqp_feasible_not_exists_optimal_counterexample` (`QCQPSparsity.lean`) gives a feasible convex
     QCQP with objective unbounded below (hence no optimal solution).
   - `socp_feasible_bddBelow_not_exists_optimal_counterexample` (`SOCPSparsity.lean`) gives a
     feasible, bounded-below SOCP on $\mathbb{R}^2$ (rotated hyperbola $\|(x_1 - x_2, 2)\|_2 \le x_1 + x_2$
     minimizing $x_2$) that satisfies the trivial joint-kernel condition of Theorem 4.1 yet has
     infimum $0$ unattained.
   - For convex QCQP, feasibility together with boundedness below *does* guarantee attainment
     (`exists_isQCQPOptimal_of_bddBelow` in `QCQPSparsity.lean`), yielding both the
     optimal-solution and bounded-below versions of Theorems 3.3 and 4.3. Theorems 3.4 and 4.1 are
     proved under the sharp hypothesis that an optimal solution exists.

2. **Inhomogeneous SOCP polynomial in Section 4.1.1**
   (`main.tex:1106-1113`, `arXiv:2207.11299v1`):
   Substituting the affine expression $q_{i,j}(x) = a_{i,j}^\top x + b_{i,j}$ directly into
   $p_i(x, y) = y_i^2 - \sum_j q_{i,j}(x)^2$ when $b_{i,j} \ne 0$ yields a non-homogeneous
   polynomial that can vanish at the proposed direction $e$ (witnessed by
   `inhomogeneous_socp_poly_counterexample` in `HyperbolicProg.lean`). Introducing explicit
   homogeneous Lorentz-cone block variables $(u_i, y_i)$ (`lorentzProdPoly` in
   `HyperbolicProg.lean`) with linear equalities $u_i = A_i x + b_i$ and $y_i = c_i^\top x + d_i$
   yields a genuine degree-$2k$ hyperbolic polynomial and recovers the exact SOCP cone and rank
   formula `2k - s(x) - e(x)` (`hpRank_socpLorentzPoint` in `HyperbolicSOCP.lean`).

3. **Complexity hypotheses and feasibility oracle in Section 2.2**
   (`main.tex:261-278`, `main.tex:565-601`, `arXiv:2207.11299v1`):
   - In Theorem 2.1 (`rankSDP_npHard`), the formal polynomial-time reduction requires the rank-bound
     function $r : \mathbb{Z}^+ \to \mathbb{Z}^+$ to be polynomial-time computable in unary
     (`ComputableInPolyTime r encUnary encUnary`), which is standard for concrete bounds such as
     $r(m) = \lfloor m^a \rfloor$ ($a < 1/2$).
   - In Corollary 2.2, the source proof (`main.tex:600`) adds an objective inequality
     $\mathrm{tr}(AX) \le c$ for bisection search; for pure equality-only SDP feasibility
     (Eq. (22)) without adding a slack variable (which would increment rank when
     $r(m) = 1$), querying exact integer equality $\mathrm{tr}(W' X') = -t$ for $t \in [K, n^2]$
     gives a polynomial-time disjunctive truth-table reduction and hence $\mathrm{NP}$-Turing-hardness
     (`rankSDPFeas_npTuringHard`) for all $r(m) \ge 1$.
