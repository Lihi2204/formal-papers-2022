# Fast Sinkhorn II: Collinear Triangular Matrix and Linear Time Accurate Computation of Optimal Transport

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of
the collinear triangular matrix theory and the 1D and 2D Fast Sinkhorn II (FS-2) optimal transport
algorithms from:

- **Title**: *Fast Sinkhorn II: Collinear Triangular Matrix and Linear Time Accurate Computation of
  Optimal Transport*
- **Author(s)**: Qichen Liao, Zihao Wang, Jing Chen, Bo Bai, Shi Jin, Hao Wu
- **arXiv / DOI**: `arXiv:2206.09049` (https://arxiv.org/abs/2206.09049), DOI:
  https://doi.org/10.1007/s10915-023-02403-2, *Journal of Scientific Computing* (2023)

## Formalization Notes

All items below refer to the compiled LaTeX source `Fast_Sinkhorn_II.tex` (`arXiv:2206.09049`, submitted 2022-06-17; published in *Journal of Scientific Computing*, 2023-11-21).

### 1. Theorem 3.4, Corollary 3.5, and Theorem 5.2: Hadamard Invertibility Requires Nonvanishing Diagonal / Superdiagonal Entries

- **Source location**: Section 3.2, Theorem 3.4 (lines 312–353) and Corollary 3.5 (lines 356–358); Section 5.1, Definition 5.1 (lines 520–527) and Theorem 5.2 (lines 558–562).
- **Note**: Theorem 3.4 states that $(\mathcal{C}_L^N, \odot)$ and $(\mathcal{C}_U^N, \odot)$ are Abelian groups, Corollary 3.5 states that $(\mathcal{C}^N, \odot)$ is an Abelian group with identity $\mathbf{1}_N \mathbf{1}_N^\top$, and Theorem 5.2 states that $(\mathcal{C}^{N,M}, \odot)$ is an Abelian group:
  1. Definition 3.1 (Eqs. `(3.1)` and `(3.2)`) and the vector parametrization on line 199 require nonzero ratio vectors $r \in (\mathbb{R}\setminus\{0\})^{N-1}$ and $r' \in (\mathbb{R}\setminus\{0\})^{N-2}$, while leaving the diagonal vector $\gamma \in \mathbb{R}^N$ of $\mathcal{C}_L^N$ and superdiagonal vector $\gamma' \in \mathbb{R}^{N-1}$ of $\mathcal{C}_U^N$ unconstrained. Whenever $\gamma_j = 0$ (or $\gamma'_i = 0$), column $j$ of $M_L$ (or column $i + 1$ of $M_U$) vanishes, so $M_L$ (or $M_U$) has no Hadamard inverse; in the proof of Theorem 3.4 (line 347), $1 / a_{jj}$ requires $a_{jj} \ne 0$.
  2. Even if one requires nonzero denominators in every quotient $m_{i+1,j}/m_{i,j} = r_i$ ($1 \le j \le i \le N-1$) in Eq. `(3.1)` (`lColtStrictRatioSet`) and every quotient $m_{i-1,j}/m_{i,j} = r'_{i-1}$ ($2 \le i < j \le N$) in Eq. `(3.2)` (`uColtStrictRatioSet`), the corner diagonal entry $m_{N,N} = \gamma_N$ in $\mathcal{C}_L^N$ and the first superdiagonal entry $m_{1,2} = \gamma'_1$ in $\mathcal{C}_U^N$ never appear in any ratio condition and may still equal $0$, precluding a Hadamard inverse.
  3. Analogously, in Definition 5.1 (`blockColtSet`), Hadamard invertibility in $(\mathcal{C}^{N,M}, \odot)$ requires the diagonal blocks $A_{k,k}$ to belong to the unit subset $\mathcal{C}^N_\times$ (equivalently, all entries of $A$ nonzero). By contrast, the diagonal-scaling permutation claims in Theorem 3.6, Corollary 3.7, and Theorem 5.2 hold unconditionally on $\mathcal{C}_L^N$, $\mathcal{C}_U^N$, $\mathcal{C}^N$, and $\mathcal{C}^{N,M}$.
- **Lean counterexamples**: `lColtCounterexample_mem_and_not_exists_hadamard_inv` ($N = 2$), `uColtCounterexample_mem_and_not_exists_hadamard_inv` ($N = 3$), and `coltCounterexample_mem_and_not_exists_hadamard_inv` ($N = 2$) in `Papers/arxiv-2206.09049/CollinearTriangularAlgebra.lean`, together with `blockColtCounterexample_mem_and_not_exists_hadamard_inv` ($N = M = 2$) in `Papers/arxiv-2206.09049/BlockCollinear.lean`, exhibit explicit matrices in `lColtStrictRatioSet 2`, `uColtStrictRatioSet 3`, `coltSet 2`, and `blockColtSet 2 2` that admit no Hadamard inverse.
- **Amended statements**: $(\mathcal{C}_L^N, \odot)$, $(\mathcal{C}_U^N, \odot)$, $(\mathcal{C}^N, \odot)$, and $(\mathcal{C}^{N,M}, \odot)$ are proved to be commutative monoids (`instCommMonoidLColtSet`, `instCommMonoidUColtSet`, `instCommMonoidColtSet`, `instCommMonoidBlockColtSet`). Their subsets of Hadamard units—characterized by nonzero diagonal entries (`lColtUnitSet`), nonzero superdiagonal entries (`uColtUnitSet`), or all entries nonzero (`coltUnitSet`, `blockColtUnitSet`), which hold automatically for all positive Gibbs kernels and IPOT iterates in Sections 4–5—form Abelian groups (`instCommGroupLColtUnitSet`, `instCommGroupUColtUnitSet`, `instCommGroupColtUnitSet`, `instCommGroupBlockColtUnitSet`).

### 2. Algorithm 5 (`1D FS-2`) and Algorithm 6 (`2D FS-2`): Transpose Superdiagonal in $Q^\top \phi$ and Post-Loop Factor of $\lambda$

- **Source location**: Section 4, Algorithm 5 (lines 436–455) and Section 5.2, Algorithm 6 (lines 606–632).
- **Note**:
  1. Across outer iterations, Algorithm 5 maintains the CoLT representation of $Q^{(t)} = K \odot \Gamma^{(t-1)}$. In line 5 (`r <- CMV(\phi, \beta^L, \beta^U, \gamma, \gamma')`), the inner update for $Q^{(t)\top} \phi$ reuses the superdiagonal vector $\gamma'$ of $Q^{(t)}$ (`Q^{(t)}_{i,i+1} = \gamma'_i`). For distinct distributions $u \ne v$, $Q^{(t)}$ is asymmetric starting at $t = 2$, and the superdiagonal of $Q^{(t)\top}$ is $(Q^{(t)\top})_{i,i+1} = Q^{(t)}_{i+1,i} = \gamma_i \alpha^L_i$ rather than $\gamma'_i$, causing the scaling iterates $(\phi, \psi)$ of literal Algorithm 5 to diverge from IPOT (Algorithm 1) at $t = 2$.
  2. Multiplying $\gamma'$, $\alpha^L$, and $\alpha^U$ by $\lambda$ in lines 10–15 at the end of the final outer iteration $t = \mathrm{itr\_max}$ updates the stored parameters to $Q^{(\mathrm{itr\_max}+1)} = K \odot \Gamma^{(\mathrm{itr\_max})}$ rather than the final transport plan $\Gamma^{(\mathrm{itr\_max})}$ needed for $\langle C, \Gamma \rangle$.
  3. Algorithm 6 shares the same diagonal-block transpose structure and additionally writes $\lambda$ for $\lambda_2$ on line 3 and $N - i$ / $N - i + 1$ for $M - i$ / $M - i + 1$ in the backward block sweeps on lines 9 and 15 (corresponding to Eq. `(5.2)`).
- **Lean counterexample**: `fs2Literal_ne_ipot_at_step_two` in `Papers/arxiv-2206.09049/FastSinkhorn1D.lean` certifies on strictly positive probability distributions $u = (1/4, 3/4)$ and $v = (1/2, 1/2)$ ($N = 2, h = 1, \delta = 1, L = 1$) that `(fs2LiteralRun 2 u v 1 1 1 2).ψ 0 ≠ (ipotRun u v (grid1DKernel 2 1 1) 1 2).ψ 0`, and that at $t = 1$ the stored CoLT $(0,1)$-entry differs from $\Gamma^{(1)}_{0,1}$ by the extra factor of $\lambda$.
- **Amended statements**: `FS2State1D` / `fs2Run1D` (`FastSinkhorn1D.lean`) and `FS2State2D` / `fs2Run2D` (`FastSinkhorn2D.lean`) maintain separate superdiagonal and ratio vectors for $\Gamma$ and $\Gamma^\top$, apply Hadamard multiplication by $K$ at the start of each outer step, and sweep over the block dimension $M$ in 2D. Theorems `fs2Run1D_eq_ipotRun` and `fs2Run2D_eq_ipotRun` establish exact equality in $\phi$, $\psi$, $\Gamma$, and $\Gamma^\top$ with `ipotRun` at every iteration $t \ge 0$ and $L \ge 0$.

### 3. Equation `(4.3)`: Upper-Triangular $O(N)$ Cost Summation Recurrence

- **Source location**: Section 4, Equation `(4.3)` (lines 485–486 of `Fast_Sinkhorn_II.tex`).
- **Note**: In the strictly upper-triangular part of $C \odot \Gamma$ (Eq. `(4.2)`), row $j$ ($1 \le j \le N - 1$ in $1$-based indexing) has sum $q_j = \sum_{m=j+1}^N (m - j) h \gamma'_{m-1} \prod_{s=j}^{m-2} r'_s$, whose superdiagonal term $(m = j + 1)$ is $h \gamma'_j$ (unmultiplied by $r'_j$). Lines 485–486 instead write $q'_{N-1} = h \gamma'_{N-1} + h$, $q_j = r'_j (q_{j+1} + q'_{j+1})$, and $q'_j = r'_j q'_{j+1} + h$, omitting the superdiagonal weights $\gamma'_1, \dots, \gamma'_{N-2}$ in the $+ h$ increments and multiplying the leading term by $r'_j$.
- **Lean counterexample**: `coltUpperLiteral_counterexample` in `Papers/arxiv-2206.09049/FastSinkhorn1D.lean` proves for $N = 3$, grid spacing $h = 1 > 0$, strictly positive unit probability distributions $u = v = (1/3, 1/3, 1/3)$, and the positive product transport plan $\Gamma = \frac{1}{9} \mathbf{1}_3 \mathbf{1}_3^\top \in \mathcal{C}^3_\times \cap \mathrm{transportPolytope}(u, v)$ that the literal recurrence gives $11/9 \ne 3/9$ on row $0$ and total sum $16/9 \ne 8/9 = \langle C, \Gamma \rangle$.
- **Formalized statement**: `coltUpperRowCost` and `coltUpperAuxCost` (`FastSinkhorn1D.lean`) define the $O(N)$ backward recurrence ($0$-indexed) $q_{N-1} = 0$, $q_{N-2} = q'_{N-2} = h\gamma'_{N-2}$, and $q_j = r'_j (q_{j+1} + q'_{j+1}) + h\gamma'_j$, $q'_j = r'_j q'_{j+1} + h\gamma'_j$ for $0 \le j \le N - 3$. Theorems `coltUpperRowCost_eq_sum`, `coltCostInner_eq_sum`, and `fs2Cost1D_eq_ipotRun` prove exact equality with the upper row sums and total Frobenius inner product $\langle C, \Gamma \rangle$ for all $N \in \mathbb{N}$ and $h \ge 0$.

## Source & Attribution

- **Title**: *Fast Sinkhorn II: Collinear Triangular Matrix and Linear Time Accurate Computation of
  Optimal Transport*
- **Author(s)**: Qichen Liao, Zihao Wang, Jing Chen, Bo Bai, Shi Jin, Hao Wu
- **Copyright**: Copyright © 2023 Qichen Liao, Zihao Wang, Jing Chen, Bo Bai, Shi Jin, Hao Wu
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09049 (`arXiv:2206.09049v1`); DOI:
  https://doi.org/10.1007/s10915-023-02403-2; *Journal of Scientific Computing* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from
  the source preprint. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope

This formalization covers all mathematical definitions, theorems, corollaries, recursive
matrix-vector and cost-summation identities, and algorithmic equivalence results in Sections 2–5 of
`arXiv:2206.09049`, together with the shift-rescaling density normalization in Section 6 (Eq.
`(6.1)`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; zero `sorry`
and zero custom axioms):

- **Section 2**: discrete Wasserstein-1 optimal transport (`wasserstein1`), attainment on compact
  transport polytopes (`exists_mem_transportPolytope_wasserstein1_eq`), KL Bregman proximal point
  subproblems (`klBregmanDiv`, `ipotSubproblemObj`), diagonal-scaling optimality and uniqueness
  (`isMinOn_ipotSubproblemObj_iff_exists_scaling`, `existsUnique_isMinOn_ipotSubproblemObj`), and
  IPOT outer/inner iteration invariants (`ipotRun_pos`, `ipotRun_Γ_mulVec_one`).
- **Section 3**: lower-collinear triangular ($\mathcal{C}_L^N$), upper-collinear triangular
  ($\mathcal{C}_U^N$), and collinear triangular ($\mathcal{C}^N$) matrices, vector representations
  (Theorem 3.2), column collinearity, $O(N)$ recursive matrix-vector multiplications (`lcmv`,
  `ucmv`, `cmv`), Hadamard commutative monoids and unit-group structures (Theorem 3.4, Corollary
  3.5), and left/right diagonal scaling permutations on both full sets and unit groups (Theorem 3.6,
  Corollary 3.7).
- **Section 4**: 1D uniform-grid $\ell^1$ cost and Gibbs kernel (`grid1DCost`, `grid1DKernel`), the
  repaired $O(N)$ 1D FS-2 algorithm (`fs2Run1D`) proved identically equal to IPOT across all outer
  and inner steps (`fs2Run1D_eq_ipotRun`), and $O(N)$ Wasserstein-1 transport-cost summation
  (`coltCostInner_eq_sum`, `fs2Cost1D_eq_ipotRun`), alongside standing-assumption Lean
  counterexamples for the literal Algorithm 5 transpose update (`fs2Literal_ne_ipot_at_step_two`)
  and the literal Eq. `(4.3)` upper recurrence (`coltUpperLiteral_counterexample`).
- **Section 5**: block collinear triangular matrices $\mathcal{C}^{N,M}$ (Definition 5.1),
  membership of all blocks in $\mathcal{C}^N$, $O(MN)$ recursive block matrix-vector multiplication
  (`bcmv_eq_mulVec`), Hadamard monoid and unit-group structures and unconditional diagonal scaling
  permutations (Theorem 5.2), 2D uniform-grid Gibbs kernel (`grid2DKernel_mem_blockColtUnitSet`),
  the repaired $O(MN)$ 2D FS-2 algorithm (`fs2Run2D_eq_ipotRun`), and $O(MN)$ 2D Wasserstein-1 cost
  evaluation (`blockColtCostInner_eq`, `fs2Cost2D_eq_ipotRun`).
- **Sections 6–7**: the shift-normalization formula Eq. `(6.1)` (`shiftNormalize`,
  `shiftedWasserstein1`) is formalized in `IPOT.lean`; the empirical runtime timings and plots in
  Subsections 6.1–6.3 and the prose summary in Section 7 are experimental/expository and are not
  part of the formal theorems.

Statement discrepancies identified in the source text are documented in `## Formalization Notes` with self-contained
Lean counterexamples and amended theorems.

## Module and Source Mapping

| Source Location | Mathematical Content | Lean Module & Key Declarations |
| --- | --- | --- |
| Section 2, Eq. `(2.1)` | Discrete $W_1$ optimal transport, $\ell^1$ cost, attainment | `IPOT.lean`: `IsProbVec`, `l1CostMatrix`, `wasserstein1`, `exists_mem_transportPolytope_wasserstein1_eq` |
| Section 2, Eqs. `(2.2)`–`(2.3)` | KL Bregman proximal subproblem, scaling characterization & uniqueness | `IPOT.lean`: `klBregmanDiv`, `gibbsKernel`, `ipotSubproblemObj`, `isMinOn_ipotSubproblemObj_iff_exists_scaling`, `existsUnique_isMinOn_ipotSubproblemObj` |
| Section 2, Eq. `(2.4)`, Alg. 1 | Sinkhorn inner step, IPOT outer loop, positivity & row marginals | `IPOT.lean`: `vecDiv`, `ipotInnerStep`, `ipotOuterStep`, `ipotRun`, `ipotRun_pos`, `ipotRun_Γ_mulVec_one` |
| Section 3.1, Defs. 3.1 & 3.3, Thm. 3.2, Algs. 2–4 | L-CoLT / U-CoLT / CoLT definitions, collinearity, $O(N)$ MV | `CollinearTriangular.lean`: `lColtSet`, `uColtSet`, `coltSet`, `lColtMatrix`, `uColtMatrix`, `coltMatrix`, `collinear_div_iff`, `lcmv_eq_mulVec`, `ucmv_eq_mulVec`, `cmv_eq_mulVec` |
| Section 3.2, Thms. 3.4 & 3.6, Cors. 3.5 & 3.7 | Hadamard monoids & unit groups, counterexamples, scaling permutations | `CollinearTriangularAlgebra.lean`: `instCommMonoidColtSet`, `lColtCounterexample`, `uColtCounterexample`, `coltCounterexample`, `instCommGroupColtUnitSet`, `coltLeftScalePerm`, `coltRightScalePerm` |
| Section 4, Eq. `(4.1)`, Alg. 5 | 1D Gibbs kernel, repaired FS-2 vs. IPOT, literal Alg. 5 counterexample | `FastSinkhorn1D.lean`: `grid1DCost`, `grid1DKernel_eq_coltMatrix`, `FS2State1D`, `fs2Run1D_eq_ipotRun`, `fs2Literal_ne_ipot_at_step_two` |
| Section 4, Eqs. `(4.2)`–`(4.3)` | $O(N)$ $W_1$ cost summation, literal upper recurrence counterexample | `FastSinkhorn1D.lean`: `coltLowerRowCost_eq_sum`, `coltUpperRowCost_eq_sum`, `coltUpperLiteral_counterexample`, `fs2Cost1D_eq_ipotRun`, `exists_fs2_1D_witness` |
| Section 5.1, Def. 5.1, Eqs. `(5.1)`–`(5.2)`, Thm. 5.2 | Block CoLT $\mathcal{C}^{N,M}$, $O(MN)$ MV, Hadamard group, scaling | `BlockCollinear.lean`: `blockColt`, `blockColtSet`, `blockColtUnitSet`, `blockColtSet_all_blocks_mem`, `bcmv_eq_mulVec`, `instCommGroupBlockColtUnitSet`, `blockColtCounterexample`, `blockColtLeftScalePerm`, `blockColtRightScalePerm` |
| Section 5.2, Alg. 6 | 2D uniform-grid Gibbs kernel, 2D FS-2 vs. IPOT, $O(MN)$ cost | `FastSinkhorn2D.lean`: `grid2DCost`, `grid2DKernel_eq_blockColt`, `fs2Run2D_eq_ipotRun`, `blockColtCostInner_eq`, `fs2Cost2D_eq_ipotRun`, `exists_fs2_2D_witness` |
| Section 6, Eq. `(6.1)` | Shift-rescaled strictly positive probability densities | `IPOT.lean`: `shiftNormalize`, `shiftedWasserstein1`, `isProbVec_shiftNormalize`, `shiftNormalize_pos` |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2206_09049'
```
