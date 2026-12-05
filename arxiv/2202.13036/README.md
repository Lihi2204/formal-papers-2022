# New Error Bounds for the Extended Vertical LCP (`arXiv:2202.13036`)

Lean 4 formalization of Shiliang Wu and Hehui Wang, *"New error bounds for the extended vertical
LCP"* (`arXiv:2202.13036`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Formalization notes comparing the compiled statements in Shiliang Wu and Hehui Wang, *"New error
bounds for the extended vertical LCP"* (`arXiv:2202.13036`, `main.tex`)
against their Lean 4 formalizations.

### 1. Proposition 2.1 (`main.tex`, Section 2, lines 235–239)

- **Compiled statement**: For $\mathbf{A} = (A_0, A_1, \dots, A_k)$ with $A_j \in \mathbb{R}^{n\times n}$
  ($j = 0, 1, \dots, k$), the cardinality of the row rearrangement set $\mathcal{R}(\mathbf{A})$ is
  $[(k+1)!]^n$.
- **Note**: The statement omits the hypothesis that, for each row index
  $i \in \{1, \dots, n\}$, the $i$-th rows $(A_0)_{i\cdot}, (A_1)_{i\cdot}, \dots, (A_k)_{i\cdot}$
  are pairwise distinct. When two or more blocks share an identical $i$-th row (as in Example 4.1
  of the paper itself, where $(A_0)_{2\cdot} = (A_1)_{2\cdot} = (A_2)_{2\cdot}$), distinct row-wise
  permutations produce the same rearranged block matrix, so $|\mathcal{R}(\mathbf{A})| < [(k+1)!]^n$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2202_13036.prop_2_1_counterexample` (`Papers/arxiv_2202_13036/Rearrangements.lean`)
    instantiates $k = 1$, $n = 1$ with $\mathbf{A} = (I_1, I_1)$, proving
    $|\mathcal{R}(\mathbf{A})| = 1 \ne (2!)^1$.
  - `Papers.arxiv_2202_13036.card_rowRearrangementSet_le` proves the sharp general upper bound
    $|\mathcal{R}(\mathbf{A})| \le (|\kappa|!)^{|\iota|}$ for all block families, and
    `Papers.arxiv_2202_13036.card_rowRearrangementSet_eq` proves exact equality
    $|\mathcal{R}(\mathbf{A})| = (|\kappa|!)^{|\iota|}$ under row-wise distinctness
    `∀ i, Function.Injective (fun j ↦ A j i)`.

### 2. Theorem 3.4, Eq. (3.10) (`main.tex`, Section 3, lines 1095–1097)

- **Compiled statement**: Assuming $\mathbf{A} = (A_0, A_1, \dots, A_k)$ has the row
  $\mathcal{W}$-property and $x^\ast$ solves $\mathrm{EVLCP}(\mathbf{A}, \mathbf{q})$, Eq. (3.10)
  states that for any $x \in \mathbb{R}^n$,
  $$\|x - x^\ast\|_\infty \le \min_{D_1, \dots, D_k} \left\{ \frac{\|A_0 + \sum_{j=1}^k D_j A_j\|_\infty}{\alpha\{A_0, A_1, \dots, A_k\}} \right\} \|r(x)\|_\infty,$$
  where $D_j = \mathrm{diag}(d_j)$ with $d_j \in [0, 1]^n$ ($j = 1, \dots, k$) and
  $\sum_{j=1}^k D_j = I$.
- **Note**: In the proof of Theorem 3.4 (`main.tex`, lines 1108–1155), the
  diagonal matrices $D_1, \dots, D_k$ are chosen via Lemma 3.1 so that
  $\min_{1 \le j \le k}(A_j x + q_j) - \min_{1 \le j \le k}(A_j x^\ast + q_j) = (\sum_{j=1}^k D_j A_j)(x - x^\ast)$,
  and therefore depend on $x$. Consequently, the inequality holds for that $x$-dependent convex
  combination (and hence with $\max_{D_1, \dots, D_k}$ / `sSup` over the row simplex), whereas
  taking the minimum (`sInf`) over all simplex tuples $(D_1, \dots, D_k)$ can strictly underestimate
  $\|x - x^\ast\|_\infty$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2202_13036.theorem_3_4_min_counterexample` (`Papers/arxiv_2202_13036/ErrorBounds.lean`)
    constructs $n = 1$, $k = 2$ with $A_0 = [100]$, $A_1 = [1]$, $A_2 = [100]$,
    $q_0 = q_1 = q_2 = [0]$, $x^\ast = [0]$, and $x = [1]$. Here $\mathbf{A}$ has the row
    $\mathcal{W}$-property, $x^\ast = [0]$ solves $\mathrm{EVLCP}(\mathbf{A}, 0)$, and
    $\|x - x^\ast\|_\infty = \|r(x)\|_\infty = 1$, whereas at $D_1 = [0], D_2 = [1]$ the ratio is
    $200 / 10000 = 1/50 < 1$.
  - `Papers.arxiv_2202_13036.exists_rowSimplex_norm_sub_le_xiuZhangRatio_mul_residual` proves the
    $x$-dependent witness inequality, and
    `Papers.arxiv_2202_13036.norm_sub_le_sup_xiuZhangRatio_mul_residual` proves the uniform
    supremum bound over `RowSimplex κ' ι`.

### 3. Specialization of Theorems 3.1–3.2 and the lower error bound to the $\ell_\infty$ norm

- **Compiled statement**: In `main.tex`, Theorem 3.1 (Eq. (3.5)), the lower global error bound
  (Section 3, lines 745–751), and Theorem 3.2 (Eq. (3.7)) are stated with an unsubscripted norm
  $\|\cdot\|$ (which Remark 3.2 relates to the $\|\cdot\|_p$ norm in Eq. (1.3), and whose proof in
  Theorem 3.2 uses norm monotonicity).
- **Formalization**: In `Papers/arxiv_2202_13036/ErrorBounds.lean`,
  `Papers.arxiv_2202_13036.norm_sub_le_convexErrorConst_mul_residual`,
  `Papers.arxiv_2202_13036.norm_residual_le_convexLowerConst_mul_sub`,
  `Papers.arxiv_2202_13036.div_convexLowerConst_le_norm_sub`, and
  `Papers.arxiv_2202_13036.hasRowWProperty_and_convexErrorConst_le_of_perronRoot_lt_one` fix this
  unsubscripted norm to the $\ell_\infty$ vector norm (`Pi.norm_def`) and induced $\ell_\infty$
  matrix operator norm (`Matrix.linftyOpNorm`), matching `convexErrorConst` and
  `convexLowerConst` in `Papers/arxiv_2202_13036/Defs.lean`.

## Source & Attribution

- **Title**: *New error bounds for the extended vertical LCP*
- **Author(s)**: Shiliang Wu, Hehui Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2202.13036 (`arXiv:2202.13036`); arXiv math.NA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, lemmas, theorems, remarks, and numerical
examples in `main.tex` under standard Lean axioms:

- **Section 1 (Introduction)**: Componentwise minimum residual
  $r(x)_i = \min_j (A_j x + q_j)_i$ (`evlcpResidual`), EVLCP solution predicate
  (`IsEVLCPSolution`), equivalence with standard $\mathrm{LCP}(A_1, q_1)$ for two blocks with
  $A_0 = I, q_0 = 0$ (`isEVLCPSolution_finTwo_iff_isLCPSolution`), row $\mathcal{W}$-property
  (`HasRowWProperty`), row rearrangements $\mathcal{R}(\mathbf{A})$ (`rowRearrangementSet`), and
  error-bound constants $\alpha_\infty(\mathbf{A})$ (`rearrangementErrorConst`) and
  $\alpha\{A_0, \dots, A_k\}$ (`evlcpXiAlpha`).
- **Section 2 (Old error bound)**:
  - **Proposition 2.1**: Upper bound $|\mathcal{R}(\mathbf{A})| \le (|\kappa|!)^{|\iota|}$
    (`card_rowRearrangementSet_le`), exact equality under row-wise distinctness across blocks
    (`card_rowRearrangementSet_eq`), and counterexample when rows coincide across blocks
    (`prop_2_1_counterexample`).
  - **Proposition 2.2**: Collapse of $\alpha_\infty(\mathbf{A})$ to
    $\max_{d \in [0, 1]^n} \|((I - D) A_0 + D A_1)^{-1}\|_\infty$ for two blocks
    (`rearrangementErrorConst_finTwo_eq`).
  - **Proposition 2.3**: Reduction of $\alpha_\infty(\mathbf{A})$ to $\binom{k+1}{2}^n$ unordered
    row-pair selections (`card_rowOrderedPairSet_le`, `rearrangementErrorConst_eq_orderedPairs`).
- **Section 3 (New error bound)**:
  - **Lemma 3.1**: Representation of $\min_j a_j - \min_j b_j$ as a convex combination
    $\sum_j \lambda_j (a_j - b_j)$ (`exists_convex_comb_sub_inf`).
  - **Lemma 3.2**: Weighted convex ratio bound
    $(\sum_j t_j b_j) / (\sum_j t_j a_j) \le \max_j (|b_j| / a_j)$
    (`sum_mul_div_sum_mul_le_sup`), reciprocal corollary (`inv_sum_mul_le_sup_inv`), and
    sub-convex inequality (`sum_mul_le_sup_abs_of_sum_le_one`).
  - **Lemmas 3.3, 3.4, Remark 3.1, and Lemma 3.5**: Sznajder–Gowda determinant characterization
    (`hasRowWProperty_iff_forall_nonneg_diag_det_ne_zero`), row-simplex invertibility
    characterization (`hasRowWProperty_iff_forall_rowSimplex_isUnit`,
    `hasRowWProperty_finTwo_iff`), and tail convex-combination equivalence
    (`hasRowWProperty_option_iff_forall_tail`).
  - **Eq. (3.4), Theorem 3.1, Remark 3.2, and lower error bound**: Residual linearization
    (`evlcpResidual_sub_eq_diagConvexComb`), uniqueness of EVLCP solutions under the row
    $\mathcal{W}$-property (`eq_of_isEVLCPSolution_of_hasRowWProperty`), upper global error bound
    `‖x - xStar‖ ≤ convexErrorConst A * ‖evlcpResidual A q x‖`
    (`norm_sub_le_convexErrorConst_mul_residual`), specializations to two blocks and LCP
    (`convexErrorConst_finTwo_eq`, `convexErrorConst_finTwo_one_eq`), and lower global error bound
    (`norm_residual_le_convexLowerConst_mul_sub`, `div_convexLowerConst_le_norm_sub`).
  - **Theorem 3.2**: Row $\mathcal{W}$-property and explicit resolvent upper bound when
    $\Lambda_j > 0$ and $\rho(\max_j \Lambda_j^{-1} |C_j|) < 1$
    (`hasRowWProperty_and_convexErrorConst_le_of_perronRoot_lt_one`).
  - **Theorem 3.3**: Row $\mathcal{W}$-property and explicit inverse margin bound when every
    $A_j$ is strictly row diagonally dominant with same-sign diagonals
    (`hasRowWProperty_and_convexErrorConst_le_of_isStrictlyRowDiagDominant`).
  - **Theorem 3.4**: Positivity of $\alpha\{A_0, \dots, A_k\}$ (`evlcpXiAlpha_pos_of_hasRowWProperty`),
    $x$-dependent and uniform supremum Xiu–Zhang-type bounds
    (`exists_rowSimplex_norm_sub_le_xiuZhangRatio_mul_residual`,
    `norm_sub_le_sup_xiuZhangRatio_mul_residual`), and a counterexample to the paper's `min`
    formulation (`theorem_3_4_min_counterexample`).
- **Section 4 (Numerical examples)**: General inequality
  `rearrangementErrorConst A ≤ convexErrorConst A` (`rearrangementErrorConst_le_convexErrorConst`)
  and full verification of Examples 2.1, 4.1, 4.2, and 4.3 (`Examples.lean`).

See `## Formalization Notes` for formalization notes on Proposition 2.1 and Eq. (3.10)
of Theorem 3.4.

## Module Map

- `Papers/arxiv_2202_13036.lean`: Top-level umbrella re-exporting all modules below.
- `Papers/arxiv_2202_13036/Defs.lean`: Core definitions, row simplex compactness, row
  rearrangements, error-bound constants, and diagonal splitting operators.
- `Papers/arxiv_2202_13036/Rearrangements.lean`: Propositions 2.1, 2.2, and 2.3.
- `Papers/arxiv_2202_13036/RowWProperty.lean`: Lemmas 3.1–3.5, Remark 3.1, Eq. (3.4), and
  solution uniqueness.
- `Papers/arxiv_2202_13036/ErrorBounds.lean`: Theorems 3.1–3.4, Remark 3.2, and lower error bound.
- `Papers/arxiv_2202_13036/Examples.lean`: General comparison and Examples 2.1, 4.1, 4.2, and 4.3.
