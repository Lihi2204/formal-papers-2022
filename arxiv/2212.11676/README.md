# Weighted Projections of Alternating Sign Matrices: Latin-Like Squares and the ASM Polytope

Lean 4 formalization of Cian O'Brien, *Weighted projections of alternating sign matrices: Latin-like squares and the ASM polytope* (`arXiv:2212.11676`, published in *The Electronic Journal of Combinatorics*, DOI `10.37236/11741`, 2024).

## Formalization Notes

The notes below record statement discrepancies and proof-step refinements encountered while formalizing Cian O'Brien, *Weighted projections of alternating sign matrices: Latin-like squares and the ASM polytope* (`arXiv:2212.11676`, `main.tex`). Each item below is accompanied by a compiling witness on the canonical carriers in `namespace Papers.arxiv_2212_11676` together with the corresponding adjusted formulation.

---

### 1. Shared-Column Condition for Opposite-Depth T-Block Pairs (Section 3, Theorem 3.4 and Corollary 3.5)

- **Source location**: Section 3, Theorem 3.4 and Corollary 3.5 (`main.tex`, lines 686–694 and 710–712, `arXiv:2212.11676`).
- **Source statement**: For $A, B \in ASM_n$ (and, in Corollary 3.5, for an $n \times n$ alternating sign matrix $A$ and $M \in ASM_n$), $v(A) = v(B)$ if and only if $B$ can be expressed as the sum of $A$ and scalar multiples of pairs of T-blocks of opposite depth ($d(T_k) = -d(T'_k)$). In the reverse-direction proof (`main.tex:692`), this is justified by writing *"Since $T_i$ and $T'_i$ have opposite depth, each $(v(T_i) + v(T'_i))$ is equal to zero."*
- **Note**: For a T-block $T = \pm T_{i_1, j_1 :\, i_2, j_2}$ ($i_1 < i_2$, $j_1 < j_2$) of depth $d(T) = \pm(i_2 - i_1) \neq 0$, its weighted projection is supported on its two active columns $\{j_1, j_2\}$:
  $$v(T)_{j_1} = d(T), \qquad v(T)_{j_2} = -d(T), \qquad v(T)_j = 0 \quad (j \notin \{j_1, j_2\}).$$
  Consequently, $v(T_1) + v(T_2) = 0$ holds if and only if $T_1$ and $T_2$ have both opposite depth ($d(T_1) = -d(T_2)$) **and** the same active column pair ($j_1 = j'_1$ and $j_2 = j'_2$). When $T_1$ and $T_2$ act on different pairs of columns, $B = A + c(T_1 + T_2)$ can lie in $ASM_n$ (and even be an alternating sign matrix) with $v(B) \neq v(A)$. Notice that in the constructive forward proof (`main.tex:702`, $T^{(1)} = T_{i, j;\, i', j'}$ and $S^{(1)} = T_{p, j;\, p', j'}$) as well as in Example 3.3 (`main.tex:666, 672`), every opposite-depth pair constructed by the author shares the same two columns $\{j, j'\}$.
- **Counterexample (`Papers.arxiv_2212_11676.exists_oppositeDepth_tBlock_pair_weightedProjection_ne` in `PolytopeTBlocks.lean`)**: On $n = 3$, let $A$ and $B$ be the permutation alternating sign matrices
  $$A = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 1 & 0 & 0 \end{pmatrix}, \qquad B = \begin{pmatrix} 0 & 0 & 1 \\ 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix},$$
  and let $T_1 = +T_{2, 1 :\, 3, 2}$ ($d(T_1) = +1$) and $T_2 = -T_{1, 2 :\, 2, 3}$ ($d(T_2) = -1 = -d(T_1)$). Then $A, B \in ASM_3$, $B = A + 1 \cdot (T_1 + T_2)$ with $d(T_1) = -d(T_2)$, yet $v(A) = (1, 3, 2) \neq (2, 1, 3) = v(B)$.
- **Formalization**: Requiring each pair $(T_k, T'_k)$ to satisfy both `TBlock.OppositeDepth` ($d(T_k) = -d(T'_k)$) and `TBlock.SameCols` (identical column pair $\{j_1, j_2\}$) makes $v(T_k + T'_k) = 0$ exact (`weightedProjection_tBlock_add_eq_zero_iff`) and yields the full biconditional in both Theorem 3.4 (`weightedProjection_eq_iff_exists_oppositeDepth_sameCols_tBlock_sum`) and Corollary 3.5 (`weightedProjection_eq_asm_iff_exists_oppositeDepth_sameCols_tBlock_sum`).

---

### 2. Potential Function in the Proof of Lemma 2.6 (Section 2, `main.tex:344` and `main.tex:460–462`)

- **Source location**: Section 2, inside the proof of Lemma 2.6 (`main.tex`, lines 344 and 460–462, `arXiv:2212.11676`).
- **Source proof step**: Line 344 defines $f(T)$ to count the number of entries (positions) in a row-increasing triangle $T$ that occur before some entry of strictly smaller value along north-east and south-east steps (illustrated by counting the $8$ and $6$ red positions in `main.tex:346–362`), and lines 460–462 state that swapping an inversion $(y, x)$ or switching an inverted trapezoid always yields $f(T') < f(T)$.
- **Note**: The statement of Lemma 2.6 (`main.tex:328`) and the trapezoid-switching construction itself are completely sound, but the single-source position count $f(T)$ (`beforeLessCount`) need not decrease on every trapezoid switch: if position $p$ (value $y$) still precedes a smaller value along its other diagonal branch after receiving $x < y$, while position $q$ (previously minimal along its outgoing paths) receives $y$ and now precedes an intermediate value $z \in (x, y)$, then $p$ remains counted while $q$ becomes newly counted.
- **Counterexample (`Papers.arxiv_2212_11676.exists_invertedTrapezoid_switch_not_lt_f` in `WeightedProjections.lean`)**: Exhibits an explicit order-$5$ `RowIncreasingTriangle` $T$ and an isolated `InvertedTrapezoid` whose switch $T'$ satisfies `beforeLessCount T = 1` and `beforeLessCount T' ≥ 2`.
- **Formalization**: Counting path-inversion **pairs** `inversionPairCount` ($|\{(p, q) : \text{OccursBefore}(p, q) \text{ and } T(q) < T(p)\}|$) has the exact same zero locus (`beforeLessCount_eq_zero_iff_inversionPairCount_eq_zero`) and strictly decreases under every inversion swap and every inverted-trapezoid switch (`InvertedTrapezoid.inversionPairCount_switch_lt`), completing the author's trapezoid-switching proof of `exists_monotoneTriangle_same_entryCount`.

---

### 3. Parity and Small-Order Boundary in the Concluding Multiplicity Display (Section 4, `main.tex:862–865`)

- **Source location**: `main.tex`, lines 819 and 862–865 (`arXiv:2212.11676`, informal summary prose following the Section 4 examples).
- **Source prose claim**: For $n$ odd or even, letting $k = \frac{n + 1}{2}$ and $m_i$ be the maximum number of occurrences of $\lfloor k \rfloor$ in row $i$ or column $i$ of any $n \times n$ ASHL, lines 863–864 write $m_1 = 1$, $n - 2 \le m_2 \le n - 1$, $\dots$, $m_{\lfloor k \rfloor} = n$, $m_{\lceil k \rceil} = n$, $\dots$, $n - 2 \le m_{n - 1} \le n - 1$, $m_n = 1$.
- **Discrepancy & witnesses**:
  1. **Even $n \ge 2$**: By Corollary 4.1, every row or column of an $n \times n$ ASHL sums to $\frac{n(n + 1)}{2}$, whereas $n$ occurrences of $\lfloor \frac{n + 1}{2} \rfloor = \frac{n}{2}$ would sum to $\frac{n^2}{2} < \frac{n(n + 1)}{2}$. Thus $m_i \le n - 1$ for **every** row and column $i$ when $n$ is even (`even_ashl_rowCount_le_sub_one`, `even_ashl_colCount_le_sub_one`), with $m_2 = 3 = n - 1$ attained at $n = 4$ (`exampleASHM4EvenSharp_counts`).
  2. **Boundary $n = 3$**: For odd $n = 3$, column $2$ coincides with the central column $k = \frac{3 + 1}{2} = 2$, so $m_2 = 3 = n$ (`exampleASHM3_col_one_count`). The five-nonzero-entry obstruction of `main.tex:821` requires rows $1, 2, n - 1, n$ and an interior row to be distinct, i.e. $n \ge 5$ (`not_forall_ashl_col_second_eq`, `not_forall_ashl_col_secondLast_eq`), giving $m_2 \le n - 1$ for all $n \ge 2$ with $n \neq 3$ (`ashlColCount_second_le_sub_one`).

## Source & Attribution

- **Title**: *Weighted Projections of Alternating Sign Matrices: Latin-Like Squares and the ASM Polytope*
- **Author(s)**: Cian O'Brien
- **Copyright**: Copyright © 2022 Cian O'Brien (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11676 (`arXiv:2212.11676`); DOI: https://doi.org/10.37236/11741; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, theorem, corollary, and worked example in `arXiv:2212.11676` is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero allowlisted megatheorems, and zero unproved conjecture hypotheses.

Minor statement and proof-step discrepancies identified during formalization (notably the shared-column condition accompanying opposite depth in Section 3's T-block characterization of equal weighted projection, the path-inversion pair potential in the termination argument of Section 2's trapezoid-switching proof, and the even-order / `n = 3` boundary conditions in Section 4's concluding multiplicity display) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2212_11676` and are exported by `Papers/arxiv_2212_11676.lean`:

- **`PaperLib/Combinatorics/AlternatingSignMatrix/Polytope.lean`** (`PaperLib.Combinatorics.AlternatingSignMatrix.Polytope`): General H-representation of the alternating sign matrix polytope `Matrix.asmMatrixPolytope`, unit-interval prefix-sum characterization, compactness and convexity, extreme points (`Matrix.extremePoints_asmMatrixPolytope`), and equivalence with the convex hull of real-cast alternating sign matrices (`Matrix.asmMatrixPolytope_eq_convexHull`).
- **`Papers/arxiv_2212_11676/Defs.lean`**: Section 1 and Section 2 foundational definitions and bridges — Latin square permutation-matrix decomposition (`latinPermMatrix`, `latinSquare_eq_sum_perm`), alternating sign hypermatrices (`IsASHM`, `ASHM`) and their Latin-like squares (`ashlOfASHM`, `IsASHL`), the staircase weight vector `z_n = (n, n - 1, ..., 2, 1)` (`staircaseNat`, `staircaseVec`, `conjugateTuple_staircaseNat`), weighted projection `v(A) = z_n^T A` (`weightedProjection`, `asmWeightedProjection`), partial sum matrix `p(A)` (`partialSumMatrix`, `asmNatPartialSumMatrix`), standard `{1, ..., n}`-valued monotone triangles (`MonotoneTriangleHasEntriesInOneToN`, `MonotoneTriangleStd`), row-increasing triangles and their `(0, 1)`-matrix bijection (`RowIncreasingTriangle`, `rowIncreasingEquivZeroOne`), and Brualdi–Dahl's majorization bound (`asmWeightedProjection_natMajorizedBy`).
- **`Papers/arxiv_2212_11676/WeightedProjections.lean`**: Section 2 main results — automatic `[1, n]` bounds for vectors majorized by `z_n` (`one_le_and_le_of_majorizedBy_staircaseVec`), Lemma 2.5 via Gale–Ryser and horizontal reflection (`exists_rowIncreasingTriangle_of_majorizedBy`, `exists_rowIncreasingTriangle_of_natMajorizedBy`), Lemma 2.6 via upward/downward inversions, `OccursBefore`, order-`2` inverted subtriangles, and `InvertedTrapezoid.switch` (`exists_monotoneTriangle_same_entryCount`), Theorem 2.7 resolving Conjecture 2.4 of Brualdi and Dahl (`exists_asm_weightedProjection_iff`, `exists_asm_weightedProjection_nat_iff`), the Section 2 `4 × 4` worked example (`exampleASM4`), and Corollary 2.8 characterizing monotone-triangle entry-count vectors (`exists_monotoneTriangle_entryCount_iff`, `exists_monotoneTriangle_entryCount_nat_iff`).
- **`Papers/arxiv_2212_11676/PolytopeTBlocks.lean`**: Section 3 results on the ASM polytope and T-blocks — Striker's permutohedron projection identity (`image_weightedProjection_asmPolytope_eq_permutohedron`, `image_weightedProjection_asmPolytope_eq_majorizedBy`), Example 3.1 (`polytopeEx1`–`polytopeEx4`), the `4 × 4` generalized Waldspurger example (`waldspurgerASM_A`, `waldspurgerASM_B`), T-blocks and depth (`TBlock`, `TBlock.depth`, `TBlock.OppositeDepth`, `TBlock.SameCols`), Lemma 3.2 (`exists_tBlock_sum_of_mem_asmPolytope`), Example 3.3 (`polytopeEx1_eq_centerASM3_add_tBlocks`, `polytopeEx4_eq_centerASM3_add_tBlocks`), and the amended Theorem 3.4 and Corollary 3.5 characterizing matrices in `ASM_n` with equal weighted projection (`weightedProjection_eq_iff_exists_oppositeDepth_sameCols_tBlock_sum`, `weightedProjection_eq_asm_iff_exists_oppositeDepth_sameCols_tBlock_sum`).
- **`Papers/arxiv_2212_11676/ASHLCharacterisation.lean`**: Section 1 `3 × 3 × 3` motivating example (`exampleASHM3`, `ashlOfASHM_exampleASHM3`) and Section 4 ASHL characterization and multiplicity bounds — Corollary 4.1 (`ashl_row_majorizedBy`, `ashl_col_majorizedBy`), outer row/column bijectivity (`ashl_first_row_existsUnique`, `ashl_last_row_existsUnique`, `ashl_first_col_existsUnique`, `ashl_last_col_existsUnique`), the `3 × 3` non-sufficiency counterexample (`nonASHLMajorized3`, `not_isASHL_nonASHLMajorized3`), the `1, 3, 5, ..., 3, 1` non-zero support bound on ASM lines (`asmRowNonzeroCount_le`, `asmColNonzeroCount_le`), the three `7 × 7 × 7` ASHM constructions (`exampleASHM7Central`, `exampleASHM7OffCentre`, `exampleASHM7SecondCol`), and multiplicity bounds for rows/columns `2` and `n - 1` and even orders (`not_forall_ashl_col_second_eq`, `ashlColCount_second_le_sub_one`, `even_ashl_colCount_le_sub_one`, `exampleASHM4EvenSharp`).
