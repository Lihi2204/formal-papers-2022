# Formalization of `arXiv:2203.02283`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jeremy Tan, *An attack on Zarankiewicz's problem through SAT solving*
(`arXiv:2203.02283`, 2022). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axiomatized megatheorems.

## Scope & Summary

This formalization proves all mathematical definitions, combinatorial bounds, algorithms,
SAT-encoding correctness and unit-propagation theorems, and theoretical matrix constructions in
`main.tex`, together with verified resolutions of five minor
source discrepancies and one notational clarification documented under `## Formalization Notes` below:

- **Section 1.1 (Definitions & Mathlib bridge)**: Defines the oriented binary-matrix Zarankiewicz
  function $z_{a,b}(m, n)$ (`zarankiewiczMatrix`), admissibility, maximality, and the
  $(a+1)$-subset packing number $T_{a,b}(m)$ (`packingNumber`), and establishes the exact bridge
  `zarankiewiczMatrix_diag_eq_simpleGraph_zarankiewicz` to Mathlib's `SimpleGraph.zarankiewicz`
  for $a = b \ge 1$ (and `simpleGraph_zarankiewicz_le_zarankiewiczMatrix` in general).
- **Section 2 (Combinatorial arguments & bounds)**: Proves Arguments A, B (counterexample to the
  unrestricted strict inequality, unconditional non-strict bound, sharp strict bound for
  $k \le m$, and balanced minimality/maximality), Čulik's Corollary 2.1, Argument D (row, column,
  and partition-pair pruning forms), Argument I (minor monotonicity, row-deletion bound, and the
  example $z_4(11, 14) \le 106$ conditional on $z_4(10, 14) \le 97$), Roman's Theorem 2.2
  (upper bound, equality regime, and unconditional imperfect-packing shift), Theorem 2.3
  ($T_{a,b}(m)$ incidence-counting upper bound), and counterexample witnesses $T_{2,5}(4) = 8$ and
  $T_{2,3}(5) = 6$ for the quoted $T_{2,b}(m)$ formula.
- **Section 2.1 (Table 1 coverings & exact packing numbers)**: Proves the packing duplication
  remark, builds a verified orbit-generated covering checker, verifies all 14 explicit
  orbit-generated coverings in Table 1 for $T_{3,3}(m)$ and $T_{4,4}(m)$, proves exact
  optimality for all 9 cases attaining Theorem 2.3 ($T_{3,3}(m)$ for
  $m \in \{5, 6, 9, 12, 13, 15, 17, 18\}$ and $T_{4,4}(7) = 21$) plus $T_{4,4}(6) = 7$, proves
  combinatorial and Farkas branch-and-bound upper bounds completing the remaining four exact
  equalities $T_{3,3}(7) = 15$, $T_{3,3}(11) = 80$, $T_{4,4}(8) = 36$, and $T_{4,4}(9) = 69$ (so
  all 14 Table 1 entries are proved unconditionally as exact equalities under standard Lean
  axioms), and establishes all remaining exact values $T_{2,2}(m)$ ($2 \le m \le 24$), $T_{3,3}(m)$
  ($3 \le m \le 16$), and $T_{4,4}(4) = 0, T_{4,4}(5) = 3$ used in Tables 2–4.
- **Section 3.1 (Algorithm 1 & Theorem 3.1)**: Formalizes Algorithm 1 both literally
  (`algAdmPartLiteral`, reading the typographical variable $k$ on lines 189–190 of `main.tex` as the
  weight parameter $w$ and demonstrating via `algAdmPartLiteral_counterexample` that its $d$-push
  shortcut skips intermediate Argument I prefix checks and emits inadmissible `[8, 3, 3, 3, 3]` for
  $(a, b, m, n, w) = (2, 2, 10, 5, 20)$) and via the sharp repair `algAdmPart` (checking all
  intermediate prefix bounds), proving full soundness (`IsAdmPartition`), completeness, strict
  lexicographic ordering, and deduplication (`algorithm1_spec`, Theorem 3.1), as well as the
  pessimal-prefix inequalities for non-increasing partitions.
- **Sections 3.0, 3.2, 3.3 (SAT encodings & unit propagation)**: Formalizes the minor-avoidance
  CNF (`minorAvoidanceCNF`), a unit-propagation calculus, Sinz's equality sequential counter
  (`sinzEqCNF`) with soundness, unique completeness, and both unit-propagation properties
  (conflict on incompletable partial assignments, forced false after $k$ trues, and forced true
  after $n - k$ falses), and the lexicographic comparison CNF (counterexamples to the literal
  $i = 1 \dots n$ indexing and soundness, unique completeness, and characterization of the sharp
  repair `lexLeCNF`).
- **Section 3.3 (Theorem 3.2 & Figures 1–2)**: Proves termination of alternating lexicographic
  sorting (both global and partitioned, ascending and reverse-lex) via the binary weight
  potential $f(A)$, verifies Figure 1 (including the block-sorted vs. globally-sorted fixed point)
  and Figure 2 (two non-identical, isomorphic, admissible, lex-sorted maximal $8 \times 8$
  matrices together with the exact value $z_2(8) = 24$).
- **Sections 4–5 (Constructions, Tables 2–4, Guy's 8 corrections, & Section 5 catalog)**: Proves
  Reiman's projective-plane theorem $z_2(q^2 + q + 1) = (q + 1)(q^2 + q + 1)$ over any finite
  field $K$, Yang's exact values $z_a(m) = m^2 - (2(m - a) + 1)$ ($a \le m < 2a$) and
  $z_a(2a) = 4a^2 - (3a + 1)$, and the mod-23 Sidon circulant $z_2(23) \ge 115$. In
  `TablesBounds.lean`, verifies all 162 non-bold Roman upper bounds (`table{2,3,4}_nonbold_roman_upper_bounds`),
  all 414 bold Roman exact equalities via Roman's Theorem 2.2 (`table{2,3,4}_bold_roman_eq`), all
  8 corrections to Guy's $z_2(m, n)$ table (exact $z_2(14, 24..28) = 78, 80, 82, 84, 86$ and
  witness lower bounds $z_2(15, 15) \ge 61$, $z_2(15, 16) \ge 64$, $z_2(15, 17) \ge 67$), all 47
  Section 5 diagonal lower bounds, and projective-plane maximality for $z_2(7) = 21$,
  $z_2(13) = 52$, and $z_2(21) = 105$. In `MaximalMatricesA2.lean` and `MaximalMatricesA34.lean`,
  decodes and verifies all 81 maximal square matrices from Section 5 (admissibility, total weight,
  row/column sums, symmetric-presentation witnesses on all 75 unstarred matrices, refutations of
  symmetric presentations on all 6 `*`-marked matrices, and pairwise non-isomorphism up to
  transpose across all 9 multi-matrix buckets). The empirical Kissat SAT/UNSAT optimality of the
  remaining interior bold cells in Tables 2–4 (including $z_2(15, 15..17)$ upper bounds below
  Roman's bound), global completeness of Section 5 buckets (open in the paper at $(3, 16)^*$), and
  nauty/GAP automorphism-group labels are external computational claims not exhaustively re-solved
  inside Lean.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2203_02283/Defs.lean` | Oriented Zarankiewicz function, admissibility, maximality, Mathlib `SimpleGraph.zarankiewicz` bridge, packing number $T_{a,b}(m)$ |
| `Papers/arxiv_2203_02283/Bounds.lean` | Arguments A, B, D, I, Čulik's Corollary 2.1, Roman's Theorem 2.2, Theorem 2.3, and $T_{2,b}(m)$ counterexamples |
| `Papers/arxiv_2203_02283/CoveringsGroups.lean` | Finite permutation groups and multiplicative closure lemmas supporting Table 1 coverings |
| `Papers/arxiv_2203_02283/CoveringsBase.lean` | Packing duplication, orbit-generated coverings, and verified bitmask-and-anchor checker |
| `Papers/arxiv_2203_02283/CoveringsUpperBounds.lean` | Combinatorial upper bounds $T_{3,3}(7) \le 15$ and $T_{3,3}(11) \le 80$ |
| `Papers/arxiv_2203_02283/CoveringsSmallPackingsBase.lean` | Double-counting, slack-`8` impossibility, and star helpers for $T_{4,4}(9) \le 72$ |
| `Papers/arxiv_2203_02283/CoveringsSmallPackings.lean` | Combinatorial upper bound $T_{4,4}(9) \le 72$ |
| `Papers/arxiv_2203_02283/CoveringsPacking448Base.lean` | Pointwise intersection and structural lemmas for $T_{4,4}(8) \le 36$ |
| `Papers/arxiv_2203_02283/CoveringsPacking448.lean` | Combinatorial upper bound $T_{4,4}(8) \le 36$ |
| `Papers/arxiv_2203_02283/CoveringsPacking449Base.lean` | Flat-array `ℕ`-only Farkas branch-and-bound certificate verifier (`checkState`) and `checkState_sound` |
| `Papers/arxiv_2203_02283/CoveringsPacking449States.lean` | Initial branching states (`CASE1`, `CASE2`, `K33`/`PRISM` `GE40` & `EQ39`) for $T_{4,4}(9) \le 69$ |
| `Papers/arxiv_2203_02283/CoveringsPacking449Verify.lean` | Subset-bitmask bridges and full `Finset (Fin 9)` soundness of `checkState_sound` |
| `Papers/arxiv_2203_02283/CoveringsPacking449Cert00.lean`–`Cert39.lean`, `CoveringsPacking449Certs.lean` | Verified Farkas certificate trees and top-level certificate theorems for all 6 branches of $T_{4,4}(9) \le 69$ |
| `Papers/arxiv_2203_02283/CoveringsPacking449Case12.lean` | Trimming, $S_9$-transport, `stateValid_zbounds_of_packing`, and Case 1–2 refutations for $T_{4,4}(9) \le 69$ |
| `Papers/arxiv_2203_02283/CoveringsPacking449Case3Base.lean` | Degree bounds, 3-regularity, 9-block triples (`GE40`/`EQ39`), and `Fin 6` cubic-graph classification (`K_{3,3}`, prism) |
| `Papers/arxiv_2203_02283/CoveringsPacking449.lean` | Combinatorial and Farkas upper bound $T_{4,4}(9) \le 69$ |
| `Papers/arxiv_2203_02283/CoveringsTablePackings.lean` | Exact packing numbers $T_{2,2}(2..24)$, remaining $T_{3,3}(m)$ ($3 \le m \le 16$), and $T_{4,4}(4..5)$ |
| `Papers/arxiv_2203_02283/Coverings.lean` | All 14 Table 1 lower bounds and all 14 exact Table 1 packing numbers, including $T_{4,4}(9) = 69$ |
| `Papers/arxiv_2203_02283/PartitionGenerator.lean` | Algorithm 1 (`algAdmPartLiteral` counterexample, sharp repaired `algAdmPart`) and Theorem 3.1 (`algorithm1_spec`) |
| `Papers/arxiv_2203_02283/SATConstraints.lean` | Minor-avoidance CNF, unit propagation, Sinz equality sequential counter, and lexicographic comparison CNF |
| `Papers/arxiv_2203_02283/LexSortAndConstructions.lean` | Theorem 3.2, Figures 1–2, $z_2(8) = 24$, Reiman's theorem, Yang's constructions, and the mod-23 circulant |
| `Papers/arxiv_2203_02283/MaximalMatricesBase.lean` | Verbatim Base64 matrix decoder, verified linear-pass bitmask checkers, `MatrixIso`, `HasSymmetricPresentation`, and signature invariants |
| `Papers/arxiv_2203_02283/MaximalMatricesA2.lean` | Decoded and verified catalog of all 38 maximal square matrices for $z_2(m)$ ($2 \le m \le 24$) and pairwise non-isomorphism |
| `Papers/arxiv_2203_02283/MaximalMatricesA34.lean` | Decoded and verified catalog of all 43 maximal square matrices for $z_3(m)$ ($3 \le m \le 16$) and $z_4(m)$ ($4 \le m \le 13$) |
| `Papers/arxiv_2203_02283/TablesBounds.lean` | Tables 2–4 Roman bounds/equalities (`576` cells), all 8 Guy corrections, Section 5 diagonal lower bounds, and projective-plane maximality |

## Formalization Notes

All counterexamples and sharp repairs below are formally verified under standard Lean axioms inside
`namespace Papers.arxiv_2203_02283`:

1. **Argument B strict inequality missing $k \le m$ (`main.tex:74-76`, `arXiv:2203.02283`)**:
   - The compiled statement gives $\binom{m-1}{k} + \binom{n+1}{k} < \binom{m}{k} + \binom{n}{k}$
     for non-negative integers $m, n, k$ with $m - n > 1$ and $k \ge 2$. When $k > m$, all four
     binomial coefficients are $0$, so both sides equal $0$ and the strict inequality fails,
     verified at $(m, n, k) = (2, 0, 3)$ in `Papers.arxiv_2203_02283.argumentB_literal_counterexample`.
   - The non-strict inequality holds unconditionally for $m - n > 1$ (`argumentB_le`), and the
     strict inequality holds under the sharp additional condition $k \le m$ (`argumentB_strict`),
     leaving all downstream balanced-minimality and maximality consequences intact
     (`balanced_minimizes_choose_sum`, `isMaximal_of_balanced_argumentA_eq`).

2. **Quoted formula for $T_{2,b}(m)$ in the "otherwise" branch (`main.tex:105-108`, `arXiv:2203.02283`)**:
   - Section 2.1 quotes Guy's formula with the "otherwise" branch (not both $m$ and $b$ even)
     written as $\lfloor \frac{b-1}{3}\binom{m}{2} \rfloor - [m \equiv 5 \bmod 6 \lor b \equiv 5 \bmod 6]$.
   - Subtracting $1$ whenever $m \equiv 5 \bmod 6$ or $b \equiv 5 \bmod 6$ undercounts cases where
     only one congruence holds: at $(m, b) = (4, 5)$, the quoted expression gives $7$ whereas
     $T_{2,5}(4) = 8$ (`Papers.arxiv_2203_02283.packingNumber_2_5_4_eq_8`); at $(m, b) = (5, 3)$,
     it gives $5$ whereas $T_{2,3}(5) = 6$ (`Papers.arxiv_2203_02283.packingNumber_2_3_5_eq_6`).
     This quoted background formula is not used in any downstream proof of the paper.

3. **Algorithm 1 $d$-push skipping intermediate Argument I prefix checks (`main.tex:189-193`, `arXiv:2203.02283`)**:
   - Lines 189–193 push $d = w - (\mathrm{cap}-1)n$ copies of the current cap $\mathrm{cap}$ onto $p$
     at once and recurse to `P(a, b, cap, n - d, w - d * cap)`, bypassing the line-4 Argument I
     check ($\sum p > z_{a,b}(m, |p|)$) at intermediate prefix lengths $|p|+1, \dots, |p|+d-1$.
   - On $(a, b, m, n, w) = (2, 2, 10, 5, 20)$, the literal $d$-push procedure
     (`Papers.arxiv_2203_02283.algAdmPartLiteral`) reaches $p = [8, 3]$ (sum
     $11 \le 11 = z_{2,2}(10, 2)$), pushes $d = 3$ copies of $3$, and emits $[8, 3, 3, 3, 3]$, which
     passes `IsNonIncPartition`, `SatisfiesArgA` ($40 \le 45$), and total weight
     ($20 \le 20 = z_{2,2}(10, 5)$) yet violates `SatisfiesArgIPrefix` at $k = 3$
     ($8 + 3 + 3 = 14 > 13 = z_{2,2}(10, 3)$) and $k = 4$ ($17 > 16 = z_{2,2}(10, 4)$), verified
     in `Papers.arxiv_2203_02283.algAdmPartLiteral_counterexample`.
   - Guarding the $d$-push branch with all intermediate Argument I prefix checks (and guarding
     remaining zero-padded lengths in the $w = 0$ base case for boundary $a = 0 \lor b = 0$) yields
     the sharp repair `Papers.arxiv_2203_02283.algAdmPart`, for which Theorem 3.1
     (`Papers.arxiv_2203_02283.algorithm1_spec`) holds with full `IsAdmPartition` soundness,
     completeness, strict lexicographic ordering, and deduplication.

4. **Figure 1 third matrix duplicates the row-sorted matrix (`main.tex:234-261`, `arXiv:2203.02283`)**:
   - Figure 1 displays a column-sorting arrow from the second matrix (`fig1RowSorted`) to an
     identical third matrix. That printed third matrix is column-sorted within equal-column-sum
     blocks, though not globally reverse-lexicographically column-sorted (column $1$ is
     $(1,1,1,1,0)^\top > (1,0,0,0,0)^\top$ at column $0$), verified in
     `Papers.arxiv_2203_02283.fig1RowSorted_not_global_colSorted_but_colSumBlocks`.
   - Globally sorting the columns of `fig1RowSorted` by the column permutation `[1, 3, 0, 4, 2]`
     yields `Papers.arxiv_2203_02283.fig1FixedPoint`, which is simultaneously row- and
     column-reverse-lex-sorted and fixed under alternating sorting (`fig1_sortRows`,
     `fig1_sortCols_fixed`, `fig1FixedPoint_isFixed`).

5. **Lexicographic comparison CNF indexing at $i = n$ (`main.tex:290-294`, `arXiv:2203.02283`)**:
   - Section 3.3 indexes Clauses 3–5 over $i = 1, \dots, n$ while dropping $c_0$ and $c_n$. At
     $i = n$, dropping $c_n$ reduces Clauses 3–5 to $c_{n-1} \lor a_n \lor b_n$,
     $c_{n-1} \lor \neg a_n \lor \neg b_n$, and $c_{n-1} \lor a_n \lor \neg b_n$, forcing
     $c_{n-1} = \mathrm{true}$ whenever $a_n = b_n$ or $(a_n, b_n) = (0, 1)$, contradicting
     $c_{n-1} = \mathrm{false}$ when $a_1 \cdots a_{n-1} = b_1 \cdots b_{n-1}$. This is verified
     for $n = 2$ on both equal inputs (`lexLeCNF_literal_unsat_equal`) and strict-inequality
     inputs (`lexLeCNF_literal_unsat_strict_lt`).
   - Indexing Clauses 3–5 over $1 \le i \le n - 1$ (retaining Clause 1 over $1 \le i \le n - 2$ and
     Clause 2 over $1 \le i \le n$) yields `Papers.arxiv_2203_02283.lexLeCNF`, which is sound,
     complete, and uniquely determines $c_1, \dots, c_{n-1}$ (`bitsVal_le_of_evalCNF_lexLeCNF`,
     `existsUnique_evalCNF_lexLeCNF_of_bitsVal_le`, `exists_evalCNF_lexLeCNF_iff_bitsVal_le`).

6. **Algorithm 1 variable name and trailing zeros (`main.tex:187-190`, `arXiv:2203.02283`)**:
   - Lines 189–190 of Algorithm 1 write $k > (m-1)n$ and $d \gets k - (m-1)n$ where the
     procedure parameter is the remaining weight $w$ (`main.tex:183`); `algAdmPartAux` reads $k$
     as $w$, matching the pigeonhole bound in the proof (`main.tex:207-213`). When $w = 0$ is
     reached with $n > 0$ remaining columns, line 188 outputs $p$ without explicit trailing zeros,
     and `algAdmPartAux` pads $n$ zeros (`p ++ List.replicate n 0`) so every output has length $n$.

## Source & Attribution

- **Title**: *An attack on Zarankiewicz's problem through SAT solving*
- **Author(s)**: Jeremy Tan
- **Copyright**: Copyright © 2022 Jeremy Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02283 (`arXiv:2203.02283v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
