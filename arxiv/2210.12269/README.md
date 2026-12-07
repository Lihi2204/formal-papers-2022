# Variations on the Missionaries and Cannibals Problem (`arXiv:2210.12269`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Variations on the Missionaries and Cannibals Problem*
- **Author(s)**: George Spahn, Doron Zeilberger
- **Copyright**: Copyright © 2022 George Spahn, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12269 (`arXiv:2210.12269v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the mathematical definitions, directed-graph and Laurent-polynomial
enumeration methods, exact infinite-family theorems, concrete puzzle enumerations, and general
solvability strategies of Spahn and Zeilberger (`arXiv:2210.12269`), entirely under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

In addition to proving all propositions, examples, and general solvability strategies of the
paper, the formalization provides full rigorous proofs of two results that the paper stated via
automated guessing:
- **Conjecture** (`main.tex:238–239`): proved for all $i \ge 3$ as
  `Papers.arxiv_2210_12269.fibonacciFamily_conjecture_proved`
  (`mcSolutionCount (i + 5) i 3 1 = Nat.fib (i + 4)`).
- **Proposition 2** (`main.tex:403–410`): proved for all $n \ge 0$ in `PowerSeries ℤ` and
  `PowerSeries ℚ` as `Papers.arxiv_2210_12269.prop2_generatingFunction_mul` and
  `Papers.arxiv_2210_12269.prop2_generatingFunction_rat` via a $5 \times 5$ zero-slack transfer
  matrix.

Two minor discrepancies found in the compiled source text—the omitted $d \ge 1$ condition in the
Simultaneous Ferry Strategy (`main.tex:455–458, 471`, refuted at `(4, 4, 2, 0)` and repaired for
`1 ≤ d`) and a printed coefficient `619` vs `1619` for $x_1^3 x_2^2$ in $g_6(x_1, x_2)$
(`main.tex:386`)—are formalized with explicit counterexample/verification theorems and documented
in [Formalization Notes](#formalization-notes). Descriptions of Maple package commands (`Cannibals.txt`,
`DiGpaths.txt`, external output files) are software notes rather than mathematical claims.

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| `Papers/arxiv_2210_12269/Defs.lean` | Generalized `(M, C, B, d)` state space `MCState`, bank/boat safety predicates, canonical `Digraph` `mcDigraph`, `mcSolvable`, `mcMinLength`, `mcWalkCount`, `mcSolutionCount`, bank-reversal automorphism `mcReverseIso`, and DP walk counter `mcWalkDP` (`main.tex:62–122`). |
| `Papers/arxiv_2210_12269/DigraphAlgebra.lean` | General `Digraph` shortest-path simplicity (`isPath_of_length_eq_edist`), length bound `< Fintype.card V`, adjacency-matrix power characterization (`edist_eq_coe_iff_adjMatrix_pow`), symbolic adjacency matrix over `MvPolynomial (V × V) ℕ` (`symbolicAdjMatrix_pow_apply`, `symbolicAdjMatrix_pow_apply_ne_zero_iff`), and concrete results for `(3, 3, 2, 0)` (including all 4 solutions), `(5, 5, 3, 0)` (25 solutions), and `(4, 4, 2, 0)` (unsolvable, 13 legal bank states) (`main.tex:131–215, 265, 391–392`). |
| `Papers/arxiv_2210_12269/PolynomialMethod.lean` | General $k$-species river-crossing model in `AddMonoidAlgebra ℕ (Fin k → ℤ)`: crossing polynomial `crossingPoly`, clean-up linear operator `cleanupOp`, sequences `polyF` / `polyG`, walk-count correspondence (`polyF_coeff_eq_card_walks`, `polyG_coeff_eq_card_walks`, `polyG_min_pos_iff`, `polyG_unsolvable_of_zero_le_states`), worked `(3, 3, 2, 0)` trace (including `classic3320_g6_coeff_3_2` and `classic3320_g6_coeff_3_2_ne_619`), and `(4, 4, 2, 0)` unsolvability via `g₁`–`g₁₄` (`main.tex:268–392`). |
| `Papers/arxiv_2210_12269/EqualCounts.lean` | Exact $d = 0, M = C$ classification for $B = 2$ (`n ≤ 3`), $B = 3$ (`n ≤ 5`), and $B \ge 4$ (always solvable), plus **Proposition 1**: `prop1_equalCounts_boat4_minLength` (`2i - 3`) and `prop1_equalCounts_boat4_solutionCount` (`361` for all `i ≥ 7`) (`main.tex:247–256, 482–486`). |
| `Papers/arxiv_2210_12269/Strategies.lean` | Sufficient solvability strategies (`twoBoat_solvable`, `bigBoat1_solvable`, `bigBoat2_solvable`, `splitCannibals_solvable`, `zeroMargin_gt_solvable`, `zeroMargin_eq_ge_four_solvable`), Simultaneous Ferry counterexample (`simultaneousFerry_counterexample`) and repaired theorem (`simultaneousFerry_solvable_repaired`), and non-necessity witness (`generalStrategies_not_necessary`) (`main.tex:415–489`). |
| `Papers/arxiv_2210_12269/FibonacciFamily.lean` | General zero-slack headcount lower bound, proof of the **Conjecture** (`fibonacciFamily_minLength`, `fibonacciFamily_conjecture_proved`: `mcSolutionCount (i + 5) i 3 1 = Nat.fib (i + 4)` for `i ≥ 3`), and verification of the first 8 terms `[4, 4, 13, 21, 34, 55, 89, 144]` (`main.tex:230–239`). |
| `Papers/arxiv_2210_12269/RationalGF.lean` | Proof of **Proposition 2**: `prop2_minLength` (`4n + 15`), $5 \times 5$ transfer-matrix formula `prop2_walkCount_eq_matrix`, order-4 linear recurrence `prop2_recurrence`, and generating-function identities `prop2_generatingFunction_mul` (`PowerSeries ℤ`) and `prop2_generatingFunction_rat` (`PowerSeries ℚ`) (`main.tex:403–410`). |
| `Papers/arxiv_2210_12269.lean` | Root umbrella re-exporting all submodules. |

## Formalization Notes

Source: George Spahn and Doron Zeilberger, *Variations on the Missionaries and Cannibals Problem*,
`arXiv:2210.12269` (`main.tex`).

### 1. Simultaneous Ferry Strategy requires $d \ge 1$ (`main.tex:455–458, 471`)

- **Compiled statement**: Under the standing assumptions $M \ge 1$, $C \ge 1$, $B \ge 2$,
  $M - C \ge d$ (`main.tex:417–424, 476`), the "Simultaneous Ferry Strategy" (`main.tex:455–458`)
  and the summary table (`main.tex:471`) state that $M - C \ge 3d$ and $B \ge d + 2$ are
  sufficient for solvability, by starting with sending $d$ missionaries across and then repeatedly
  sending $(d + 1, 1)$ across and $(d, 0)$ back.
- **Discrepancy**: When $d = 0$, the conditions $M - C \ge 3d$ and $B \ge d + 2$ reduce to
  $M \ge C$ and $B \ge 2$, which are satisfied by $(M, C, B, d) = (4, 4, 2, 0)$. However, the boat
  cannot cross empty ($e_1 + e_2 > 0$, `main.tex:55, 119`), so sending $d = 0$ missionaries is not
  a legal move, and $(4, 4, 2, 0)$ has no solution (as also noted in `main.tex:265, 391–392`).
- **Formalized counterexample**: `Papers.arxiv_2210_12269.simultaneousFerry_counterexample`
  (`Papers/arxiv_2210_12269/Strategies.lean`), proved under standard Lean axioms using
  $(M, C, B, d) = (4, 4, 2, 0)$.
- **Sharp repair**: Adding the condition $1 \le d$ makes the strategy valid in full generality.
  Formalized as `Papers.arxiv_2210_12269.simultaneousFerry_solvable_repaired`
  (`Papers/arxiv_2210_12269/Strategies.lean`). (The $d = 0$ case is analyzed separately by the
  paper in `main.tex:478–486` and formalized in `EqualCounts.lean` and `Strategies.lean`.)

### 2. Printed coefficient of $x_1^3 x_2^2$ in $g_6(x_1, x_2)$ for $(3, 3, 2, 0)$ (`main.tex:386`)

- **Compiled statement**: In the worked Laurent-polynomial illustration for $(M, C, B, d) = (3, 3, 2, 0)$,
  `main.tex:386` prints
  $$g_6(x_1, x_2) = 619\,x_1^3 x_2^2 + 3353\,x_1^3 x_2 + 3353\,x_2^2 x_1^2 + 2284\,x_1^3 + 690\,x_1 x_2 + 164\,x_2^2 + 28\,x_2 + 4.$$
- **Discrepancy**: The coefficient of $x_1^3 x_2^2$ in $g_6 = T[P(x_1^{-1}, x_2^{-1}) f_5]$ is
  $1619$ rather than $619$ (a dropped leading digit `1`; the only contributing term from
  $f_5 = 1619\,x_1^3 x_2^3 + \cdots$ is $1619\,x_1^3 x_2^3 \cdot x_2^{-1}$). All other
  coefficients of $g_6$, including the constant term $4$ giving the solution count, are correct.
- **Formalized verification**: `Papers.arxiv_2210_12269.classic3320_g6_coeff_3_2` and
  `Papers.arxiv_2210_12269.classic3320_g6_coeff_3_2_ne_619`
  (`Papers/arxiv_2210_12269/PolynomialMethod.lean`), proved under standard Lean axioms.
