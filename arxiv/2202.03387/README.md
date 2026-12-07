# `arxiv-2202.03387` Formalization Notes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Daniel Gandolfo and Michel Rouleux, *Generalized Pell-Fermat equations and Pascal triangle*
(`arXiv:2202.03387`, `Rama_bis.tex`).

The following discrepancies in the compiled source preprint are disproved and amended in
Lean 4:

1. **Non-strict triangle lattice point count for `(C2)` (`Rama_bis.tex:55-57`, Section 1b)**:
   The paper equates `(C2)` with the number of nonnegative integer points `(x₁, x₂)` satisfying
   `x₁ + x₂ ≤ n` being `2 * #{x₁ + x₂ ≤ m} + m`, which counts `(n + 2).choose 2` rather than
   `(n + 1).choose 2` (and `(m + 2).choose 2` rather than `m.choose 2`). At `(m, n) = (6, 8)` this
   gives `45 ≠ 2 * 28 + 6 = 62`. The strict counts `x₁ + x₂ < n` and `x₁ + x₂ < m - 1` recover
   `(C2)` exactly. Formalized in `Papers.arxiv_2202_03387.c2_triangle_le_erratum`
   (`TriangularPell.lean`).

2. **Unshifted tetrahedron lattice point count for `(C3)` (`Rama_bis.tex:72-75`, Section 1c)**:
   The paper states that `(C3)` equates the number of positive-coordinate integer points
   `x₁ + x₂ + x₃ ≤ n` to `2 * #{x₁ + x₂ + x₃ ≤ m} + (m + 1).choose 2`. Both the
   positive-coordinate interpretation (`n.choose 3`) and the nonnegative-coordinate
   interpretation (`(n + 3).choose 3`) fail already at `(m, n) = (1, 1)` (`0 ≠ 1` and `4 ≠ 9`).
   Shifting the upper bounds to `x₁ + x₂ + x₃ ≤ n + 2` and `x₁ + x₂ + x₃ ≤ m + 1` (with positive
   coordinates) yields an exact equivalence with `IsEqCkNat 3 m n`. Formalized in
   `Papers.arxiv_2202_03387.c3_tetrahedron_erratum` (`AsymptoticsAndModular.lean`).

3. **Unrestricted `m + 1 ∈ ℝ₊` validity domain in Proposition 3.1 (`Rama_bis.tex:207-210`, Section 3a)**:
   Proposition 3.1 states that for all `m + 1 ∈ ℝ₊`, equation `(3.2)` has a unique real root
   given by `(3.3)`. For `m = 0` (`m + 1 = 1 > 0`), the discriminant is positive (the square-root
   radicand in `B` is `-108 < 0`) and `(C3)` has three distinct real roots `n ∈ {-2, -1, 0}`; at
   `m = -1/4` (`m + 1 = 3/4 > 0`), the square-root radicand is negative and even the real-totalized
   expression `c3Sol (-1 / 4) - 1` fails `(C3)`. Under the sharp discriminant condition
   `4 < 27 * ((m + 1) - 3 * (m + 1)^2 + 2 * (m + 1)^3)^2` (which holds whenever `2 ≤ m + 1`),
   `(3.3)` holds uniquely. Formalized in `Papers.arxiv_2202_03387.prop3_1_radicand_neg_at_zero`,
   `prop3_1_three_roots_at_zero`, `prop3_1_formula_false_at_neg_quarter`, `prop3_1_repaired`, and
   `isEqC3_iff_eq_c3Sol_of_two_le` (`SimplicialRadicals.lean`).

4. **Printed coordinate typo `(22964, 460)` in Proposition 3.2 `(3.11)` (`Rama_bis.tex:271`, Section 3b)**:
   The fourth sequence `(3.11)` prints `(u, j) = ..., (22964, 460), ...`, which does not satisfy
   `u^2 = 8 * (2 * j - 1)^2 + 8`; the correct `α = 1` term is `(22964, 4060)`. (In addition,
   `(4, 1), (20, 4)` printed before `(3.8)`–`(3.11)` are the excluded small positive solutions of
   `(3.7)`, matching `α = 0` of `(3.10)` and `(3.11)`, whereas `(3.8)` and `(3.9)` evaluate at
   `α = 0` to `(4, 0)` and `(20, -3)` respectively.) Formalized in
   `Papers.arxiv_2202_03387.prop3_2_typo_counterexample`, `prop3_2_alpha_zero`, and
   `prop3_2_initial_terms` (`TriangularPell.lean`).

5. **Unrestricted `u ∈ ℝ₊` uniqueness and positivity in Proposition 3.3 (`Rama_bis.tex:319-324`, Section 3d)**:
   Proposition 3.3 states that `(3.17)` has a unique solution `v ∈ ℝ₊` given by `(3.18)` for every
   `u ∈ ℝ₊`. At `u = 1 > 0` (and `u = 25`), the square-root radicand in `B` is negative and `(3.17)`
   admits multiple positive solutions `v = 4` and `v = 16`. Under the sharp discriminant threshold
   `143982592 < (2885 + 27 * u * (259 + (-35 + u) * u))^2` (satisfied in particular for all
   `26 ≤ u`), `(3.17)` has a unique real (and positive for `26 ≤ u`) root given by `(3.18)`.
   Formalized in `Papers.arxiv_2202_03387.prop3_3_counterexample`, `prop3_3_radicand_neg_at_25`,
   `prop3_3_repaired`, and `prop3_3_pos_unique_of_26_le` (`SimplicialRadicals.lean`).

6. **Inaccurate polynomial coefficients in `(Q14)` / `(4.10)` (`Rama_bis.tex:360-362`, Section 4)**:
   The paper writes `4(2m + 3/2)^4 + 106(2m + 3/2)^2 + 2772(2m + 3/2) + 23409/4` (and keeps
   `+ 23409/4` in `(4.10)` after subtracting `9`), which disagrees with `(Q14)`. The exact RHS in
   `z = 2m + 3/2` is `4 z^4 - 22 z^2 + 12 z + 45/4` (yielding `+ 9/4` in `(4.10)`). Disproved and
   repaired (with universal non-integrality for `m + 2 = k ∓ 1/4`) in
   `Papers.arxiv_2202_03387.q14_paper_formula_false`, `isEqQ14_iff_repaired`,
   `isEqQ14_iff_four_ten_sub`, `isEqQ14_iff_four_ten_add`, `isEqQ14_no_int_sub`, and
   `isEqQ14_no_int_add` (`Defs.lean`, `SimplicialRadicals.lean`).

7. **Inaccurate constant term in `(Q34)` / `(4.11)` (`Rama_bis.tex:369-371`, Section 4)**:
   The paper prints constant term `-27/8` inside `4[...]` (producing `-81` in `(4.11)`), whereas the
   exact constant term is `+45/16` (producing `-63/2` in `(4.11)`). Disproved and repaired (with
   universal non-integrality for `m + 2 = k ± 1/4`) in
   `Papers.arxiv_2202_03387.q34_paper_formula_false`, `isEqQ34_iff_repaired`,
   `isEqQ34_iff_four_eleven_add`, `isEqQ34_iff_four_eleven_sub`, `isEqQ34_no_int_add`, and
   `isEqQ34_no_int_sub` (`Defs.lean`, `SimplicialRadicals.lean`).

8. **Index-shift typo `m + 8 = k ± 1/4` in `(Q36)` / `(4.12)` (`Rama_bis.tex:382-384`, Section 4)**:
   The text writes `m + 8 = k ± 1/4` before writing `2m + 8 - 7/2 = 2k - 3`, which gives
   `2k - 7 ± 1/2` rather than `2k - 3`. The shift matching `(Q36)` (`{m + 4 \choose ...}`) and
   `(4.12)` is `m + 4 = k + 1/4` (with `m + 4 = k - 1/4` giving `2k - 4`). Disproved and repaired
   in `Papers.arxiv_2202_03387.q36_index_shift_counterexample`, `isEqQ36_iff_four_twelve`,
   `isEqQ36_iff_four_twelve_sub`, `isEqQ36_no_int_add`, and `isEqQ36_no_int_sub` (`Defs.lean`,
   `SimplicialRadicals.lean`).

9. **Printed modulus typo `\mathbf{F}_3` for `\mathbf{F}_5` (`Rama_bis.tex:413-414`, Section 5)**:
   In the mod-`5` analysis of `(C4)`, lines 413–414 print `\mathbf{F}_3` twice where `\mathbf{F}_5`
   is intended (over `ZMod 3`, `polyP4 x y = 0` holds identically, and `(0, 4)` is an `F_5`
   residue class). Verified in `Papers.arxiv_2202_03387.c4_mod5_classification` and
   `c4_mod3_typo_all` (`AsymptoticsAndModular.lean`).

10. **Printed convergent typo `19/22` in Appendix `(A.1)` (`Rama_bis.tex:462`)**:
    The 4th continued-fraction convergent of `2^{2/3}` (`[1; 1, 1, 2, 2, ...]`) is printed as
    `19/22` instead of `19/12` (and `19/22` is not even a Diophantine approximation to `2^{2/3}`).
    Formalized in `Papers.arxiv_2202_03387.appendix_A1_two_two_thirds`
    (`AsymptoticsAndModular.lean`).

11. **Swapped `(x, y)` coordinates for `Q_2` in Appendix `(A.2)` (`Rama_bis.tex:475`)**:
    The table prints `Q_2(x, y) = x^2 - 3y^2 + 2` with `x = 2n + 1`, `y = 4m + 1`, swapping the
    variables relative to `(2.3)` (`(4m + 1)^2 - 3(2n + 1)^2 + 2 = 0`). Disproved at
    `(m, n) = (9/2, 5)` and verified with `(4m + 1, 2n + 1)` in
    `Papers.arxiv_2202_03387.appendix_A2_q2_swap_counterexample` and `appendix_A2_curves`
    (`AsymptoticsAndModular.lean`). (Note also that relative to Section 3's `(Ck)`, `(A.2)` shifts
    `(m, n)` to `(m - (k - 2), n - (k - 2))` for `P_k` (`k = 3..6`), i.e., `(m - 1, n - 1)` for
    `P_3`, `(m - 2, n - 2)` for `P_4`, `(m - 3, n - 3)` for `P_5`, and `(m - 4, n - 4)` for `P_6`.)

12. **Nontrivial `(C6)` solution count in `n ≤ 10^8` (`Rama_bis.tex:310-312`, Section 3d)**:
    After excluding `(m, n) = (0, 0)` and `(1, 1)`, the text announces "at least 2 non-trivial
    solutions in the range `n ≤ 10^8`" (whereas lines 76, 326–328, and 402–403 record only
    `(m, n) = (10, 11)` alongside the excluded `(1, 1)`). Over the full range `2 ≤ n ≤ 10^8`,
    `(m, n) = (10, 11)` is the unique integer solution, and there are no half-integer solutions
    for `n ≤ 10^8`. Formalized in `Papers.arxiv_2202_03387.c6_nontrivial_unique_le`,
    `c6_bounded_solutions_n_le`, and `c6_no_half_solution_le` (`BoundedSearches.lean`).

## Source & Attribution

- **Title**: *Generalized Pell-Fermat equations and Pascal triangle*
- **Author(s)**: Daniel Gandolfo, Michel Rouleux
- **Copyright**: Copyright © 2022 Daniel Gandolfo, Michel Rouleux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.03387 (`arXiv:2202.03387v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a faithful Lean 4 formalization of Daniel Gandolfo and Michel Rouleux,
*Generalized Pell-Fermat equations and Pascal triangle* (`arXiv:2202.03387`, English LaTeX
source `Rama_bis.tex`).

Every definition, algebraic reduction, Pell-Fermat classification, Cardano radical solution,
bounded search (`n ≤ 10^8`, `v ≤ 10^8`), asymptotic Diophantine approximation bound, modular
reduction, asymmetric Pascal triangle bound, and Appendix check is formalized with zero `sorry`s.

## Module Map

- `Papers/arxiv_2202_03387.lean`: Root re-export umbrella for the paper formalization.
- `Papers/arxiv_2202_03387/Defs.lean`: Asymmetric Pascal binomial coefficients `asymChoose` and
  their Pascal recurrence; simplicial median and quartile equations `(C2)`–`(C6)`, `(Q1)`, `(Q3)`,
  `(Q13)`–`(Q36)` (`IsEqCkNat`, `IsEqC2`–`IsEqC6`, `IsEqQ1`, `IsEqQ3`, `IsEqQ13`–`IsEqQ36`);
  Appendix `(A.2)` curve polynomials `polyP2`–`polyP6`, `polyQ2`, and `polyC6Reduced` with parity
  and unmixed-degree properties (`polyP_parity`, `polyP_unmixed_degree`); Diophantine
  approximation predicate `(2.2)` (`IsDiophantineApprox`); recurrences `c2Pair`/`c2N`/`c2M` and
  `q3Pair`/`q3X`/`q3Y`; and exact algebraic equivalence reductions.
- `Papers/arxiv_2202_03387/TriangularPell.lean`: Section 1b cumulant sum and triangle lattice
  identities (`house_of_ramanujan_sum_iff`, `triangle_card_eq_choose`, `c2_triangle_le_erratum`);
  Section 2 exact solutions of `(Q1)` (`isEqQ1_iff_branches`, `isEqQ1_nat`) and `(C2)` via
  `PaperLib.NumberTheory.Zsqrtd.SignedPell` (`c2_pos_iff`, `c2_pos_existsUnique`,
  `c2N_real_eq`, `c2M_real_eq`, `c2_first_ten_pairs`, `c2_diophantine_approx`); Proposition 2.1
  complete solution and bounded completeness for `(Q3)` (`q3_pell_pos_iff`, `prop2_1_bounded`,
  `q3_nontrivial_eleven_couples`, `q3Pair_isBigO_two_five`, `q3Pair_isBigO_two_six`); and
  Section 3b `(C4)` Pell sequences Proposition 3.2 (`c4Seq1`–`c4Seq4`, `c4_pell_complete_3_7`,
  `prop3_2_typo_counterexample`, `c4Gen_pos_iff`, `eq3_14_no_int_solutions`).
- `Papers/arxiv_2202_03387/SimplicialRadicals.lean`: Section 3a Proposition 3.1 Cardano radical
  resolutions for `(C3)` (`c3Sol`, `c3HalfSol`) via `PaperLib.Analysis.Real.CardanoCubic`,
  counterexamples on `m + 1 > 0` (`prop3_1_radicand_neg_at_zero`,
  `prop3_1_three_roots_at_zero`, `prop3_1_formula_false_at_neg_quarter`), and sharp repaired
  resolutions (`prop3_1_repaired`, `isEqC3_iff_eq_c3Sol_of_two_le`, `isEqC3_half_of_one_le`,
  `c3HalfSol_inverse_check`); Section 3d Proposition 3.3 for `(C6)` (`c6Sol`,
  `prop3_3_counterexample`, `prop3_3_radicand_neg_at_25`, `prop3_3_repaired`,
  `prop3_3_pos_unique_of_26_le`); and Section 4 Proposition 4.1 (deriving and proving the explicit
  Cardano formulas `q13Sol` and `q33Sol` left as `(...)` at `Rama_bis.tex:352`), repaired
  reductions for `(Q14)`, `(Q34)`, `(Q36)` (`q14_paper_formula_false`, `q34_paper_formula_false`,
  `q36_index_shift_counterexample`), and universal non-integrality theorems.
- `Papers/arxiv_2202_03387/BoundedSearches.lean`: Certified continued-fraction mediant and
  Worley-bound elimination engine plus Pell descent proving all `n ≤ 10^8` and `v ≤ 10^8`
  search claims rigorously without `native_decide`: `c3_no_nat_solution_le`,
  `c3_no_half_solution_le`, `c4_no_nat_solution_le`, `c4_no_half_solution`,
  `c5_no_nat_solution_le`, `c5_no_half_solution_le`, `c6_bounded_solutions_n_le`,
  `c6_nontrivial_unique_le`, `c6_no_half_solution_le`, `c6_bounded_solutions`,
  `c6_bounded_pos_solutions`, `c6_bounded_any_squares`, and `c6_bounded_half_no_solution`.
- `Papers/arxiv_2202_03387/AsymptoticsAndModular.lean`: Section 1 Pascal row/diagonal/column
  growth and asymmetric Pascal `IsBigO` bounds (`binomial_sum_two_pow`, `pascal_diag_fib`,
  `pascal_column_isBigO`, `asymChoose_isBigO`, `asymChoose_sub_choose_isBigO`,
  `c3_tetrahedron_erratum`); irrationality proofs for `4^(1/3)`, `2^(2/3)`, `2^(1/3)`, `2^(5/4)`,
  `2^(4/5)`, `2^(1/6)`, `(4/3)^(1/6)`; infinite Diophantine quasi-solution sequences and `IsBigO`
  bounds for `(C3)`–`(C6)` and `(Q36)` plus explicit tables; Section 5 modular reductions in
  `ZMod 3`, `ZMod 5`, `ZMod 7`; Section 6 Proposition 5.1 (`prop5_1_c2`, `prop5_1_c3`); Appendix
  `(A.1)` continued-fraction convergent verifications (including the blank `(4/3)^(1/6)` entry)
  and `(A.2)` algebraic curve checks; and `isEqCk_trivial_pairs` /
  `eq3_14_half_quadratic_isSquare`.

## Notes on Formalization Notes & Minor Typos

- Mathematical claims and printed formulas in `Rama_bis.tex` that fail under all stated
  hypotheses—together with their verified counterexamples and adjusted formulations—are documented in
  `## Formalization Notes`.
- In Section 2 (`Rama_bis.tex:173–177`), the text announces "the 12 first couples" for `(Q3)` and
  lists 11 nontrivial pairs (`4.5; ...; 2493270`); all 11 nontrivial pairs are verified in
  `q3_nontrivial_eleven_couples` alongside the initial `(0, 0)` and `(1, 1)` pairs in
  `q3_trivial_couples`.
- In Section 4 (`Rama_bis.tex:352`), Proposition 4.1 omits the explicit radical formulas with
  `(\dots)`; our formalization supplies and proves the explicit Cardano expressions `q13Sol` and
  `q33Sol` in `prop4_1_q13` and `prop4_1_q33`.
- In Section 6 (`Rama_bis.tex:450–452`), Proposition 5.1 is numbered `5.1` (following Section 5)
  and cites `(2.2)` where the `(C2)` sequence `(2.1)` is intended; in Appendix `(A.1)`
  (`Rama_bis.tex:466`), `(4/3)^{1/6}=` is left blank and is filled in by
  `appendix_A1_four_thirds_one_sixth`.
- In Section 1c (`Rama_bis.tex:76`), the authors conjecture ("Our guess is...") that `(C3)`, `(C4)`,
  and `(C5)` admit no solutions with `m, n ≥ 2` and `(C6)` has only `(10, 11)` in that range;
  these open full-range Diophantine questions are verified unconditionally for `n ≤ 10^8` (and
  also `v ≤ 10^8` for `(3.17)` square solutions) in `BoundedSearches.lean`.
