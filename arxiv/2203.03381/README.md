# On a variant of the happy numbers and their generalizations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luca Onnis, *On a variant of the happy numbers and their generalizations* (`arXiv:2203.03381v1`, `math.GM`, 2022), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Lemma 1 (Section 2, `main.tex` line 80) — 1-step boundary case and unproved binary-square step**:
   - *Paper statement*: "Let $k$ be a term of the sequence, then the second last iteration is a number of the form $10^{2h}$ where $h \in \mathbb{N}$."
   - *Discrepancy 1 (1-step boundary case)*: When $k$ converges to $1$ in a single step (`stepsToOne 2 k = 1`), the penultimate iterate is $k$ itself, which need only have decimal digits in $\{0, 1\}$ and need not be of the form $10^{2h}$. In [`Lemma1.lean`](Papers/arxiv_2203_03381/Lemma1.lean), `stepsToOne_eleven` and `eleven_ne_ten_pow_two_mul` prove `stepsToOne 2 11 = 1` and `11 ≠ 10 ^ (2 * h)` for all `h : ℕ`; likewise `stepsToOne_ten` and `ten_ne_ten_pow_two_mul` prove `stepsToOne 2 10 = 1` and `10 ≠ 10 ^ (2 * h)` for all `h : ℕ`. Restricting to `2 ≤ stepsToOne 2 k` (`penultimate_eq_ten_pow_two_mul`) ensures the penultimate iterate is the output of `variantStep`, hence a positive perfect square.
   - *Discrepancy 2 (open binary-square problem)*: In the proof of Lemma 1 (`main.tex` lines 108–183), after ruling out small moduli such as $101 \pmod{1000}$, the text explicitly remarks that *"it remains an open problem to understand if such number can exist"* (referring to a positive perfect square with digits in $\{0, 1\}$ other than powers of $10$). Accordingly, [`penultimate_eq_ten_pow_two_mul`](Papers/arxiv_2203_03381/Lemma1.lean) is formalized conditionally on `BinarySquareConjecture`, whereas the unconditional penultimate binary-digit property is proved in [`hasBinaryDigits_penultimate`](Papers/arxiv_2203_03381/Lemma1.lean).

2. **Theorem 1 (Section 4, `main.tex` line 233) and its proof (`main.tex` lines 235–246)**:
   - *Paper statement*: "Let $k$ be a term of the sequence, then it converges to 1 in a number of steps less than or equal to 3." The proof opens with: "First of all note that theorem 1 is true if and only if the fourth last iteration is not a perfect square."
   - *Explicit `Conjecture 1` hypothesis*: Although the statement header of Theorem 1 does not repeat `Conjecture 1`, the paper's proof explicitly assumes `Conjecture 1` (`main.tex` lines 240 and 246). Accordingly, [`theorem1_of_conjecture1`](Papers/arxiv_2203_03381/Theorem1.lean) takes `Conjecture1` as an explicit hypothesis.
   - *Fourth-last iterate equivalence (`3 ≤ stepsToOne 2 k` vs. `4 ≤ stepsToOne 2 k`)*: For $k$ with `stepsToOne 2 k = 3`, the fourth-last iterate is the starting number $k$ itself (`variantStep^[0] k = k`). The implication from Theorem 1 (`stepsToOne 2 k ≤ 3`) to "the fourth-last iterate is not a perfect square" holds for all `3 ≤ stepsToOne 2 k` under `Conjecture1` ([`theorem1_iff_fourth_last_not_square`](Papers/arxiv_2203_03381/Theorem1.lean)), and unconditionally when restricted to `4 ≤ stepsToOne 2 k` ([`theorem1_iff_fourth_last_not_square_of_four_le`](Papers/arxiv_2203_03381/Theorem1.lean)).

3. **Finite tables `S₃(1000)`, `S₄(1000)`, and `S₅(1000)` (Section 5.1, `main.tex` lines 351–396)**:
   - *Paper statement*: The Mathematica listings compute terms in `[1, 1000]` using `FixedPoint[..., #, 10]` (a 10-step cutoff) and conjecture (`main.tex` line 374) that every term of $S_3$ reaches $1$ in at most $10$ steps.
   - *Formalization note*: Membership of all listed elements (`186` for $S_3(1000)$, `23` for $S_4(1000)$ and $S_5(1000)$) is proved unconditionally in [`Generalizations.lean`](Papers/arxiv_2203_03381/Generalizations.lean). Exact equality `variantSeqFinset 3 1000 = seq3List1000.toFinset` is proved conditionally on `ExponentThreeTenStepConjecture` ([`variantSeqFinset_three_1000`](Papers/arxiv_2203_03381/Generalizations.lean)), and exact `2`-step bounded-horizon equalities on `[1, 1000]` are proved unconditionally for $e = 4, 5$ ([`filter_reachesOneWithin_four_2_1000`](Papers/arxiv_2203_03381/Generalizations.lean), [`filter_reachesOneWithin_five_2_1000`](Papers/arxiv_2203_03381/Generalizations.lean)).

## Source & Attribution

- **Title**: *On a variant of the happy numbers and their generalizations*
- **Author(s)**: Luca Onnis
- **Copyright**: Copyright © 2022 Luca Onnis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.03381 (`arXiv:2203.03381v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

All formalized claims are checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no extra axioms. Several results in the paper depend on explicit open problems or heuristic/computational hypotheses, which are faithfully parameterized as `Prop` hypotheses rather than assumed unconditionally:

- **Lemma 1 (`penultimate_eq_ten_pow_two_mul`)**: conditional on `BinarySquareConjecture` (every positive square with decimal digits in `{0, 1}` is an even power of `10`) and `2 ≤ stepsToOne 2 k` (see `## Formalization Notes` for `stepsToOne 2 k = 1`, e.g., `k = 11` and `k = 10`).
- **Conjecture 1 & Theorem 1 (`square_stepsToOne_le_two_of_conjecture1`, `square_variantHappy_classification`, `theorem1_of_conjecture1`, `theorem1_iff_fourth_last_not_square`)**: conditional on `Conjecture1` (and `BinarySquareConjecture` for the full square classification).
- **Section 5 conjectures & finite tables up to `1000`**: the six open conjectures (`NoFourOrEightInThreeStepSecondIterate`, `SevenSmoothBalancedSquareConjecture`, `NoDigitNineInVariantHappyConjecture`, `CardS2LeCardS3Conjecture`, `ExponentThreeTenStepConjecture`, `LargeExponentTwoStepConjecture`) are defined as explicit `Prop` statements. For exponent `2`, `S₂(1000)` (`44` terms) is proved unconditionally; for exponents `3`, `4`, and `5`, membership of all listed terms (`186` for `S₃(1000)`, `23` for `S₄(1000)` and `S₅(1000)`) and `|S₂(1000)| ≤ |S₃(1000)|` are proved unconditionally, while exact equality with `variantSeqFinset 3 1000` is proved under `ExponentThreeTenStepConjecture`, and exact bounded-horizon equality on `[1, 1000]` within `2` steps is proved unconditionally for `e = 4, 5` (`filter_reachesOneWithin_four_2_1000`, `filter_reachesOneWithin_five_2_1000`, `filter_reachesOneWithin_four_eq_five_1000`).
- **Non-theorem remarks**: the heuristic probability estimate `1 / (sqrt 5 * 10) ^ n` (Section 2) and Wolfram Mathematica listings are computational/heuristic remarks rather than mathematical theorems and are omitted.

## Module Map

- `Papers/arxiv_2203_03381/Basic.lean`: Section 1 definitions (`happyStep`, `IsHappyNumber`, `nonzeroDigitProd`, `variantStep`, `powVariantStep`, `IsVariantHappy`, `IsPowVariantHappy`, `stepsToOne`, `variantSeqSet`, `variantSeqFinset`, `HasBinaryDigits`, `IsSevenSmooth`, `digitCount`, `reachesOneWithin`), digit insertion/permutation invariance, `10 ^ k` convergence, and introductory examples (`7`, `375`, `4`).
- `Papers/arxiv_2203_03381/Lemma1.lean`: Section 2 binary-digit penultimate property, `7`-smoothness, modular constraints (`mod 10`, `mod 100`, `mod 1000`, `mod 9`), `BinarySquareConjecture`, conditional `10 ^ (2 * h)` penultimate form, 1-step boundary counterexamples (`11`, `10`), `mod 10 ^ 9` periodicity, and the `5,643,470`-digit length proof for `9 ^ 10 * 49 ^ 3338938`.
- `Papers/arxiv_2203_03381/Theorem1.lean`: Sections 3–4 (`Conjecture1`, conditional square classification, example `7152`, `theorem1_of_conjecture1`, and fourth-last-iterate equivalences).
- `Papers/arxiv_2203_03381/Generalizations.lean`: Sections 5–5.1 open conjectures, arbitrary-exponent digit invariance, finite classifications up to `1000` (`S₂(1000)`, `S₃(1000)`, `S₄(1000)`, `S₅(1000)`), and exponent-`3` trajectories of `4` and `217`.
