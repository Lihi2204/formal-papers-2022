# Feynman Checkers with Absorption

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mikhail Dmitriev, *Feynman Checkers with Absorption* (`arXiv:2204.07861v1`, Russian original: *Модель «шашки Фейнмана» с поглощением*, matching original labels , , , –, , and ).

## Source & Attribution

- **Title**: *Feynman Checkers with Absorption*
- **Author(s)**: Mikhail Dmitriev
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2204.07861 (`arXiv:2204.07861v1`); arXiv quant-ph (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, worked examples, intermediate lemmas, proposition, and theorems of `arXiv:2204.07861v1` (`article.tex`, originally written in Russian) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, isolated inside `namespace Papers.arxiv_2204_07861`.

Main formalized results:
1. **Model definition**: finite diagonal checker paths in $\mathbb{Z} \times \mathbb{Z}$, geometric right-angle turns, unrestricted amplitudes `a(x, t)` and probabilities `P(x, t)`, and absorption-avoiding (`bypass`) amplitudes `a(x, t \;\mathrm{bypass}\; x_0)` and probabilities `P(x, t \;\mathrm{bypass}\; x_0)` (`Defs.lean`, `Amplitudes.lean`).
2. **Path bijections near the origin (–, )**:
   - `bypassAmplitude_neg_one`: for $t > 2$, $a(-1, t \;\mathrm{bypass}\; {-1}) = \sqrt{2}\,a(0, t+1 \;\mathrm{bypass}\; 0)$.
   - `bypassAmplitude_two`: for $t > 2$, $a(2, t \;\mathrm{bypass}\; 2) = -i\,a(0, t \;\mathrm{bypass}\; 0)$.
   - `bypassAmplitude_three_recurrence`: for $t > 3$, $a(3, t \;\mathrm{bypass}\; 3) = \sqrt{2}\,a(2, t-1 \;\mathrm{bypass}\; 2) - i\,a(-1, t \;\mathrm{bypass}\; {-1})$.
   - `bypassAmplitude_three_eq`: for $t > 3$, $a(3, t \;\mathrm{bypass}\; 3) = -i\sqrt{2}\,a(0, t+1 \;\mathrm{bypass}\; 0) - i\sqrt{2}\,a(0, t-1 \;\mathrm{bypass}\; 0)$.
   Together with sharpness counterexamples at $t = 1, 2, 3$ (`PathBijections.lean`).
3. **Catalan recurrence and Ambainis et al. return theorem**:
   - `bypassAmplitude_zero_two_mul_recurrence`: for $n > 2$, $a(0, 2n \;\mathrm{bypass}\; 0) = -\frac{1}{\sqrt{2}} \sum_{j=2}^{n-2} a(0, 2(n-j)\;\mathrm{bypass}\;0)\, a(0, 2j\;\mathrm{bypass}\;0)$.
   - `ambainis_bypassAmplitude_zero` and `ambainis_theorem`: closed form for $a(0, t \;\mathrm{bypass}\; 0)$ ($t > 0$) in terms of central binomial coefficients / Catalan numbers and total return probability $\sum_{t=1}^\infty P(0, t \;\mathrm{bypass}\; 0) = 2/\pi$ (`CatalanRecurrence.lean`, `MainResult.lean`).
   - `hasSum_catalan_div_four_pow_sq` and `tsum_bypassProb_zero_nat_succ`: algebraic telescoping evaluation of $\sum_{k=0}^\infty (C_k / 4^k)^2 = 16/\pi - 4$ via Wallis's product (`CatalanSeries.lean`, `MainResult.lean`).
4. **Main absorption-probability theorem**:
   - `main_return_absorption_prob_eq`, `main_return_absorption_prob_int_eq`, and `main_return_absorption_prob_hasSum`:
     $$\sum_{t=1}^\infty P(3, t \;\mathrm{bypass}\; 3) = 2\sum_{t=1}^\infty P(-1, t \;\mathrm{bypass}\; {-1}) = \frac{8}{\pi} - 2.$$

## Formalization Notes

1. **First-return upper bound in the proof of Lemma  (`article.tex:313`, `arXiv:2204.07861v1`)**:
   - The proof prose at `article.tex:313` states that the index $j$ of an intersection $(1, 2j + 1)$ of a path $p$ from $(0, 0)$ to $(0, 2n)$ ($n > 2$) with the line $x = 1$ distinct from $(1, 1)$ ranges from $1$ to $n - 2$ ("Здесь $j$ может принимать значения от $1$ до $n - 2$"). Because the penultimate vertex of $p$ is $(1, 2n - 1) = (1, 2(n - 1) + 1)$, the index $j$ also takes the value $n - 1$ (as used later in the same proof at `article.tex:328` and `article.tex:334–338`, where the $j = 1$ and $j = n - 1$ terms cancel).
   - `Papers.arxiv_2204_07861.errata_first_return_upper_bound_counterexample` (`Errata.lean`) exhibits the explicit $n = 3$ path $(0, 0) \to (1, 1) \to (2, 2) \to (3, 3) \to (2, 4) \to (1, 5) \to (0, 6)$ in `bypassPaths 0 (2 * 3) 0` for which no $j \in [1, 3 - 2]$ satisfies $(1, 2j + 1) \in p$, and `Papers.arxiv_2204_07861.exists_return_index_in_Icc` (`Errata.lean`) proves the repaired bound $1 \le j \le n - 1$ for all $n \ge 2$.
2. **Entry `(0, 4)` in Figure  (`geogebra-export2222.png`, `article.tex:138–140`, `arXiv:2204.07861v1`)**:
   - Figure  displays $\frac{i}{2\sqrt{2}}$ in cell $(0, 4)$, whereas Definition  (with the unique admissible path $(0, 0) \to (1, 1) \to (2, 2) \to (1, 3) \to (0, 4)$ having one turn) and Theorem  ($k = 0$) give $a(0, 4 \;\mathrm{bypass}\; 0) = \frac{1}{2\sqrt{2}}$ (`Papers.arxiv_2204_07861.bypassAmplitude_zero_four` in `Amplitudes.lean`, and `Papers.arxiv_2204_07861.bypassAmplitude_zero_four_ne_imag` in `Errata.lean`; the probability $P(0, 4 \;\mathrm{bypass}\; 0) = \frac{1}{8}$ used at `article.tex:292` is unaffected).

## Module Map

| Source section (`article.tex`) | Lean module | Main formalized content |
| :--- | :--- | :--- |
| Model definition (L81–134, ) | [`Defs.lean`](Papers/arxiv_2204_07861/Defs.lean) | `IsCheckerStep`, `CheckerPath`, `IntVecOrthogonal`, `IsTurnIndex`, `IsTurnPoint`, `CheckerPath.turns`, `singletonPath`, `CheckerPath.snocStep`, `pathsFrom`, discrete IVT and parity |
| Model amplitudes & worked examples (L95–145, L292) | [`Amplitudes.lean`](Papers/arxiv_2204_07861/Amplitudes.lean) | `pathAmplitude`, `IsAdmissiblePath`, `amplitude`, `prob`, `IsBypassPath`, `bypassPaths`, `bypassAmplitude`, `bypassProb`, and small-time evaluations |
| Main result bijections (–, ) | [`PathBijections.lean`](Papers/arxiv_2204_07861/PathBijections.lean) | `bypassAmplitude_neg_one`, `bypassAmplitude_two`, `bypassAmplitude_three_recurrence`, `bypassAmplitude_three_eq`, and sharpness at $t = 1, 2, 3$ |
| Variations (,  part 1) | [`CatalanRecurrence.lean`](Papers/arxiv_2204_07861/CatalanRecurrence.lean) | `bypassAmplitude_zero_two_mul_recurrence`, `bypassAmplitude_zero_four_mul_add_four`, `ambainis_bypassAmplitude_zero`, `bypassProb_zero_four_mul_add_four` |
| Analytic series ( part 2, L157 & L362) | [`CatalanSeries.lean`](Papers/arxiv_2204_07861/CatalanSeries.lean) | `sum_range_catalan_div_four_pow_sq`, `hasSum_catalan_div_four_pow_sq`, `hasSum_two_div_pi_of_catalan_support`, time-domain splitting |
| Main theorem (,  part 2) | [`MainResult.lean`](Papers/arxiv_2204_07861/MainResult.lean) | `hasSum_bypassProb_zero_nat_succ`, `hasSum_bypassProb_neg_one_nat_succ`, `hasSum_bypassProb_three_nat_succ`, `main_return_absorption_prob_eq`, `main_return_absorption_prob_int_eq`, `ambainis_theorem` |
| Formalization notes (`article.tex:313`, `article.tex:138–140`) | [`Errata.lean`](Papers/arxiv_2204_07861/Errata.lean) | `errata_first_return_upper_bound_counterexample`, `exists_return_index_in_Icc`, `bypassAmplitude_zero_four_ne_imag` |
| Umbrella export | [`Papers/arxiv_2204_07861.lean`](Papers/arxiv_2204_07861/) | Publicly re-exports all modules of the formalization |
