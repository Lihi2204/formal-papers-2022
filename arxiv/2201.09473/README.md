# Delay reductions of the two-dimensional Toda lattice equation (`arXiv:2201.09473v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Delay reductions of the two-dimensional Toda lattice equation*
- **Author(s)**: Aika Tsunematsu, Kenta Nakata, Yuta Tanaka, Ken-ichi Maruno
- **Copyright**: Copyright © 2022 Aika Tsunematsu, Kenta Nakata, Yuta Tanaka, Ken-ichi Maruno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.09473 (`arXiv:2201.09473v1`); arXiv nlin.SI (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all definitions, differential and Hirota bilinear transformations, delay reductions, and multi-soliton Gram determinant solutions presented in Section 2 of Tsunematsu, Nakata, Tanaka, and Maruno (`arXiv:2201.09473v1`, equations (1)–(45)), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Two-Dimensional Toda Lattice (2DTL) & Hirota Bilinear Form** (`HirotaBilinear.lean`, eqs. (1)–(6), (18)–(21)):
   - Defines Hirota's bilinear operator $D_x^m D_y^n f \cdot g = (\partial_x - \partial_{x'})^m (\partial_y - \partial_{y'})^n f(x,y) g(x',y')|_{x=x',y=y'}$, proves the self-bilinear second-derivative identities for $D_x D_y (f \cdot f)$, $D_x^2 (f \cdot f)$, and $D_y^2 (f \cdot f)$, and establishes the dependent-variable transformations between the nonlinear $V_n$, $r_n$, and $u_n$ formulations and the Hirota bilinear equation in both characteristic coordinates $(x, y)$ and wave coordinates $(t, s)$ via $x = (t + s)/2$, $y = (t - s)/2$.
2. **Gram Determinant $N$-Soliton Solutions of the 2DTL Equation** (`GramSoliton2DTL.lean`, eqs. (7), (22)):
   - Proves the algebraic Sylvester/Jacobi rank-1 and rank-2 determinant perturbation identities over arbitrary commutative rings, establishes the equivalence between the symmetric and column-factored Gram matrices, verifies Hirota's bilinear 2DTL equation for the $N$-soliton determinant $\tau_n(x, y)$ (and $\tau_n(t, s)$), and proves global strict positivity $\tau_n \ge 1 > 0$ on ordered wave-number regimes via principal-minor expansion and Cauchy determinant positivity.
3. **Three Integrable Delay Reductions of the 2DTL Equation** (`DelayReduction2DTL.lean`, eqs. (8)–(17), (23)–(37)):
   - Formalizes Delay Reduction I ($V_n(x, y) = w(x + h n, y)$ with $\log p_i - \log q_i = h(p_i - q_i)$), Delay Reduction II ($V_n(t, s) = w(t + h n, s)$ with $\log p_i - \log q_i = \frac{h}{2}(p_i - p_i^{-1} - q_i + q_i^{-1})$), and Delay Reduction III ($V_n(t, s) = w(t + h_1 n, s + h_2 n)$ with $\log p_i - \log q_i = \frac{h_1}{2}(p_i - p_i^{-1} - q_i + q_i^{-1}) + \frac{h_2}{2}(p_i + p_i^{-1} - q_i - q_i^{-1})$), proves their nonlinear/bilinear equivalences and $N$-soliton Gram determinant solutions, and verifies the $h_2 = 0$ and $h_1 = 0$ specializations.
4. **Reduction to the Delay One-Dimensional Toda Lattice (1DTL)** (`DelayReduction1DTL.lean`, eqs. (38)–(45)):
   - Formalizes the $s$-independent reduction of Delay Reduction II to the delay 1DTL equation, proves that only the 1-soliton solution survives under $q_j = 1/p_j$ for $h \ne 0$ (no $N \ge 2$ solution exists for any injective $p$, and any general $N \ge 1$ reciprocal determinant collapses identically to a 1-soliton), establishes the 1-soliton solution theorem under $2 \log p_1 = h(p_1 - p_1^{-1})$, and provides constructive joint-satisfiability witnesses for both the 1-soliton delay 1DTL solution ($N = 1$) and 2-soliton delay 2DTL solutions ($N = 2$) for Delay Reductions I, II, and III.

## Module Map

- `Papers/arxiv_2201_09473/HirotaBilinear.lean` — Differential operators, Hirota's $D$-operator, and 2DTL equations in $(x, y)$ and $(t, s)$ coordinates (eqs. (1)–(6), (18)–(21)).
- `Papers/arxiv_2201_09473/GramSoliton2DTL.lean` — Rank-1/rank-2 determinant perturbation identities, Cauchy-minor positivity, and Gram determinant $N$-soliton solutions of the 2DTL equation (eqs. (7), (22)).
- `Papers/arxiv_2201_09473/DelayReduction2DTL.lean` — Delay Reductions I, II, and III of the 2DTL equation and their $N$-soliton Gram determinant solutions (eqs. (8)–(17), (23)–(37)).
- `Papers/arxiv_2201_09473/DelayReduction1DTL.lean` — Delay 1DTL reduction, surviving 1-soliton solution under $q_1 = 1/p_1$ and $2 \log p_1 = h(p_1 - p_1^{-1})$, and constructive $N = 1$ and $N = 2$ soliton witnesses (eqs. (38)–(45)).

## Formalization Notes

- **Wave-coordinate derivative notation in eqs. (20)–(21)**: In the source preprint (`arXiv:2201.09473v1`), eqs. (20) and (21) print $\partial^2 / \partial y^2$ in place of $\partial^2 / \partial s^2$, a routine typographical slip relative to the wave coordinates $(t, s)$ used in eqs. (18)–(19) and (22). The formalization (`HirotaBilinear.lean`) uses the intended wave operator $\partial^2 / \partial t^2 - \partial^2 / \partial s^2$ (`dAlembertian`).
- **Explicit smoothness, positivity, and non-resonance conventions**: Standard analytic regularity (`Smooth2D` / `Smooth1D`, i.e., $C^\infty$) and strict positivity ($1 + V_n > 0$, $\tau_n > 0$, $f > 0$) required for the logarithmic dependent-variable transformations and Hirota bilinear identities are stated explicitly as hypotheses. In the $N$-soliton parameter structure (`SolitonParams N`), the non-resonance condition $p_i \ne q_j$ (for all $1 \le i, j \le N$) is likewise stated explicitly so that all Cauchy-type denominators $p_i - q_j$ are nonzero.
- **Global positivity via ordered wave numbers (`OrderedWaveNumbers`)**: To discharge global strict positivity $\tau_n > 0$ (and $f > 0$) unconditionally for arbitrary $N$-soliton Gram determinants, the formalization introduces the ordered wave-number regime `SolitonParams.OrderedWaveNumbers` ($p_1 < \dots < p_N$, $q_1 > \dots > q_N$, and $q_j < p_i$ for all $i, j$), under which principal-minor expansion and Cauchy determinant positivity prove $\tau_n \ge 1 > 0$ everywhere. For the surviving 1-soliton delay 1DTL solution, the condition $1 < p_1$ similarly guarantees $f(z) > 1 > 0$.
