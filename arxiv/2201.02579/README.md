# Formalization of `arxiv-2201.02579`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Source: Jerad Ipsen, Sudipta Mallik, *Incidence and Laplacian matrices of wheel graphs and their inverses*, `arXiv:2201.02579v2` (January 2022).

## Source & Attribution

- **Title**: *Incidence and Laplacian matrices of wheel graphs and their inverses*
- **Author(s)**: Jerad Ipsen, Sudipta Mallik
- **Copyright**: Copyright © 2022 Jerad Ipsen, Sudipta Mallik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.02579v2 (`arXiv:2201.02579v2`); arXiv math.CO (January 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, corollaries, and concrete $W_6$ examples in `main.tex` inside `namespace Papers.arxiv_2201_02579`. All proofs are complete and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

All theorems are stated using canonical shared carriers:
- `SimpleGraph.wheelGraph` (`PaperLib.Combinatorics.FailedZeroForcing.Products`)
- `SimpleGraph.incMatrix` (`Mathlib.Combinatorics.SimpleGraph.IncMatrix`), `SimpleGraph.lapMatrix`, `SimpleGraph.degMatrix`, and `SimpleGraph.adjMatrix` (`Mathlib.Combinatorics.SimpleGraph.LapMatrix`)
- `Matrix.rowCirculant` (`PaperLib.LinearAlgebra.Matrix.CirculantSpectral`) and `Matrix.IsRowCirculant` (`PaperLib.Combinatorics.HadamardMatrix.BackCirculant`)
- `Matrix.pinv` and `Matrix.IsMoorePenroseInverse` (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`)

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2201_02579/Circulant.lean` | Proposition 1.1(a)–(d), strict diagonal dominance for `circ(3, ±1, 0, …, 0, ±1)`, Theorem 2.4 (Searle's Theorem 1), Corollary 2.5, Corollary 3.3 |
| `Papers/arxiv_2201_02579/WheelGraph.lean` | Canonical vertex/edge equivalences for `SimpleGraph.wheelGraph`, block matrices $M, Q, N, L$, exact identifications with `SimpleGraph.incMatrix`, `degMatrix + adjMatrix`, and `SimpleGraph.lapMatrix`, and $Q = MM^T$, $L = NN^T$ |
| `Papers/arxiv_2201_02579/SignlessLaplacian.lean` | Theorem 2.1 ($M^+$), Corollary 2.2, Corollary 2.6 (closed-form $X$), Corollary 2.7 (closed-form $Y$), Theorem 2.8 ($Q^+$ and canonical `wheelGraph` form) |
| `Papers/arxiv_2201_02579/Laplacian.lean` | Theorem 3.1 ($N^+$), Corollary 3.4 (closed-form $X$), Corollary 3.5 (closed-form $Y$), Theorem 3.6 ($L^+$ and canonical `wheelGraph` form) |
| `Papers/arxiv_2201_02579/Examples.lean` | Concrete $W_6$ verifications: Example 2.3 ($M, M^+$), Example 2.9 ($Q, Q^+$), Example 3.2 ($N, N^+$), Example 3.7 ($L, L^+$) |
| `Papers/arxiv_2201_02579.lean` | Umbrella module re-exporting all submodules |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2201_02579.*`) |
|---|---|
| Proposition 1.1 (L86–93) | `prop_1_1_a`, `prop_1_1_b`, `prop_1_1_c`, `prop_1_1_d` |
| Theorem 2.1 (L110–124) | `theorem_2_1` |
| Corollary 2.2 (L238–240) | `corollary_2_2` |
| Example 2.3 (Figure 1, L242–295) | `example_2_3_eq_wheelIncMatrix`, `example_2_3_pinv`, `example_2_3_pinv_eq` |
| Theorem 2.4 (L299–308) | `searle_tridiag_circulant_inv_ge_three`, `theorem_2_4` |
| Corollary 2.5 (L310–316) | `inv_circTridiag_three_one_one_ge_three`, `corollary_2_5` |
| Corollary 2.6 (L334–338) | `corollary_2_6` |
| Corollary 2.7 (L358–366) | `corollary_2_7` |
| Theorem 2.8 (L419–434) | `theorem_2_8`, `theorem_2_8_wheelGraph` |
| Example 2.9 (L522–542) | `example_2_9_eq_wheelSignlessLaplacian`, `example_2_9_pinv`, `example_2_9_pinv_eq` |
| Theorem 3.1 (L562–576) | `theorem_3_1` |
| Example 3.2 (Figure 2, L734–787) | `example_3_2_eq_wheelOrientIncMatrix`, `example_3_2_pinv`, `example_3_2_pinv_eq` |
| Corollary 3.3 (L791–797) | `inv_circTridiag_three_neg_one_ge_three`, `corollary_3_3` |
| Corollary 3.4 (L815–819) | `corollary_3_4` |
| Corollary 3.5 (L838–845) | `corollary_3_5` |
| Theorem 3.6 (L890–907) | `theorem_3_6`, `theorem_3_6_wheelGraph` |
| Example 3.7 (L978–999) | `example_3_7_eq_wheelLaplacian`, `example_3_7_pinv`, `example_3_7_pinv_eq` |

## Formalization Notes

- **Explicit $c \neq 0$ domain hypothesis in Theorem 2.4 (`searle_tridiag_circulant_inv_ge_three` / `theorem_2_4`)**: In `main.tex`, Theorem 2.4 (citing Searle's Theorem 1) explicitly states $a^2 > 4bc$ and $b \neq 0$ while leaving $c \neq 0$ implicit, even though the roots $z_1, z_2 = (-a \pm \sqrt{a^2 - 4bc})/(2c)$ divide by $2c$. Both `searle_tridiag_circulant_inv_ge_three` and `theorem_2_4` add the explicit hypothesis `hc : c ≠ 0` so that the root formula is well-defined.
- **Positive-order `[NeZero n]` convention in Proposition 1.1(d) (`prop_1_1_d`)**: Proposition 1.1(d) states that if $s$ is the row sum of an invertible circulant matrix $C$, then $1/s$ is the row sum of $C^{-1}$. For $n = 0$ the empty row sum is $0$, so `prop_1_1_d` makes the standard positive-order convention `[NeZero n]` explicit (while generalizing the scalars to any `Field K` and also establishing `s ≠ 0`).
- **Generalization to $n \ge 3$ in Theorem 2.4 and Corollaries 2.5 & 3.3 (covering $W_4$)**: In `main.tex`, Theorem 2.4 and Corollaries 2.5 and 3.3 are stated for circulant matrices of order $n > 3$, whereas the wheel graph $W_n$ is defined for $n \ge 4$ and its rim cycle has order $m = n - 1 \ge 3$ (so $W_4$ requires $m = 3$). The formalization provides both the exact $n > 3$ statements (`theorem_2_4`, `corollary_2_5`, `corollary_3_3`) and their $n \ge 3$ generalizations (`searle_tridiag_circulant_inv_ge_three`, `inv_circTridiag_three_one_one_ge_three`, `inv_circTridiag_three_neg_one_ge_three`), enabling Corollaries 2.6, 2.7, 3.4, and 3.5 and Theorems 2.8 and 3.6 to hold uniformly for all $n \ge 4$ including $W_4$.
