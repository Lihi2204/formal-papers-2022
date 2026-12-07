# Univalency of certain transform of univalent functions (`arXiv:2209.12688`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Milutin Obradović and Nikola Tuneski, *"Univalency of certain transform of univalent functions"* (`arXiv:2209.12688`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Univalency of certain transform of univalent functions*
- **Author(s)**: M. Obradovic, N. Tuneski
- **Copyright**: Copyright © 2022 M. Obradovic, N. Tuneski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.12688 (`arXiv:2209.12688v1`); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate representations, lemmas, theorems, and best-possible sharpness counterexamples from `main.tex` are formalized inside `namespace Papers.arxiv_2209_12688` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Notice that the transform $g(z) = ((z / f(z)) - 1) / (-a_2)$ in (2) requires $a_2 = f''(0)/2 \ne 0$, which is explicitly carried where $g$ is formed.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2209_12688.lean` | Public module re-exporting all submodules |
| `Papers/arxiv_2209_12688/Defs.lean` | Operators `uOperator`, `invRatio`, `obradovicTuneskiTransform`; disc-radius predicates `IsAksentievClassUOnBall`, `IsStarlikeOnBall`, `IsBoundedTurningOnBall`; class `IsClassSPlus` ($\mathcal{S}^+$) with concrete examples (`id`, $z/(1+z)^2$) and non-members |
| `Papers/arxiv_2209_12688/Representation.lean` | Schwarz representation formulas (3)–(4) for $\mathcal{U}$, Theorem A (parts (a), (b), (c), and best-possible sharpness), and Theorem 1 on $\frac{5}{4} \le \|a_2\| \le 2$ |
| `Papers/arxiv_2209_12688/CoefficientCriteria.lean` | Lemma 1 Taylor coefficient criterion (7), inverse-coefficient characterization (9) of $\mathcal{S}^+$, and Theorem 2 with extremal family $z / (1 + b z + z^2)$ |
| `Papers/arxiv_2209_12688/SchlichtTransformRadius.lean` | Exterior schlicht area inequality (12) for $z/f(z)$, monotonicity and unique-root analysis of (11) on $(0, 1)$, and Theorem 3 with Koebe specialization |

## Correspondence with Source Results

| Source reference | Lean declaration(s) |
| :--- | :--- |
| Definitions $\mathcal{A}, \mathcal{S}, \mathcal{S}^\star, \mathcal{U}$, (1), (2), (5) | `uOperator`, `invRatio`, `obradovicTuneskiTransform`, `isAksentievClassU_iff_uOperator` |
| Representations (3), (4) | `exists_schwarzMap_invRatio_eq_of_isAksentievClassU`, `exists_schwarzMap_obradovicTuneskiTransform_eq` |
| Theorem A (a)–(c) & sharpness | `theoremA_partA`, `theoremA_partB_norm_logDeriv_sub_one_lt`, `theoremA_partB`, `theoremA_partC`, `theoremA_bestPossible` |
| Theorem 1 & (6) | `theorem1Radius`, `theorem1AuxPhi`, `theorem1`, `exists_theorem1_applicable` |
| Lemma 1 & (7) | `lemma1_boundedTurning`, `lemma1_logDeriv_sub_one_lt`, `lemma1_starlike`, `lemma1_isAksentievClassU`, `lemma1` |
| Class $\mathcal{S}^+$, (8), (9) | `IsClassSPlus`, `isClassSPlus_koebeNeg`, `isClassSPlus_coeff_sum_le_one`, `isClassSPlus_of_coeff_sum_le_one`, `isClassSPlus_iff_coeff_sum_le_one` |
| Theorem 2 & (10) | `theorem2`, `theorem2Extremal`, `isClassSPlus_theorem2Extremal`, `theorem2_bestPossible` |
| Inequality (12), root eq. (11), Theorem 3 | `tsum_mul_norm_sq_invRatio_le_one_of_isSchlicht`, `theorem3Lhs`, `existsUnique_theorem3Radius`, `theorem3Radius`, `theorem3`, `isAksentievClassUOnBall_obradovicTuneskiTransform_koebeFun` |

## Verification

```bash
lake build
```

## Formalization Notes

All compiled definitions, intermediate representations, lemmas, theorems, and sharpness constructions in `main.tex` (`arXiv:2209.12688`) formalize consistently as stated.
