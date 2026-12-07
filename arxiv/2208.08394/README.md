# Constant-Depth Sorting Networks (`arXiv:2208.08394v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Constant-Depth Sorting Networks* by Natalia
Dobrokhotova-Maikova, Alexander Kozachinskiy, and Vladimir Podolskii (`arXiv:2208.08394v1`). All
definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Constant-Depth Sorting Networks*
- **Author(s)**: Natalia Dobrokhotova-Maikova, Alexander Kozachinskiy, Vladimir Podolskii
- **Copyright**: © 2022 Natalia Dobrokhotova-Maikova, Alexander Kozachinskiy, and Vladimir Podolskii
- **Source**: https://arxiv.org/abs/2208.08394 (`arXiv:2208.08394v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2208_08394` across the modules in
`Papers/arxiv_2208_08394/`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2208_08394/Basic.lean` | Comparator layers (`Finpartition`), sorting networks of depth `d` and arity `k`, Zero-One Principle, minimal arity `minArity`, wire restriction, first-layer coarsening |
| `Papers/arxiv_2208_08394/Techniques.lean` | Wire connections, `HasAccess`, Lemma 2 (`lem:access_stability`), arbitrary-depth lower bound `k ≥ (n / 2)^{1/⌈d/2⌉}`, growing branches (Lemma 5, `lem:method`), depth `1 ≤ d ≤ 2` (`k = n`) |
| `Papers/arxiv_2208_08394/Cubes.lean` | First Cubes Problem (`CubeConfig`, `CondA`, `CondB`, `IsCubeWalk`), Lemma 8 (`lem:first_step`), Lemma 9 (`lem:second_step`) |
| `Papers/arxiv_2208_08394/Depth3.lean` | Depth-3 upper bound, depth-3 lower bound, `n = 2` boundary analysis, sharp theorem `minArity 3 n = ⌈n / 2⌉` (`n ≠ 2`) and `max 2 ⌈n / 2⌉` (`n ≥ 2`) |
| `Papers/arxiv_2208_08394/ColumnSort.lean` | Leighton's 4-layer ColumnSort network and explicit depth-4 upper bound `arity ≤ 8 n^{2/3}` |
| `Papers/arxiv_2208_08394/TwoLayerCubes.lean` | Second Cubes Problem (`TwoLayerCubesConfig`), Lemma 11 (`prob_lemma`, plus finite-`n` `prob_lemma_explicit`) via finite-PMF Hoeffding (`CslibFrontier.Probability.Concentration`), greedy substack removal walk |
| `Papers/arxiv_2208_08394/Depth4.lean` | First-layer merging into `[t, 3t]`, depth-4 `Ω(n^{2/3})` lower bound, tight `minArity 4 n = Θ(n^{2/3})` theorem |
| `Papers/arxiv_2208_08394/Witnesses.lean` | Concrete non-degenerate intended-domain witnesses (`n = 8` depth-3, `n = 16` ColumnSort, growing branch, cube configurations, `prob_lemma`) |

## Main Results Mapping

| Source item (`cubes_main.tex`) | Lean declaration (`Papers.arxiv_2208_08394.*`) |
| :--- | :--- |
| Lemma 1: Zero-One Principle (§2, `cubes_main.tex:277-279`) | `ComparatorNetwork.isSorting_iff_bool`, `ComparatorNetwork.isSorting_iff_zero_one` |
| Lemma 2 (`lem:access_stability`, `cubes_main.tex:287-289`) | `ComparatorNetwork.access_stability` |
| Theorem 3: arbitrary depth (`cubes_main.tex:304-306`) | `ComparatorNetwork.arity_ge_arbitrary_depth`, `ComparatorNetwork.two_mul_arity_pow_ceil_half_ge` |
| Definition 4: growing branch (`cubes_main.tex:325-327`) | `IsGrowingBranch` |
| Lemma 5 (`lem:method`, `cubes_main.tex:330-333`) | `ComparatorNetwork.last_layer_arity_ge_of_growing_branch` |
| Proposition 6: depth `d ≤ 2` (`cubes_main.tex:354-356`) | `ComparatorNetwork.arity_eq_of_depth_le_two` |
| Theorem 7: depth `d = 3` (`cubes_main.tex:372-374`) | `minArity_depth3`, `minArity_depth3_ge_two`, `depth3_upper_bound`, `depth3_lower_bound` |
| Lemma 8 (`lem:first_step`, `cubes_main.tex:538-541`) | `cubes_first_step` |
| Lemma 9 (`lem:second_step`, `cubes_main.tex:555-558`) | `cubes_second_step` |
| Theorem 10: depth `d = 4` (`cubes_main.tex:620-622`) | `minArity_depth4_isTheta`, `minArity_depth4_bounds`, `depth4_upper_bound`, `depth4_lower_bound` |
| Lemma 11 (`prob_lemma`, `cubes_main.tex:805-807`) | `prob_lemma`, `exists_good_substacks` |

## Upstream Dependencies

- `Mathlib`: finite partitions (`Finpartition`), tuple sorting (`Tuple.comp_sort_eq_comp_iff_monotone`), asymptotics (`Asymptotics.IsTheta`), real powers and exponentials.
- `Cslib` & `CslibFrontier`: `Cslib.Probability.PMF.pi` (`CslibFrontier.Probability.Product`), `Cslib.Probability.PMF.pi_sum_ge_mean_add` (`CslibFrontier.Probability.Concentration`), `Cslib.Probability.PMF.uniformOfFintype` (`CslibFrontier.Probability.PMF.Uniform`), and `Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl` / `toOuterMeasure_toReal_pos_iff` (`CslibFrontier.Probability.PMF.Event`).

## Formalization Notes

- **Boundary case `n = 2` for depth `d = 3` (`cubes_main.tex:372-374`, `cubes_main.tex:589`, `arXiv:2208.08394v1`)**:
  The depth-3 theorem (Theorem 7, `cubes_main.tex:372-374`) states that the minimal arity of a depth-3
  sorting network on `n` inputs is `k = ⌈n / 2⌉` (with footnote 2 at `cubes_main.tex:589` noting
  `n ≥ 2`). At `n = 2`, however, `⌈2 / 2⌉ = 1`, whereas every comparator network of arity `1`
  leaves its input unchanged and therefore cannot sort `(1, 0)`; indeed, the upper-bound
  construction at `cubes_main.tex:402` uses a third layer of arity `2` (giving arity
  `max (n / 2) 2 = 2` when `n = 2`).
  - Compiling counterexample under standard Lean axioms:
    `Papers.arxiv_2208_08394.not_exists_depth3_sorting_two_arity_one` and
    `Papers.arxiv_2208_08394.minArity_depth3_two` (`minArity 3 2 = 2`).
  - Sharp repaired statements: `Papers.arxiv_2208_08394.minArity_depth3`
    (`∀ {n}, n ≠ 2 → minArity 3 n = (n + 1) / 2`) and
    `Papers.arxiv_2208_08394.minArity_depth3_ge_two`
    (`∀ {n}, 2 ≤ n → minArity 3 n = max 2 ((n + 1) / 2)`).
  - In Lemma 8 (`lem:first_step`, `cubes_main.tex:538-541`), `cubes_first_step` requires only `0 < n`
    (the stack-size bound `< ⌈n / 2⌉` automatically forces `3 ≤ n` for any `n ≥ 1` configuration).
    In Lemma 9 (`lem:second_step`, `cubes_main.tex:555-558`), `cubes_second_step` derives `2 ≤ m`
    directly from the Cubes Problem color-count bound (`colorCount cfg c < m`) and `(A) ∨ (B)`;
    at `cubes_main.tex:589`, the inequality written as `⌈m / 2⌉ + 1 ≥ 2` stands for
    `⌊m / 2⌋ + 1 ≥ 2`, which holds for all `m ≥ 2`.
- **Standing depth and branch-length conventions (`cubes_main.tex:183`, `cubes_main.tex:304-306`, `cubes_main.tex:330-333`, `cubes_main.tex:354-356`)**:
  Throughout the paper, network layers are numbered `1, …, d` (`d ≥ 1`). The real-exponent
  arbitrary-depth lower bound `ComparatorNetwork.arity_ge_arbitrary_depth` (`cubes_main.tex:304-306`)
  and the `d ≤ 2` characterization `ComparatorNetwork.arity_eq_of_depth_le_two`
  (`cubes_main.tex:354-356`) include `0 < d` / `1 ≤ d` (matching `cubes_main.tex:183` and guarding
  Lean's totalized `1 / 0 = 0` exponent and the vacuous depth-0 `n = 1` case where `arity = 0 ≠ 1`),
  whereas the integer form `ComparatorNetwork.two_mul_arity_pow_ceil_half_ge` holds for all `d ≥ 0`.
  Likewise, `ComparatorNetwork.last_layer_arity_ge_of_growing_branch` (`lem:method`,
  `cubes_main.tex:330-333`) takes depth `d + 1 ≥ 1` (so a last layer exists) and `2 ≤ k` (so the
  growing branch of length `k - 1` is non-empty rather than totalizing `0 - 1 = 0`).
- **Large-`n` regime in `prob_lemma` (`cubes_main.tex:805-818`)**:
  Lemma 11 (`prob_lemma`, `cubes_main.tex:805-807`) is stated in the paper's asymptotic Second Cubes
  Problem regime (`t = n^{2/3} / 100`, `l = ⌊n^{1/3}⌋`, for all sufficiently large `n`); the
  explicit finite-`n` Hoeffding lemma `prob_lemma_explicit` (with corollary
  `exists_good_substacks_explicit`) is also retained for the quantitative threshold `n ≥ (10 ^ 12) ^ 3`
  in `depth4_lower_bound_large`.
