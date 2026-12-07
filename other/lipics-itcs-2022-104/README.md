# Lifting with Sunflowers (`lipics-itcs-2022-104`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2022.104`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shachar Lovett, Raghu Meka, Ian Mertz, Toniann Pitassi, and Jiapeng Zhang, *"Lifting with Sunflowers"* (ITCS 2022, LIPIcs vol. 215, 104:1–104:24).

## Source & Attribution

- **Title**: *Lifting with Sunflowers*
- **Author(s)**: Shachar Lovett, Raghu Meka, Ian Mertz, Toniann Pitassi, Jiapeng Zhang
- **Copyright**: Copyright © Shachar Lovett, Raghu Meka, Ian Mertz, Toniann Pitassi, Jiapeng Zhang (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2022-104`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.104; LIPIcs ITCS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/lipics-itcs-2022-104.lean` — Top-level umbrella importing all modules of `Papers.lipics_itcs_2022_104`.
- `Papers/lipics-itcs-2022-104/Defs.lean` — Core definitions reusing `Cslib`, `CslibFrontier`, and `PaperLib`: `Pointer`, `IsBlockRespecting`, `Restriction`, `minEntropy`, `deficiency`, `setDeficiency`, `HasBlockwiseMinEntropy`, `SystemHasBlockwiseMinEntropy`, `indGadget`, `liftSearch`, `Pdt`, `Pcc`, `PccNat`, `RealProtocol`, `PrccNat`, `IsTriangle`, `IsSatisfying`, `NonTautClause`, `CNF`, `monotonizeCNF`, `conjecture11_subcube_deficiency`, `IsStructured`, `IsAlmostStructured`, `IsNice`.
- `Papers/lipics-itcs-2022-104/SunflowersAndCNF.lean` — Erdős–Rado sunflower lemma (Lemma 5 counterexample & sharp bound), robust sunflower lemma (Lemma 6), blockwise robust sunflower lemma (Lemma 7), CNF monotonization (Claim 8), Full-Range Master Lemma, Lemma 12, and Lemma 21.
- `Papers/lipics-itcs-2022-104/RectanglePartition.lean` — Density-restoring rectangle partition (Algorithm 1), Claims 14–16, bad-`Y` union bound, median-splitting real-triangle half-rectangle lemma, and 6×6 counterexample for choosing the larger triangle side.
- `Papers/lipics-itcs-2022-104/ProtocolBasics.lean` — Complexity bounds for `Pdt`, `PccNat`, `RealProtocol`, `PrccNat`, and combinatorial triangle partitions at real-protocol internal nodes.
- `Papers/lipics-itcs-2022-104/Simulation.lean` — Lemma 17, Algorithm 2 decision-tree simulation, loop invariants, and master simulation theorems (`master_simulation_of_leaf`, `master_simulation_general`, `master_simulation_nice`).
- `Papers/lipics-itcs-2022-104/MainTheorems.lean` — Theorems 9, 10, 18, 19, 20, and 22, plus unconditional non-degenerate joint-hypothesis witnesses (`joint_witness_basic_and_scaling`, `joint_witness_nice_search`).

## Results Mapped to Source

| Source Item | Lean Declaration (`Papers.lipics_itcs_2022_104.*`) |
|---|---|
| Definition 1 | `Pointer`, `IsBlockRespecting`, `IsBlockRespectingSystem`, `pointerSet` |
| Definition 2 | `minEntropy`, `deficiency`, `setDeficiency` |
| Definition 3 | `HasBlockwiseMinEntropy`, `SystemHasBlockwiseMinEntropy` |
| Definition 4 | `indGadget`, `liftSearch`, `SolvesDT`, `Pdt`, `Pcc`, `PccNat` |
| Lemma 5 | `lemma5_sunflower_counterexample`, `lemma5_sunflower_sharp` |
| Lemma 6 | `lemma6_robust_sunflower`, `lemma6_robust_sunflower_logb` |
| Lemma 7 | `lemma7_blockwise_robust_sunflower`, `lemma7_blockwise_robust_sunflower_logb` |
| Claim 8 | `claim8_monotonize_cnf`, `card_avoid_assignments_le_allTrue` |
| Theorem 9 | `theorem9_basic_lifting`, `theorem9_basic_lifting_eps`, `theorem9_basic_lifting_both_bounds` |
| Theorem 10 | `theorem10_min_gadget_lifting` |
| Conjecture 11 | `conjecture11_subcube_deficiency` (open-conjecture `Prop` definition) |
| Lemma 12 | `lemma12_full_range`, `lemma12_full_range_n11` |
| Definition 13 | `IsStructured`, `IsAlmostStructured` |
| Algorithm 1 | `exists_pieces_nonempty`, `phaseIIPart`, `pieceRestriction` |
| Claim 14 | `claim14_rectPartition_fixed` |
| Claim 15 | `claim15_rectPartition_minEntropy` |
| Claim 16 | `claim16_rectPartition_deficiency`, `claim16_rectPartition_deficiency_rpow` |
| Lemma 17 | `lemma17_good_piece` |
| Algorithm 2 | `queryCoords`, `SimInv`, `master_simulation_of_leaf`, `master_simulation_general`, `master_simulation_nice` |
| Theorem 18 | `theorem18_scaling_lifting` |
| Theorem 19 | `theorem19_graduated_large_d` |
| Theorem 20 | `theorem20_graduated_small_d` |
| Lemma 21 | `lemma21_d_full_range`, `lemma21_d_full_range_of_pow` |
| Theorem 22 | `theorem22_real_lifting`, `theorem22_real_lifting_large_d`, `theorem22_real_lifting_nice`, `theorem22_real_lifting_both_bounds` |

## Formalization Notes

- **Lemma 5 (`paper.md:131`):** The source states the Erdős–Rado sunflower threshold with non-strict inequality `|ℱ| ≥ s!(k - 1)^s`. At `s = 1`, `k = 2`, and `ℱ = {{0}}`, we have `|ℱ| = 1 ≥ 1!(2 - 1)^1`, yet `ℱ` contains no 2-petal sunflower (`lemma5_sunflower_counterexample`). The sharp Erdős–Rado condition `|ℱ| > s!(k - 1)^s` (`k ≥ 2`) is formalized in `lemma5_sunflower_sharp`.
- **Proof sketch of Theorem 22 (`paper.md:539`):** The proof sketch remarks that descending to the side `T_b` maximizing `|T_b|` yields a subrectangle `X' × Y' ⊆ T_b` with `|X'| ≥ |X|/2` and `|Y'| ≥ |Y|/2`. On a 6×6 grid, the triangle `T₀ = {(x, y) | x ≤ 1 ∨ y ≤ 1}` has `|T₀| = 20 > 16 = |T₁|` yet contains no 3×3 subrectangle (`triangle_max_side_counterexample`). Theorem 22 holds unconditionally by instead choosing the side containing the median pair `(x*, y*)` (`exists_half_rect_of_isTriangle`).
