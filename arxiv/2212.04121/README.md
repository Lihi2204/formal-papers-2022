# Formalization of Antal Joós, *Perfect packing of squares*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: `perfectPacking_Joos.tex` (*Perfect packing of squares* by Antal Joós, `arXiv:2212.04121`, `2022-12-08`).

### 1. Initial index `n₁` in step `(c1)` of Algorithm `c`

- **Location**: Section 4, Algorithm `c`, step `(c1)` (`perfectPacking_Joos.tex`, line 261).
- **Statement in source**:
  `({\bf c}1)\ \text{Let } n_1 = n + 1 \text{ and } \B_1 = \B.`
- **Note**: In Section 4 (lines 254–257), Algorithm `c` receives an integer `n ≥ 1` and a set of boxes `ℬ`, with intended action to pack `S^t_n, S^t_{n+1}, ...` into `ℬ`. Step `(c3)` (line 271) likewise states that at stage `i`, the squares `S^t_n, ..., S^t_{n_i - 1}` have been packed. Setting `n₁ = n + 1` in `(c1)` makes `n₁ - 1 = n` before any square has been placed by Algorithm `c` and causes the algorithm to skip `S^t_n` entirely (for example, omitting `S^t_4` when Lemma 5 is invoked with `n = 4` in the proofs of Theorems 1 and 2 at lines 507 and 526).
- **Lean witness**: `Papers.arxiv_2212_04121.erratum_algCVerbatim_misses_n` in `Papers/arxiv_2212_04121/MainTheorems.lean` evaluates `runAlgCVerbatim` (which initializes `n₁ = n + 1`) on the three-box Paulhus remainder collection `paulhusBoxes` at `t = 2 / 3` and `n = 4`, proving that for every `k : ℕ`, square `4` remains unplaced at `(0, 0)` and outside every box in `paulhusBoxes`.
- **Amended formalization**: `runAlgC` in `Papers/arxiv_2212_04121/AlgorithmC.lean` initializes `n₁ = n` instead of `n + 1`, matching `(c3)`, `(c8)–(c15)`, Lemma 5 (`eq:8` and `eq:9`), and Theorems 1–2. Under this repair, `lemma5_inv`, `lemma5_algC_packs_into_boxSet`, `theorem1_perfectPacking`, `theorem2_perfectPacking`, and `remark1_perfectPacking_square` are proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Perfect packing of squares*
- **Author(s)**: Antal Joós
- **Copyright**: Copyright © 2022 Antal Joós (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.04121 (`arXiv:2212.04121v1`, `2022-12-08`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, algorithms, lemmas, theorems, and remarks from Antal Joós, *Perfect packing of squares* (`perfectPacking_Joos.tex`, `arXiv:2212.04121`, `2022-12-08`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using the explicit rectangle- and square-packing geometry from `PaperLib.Geometry.RectanglePacking` and `PaperLib.Geometry.SquarePacking`, together with Mathlib's Riemann zeta and `p`-series libraries.

All paper-specific definitions, theorems, and local instances live in `namespace Papers.arxiv_2212_04121`. Step `(c1)` of Algorithm `c` (`n₁ = n + 1` in the source text) is amended to `n₁ = n` in `runAlgC`, while the literal `n₁ = n + 1` initialization is preserved as `runAlgCVerbatim` with a compiling counterexample witness (see `## Formalization Notes`). Routine standing domain conditions omitted from informal statements (such as `2 ≤ a` in the real upper bound `lemma3_eq2` of Lemma 3 `(2)`, where `(a - 1)^{1 - 2t}` otherwise involves `0` to a negative exponent, complemented by `lemma3_eq2_lower` and `lemma3_eq2_upper_ennreal` for all `1 ≤ a`) are stated explicitly on the corresponding Lean lemmas. Figure 1 (`fig1.eps`, referenced at line 500 of `perfectPacking_Joos.tex`) is absent from the arXiv source archive; its exact three-box decomposition is given explicitly in the proof of Theorem 1 (`perfectPacking_Joos.tex`, lines 502–504) and formalized in `paulhusInitPos` and `paulhusBoxes`.

## Section-to-Module Mapping

| Source section & item | Module | Main Lean declarations |
|:--- |:--- |:--- |
| Section 3 (Notation) & Section 5, Lemma 1 | `Boxes.lean` | `Box`, `Box.width`, `Box.height`, `Box.area`, `Box.semiPerim`, `boxSetArea`, `boxSetHeight`, `boxSetWidth`, `lemma1_boxSetArea_le_width_mul_height`, `IsDisjointBoxSet.isAxisParallelRectPackingInBox`, `Box.remAfterSnug?`, `Box.splitPrefix` |
| Section 3 & Section 5, Lemma 3 (`(1)`, `(2)`) & numerical bounds | `PSeriesBounds.lean` | `squareSide`, `realZeta`, `lemma3_eq1`, `lemma3_eq2_lower`, `lemma3_eq2`, `lemma3_eq2_upper_ennreal`, `tail_rpow_ge_of_one_le`, `tail_rpow_lt_of_two_le`, `realZeta_sub_three_gt_one`, `height_bound_interval` |
| Section 4 (Algorithm `b`) & Section 5, Lemma 2 | `AlgorithmB.lean` | `runAlgB`, `runAlgBLoop`, `AlgBTerminates`, `algBM`, `algBB`, `algBPlaced`, `algB_terminated_spec`, `lemma2_algB_height_le`, `algB_nonterminating_spec`, `algB_terminated_rectPacking`, `algB_nonterminating_rectPacking` |
| Section 4 (Algorithm `c`) & Section 5, Lemmas 4–5 | `AlgorithmC.lean` | `AlgCState`, `algCStep`, `runAlgC`, `runAlgCVerbatim`, `lemma4_not_fail_of_area_height`, `lemma5_inv`, `algCPlaced`, `lemma5_algC_packs_into_boxSet`, `lemma5_algC_rectPackingInBox` |
| Section 2, Theorems 1–2 & Section 5, Remark 1 | `MainTheorems.lean` | `IsPerfectSquarePackingInRect`, `IsPerfectSquarePackingInSquare`, `paulhusBoxes`, `theorem2_perfectPacking`, `theorem1_perfectPacking`, `theorem1_perfectPacking_eval`, `remark1_perfectPacking_square`, `lemma4_lemma5_joint_nonvacuity`, `erratum_algCVerbatim_misses_n` |
| Umbrella export | `Papers/arxiv_2212_04121.lean` | Public re-export of all five modules |
