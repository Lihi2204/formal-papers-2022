# $\Delta$-Revolving Sequences and Self-Similar Sets in the Plane (`arXiv:2208.08505v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kiko Kawamura and Tobey Mathis, *$\Delta$-revolving sequences and self-similar sets in the plane* (`arXiv:2208.08505v1`).

## Source & Attribution

- **Title**: $\Delta$-revolving sequences and self-similar sets in the plane
- **Authors / Creators**: Kiko Kawamura and Tobey Mathis
- **Source**: [https://arxiv.org/abs/2208.08505](https://arxiv.org/abs/2208.08505) (`arXiv:2208.08505v1`, source file `8-16-2022-delta-revolving.tex`, publication date `2022-08-17`)
- **Copyright**: Copyright © 2022 Kiko Kawamura and Tobey Mathis (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  - Canonical license URL: [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  - Legal code URL: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
  - Disclaimer of warranties: Provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
- **Adaptation Notice**: The Lean 4 formalization modules (`Papers/arxiv_2208_08505.lean` and `Papers/arxiv_2208_08505/*.lean`) and `README.md` are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement Notice**: The original authors have not reviewed or endorsed this formalization and are not affiliated with it.

## Scope

This formalization covers every compiled definition, lemma, theorem, corollary, example, and remark in `8-16-2022-delta-revolving.tex` (`arXiv:2208.08505v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

- **Derived Kawamura–Allen theorem & Lemma 3.1**: Theorem 2.4 is derived unconditionally as a special case of Theorem 3.3 (following Remark 3.6), and Lemma 3.1 is proved directly from the Hutchinson–Barnsley attractor uniqueness theorem on $\mathbb{C}$.

## Formalization Notes

- **Figure 3 caption (`8-16-2022-delta-revolving.tex:388-392`, `arXiv:2208.08505v1`)**: The caption describes the Fudgeflake parameters $(m, c_0, c_1, c_2, \alpha) = (3, 0, \alpha, \bar{\alpha}, \frac{1}{2} - \frac{\sqrt{3}i}{6})$ with $(\theta_1, \theta_2) = (\pi/3, -2\pi/3)$ as "a union of 3 fudgeflake (top)". For $S = \{0, \pi/3, -2\pi/3\}$, the reduced denominators of $\theta_1/(2\pi) = 1/6$ and $\theta_2/(2\pi) = -1/3$ are $p_1 = 6$ and $p_2 = 3$, so by Theorem 3.3 and its proof (`8-16-2022-delta-revolving.tex:371`) the revolving group $\Delta$ has cardinality $|\Delta| = \mathrm{lcm}(6, 3) = 6$. Moreover, $1 \in T_{\alpha, S}$ while $T_{\alpha, S} \subseteq \overline{B}(1/2, (\sqrt{3}+1)/4)$ excludes all five nontrivial sixth roots of unity $e^{i j \pi / 3}$ ($1 \le j \le 5$), so all six rotated copies are irredundant and no union of at most three rotated copies from $\Delta$ equals $X_{\alpha, S}$ (`Papers.arxiv_2208_08505.ncard_revolvingGroup_fudgeflakeAngles`, `Papers.arxiv_2208_08505.one_mem_fudgeflakeAttractor`, `Papers.arxiv_2208_08505.fudgeflakeAttractor_subset_closedBall`, `Papers.arxiv_2208_08505.not_pow_mem_fudgeflakeAttractor`, `Papers.arxiv_2208_08505.fudgeflake_irredundant_six_copies`, `Papers.arxiv_2208_08505.not_fudgeflake_union_of_three_copies`, and the 6-copy representation `Papers.arxiv_2208_08505.fudgeflake_revolving_theorem`; no downstream theorem depends on this caption).
- **Indexing and branch-count conventions**:
  - Sequences $(x_n)_{n \ge 1}$, $(\gamma_n)_{n \ge 1}$, $(\delta_n)_{n \ge 1}$, and digit counts $I_k(x, n) = \#\{j \le n : x_j = k\}$ are $1$-indexed in the source and $0$-indexed (`ℕ → Fin m`, `digitCount k x n` over `Finset.range n`) in Lean, shifting the series index in Lemma 3.1 (Eq. (3.2)) from $n \ge 1$ with $I_k(x, n - 1)$ to $n \in \mathbb{N}$ with `digitCount k x n`.
  - In Section 1 and Lemma 3.1, the finite IFS $\{\psi_0, \dots, \psi_{m-1}\}$ implicitly assumes $m \ge 1$, made explicit via `[NeZero m]` for `Papers.arxiv_2208_08505.complexAffineAttractor` and its characterizations. Lemma 3.1 requires only $|\alpha_k| < 1$ (allowing constant contractions $\alpha_k = 0$), whereas `Dynamics.IsContractingSimilarity` additionally requires $0 < \|\alpha_k\|$.
  - In Corollary 4.3, the paper's $m \ge 2$ convention (branch list $k = 1, \dots, m - 1$) is made explicit via `hm : 2 ≤ m` in `Papers.arxiv_2208_08505.deltaZeroPowerSeriesSet_eq_iUnion_attractor`, and shown sharp by `Papers.arxiv_2208_08505.not_deltaZeroPowerSeriesSet_eq_iUnion_attractor_fin_one`.

## Module Structure & Source Correspondence

| Module | Paper Sections & Items | Key Declarations (`Papers.arxiv_2208_08505.*`) |
| :--- | :--- | :--- |
| [RevolvingGroup.lean](Papers/arxiv_2208_08505/RevolvingGroup.lean) | §2 (Definitions 2.1, 2.5, 2.6, Cayley digraph / Figure 2, Example 2.7), §3 (line 371) | `IsRevolvingAngle`, `revolvingOrder`, `IsGeneratorSet`, `revolvingSubgroup`, `revolvingGroup`, `ncard_revolvingGroup_eq_lcm`, `revolvingCayleyDigraph`, `example27Angles`, `not_isGeneratorSet_terdragon` |
| [RevolvingSequences.lean](Papers/arxiv_2208_08505/RevolvingSequences.lean) | §2 (Definitions 2.2, 2.8, $W_\theta, W^\Delta, W_1^\Delta$, Cayley walk), §3 (Definition 3.2 $s_\Sigma$), §4 (Definition 4.1, $W^{\Delta_0}$) | `deltaThetaSet`, `lastNonzero`, `IsGeneralizedRevolvingSeq`, `IsDeltaRevolvingSeq`, `isDeltaRevolvingSeq_iff_exists_cayleyWalk`, `deltaZeroGroup`, `IsDeltaZeroRevolvingSeq`, `constSeq` |
| [SequenceExamples.lean](Papers/arxiv_2208_08505/SequenceExamples.lean) | §2 (Examples 2.3 & 2.9, Eqs. (2.1)–(2.2)), §4 (Example 4.2, Eq. (4.1)) | `deltaThetaSet_pi_div_three_eq`, `example23Seq_mem`, `example29Seq_mem`, `example29Seq_mem_one`, `deltaZeroGroup_example27Angles_eq`, `example42Seq_mem` |
| [AffineIFS.lean](Papers/arxiv_2208_08505/AffineIFS.lean) | §1 (Eq. (1.1)), §3 (Lemma 3.1, Eqs. (3.1)–(3.2)) | `complexAffineIFS`, `complexAffineAttractor`, `iUnion_image_complexAffineAttractor`, `digitCount`, `complexAffineSeries`, `complexAffineAttractor_eq_range_limit`, `complexAffineAttractor_eq_range_series` |
| [MainTheorem.lean](Papers/arxiv_2208_08505/MainTheorem.lean) | §3 (Eqs. (3.3)–(3.4), Theorem 3.3) | `revolvingBranchIFS`, `revolvingAttractor`, `iUnion_image_revolvingAttractor`, `revolvingPowerSeriesSet`, `revolvingAttractor_eq_series_set`, `revolvingPowerSeriesOneSet_eq_revolvingAttractor`, `revolvingPowerSeriesSet_eq_iUnion_revolvingAttractor`, `revolvingGroup_ncard_eq_lcm_int_of_coprime`, `example27_mainTheorem_witness` |
| [KawamuraAllen.lean](Papers/arxiv_2208_08505/KawamuraAllen.lean) | §1 (Eqs. (1.4)–(1.5)), §2 (Theorem 2.4), §3 (Remark 3.6) | `twoAngleSet`, `kawamuraAllenSeriesSet`, `kawamuraAllenIFS`, `kawamuraAllenAttractor`, `kawamuraAllenAttractor_eq_union`, `isGeneralizedRevolvingSeq_inv_mul_constSeq`, `revolvingPowerSeriesSet_kawamuraAllen_eq`, `kawamuraAllenSeriesSet_eq_iUnion_attractor`, `kawamuraAllenSeriesSet_eq_iUnion_attractor_of_coprime` |
| [DragonExamples.lean](Papers/arxiv_2208_08505/DragonExamples.lean) | §1 (Eqs. (1.2)–(1.3), Tetradragon, Lévy, $X^R$), §3 (Example 3.5, Eqs. (3.6)–(3.7), Heighway & Twindragon) | `tetradragonSeriesSet`, `tetradragonSeriesSet_eq_four_paperFoldingDragons`, `tetradragon_eq_four_paperFoldingDragons`, `levyDragon_eq_four_copies`, `levyDragonConjSeriesSet_eq`, `levyDragonConjSeriesSet_eq_four_copies`, `heighwayTypeAttractor_eq_div_kawamuraAllenAttractor`, `heighwayDragon_eq_four_copies`, `twindragon_eq_two_copies` |
| [Fudgeflake.lean](Papers/arxiv_2208_08505/Fudgeflake.lean) | §3 (Example 3.4, Eq. (3.5), Fudgeflake & Terdragon, Figure 3 analysis) | `fudgeflake_revolving_theorem`, `fudgeflake_irredundant_six_copies`, `not_fudgeflake_union_of_three_copies`, `ncard_revolvingGroup_figure3BottomLeftAngles`, `ncard_revolvingGroup_figure3BottomRightAngles`, `terdragonAttractor`, `not_isGeneratorSet_terdragonAngles` |
| [DeltaZeroRevolving.lean](Papers/arxiv_2208_08505/DeltaZeroRevolving.lean) | §4 ($X^*_{\alpha, S}$, Corollary 4.3, $m \ge 2$ sharpness, Remark 4.4) | `deltaZeroPowerSeriesSet`, `deltaZeroAttractor`, `deltaZeroPowerSeriesSet_eq_iUnion_attractor`, `not_deltaZeroPowerSeriesSet_eq_iUnion_attractor_fin_one`, `codingToDeltaZeroSeq_mem`, `deltaZeroPowerSeries_codingToDeltaZeroSeq_eq`, `exists_not_deltaZeroPowerSeriesSet_eq`, `exists_distinct_coding_same_codingToDeltaZeroSeq` |
| [Papers/arxiv_2208_08505.lean](Papers/arxiv_2208_08505/) | Umbrella module | Re-exports all nine modules above |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2208_08505
```
