# Non-Minimum Tensor Rank Gabidulin Codes (`arXiv:2201.08242`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled theorem, proposition, table entry, remark, and appendix result in *"Non-minimum tensor rank Gabidulin codes"* (`arXiv:2201.08242`), built on canonical finite-field, linearized-polynomial, tensor-rank, and generalized Gabidulin-code libraries under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Non-minimum tensor rank Gabidulin codes*
- **Author(s)**: Daniele Bartoli, Giovanni Zini, Ferdinando Zullo
- **Copyright**: Copyright © 2022 Daniele Bartoli, Giovanni Zini, Ferdinando Zullo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.08242 (`arXiv:2201.08242v1`); DOI: https://doi.org/10.1016/j.laa.2022.06.012; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results (`namespace Papers.arxiv_2201_08242`)

- **Theorem 1.1 (`Th:main3`) & Remark 5.1**:
  - `main_gabidulin_four_two`, `thm_main3`, `thm_main3_dichotomy` (`MainTheorem.lean`): any matrix code square-linearly equivalent to an $8$-dimensional generalized Gabidulin code over $E / F$ with $[E : F] = 4$ and $\gcd(s, 4) = 1$ has `codeTensorRank C = 11` for $3 \le |F|$, `codeTensorRank C = 12` for $|F| = 2$, and `¬ IsMTR C`.
  - `exists_thm_main3_witness` (`MainTheorem.lean`): constructs explicit `F, E, b, C` satisfying every hypothesis and conclusion of `thm_main3` for every prime power $q$.
- **Section 3 Preliminaries (`main.tex:167–217`)**:
  - `prop_tenrank` (`MainTheorem.lean`, ): rank-one matrix span characterization of `sliceTensorRank`.
  - `thm_kru` (`MainTheorem.lean`, ): Kruskal's mode-one tensor rank lower bound for $1$-nondegenerate $3$-tensors.
  - `prop_equiv_rect`, `prop_equiv_square` (`MainTheorem.lean`, ): invariance of `codeTensorRank` under rectangular and square linear equivalences.
  - `thm_gabidulin_kruskal_lower` (`MainTheorem.lean`, `main.tex:198–200`): Kruskal lower bound $(k+1)n - k \le \mathrm{trk}(\mathcal{G}_{s,k})$ for $1 \le k \le n$ and $\gcd(s, n) = 1$.
  - `thm_byrne_neri_upper` (`MainTheorem.lean`, `main.tex:211–213`): upper bound $\mathrm{trk}(\mathcal{G}_{s,k}) \le \min\{n^2, k(2n - 1)\}$ for $q \ge 2n - 2$.
  - `thm_byrne_cotardo_sub_one` (`MainTheorem.lean`, `main.tex:215–217`): exact formula $\mathrm{trk}(\mathcal{G}_{s,n-1}) = n^2 - n + 1$ for $n \ge 2$ and $\gcd(s, n) = 1$.
- **Theorem 4.1 (`Th:main`)**:
  - `codeTensorRank_gabidulin_four_two_ge_eleven`, `not_isMTR_gabidulin_four_two` (`LowerBound.lean`): $11 \le \mathrm{trk}(\mathcal{G}_{s,2})$ and non-MTR for all prime powers $q$.
- **Theorem 4.2 (`Th:main2`)**:
  - `codeTensorRank_gabidulin_four_two_eq_eleven` (`LargeFieldRank.lean`): $\mathrm{trk}(\mathcal{G}_{s,2}) = 11$ for $5 \le |F|$.
- **Section 5, Table 1, and Remark 5.2**:
  - `codeTensorRank_gabidulin_four_two_ge_twelve_of_card_two`, `table_row1_n3_k2_q2` through `table_row8_n4_k3_q3` (`SmallFieldCases.lean`): exact tensor rank and `IsMTR` status for all 8 Table 1 rows (and $\mathrm{trk} \in \{7, 8\}$ for Rows 2 and 3), proved over arbitrary finite fields of matching cardinality and extensions of matching degree.
  - `remark_nonidentifiable_exact_rows`, `remark_disjoint_decomps_rows_two_three` (`SmallFieldCases.lean`): disjoint optimal pure-tensor decompositions and non-identifiability for every generator tensor.
- **Appendix Theorems (`Th:O'Sistemone`, `Th:Ranghi`)**:
  - `thm_o_sistemone`, `sistemone_branches_pairwise_disjoint` (`AppendixSystem.lean`): complete classification of System (3) over degree-four extensions.
  - `thm_ranghi_R1`, `thm_ranghi_R1_of_not_both`, `thm_ranghi_R2`, `thm_ranghi_R3`, `thm_ranghi_rank_lt_ten` (`AppendixRank.lean`): exact rank $2$ or $6$ of the $10 \times 10$ Frobenius-orbit matrix.

## Formalization Notes

During formalization of `arXiv:2201.08242`, three statement/certificate discrepancies and one typographical slip in the compiled source (`main.tex`) were identified, with compiling counterexamples and repaired formulations proved in Lean 4 under standard Lean axioms:

1. **Boundary threshold for $\mathrm{trk}(\mathcal{G}_{1,s}) > 2n - 1$ (`main.tex:203`)**:
   - Section 3 (`main.tex:203`) states, citing Proposition 14.47–14.48 of Bürgisser–Clausen–Shokrollahi and Lemma 5.13 of Byrne–Neri–Ravagnani–Sheekey, that $\mathrm{trk}(\mathcal{G}_{1,s}) = 2n - 1$ if $q \ge 2n - 1$ and $\mathrm{trk}(\mathcal{G}_{1,s}) > 2n - 1$ if $q \le 2n - 2$.
   - At the boundary $q = 2n - 2$, multiplication in $\mathbb{F}_{q^n}$ requires only $2n - 1$ bilinear multiplications (using the point at infinity in addition to $2n - 2$ affine points of $\mathbb{F}_q$), so $\mathrm{trk}(\mathcal{G}_{1,s}) = 2n - 1$ already holds at $q = 2n - 2$. For $(n, q) = (2, 2)$ ($F = \mathbb{F}_2$, $E = \mathbb{F}_{2^2}$, $s = 1$), $q \le 2n - 2$ ($2 \le 2$) holds, yet $\mathrm{trk}(\mathcal{G}_{1,1}) = 3 = 2n - 1$.
   - `Papers.arxiv_2201_08242.erratum_line203_boundary_counterexample` (`MainTheorem.lean`) proves `Fintype.card (ZMod 2) ≤ 2 * Module.finrank (ZMod 2) (GaloisField 2 2) - 2`, `RankMetric.codeTensorRank C = 3`, and `¬ (2 * 2 - 1 < RankMetric.codeTensorRank C)`.
   - `RankMetric.codeTensorRank_genGabidulinCode_one` (`GabidulinTensorRank.lean`) proves $\mathrm{trk}(\mathcal{G}_{s,1}) = 2n - 1$ for all $2n - 2 \le q$; consequently, the strict inequality $\mathrm{trk}(\mathcal{G}_{s,1}) > 2n - 1$ requires $q \le 2n - 3$.

2. **Typographical slip in Proposition 5.15 citation (`main.tex:212`)**:
   - In Section 3 (`main.tex:212`), citing Proposition 5.15 of Byrne–Neri–Ravagnani–Sheekey, the printed formula writes $\mathrm{trk}(\mathcal{G}_{1,s}) \le \min\{n^2, k(2n - 1)\}$ instead of $\mathrm{trk}(\mathcal{G}_{k,s}) \le \min\{n^2, k(2n - 1)\}$.
   - Both the intended general-$k$ bound (`RankMetric.codeTensorRank_genGabidulinCode_le` and `Papers.arxiv_2201_08242.thm_byrne_neri_upper`) and the $k = 1$ bound (`RankMetric.codeTensorRank_genGabidulinCode_one_le`) are formalized under standard Lean axioms.

3. **Omitted denominator factors $1/\beta_i$ and $1/\beta_i'$ in Section 4.2 (`main.tex:413–414`)**:
   - In the proof of Theorem 4.2 (, `main.tex:413–414`), the displayed equations print $\alpha_i = c_i \alpha_0 \beta_0 D(\lambda_i)^{q^2+q+1} / N(\lambda_i)^{q+1}$ and $\alpha_i' = c_i' \alpha_0 \beta_0 D'(\lambda_i')^{q^2+q+1} / N'(\lambda_i')^{q+1}$.
   - Equation `(eq:condbeta3q-12)` (`main.tex:335`) determines the *product* $\alpha_i \beta_i = c_i \alpha_0 \beta_0 D(\lambda_i)^{q^2+q+1} / N(\lambda_i)^{q+1}$, not $\alpha_i$ alone; omitting $1/\beta_i$ (and $1/\beta_i'$) contradicts `(eq:condbeta3q-12)`, mismatches the coefficients in `(eq:sistquasi)` (`main.tex:429`), and places the resulting rank-one map $\alpha_i \mathrm{Tr}(\beta_i x)$ outside the Step-1 subspace $\mathcal{G}_{1,2} \sqcup \langle F_0, F_1 \rangle_{\mathbb{F}_q}$ whenever $\beta_i \ne 1$.
   - `Papers.arxiv_2201_08242.erratum_sec42_printed_alpha_failure` (`MainTheorem.lean`) establishes this failure for every finite field with $|F| \ge 5$ and degree-four extension $E / F$ (instantiated over $\mathbb{F}_{5^4} / \mathbb{F}_5$ in `Papers.arxiv_2201_08242.erratum_sec42_printed_alpha_counterexample_E5_4`), and proves in the second branch that dividing by $\beta_i$ restores `(eq:condbeta3q-12)`, matches `stepOneTraceEnd`, and yields membership in $\mathcal{G}_{1,2} \sqcup \langle F_0, F_1 \rangle_{\mathbb{F}_q}$ (used in `LargeFieldRank.lean`).

4. **Printed index sets $I$ in Table 1 Rows 5–7 (`main.tex:508–521`)**:
   - Section 5 (`main.tex:486`) defines $B = \{\xi^i \mathrm{Tr}(\xi^j x) : (i, j) \in I\}$ as a spanning basis of $U \supseteq \mathcal{G}_{k,1}$, where $\xi$ is a primitive root of $\mathrm{MinPol}(\xi)$ in Table 1.
   - The printed index lists for Rows 5 ($n = 4, k = 2, q = 3$, `main.tex:508–510`), 6 ($n = 4, k = 2, q = 4$, `main.tex:512–516`), and 7 ($n = 4, k = 3, q = 2$, `main.tex:518–521`) do not span the corresponding generalized Gabidulin code $\mathcal{G}_{1,k}$, regardless of which primitive element $\eta$ of $\mathbb{F}_{q^4}$ is chosen (while the printed index sets for Rows 1, 2, 3, 4, and 8 are all verified spanning).
   - `Papers.arxiv_2201_08242.row5Printed_not_span`, `row6Printed_not_span`, and `row7Printed_not_span` (`TableWitnesses.lean`) exhibit explicit $\mathbb{F}_q$-linear dual functionals vanishing on all printed generators while evaluating nonzero on a target Gabidulin polynomial, universally for every primitive element of `E3_4`, `E4_4`, and `E2_4` respectively, with concrete instantiations `row5PrintedCounterexample`, `row6PrintedCounterexample`, and `row7PrintedCounterexample`.
   - Verified rank-one spanning sets `row5I` (`11` pairs), `row6I` (`11` pairs), and `row7I` (`13` pairs) are proved in `row5SpanWitness`, `row6SpanWitness`, and `row7SpanWitness` (`TableWitnesses.lean`) and establish `codeTensorRank = 11`, `11`, and `13` (together with Remark 5.2 shift-disjointness) in `table_row5_n4_k2_q3`, `table_row6_n4_k2_q4`, `table_row7_n4_k3_q2`, and `remark_nonidentifiable_exact_rows` (`SmallFieldCases.lean`).

## Module Structure

- Entry point: `Papers/arxiv_2201_08242.lean`
- `Papers/arxiv_2201_08242/`:
  - `AppendixSystem.lean`: System (3), homogeneous norm equation, and `thm_o_sistemone`.
  - `FrobeniusMatrix.lean`: $N(\lambda)$, $D(\lambda)$, `frobSystemMatrix`, Galois kernel descent, and Cauchy invertibility.
  - `AppendixRank.lean`: rank classification `thm_ranghi_*` of `frobSystemMatrix`.
  - `LowerBound.lean`: Step 1/Step 2 analysis and Theorem 4.1 (`≥ 11`, non-MTR).
  - `LargeFieldRankCore.lean`: parameter existence for $q \ge 5$, norm-one verification, and algebraic elimination (`eq_zero_of_sistquasi`).
  - `LargeFieldRank.lean`: 11-element rank-one family and Theorem 4.2 (`= 11` for $q \ge 5$).
  - `TablePolyVec.lean`: computable ZMod/`F4` vector algebra, degree-4 irreducibility checker, and dual-functional non-spanning test.
  - `TableFields.lean`: explicit `AdjoinRoot` models (`F4`, `E2_3`, `E2_4`, `E3_4`, `E4_4`, `E5_4`), primitive elements, and multiplicative orders.
  - `TableWitnesses.lean`: Table 1 spanning certificates, Remark 5.2 shift-disjointness, and printed Row 5–7 counterexamples.
  - `SmallFieldCases.lean`: binary lower bound `≥ 12`, Table 1 Rows 1–8 over arbitrary fields, and Remark 5.2 non-identifiability.
  - `MainTheorem.lean`: Theorem 1.1 (`thm_main3`), Section 3 1:1 recalls, prime-power non-vacuity, and discrepancy counterexamples.
- Supporting reusable modules (`PaperLib/`):
  - `PaperLib/LinearAlgebra/PiTensorProduct/SliceSpace.lean`
  - `PaperLib/InformationTheory/Coding/{RankDistance,CodeTensorRank,LinearizedEnd,GeneralizedGabidulin,GabidulinTensorRank}.lean`
