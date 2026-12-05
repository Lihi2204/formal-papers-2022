# Further Properties of PPT and Hyponormal Matrices (`arXiv:2212.08288v1`)

Lean 4 formalization of Hamid Reza Moradi, Ibrahim Halil Gümüş, and Mohammad Sababheh,
*"Further Properties of PPT and Hyponormal Matrices"* (`arXiv:2212.08288v1`, 2022). All sound
definitions, literature preliminaries, theorems, corollaries, and remarks (together with two local
Section 2 statement repairs) are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), while **Proposition 3.1** (`main.tex:776-779`) and **Inequality (3.7)**
(`\eqref{22}`, `main.tex:786-788`) are formally refuted as false in general via concrete $3 \times 3$
counterexamples (see `## Refuted Key Results` and `## Formalization Notes`).

## Source & Attribution

- **Title**: *Further Properties of PPT and Hyponormal Matrices*
- **Author(s)**: Hamid Reza Moradi, Ibrahim Halil Gümüş, Mohammad Sababheh
- **Copyright**: Copyright © 2022 Hamid Reza Moradi, Ibrahim Halil Gümüş, Mohammad Sababheh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.08288 (`arXiv:2212.08288v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, literature preliminaries, sound theorems, corollaries, remarks,
non-vacuity witnesses, counterexamples, and refutations in `Papers.arxiv_2212_08288` (exported
via `Papers/arxiv_2212_08288.lean`) and in the reusable `PaperLib` extension
`PaperLib.Analysis.Matrix.SemidefWeightedMean` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open-conjecture
hypotheses.

- **Refuted key claims**: The reverse arithmetic–geometric mean `Proposition` (`main.tex:776-779`)
  and both inequalities of `(3.7)` (`\eqref{22}`, `main.tex:786-788`) are false in general on
  $(\alpha, \beta)$-normal matrices; explicit $3 \times 3$ invertible non-normal counterexamples
  and standard-Lean-axioms disproofs are provided (see `## Refuted Key Results` and
  `## Formalization Notes`).
- **Repaired local discrepancies**: Two local discrepancies in Section 2—the off-diagonal block
  orientation in `Theorem \ref{5}` (`main.tex:190-204`, matching its proof at `main.tex:211-212`)
  and an extraneous factor of $2$ at `main.tex:475` in the Furuta norm `Remark`—are refuted on
  $2 \times 2$ counterexamples and proved in repaired form in `BlockPPT.lean` (see
  `## Formalization Notes`).
- **All sound results formalized**: Every sound definition, literature lemma (Bourin–Lee,
  Hiroshima, Tao, Kittaneh, Furuta, Bhatia, Ando), lemma, theorem, corollary, and remark across
  Sections 1–3—extended to positive semidefinite blocks via `posSemidefWeightedGeometricMean` and
  without implicit invertibility assumptions—is proved in full.

## Refuted Key Results

- **Proposition 3.1** (`main.tex:776`, `arXiv:2212.08288v1`): refuted under all standing and local hypotheses (`0 < α`, `IsAlphaBetaNormal α β T`) by `Papers.arxiv_2212_08288.proposition_l776_disproof` and `Papers.arxiv_2212_08288.proposition_l776_fin3_counterexample` (paired with non-vacuity witness `Papers.arxiv_2212_08288.nonvacuity_alphaBetaNormal`); details under `## Formalization Notes`.
- **Inequality (3.7)** (`main.tex:786`, `arXiv:2212.08288v1`): both inequalities of `\eqref{22}` are refuted under all standing and local hypotheses by `Papers.arxiv_2212_08288.eq_22_part1_disproof` and `Papers.arxiv_2212_08288.eq_22_part2_disproof` (paired with `Papers.arxiv_2212_08288.nonvacuity_alphaBetaNormal`); details under `## Formalization Notes`.

## Formalization Notes

1. **Reverse Arithmetic–Geometric Mean Bound (`Proposition` at `main.tex:776-779` and `\eqref{22}` at `main.tex:786-788`, `arXiv:2212.08288v1`)**:
   - **Compiled claim**: For any $(\alpha, \beta)$-normal matrix $T \in \mathcal{M}_n$ (with $0 < \alpha \le 1 \le \beta$), `Proposition` (`main.tex:776-779`) states
     $$\frac{|T| + |T^*|}{2} \le \min\left\{\frac{1}{\sqrt{\alpha}}, \sqrt{\beta}\right\}\bigl(|T| \sharp |T^*|\bigr),$$
     relying in its proof on `\eqref{22}` (`main.tex:786-788`):
     $$|T^*| \le \frac{1}{\sqrt{\alpha}}\bigl(|T| \sharp |T^*|\bigr) \quad\text{and}\quad |T| \le \sqrt{\beta}\bigl(|T| \sharp |T^*|\bigr).$$
   - **Reason for divergence**: Conjugating the valid bounds `\eqref{21}` (`main.tex:782-784`, proved in `Papers.arxiv_2212_08288.eq_21_abs_le_geometricMean`) by the polar unitary $U$ in $T = U|T|$ maps $|T| \mapsto |T^*|$ on the left, but sends $|T| \sharp |T^*| \mapsto |T^*| \sharp (U|T^*|U^*)$, which generally differs from $|T| \sharp |T^*|$ when $T$ is non-normal.
   - **Counterexamples and Lean disproofs** (`Papers/arxiv_2212_08288/AlphaBetaBounds.lean`, standard Lean axioms):
     - For $T_1 = \begin{bsmallmatrix} 0 & 0 & 64 \\ 1 & 0 & 0 \\ 0 & 4 & 0 \end{bsmallmatrix}$ with $\alpha_1 = 1/16$, $\beta_1 = 64$ (invertible, non-normal, witnessed by `Papers.arxiv_2212_08288.nonvacuity_alphaBetaNormal`), $|T_1| = \mathrm{diag}(1, 4, 64)$, $|T_1^*| = \mathrm{diag}(64, 1, 4)$, and $|T_1| \sharp |T_1^*| = \mathrm{diag}(8, 2, 16)$. At the $(0, 0)$ entry, $(1 + 64)/2 = 65/2 > 32 = \min\{\alpha_1^{-1/2}, \beta_1^{1/2}\} \cdot 8$ and $64 > 32 = \alpha_1^{-1/2} \cdot 8$, refuting `Proposition` (`Papers.arxiv_2212_08288.proposition_l776_fin3_counterexample`, `Papers.arxiv_2212_08288.proposition_l776_disproof`) and the first inequality of `\eqref{22}` (`Papers.arxiv_2212_08288.eq_22_part1_disproof`).
     - For $T_2 = \begin{bsmallmatrix} 0 & 0 & 1/16 \\ 16 & 0 & 0 \\ 0 & 1 & 0 \end{bsmallmatrix}$ with $\alpha_2 = 1/256$, $\beta_2 = 16$, $|T_2| = \mathrm{diag}(16, 1, 1/16)$, $|T_2^*| = \mathrm{diag}(1/16, 16, 1)$, and $|T_2| \sharp |T_2^*| = \mathrm{diag}(1, 4, 1/4)$. At the $(0, 0)$ entry, $16 > 4 = \sqrt{\beta_2} \cdot 1$, refuting the second inequality of `\eqref{22}` (`Papers.arxiv_2212_08288.eq_22_part2_disproof`).
     - `Remark` (`main.tex:796-803`) mentions `\eqref{22}` alongside `\eqref{21}` in prose while proving only the first inequality of `\eqref{21}` (`Papers.arxiv_2212_08288.remark_21_loewner_alt`). All subsequent Section 3 results depend only on `\eqref{21}`, `\eqref{11}`, and `Theorem \ref{18}`, and are proved in full.

2. **Off-Diagonal Block Orientation in `Theorem \ref{5}` (`main.tex:190-204`, `main.tex:235`, `arXiv:2212.08288v1`)**:
   - **Compiled claim**: `Theorem \ref{5}` writes the hypothesis as $\begin{bsmallmatrix} A & X \\ X^* & B \end{bsmallmatrix} \ge O$ with polar decomposition $X = U|X|$, and concludes `\eqref{16}`, `\eqref{15}`, and their $t = 1/2$ specializations.
   - **Counterexample and repair** (`Papers/arxiv_2212_08288/BlockPPT.lean`): With $A = I_2$, $B = \mathrm{diag}(1/16, 4)$, $X = \begin{bsmallmatrix} 0 & 2 \\ 0 & 0 \end{bsmallmatrix}$, and $U = \begin{bsmallmatrix} 0 & 1 \\ 1 & 0 \end{bsmallmatrix}$, one has $\begin{bsmallmatrix} A & X \\ X^* & B \end{bsmallmatrix} \ge O$ and $X = U|X|$, yet all four conclusions fail for every $t \in [0, 1]$ (`Papers.arxiv_2212_08288.theorem_5_literal_counterexample`). The proof (`main.tex:211-212`) uses the transposed orientation $\begin{bsmallmatrix} A & X^* \\ X & B \end{bsmallmatrix} \ge O$ (also noting a typographical `BU` for `B` at `main.tex:235`); under $\begin{bsmallmatrix} A & X^* \\ X & B \end{bsmallmatrix} \ge O$, all four inequalities and all downstream corollaries hold (`Papers.arxiv_2212_08288.theorem_5_repaired`, `Papers.arxiv_2212_08288.theorem_5_repaired_half`).

3. **Extraneous Factor of $2$ in the Furuta Norm Remark (`main.tex:475`, `arXiv:2212.08288v1`)**:
   - **Compiled claim**: `main.tex:474-475` writes $\||T|^{2\alpha} + U^* |T^*|^{2\beta} U\| = 2\||T|^{2\alpha} + |T|^{2\beta}\|$.
   - **Counterexample and repair** (`Papers/arxiv_2212_08288/BlockPPT.lean`): Since $U^* |T^*|^{2\beta} U = |T|^{2\beta}$, the left-hand side equals $\||T|^{2\alpha} + |T|^{2\beta}\|$ without the factor of $2$; on $T = U = I_2$ and $\alpha = \beta = 1/2$, the two sides evaluate to $2$ and $4$ (`Papers.arxiv_2212_08288.remark_l475_literal_counterexample`). The repaired chain holds with the sharper factor $1/2$ in front of $\||T|^{2\alpha} + |T|^{2\beta}\|$ (`Papers.arxiv_2212_08288.remark_furuta_norm_chain`).

## Module Map

| Module | Source Coverage | Main Declarations |
| :--- | :--- | :--- |
| `PaperLib/Analysis/Matrix/SemidefWeightedMean.lean` | Reusable PSD weighted geometric mean $A \sharp_t B$ (`t ∈ [0, 1]`) | `Matrix.posSemidefWeightedGeometricMean`, `Matrix.PosSemidef.tendsto_weightedGeometricMean_nhdsGT`, `Matrix.PosSemidef.posSemidefWeightedGeometricMean_mono`, `Matrix.PosSemidef.posSemidefWeightedGeometricMean_smul`, `Matrix.PosSemidef.posSemidefWeightedGeometricMean_congr`, `Matrix.PosSemidef.posSemidefWeightedGeometricMean_le_add`, `Matrix.PosDef.weightedGeometricMean_midpoint`, `Matrix.PosDef.continuous_weightedGeometricMean` |
| `Papers/arxiv_2212_08288/Defs.lean` | Section 1 matrix classes (`IsPPTBlock`, `IsHyponormal`, `IsSemiHyponormal`, `IsAlphaBetaNormal`), Loewner/norm/CFC & polar helpers | `IsPPTBlock`, `isPPTBlock_iff`, `IsHyponormal`, `IsSemiHyponormal`, `IsAlphaBetaNormal`, `exists_unitary_polar_decomp`, `abs_conjTranspose_eq_unitary_conj`, `hermitian_le_abs`, `IsAlphaBetaNormal.abs_le` |
| `Papers/arxiv_2212_08288/Prelims.lean` | Cited matrix bounds: Bourin–Lee `[2, Lemma 3.4]`, `\eqref{8}`, Hiroshima `\eqref{9}`, Tao `[8]`, Kittaneh `[12, Lemma 1]`, Furuta `[14]` | `posSemidef_fromBlocks_eq_unitary_sum`, `l2_opNorm_fromBlocks_le_add`, `l2_opNorm_fromBlocks_le_add_of_isHermitian`, `two_mul_l2_opNorm_le_fromBlocks`, `posSemidef_fromBlocks_iff_inner`, `furuta_mixed_cauchy_schwarz`, `norm_abs_mul_abs_conjTranspose_eq_norm_sq` |
| `Papers/arxiv_2212_08288/PrelimsPosMaps.lean` | Unitary spectral theorem, Bhatia `[4, Lemma 2.3.1 & Exercise 3.2.2]`, Ando `[13]` | `unitary_spectral_diagonalization`, `positiveLinearMap_conjTranspose`, `fromBlocks_posSemidef_iff_exists_contraction`, `positiveLinearMap_fromBlocks_posSemidef_of_eq` |
| `Papers/arxiv_2212_08288/BlockPPT.lean` | `Lemma \ref{2}`, `Theorem \ref{5}` (counterexample + repair), `Corollary \ref{6}` (`\eqref{17}`, `\eqref{7}`), `Corollary \ref{26}` (`\eqref{eq_lee}`), `Theorem \ref{10}`, `Theorem \ref{12}`, `Corollary \ref{13}`, `Remark` L431, `Remark` L460 (counterexample + repair), `Theorem` L492 | `lemma_2_isPPTBlock_posSemidefWeightedGeometricMean`, `theorem_5_literal_counterexample`, `theorem_5_repaired`, `corollary_6`, `corollary_17_fu_lau_tam`, `theorem_7_lee`, `corollary_26`, `theorem_10`, `theorem_12`, `corollary_13`, `remark_ando_tao_ppt`, `remark_furuta_block_psd`, `remark_furuta_norm_chain`, `remark_l475_literal_counterexample`, `remark_norm_eq_half_fromBlocks_abs`, `theorem_norm_fromBlocks_le_add_abs`, `nonvacuity_isPPTBlock` |
| `Papers/arxiv_2212_08288/Hyponormal.lean` | Section 3 `Theorem \ref{1}`, `\eqref{590}`, `Corollary` L594 (`\eqref{3}`), `Corollary \ref{14}`, `Remark` L618 | `theorem_1_fromBlocks_abs_posSemidef_iff_isSemiHyponormal`, `eq_3_fromBlocks_add_abs_posSemidef`, `corollary_add_semiHyponormal`, `eq_590_add_isStarNormal`, `corollary_14_norm_add_semiHyponormal`, `remark_norm_add_isStarNormal`, `nonvacuity_isSemiHyponormal` |
| `Papers/arxiv_2212_08288/AlphaBetaNormal.lean` | Section 3 `Theorem \ref{25}`, `\eqref{11}`, `Theorem \ref{18}`, `Corollary \ref{27}`, `Remark` L765 | `theorem_25_tfae`, `eq_11_fromBlocks_alphaBetaNormal`, `theorem_18`, `corollary_27`, `remark_norm_abs_sub_abs_conjTranspose_le`, `remark_norm_alphaBetaNormal` |
| `Papers/arxiv_2212_08288/AlphaBetaBounds.lean` | Section 3 `\eqref{21}`, `Proposition` L776 & `\eqref{22}` disproofs, `Remark` L796, `Theorem` L811, `Theorem \ref{24}`, `Remark` L866 | `eq_21_abs_le_geometricMean`, `remark_21_loewner_alt`, `nonvacuity_alphaBetaNormal`, `proposition_l776_fin3_counterexample`, `proposition_l776_disproof`, `eq_22_part1_disproof`, `eq_22_part2_disproof`, `theorem_positiveLinearMap_alphaBetaNormal`, `theorem_24`, `remark_24_alt` |
| `Papers/arxiv_2212_08288.lean` | Root umbrella module | Re-exports all seven paper modules |
