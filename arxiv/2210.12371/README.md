# Structure of Singular and Nonsingular Tournament Matrices (`arXiv:2210.12371v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Structure of singular and nonsingular tournament matrices*
- **Author(s)**: Matt Burnham
- **Copyright**: Copyright © 2022 Matt Burnham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12371 (`arXiv:2210.12371v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

This formalization covers all definitions, constructions, lemmas, propositions, theorems, and
corollaries in the compiled source `main.tex` (`arXiv:2210.12371v1`,
submitted 2022-10-22). Every declaration lives strictly inside `namespace Papers.arxiv_2210_12371`
on canonical `Mathlib` and `PaperLib` carriers (`Matrix`, `Digraph`, `Matrix.IsTournamentMatrix`,
`Matrix.toDigraph`, `Digraph.IsTournament`, `Digraph.SCC`, `Digraph.outDegree`,
`Digraph.sortedOutDegreeSeq`, `Digraph.cyclicTriangleCount`, `Digraph.IsRegularTournament`,
`Digraph.IsAlmostRegularTournament`, `Digraph.IsUpsetTournament`, `Digraph.reversePath`,
`Digraph.reverseArc`, `Digraph.rotationalTournament`), and all proofs depend solely on **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external
`megatheorem` axioms. Cited literature results used by the paper — Moon's maximum `3`-cycle bound,
Shader's inequality for singular tournament matrices, Moon's strong subtournament deletion lemma, and
Burzio–Demaria's theorem on minimal strong `3`-cycle counts — are proved directly under standard
Lean axioms.

## Formalization Notes

Three minor source discrepancies in `main.tex` (`arXiv:2210.12371v1`)
under the paper's standing assumptions are resolved with compiling Lean 4 counterexamples and sharp
repaired theorems (all proved under standard Lean axioms):

1. **Printed order-7 matrix $M_1$ is nonsingular and "nontrivial" is needed (`main.tex`, lines 209–218, `arXiv:2210.12371v1`)**:
   - Section 2 writes that *"there are exactly 3 nonisomorphic singular tournament matrices which maximize $C_3$ over $\mathcal{S}_7$"* with score vector $(1,2,2,3,4,4,5)$, and displays three $7 \times 7$ matrices $M_1, M_2, M_3$.
   - The first displayed matrix $M_1$ (`Papers.arxiv_2210_12371.paper7Mat1`) has $\det(M_1) = 1 \ne 0$, so $M_1 \notin \mathcal{S}_7$ (`Papers.arxiv_2210_12371.det_paper7Mat1`, `Papers.arxiv_2210_12371.paper7Mat1_not_singular_counterexample`). Moreover, order $7$ admits trivial singular maximizers obtained by adding a sink or source to an order-$6$ almost regular tournament (`Papers.arxiv_2210_12371.trivialOrder7Tournament_spec`).
   - Replacing $M_1$ with `Papers.arxiv_2210_12371.alt7Mat1` yields the three pairwise non-isomorphic **nontrivial** (strongly connected) singular maximizers of order $7$ (`Papers.arxiv_2210_12371.order7_three_nontrivial_singular_maximizers`), and `Papers.arxiv_2210_12371.order7_nontrivial_singular_maximizer_classification` / `Papers.arxiv_2210_12371.order7_exact_three_nontrivial_singular_maximizers` prove exhaustively that every nontrivial order-$7$ singular maximizer has score vector $(1,2,2,3,4,4,5)$ and is isomorphic to `alt7Mat1`, `paper7Mat2`, or `paper7Mat3`.

2. **Missing factor $\frac{1}{4}$ in the non-strong lemma and even-order inequality in `prop:nontrivialifandonlyifstrong` (`main.tex`, lines 263, 288, 293–298, and 311, `arXiv:2210.12371v1`)**:
   - The unlabelled Lemma at `main.tex:288` prints $C_3(M) \le \binom{n-2}{3} + 1$ (omitting the factor $\frac{1}{4}$ derived in its proof at `main.tex:300`, $\frac{1}{4}\binom{n-2}{3} + 1$). While the weaker line-288 inequality holds (`Papers.arxiv_2210_12371.threeCycleCount_le_choose_sub_two_add_one_of_not_isStronglyConnected`), the sharp $\frac{1}{4}$ bound is required for `prop:nontrivialifandonlyifstrong` and is formalized in `Papers.arxiv_2210_12371.four_mul_threeCycleCount_le_of_not_isStronglyConnected` and `Papers.arxiv_2210_12371.threeCycleCount_le_rat_of_not_isStronglyConnected`.
   - In the proof of `prop:nontrivialifandonlyifstrong` (`main.tex:311`), the printed lower bound $2\binom{\frac{n}{2}+1}{3} \le C_3(M)$ holds for odd $n$ when read as $2\binom{(n+1)/2}{3}$ (`prop:singularextreme`), but fails for even $n \ge 6$: at $n = 8$, `Papers.arxiv_2210_12371.line311_even_bound_counterexample_order8` proves `maxSingularThreeCycleCount 8 = 14 < 2 * (8 / 2 + 1).choose 3 = 20` (and `14 < (8 - 2).choose 3 + 1 = 21`), witnessed by `addSinkVertex (circulantTournament 3)`. `Papers.arxiv_2210_12371.not_isTrivialSingularMaximizer_iff_isStronglyConnected` proves `prop:nontrivialifandonlyifstrong` faithfully by splitting on the parity of $n \ge 7$.
   - Minor typographical slips in proofs (`main.tex:263`: "nonsingular minimizer" for "singular maximizer"; `main.tex:293–298`: $M(V_\ell)$ for $M(V_i)$ and $n$ for $\ell$) are resolved directly in the Lean proofs.

3. **"Singular minimizers" in place of "Nonsingular minimizers" (`main.tex`, line 397, `arXiv:2210.12371v1`)**:
   - Line 397 prints *"Singular minimizers of $C_3$ are not totally unimodular, but they are almost totally unimodular"* immediately after the corollaries on nonsingular minimizers. Literally read for singular minimizers ($n \ge 1$), every transitive tournament matrix `Papers.arxiv_2210_12371.transitiveTournamentMat n` minimizes $C_3$ over $\mathcal{S}_n$ ($C_3 = 0$, $\det = 0$) and **is** totally unimodular (`Papers.arxiv_2210_12371.isTotallyUnimodular_transitiveTournamentMat`, `Papers.arxiv_2210_12371.line397_singular_minimizer_isTotallyUnimodular`).
   - For the intended **nonsingular** minimizers, `Papers.arxiv_2210_12371.threeCycleChain9Mat_nonsingular_minimizer_not_TU` (and `Papers.arxiv_2210_12371.not_isTotallyUnimodular_threeCycleChain9Mat`) exhibits the order-$9$ nonsingular minimizer `threeCycleChain9Mat` ($F_1 \to F_1 \to F_1$, `det = 1`, $C_3 = 3$), which fails total unimodularity via a $4 \times 4$ minor of determinant $2$, while `Papers.arxiv_2210_12371.det_submatrix_mem_of_isTournamentMatrix_threeCycleCount_eq` proves that every subtournament matrix of any nonsingular minimizer has determinant in $\{-1, 0, 1\}$.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2210_12371.lean`](Papers/arxiv_2210_12371/) | Top-level umbrella module exporting all paper modules. |
| [`FastDet.lean`](Papers/arxiv_2210_12371/FastDet.lean) | Computable `ℚ` Gaussian-elimination determinant (`fastDet`, `pairListDet`) and ring-homomorphism pushforward of total unimodularity. |
| [`Defs.lean`](Papers/arxiv_2210_12371/Defs.lean) | Transparent `PaperLib` carrier recalls (`IsTournamentMatrix`, `matrixToDigraph`, `threeCycleCount`, `IsRegularTournament`, `IsAlmostRegularTournament`, `reversePath`, `IsUpsetTournament`, `circulantTournament`) and paper-specific extremal predicates (`maxTournamentThreeCycleCount`, `maxSingularThreeCycleCount`, `IsSingularMaximizer`, `IsTrivialSingularMaximizer`). |
| [`TournamentBasics.lean`](Papers/arxiv_2210_12371/TournamentBasics.lean) | Matrix–digraph equivalences, Score Vector Formula for `3`-Cycles, transitive/regular/almost-regular score vectors, SCC `3`-cycle decomposition, arc-reversal `3`-cycle difference lemma, and extremal `sSup` bounds. |
| [`SmallMatrices.lean`](Papers/arxiv_2210_12371/SmallMatrices.lean) | Upset matrices `F₁, F₂, F₃, F₄` (with total unimodularity), `threeCycleChain9Mat` (`F₁ → F₁ → F₁`), order-`7` matrices (`paper7Mat1`–`3`, `alt7Mat1`), and digraph bridges. |
| [`SmallScoreClassifications.lean`](Papers/arxiv_2210_12371/SmallScoreClassifications.lean) | Pairwise non-isomorphisms of `alt7Mat1`, `paper7Mat2`, `paper7Mat3`, and order `3, 4, 5` upset score-vector isomorphism classifications. |
| [`MoonBounds.lean`](Papers/arxiv_2210_12371/MoonBounds.lean) | Circulant regular and almost-regular existence theorems and Moon's maximum `C₃` bound (`prop:max3cycles`). |
| [`ShaderBounds.lean`](Papers/arxiv_2210_12371/ShaderBounds.lean) | Sink embedding (`lem:maxSing>=maxPrevTourn`), Shader's inequality (`lem:Max`), extremal `C₃` values (`prop:singularextreme`, `n = 7`), and Section 1 determinant results (`main.tex`, line 121). |
| [`SingularMaximizers.lean`](Papers/arxiv_2210_12371/SingularMaximizers.lean) | Trivial singular maximizer equivalence (`thm:TSE`), non-strong `3`-cycle bound, nontriviality iff strong connectivity (`prop:nontrivialifandonlyifstrong`), and the order-`8` counterexample to `main.tex`, line 311. |
| [`ComponentDeterminant.lean`](Papers/arxiv_2210_12371/ComponentDeterminant.lean) | SCC determinant factorization (`prop:Determinant`), singularity characterization (`cor:SingIffStrCnnCmpts`), and `≥ 3`-vertex nonsingular SCC bound (`cor:nonsingularscc3verts`). |
| [`UpsetStructure.lean`](Papers/arxiv_2210_12371/UpsetStructure.lean) | Converse invariance, upset score vector `(1, 1, 2, ..., n - 2, n - 2)`, `C₃ = n - 2`, strong connectivity, and Moon's strong subtournament deletion lemma. |
| [`UpsetTournaments.lean`](Papers/arxiv_2210_12371/UpsetTournaments.lean) | Burzio–Demaria theorem (`thm:upset`: `C₃(D) ≥ n - 2` with equality iff upset). |
| [`NonsingularMinimizers.lean`](Papers/arxiv_2210_12371/NonsingularMinimizers.lean) | Main theorem (`thm:nonsingularextreme`, generalized to all finite `n : ℕ`), determinant `(-1)^{n % 3}` (`±1`) corollary, subtournament `det ∈ {-1, 0, 1}` corollary, `F₃ ≇ F₄` (`isEmpty_iso_upsetOrder5MatA_upsetOrder5MatB`), and explicit order `3, 4, 5, 9` minimizer witnesses. |
| [`ExtremalWitnesses.lean`](Papers/arxiv_2210_12371/ExtremalWitnesses.lean) | Order-`7` nontrivial maximizers, `paper7Mat1` (`det = 1`) and `trivialOrder7Tournament` witnesses, and total unimodularity of transitive tournament matrices. |
| [`Order7Classification.lean`](Papers/arxiv_2210_12371/Order7Classification.lean) | Exhaustive score-vector elimination and isomorphism classification showing there are exactly three non-isomorphic nontrivial order-`7` singular maximizers (`alt7Mat1`, `paper7Mat2`, `paper7Mat3`), all with score `(1, 2, 2, 3, 4, 4, 5)`. |

## Paper-to-Lean Correspondence

| Paper Result (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Sec. 1 (`103–105`): Tournament matrix ↔ tournament digraph | `IsTournamentMatrix`, `matrixToDigraph`, `isTournamentMatrix_iff_exists_isTournament` |
| Sec. 1 (`108–111`): Score Vector Formula for `3`-Cycles | `threeCycleCount_add_sum_choose_two`, `threeCycleCount_eq_choose_sub_sum`, `threeCycleCount_matrix_score` |
| Sec. 1 (`113, 119`): Transitive, regular, almost regular, upset tournaments | `IsRegularTournament`, `IsAlmostRegularTournament`, `IsUpsetTournament`, `isAlmostRegularTournament_iff_max_outDegree_diff_eq_one` |
| Sec. 1 (`121`): Determinants of transitive, regular, almost regular matrices | `det_adjMatrix_eq_zero_of_isTrans`, `IsRegularTournament.det_adjMatrix_ne_zero`, `IsAlmostRegularTournament.det_adjMatrix_ne_zero` |
| Sec. 2, `prop:max3cycles` (`174–181`): Moon's bound & equality | `four_mul_threeCycleCount_le_of_odd`, `threeCycleCount_le_of_even`, `four_mul_threeCycleCount_eq_iff_isRegularTournament`, `threeCycleCount_eq_iff_isAlmostRegularTournament`, `maxTournamentThreeCycleCount_{odd,even}` |
| Sec. 2, `lem:maxSing>=maxPrevTourn` (`185–190`): Sink embedding | `addSinkVertex`, `maxTournamentThreeCycleCount_le_maxSingularThreeCycleCount_succ` |
| Sec. 2, `lem:Max` (`194–196`): Shader's inequality | `four_mul_threeCycleCount_le_of_det_eq_zero`, `threeCycleCount_le_rat_of_det_eq_zero`, `IsTournamentMatrix.*` |
| Sec. 2, `prop:singularextreme` (`159–165, 200–207`): Extremal `S_n` values | `four_mul_maxSingularThreeCycleCount_even`, `maxSingularThreeCycleCount_even`, `maxSingularThreeCycleCount_odd_bounds`, `maxSingularThreeCycleCount_seven` |
| Sec. 2 (`209–233`): Order-7 singular maximizers & `M₁` note | `order7_three_nontrivial_singular_maximizers`, `order7_nontrivial_singular_maximizer_classification`, `order7_nontrivial_singular_maximizer_matrix_classification`, `order7_exact_three_nontrivial_singular_maximizers`, `paper7Mat1_not_singular_counterexample`, `trivialOrder7Tournament_spec` |
| Sec. 2 (`241–243`): Arc-reversal `3`-cycle difference lemma | `threeCycleCount_reverseArc_sub` |
| Sec. 2, `thm:TSE` (`245–284`): Trivial singular maximizer equivalence | `tfae_isTrivialSingularMaximizer`, `isTrivialSingularMaximizer_iff_exists_scc_card_eq_one`, `isTrivialSingularMaximizer_iff_exists_sink_or_source` |
| Sec. 2 (`286–301`): Non-strong `3`-cycle bound (literal & sharp `1/4`) | `threeCycleCount_le_choose_sub_two_add_one_of_not_isStronglyConnected`, `four_mul_threeCycleCount_le_of_not_isStronglyConnected`, `threeCycleCount_le_rat_of_not_isStronglyConnected` |
| Sec. 2, `prop:nontrivialifandonlyifstrong` (`303–313`) | `not_isTrivialSingularMaximizer_iff_isStronglyConnected`, `line311_even_bound_counterexample_order8` |
| Sec. 3, `prop:Determinant` (`319–321`): SCC determinant product | `det_adjMatrix_eq_prod_scc`, `det_tournamentMatrix_eq_prod_scc`, `det_tournamentMatrix_eq_prod_submatrix` |
| Sec. 3, `cor:SingIffStrCnnCmpts` (`323–325`) | `det_adjMatrix_eq_zero_iff_exists_scc`, `det_eq_zero_iff_exists_scc_of_isTournamentMatrix` |
| Sec. 3, `cor:nonsingularscc3verts` (`327–332`) | `three_le_card_scc_of_det_adjMatrix_ne_zero`, `three_le_card_scc_of_isTournamentMatrix_det_ne_zero` |
| Sec. 3 (`334`, `353`): Upset `C₃ = n - 2` & score vector | `IsUpsetTournament.threeCycleCount_eq`, `IsUpsetTournament.sortedOutDegreeSeq`, `IsUpsetTournament.isStronglyConnected` |
| Sec. 3, `thm:upset` (`336–338`): Burzio–Demaria theorem | `threeCycleCount_ge_card_sub_two_of_isStronglyConnected`, `threeCycleCount_eq_card_sub_two_iff_isUpsetTournament` |
| Sec. 3, `thm:nonsingularextreme` (`152–155, 342–385`, generalized to all finite `n : ℕ`, with `F₃ ≇ F₄`) | `threeCycleCount_ge_card_sub_two_mul_div_three`, `nonsingular_threeCycleCount_eq_iff`, matrix forms, `upsetOrder*Mat*_nonsingular_minimizer`, `isEmpty_iso_upsetOrder5MatA_upsetOrder5MatB`, `threeCycleChain9Mat_nonsingular_minimizer_not_TU` |
| Sec. 3, Unlabelled Corollary 1 (`387–395`): `det = ±1` | `det_adjMatrix_eq_of_threeCycleCount_eq`, `det_adjMatrix_eq_one_or_neg_one_of_threeCycleCount_eq`, matrix forms |
| Sec. 3 (`397`): TU of transitive vs non-TU `9 × 9` minimizer | `isTotallyUnimodular_transitiveTournamentMat`, `line397_singular_minimizer_isTotallyUnimodular`, `not_isTotallyUnimodular_threeCycleChain9Mat` |
| Sec. 3, Unlabelled Corollary 2 (`399–404`): Subtournament `det ∈ {-1, 0, 1}` | `det_induce_adjMatrix_mem_range_signType_of_threeCycleCount_eq`, `det_induce_adjMatrix_eq_cases_of_threeCycleCount_eq`, `det_submatrix_mem_of_isTournamentMatrix_threeCycleCount_eq` |
