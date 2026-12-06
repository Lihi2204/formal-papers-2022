# The Diophantine Problem for Systems of Algebraic Equations with Exponents (`arXiv:2210.00086v2`)

Lean 4 formalization of *The Diophantine problem for systems of algebraic equations with exponents* by Richard Mandel and Alexander Ushakov (`arXiv:2210.00086v2`, *Journal of Algebra* 635, 2023).

## Formalization Notes

- **Title**: *The Diophantine problem for systems of algebraic equations with exponents*
- **Authors**: Richard Mandel and Alexander Ushakov
- **Source**: `arXiv:2210.00086v2` (https://arxiv.org/abs/2210.00086); published in *Journal of Algebra* 635 (2023), DOI: https://doi.org/10.1016/j.jalgebra.2023.08.025.

The notes below record three statement discrepancies encountered while formalizing `arXiv:2210.00086v2` (`main.tex`), together with their counterexample theorems (proved under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` with zero external megatheorems) and the amended formulations used in `Papers/arxiv_2210_00086/`.

---

### 1. Permutation-Uniqueness Clause in Proposition 2.5 (`\label{pr:3-part}`, `main.tex:459–468`)

- **Compiled statement (`main.tex:459–466`, `arXiv:2210.00086v2`)**: For a 3-Partition instance $S = (a_1, \dots, a_{3k})$ with target sum $L$, $S$ is a positive instance of $\mathrm{3PART}$ if and only if Equation `(10)` (`\label{eq:3-part}`) has an integer solution; furthermore, a solution $x_1, \dots, x_{3k}$ for `(10)`, if it exists, is claimed to be unique up to a permutation and to satisfy $0 \le x_1, \dots, x_{3k} \le 2ckL$.
- **Note**: Even for $k = 1$ with distinct item weights $a_1, a_2, a_3$ summing to $L$ (for example $I = \langle 1, 15, [4, 5, 6]\rangle$ with $\alpha = 2$), tiling the single interval $[0, L)$ in two different orders yields different cumulative starting offsets: ordering $(4, 5, 6)$ gives $x = (0, 4c, 9c)$, whereas ordering $(4, 6, 5)$ gives $y = (0, 10c, 4c)$. Since $c \ge 1$, $9c \notin \{0, 4c, 10c\}$, so $y$ is not a permutation of $x$. Both the solvability equivalence ($S \in \mathrm{3PART} \iff E_S$ has a solution) and the upper bound $0 \le x_i \le 2ckL$ — which are all that Corollary 2.6 (`\label{co:semenov-NP-hard}`) requires — remain valid unconditionally.
- **Counterexample (`HardnessNonROU.lean`)**:
  - `Papers.arxiv_2210_00086.threePartToExpEq_not_perm_unique_example` exhibits the positive instance $I = \langle 1, 15, [4, 5, 6]\rangle$ ($k = 1$, $L = 15$, $\alpha = 2$) admitting both $x = (0, 4c, 9c)$ and $y = (0, 10c, 4c)$ as integer solutions of `(10)` while $\neg \exists \sigma \in S_3,\, y = x \circ \sigma$.
- **Formalized equivalence and downstream hardness (`HardnessNonROU.lean`, `HardnessNonROUPolyTime.lean`)**:
  - `Papers.arxiv_2210_00086.threePartToExpEq_hasSolution_iff` proves the unconditional solvability equivalence $I \in \mathrm{3PART} \iff (E_I).\text{HasSolution}$ together with the bound $0 \le x_i \le 2ckL$ for every solution $x$.
  - `Papers.arxiv_2210_00086.polyTimeManyOneReducible_threePartition_fixedBaseSingleEq`, `Papers.arxiv_2210_00086.fixedBaseSingleEqLanguage_isNPHard_of_not_isOfFinOrder`, and `Papers.arxiv_2210_00086.fixedBaseSingleEqLanguage_isNPHard` establish Corollary 2.6 in full generality.

---

### 2. Omitted Summation in Theorem 3.8(a) (`\label{th:sol-bound-rational}`, `main.tex:731–737`)

- **Compiled statement (`main.tex:734`, `arXiv:2210.00086v2`)**: For a homogeneous equation $E$ with rational base $\alpha \in \mathbb{Q} \setminus \{-1, 0, 1\}$ and integer coefficients $q_1, \dots, q_k \in \mathbb{Z} \setminus \{0\}$, part `(a)` (`\label{st:mspn-bound}`) is printed as
  $$\mathrm{max\,span}(E) \le \left|\log_{|\alpha|}(|q_i| + 1)\right|$$
  with an unbound index $i$, omitting $\sum_{i=1}^k$. Both Proposition 3.11 (`\label{pr:block-length}`, `main.tex:868`) from which Theorem 3.8(a) is deduced and Theorem 3.8(b) (`\label{st:mspn-lin}`, `main.tex:735–736`, $\mathrm{max\,span}(E) = O(\mathrm{size}(E))$) correspond to the summed bound $\sum_{i=1}^k \left|\log_{|\alpha|}(|q_i| + 1)\right|$.
- **Counterexample (`RationalBase.lean`)**:
  - `Papers.arxiv_2210_00086.erratum1_counterexample` constructs `erratum1Equation`: $-1 \cdot 2^{x_0} + 3 \cdot 2^{x_1} + 2 \cdot 2^{x_2} = 0$ ($\alpha = 2$, $k = 3$, $q = (-1, 3, 2)$), which admits the single-block solution $(3, 1, 0)$ of span $3$ ($3 \le \mathrm{maxSpanEq}$), so $\left|\log_{|2|}(|q_i| + 1)\right| \le 2 < 3 \le \mathrm{maxSpanEq}$ for every $i \in \{0, 1, 2\}$.
- **Amended bound and linear corollary (`RationalBase.lean`)**:
  - `Papers.arxiv_2210_00086.maxSpanEq_le_sum_log_rational` proves $\mathrm{max\,span}(E) \le \sum_{j=1}^k \left|\log_{|\alpha|}(|q_j| + 1)\right|$.
  - `Papers.arxiv_2210_00086.maxSpanEq_rational_linear_fixedBaseSize` proves Theorem 3.8(b) ($\mathrm{max\,span}(E) \le C_\alpha \cdot \mathrm{fixedBaseSize}(E)$).

---

### 3. Exponent $k$ vs. $s - t$ in Equation `(16)` (`\label{eq:N-exp-bound}`, `main.tex:1136`) and Section 7 (`\label{pr:complexity}`, `\label{co:bounded-Semenov-polynomial-time}`, `main.tex:1256–1287`)

- **Compiled statements (`main.tex:1136` and `main.tex:1256–1287`, `arXiv:2210.00086v2`)**:
  - In Section 5.2 (`main.tex:1136`), $N = \mathrm{lcm}(n_{t+1}, \dots, n_s)$ is the least common multiple of the multiplicative orders $n_i < 2\,\mathrm{size}^2(E)$ of the $s - t$ root-of-unity bases. Equation `(16)` (`\label{eq:N-exp-bound}`) writes $N < 2^k\,\mathrm{size}^{2k}(E)$ with the variable count $k$ in the exponent rather than the root-of-unity equation count $s - t$.
  - In Section 7 (`main.tex:1266–1270`), the proof of Proposition 7.1 (`\label{pr:complexity}`) substitutes `(16)` into the certificate-box count $(N_E + \mathrm{max\,span}(E_{\le t}))^k$ to obtain $O(2^{k^2} \mathrm{size}^{2k^2}(E) \cdot p(\mathrm{size}(E))^k \cdot q(\mathrm{size}(E)))$, from which Corollary 7.2 (`\label{co:bounded-Semenov-polynomial-time}`) concludes polynomial-time solvability for fixed variable cap $k \le K$.
- **Impact across Sections 5–7**:
  - In Sections 5 and 6, $s - t \le s \le \mathrm{size}(E)$, so replacing $k$ by $s - t$ in `(16)` still yields the logarithmic bound $\log_2(N) \le 2\,\mathrm{size}^2(E)$ (`\label{eq:N-bound}`, `main.tex:1140`). Consequently, Theorem 5.2, Corollaries 5.3–5.4 ($\mathrm{NP}$-membership and $\mathrm{NP}$-completeness), Proposition 6.1, and the Section 6 semilinearity corollary hold unconditionally as stated.
  - In Section 7, however, when $k$ is fixed (already at $k = 2$) and $s - t$ is allowed to grow across distinct prime cyclotomic equations, $N_E$, the certificate-box cardinality $(N_E + \mathrm{max\,span}(E_{\le t}))^k$, and even the minimum solution norm $\min_{x \in S(E)} \max_j |x_j|$ grow superpolynomially in $\mathrm{size}(E)$.
- **Counterexamples (`GeneralSystems.lean`, `ParameterizedComplexity.lean`)**:
  - `Papers.arxiv_2210_00086.erratum3_rouOrderLcm_counterexample`: exhibits a $2$-variable, $13$-equation homogeneous pure root-of-unity system $E$ (over the odd primes $3, 5, \dots, 43$, with every variable appearing with nonzero coefficient in every equation) satisfying $\mathrm{rouOrderLcm}(E, 0) > 2^2 \cdot \mathrm{uniformSize}(E)^4$.
  - `Papers.arxiv_2210_00086.erratum3_min_solution_superpoly_for_two_vars` and `Papers.arxiv_2210_00086.erratum3_certBox_superpoly_for_two_vars`: for arbitrary $C, d \in \mathbb{N}$, construct a solvable $2$-variable homogeneous pure root-of-unity system $E$ (with all $\mathrm{lhsCoeff}\,i\,j \neq 0$) whose minimum solution norm and certificate-box cardinality exceed $C \cdot (\mathrm{uniformSize}(E) + 1)^d$.
- **Amended bounds and polynomial-time algorithms (`GeneralSystems.lean`, `ParameterizedComplexity.lean`)**:
  - `Papers.arxiv_2210_00086.rouOrderLcm_lt_exp_uniformSize`: proves $N < 2^{s-t}\,\mathrm{uniformSize}(E)^{2(s-t)}$ for $t < s$, yielding `Papers.arxiv_2210_00086.logb_rouOrderLcm_le_two_mul_uniformSize_sq` ($\log_2 N \le 2\,\mathrm{uniformSize}(E)^2$).
  - `Papers.arxiv_2210_00086.card_boundedCertBox_le_repaired` and `Papers.arxiv_2210_00086.card_boundedCertBox_le_of_isPureNonROU`: prove the $(s - t)$-exponent certificate-box bound and its pure polynomial specialization $(1 + C(\mathrm{uniformSize}(E) + 1)^{10})^k$ when $t = s$.
  - `Papers.arxiv_2210_00086.exists_polyTime_decide_pureNonROU_boundedVar`: deterministic polynomial-time solver (`ComputableInTime`) for $k \le K$ on pure non-root-of-unity systems with arbitrary unbounded equation count $s$ (homogeneous or non-homogeneous).
  - `Papers.arxiv_2210_00086.exists_polyTime_decide_boundedROU_boundedVar`: deterministic polynomial-time solver (`ComputableInTime`) for $k \le K$ on mixed systems with at most $R$ root-of-unity equations and arbitrarily many non-root-of-unity equations (covering in particular all single equations $s = 1$ and fixed-degree extension reductions).
  - `Papers.arxiv_2210_00086.fixedBaseBoundedVarLanguage_inP`: unconditional `InP id` membership on arbitrary bitstrings for any fixed tuple of bases $\alpha_1, \dots, \alpha_s \in \overline{\mathbb{Q}} \setminus \{0, 1\}$ and $k \le K$ under standard Lean axioms alone.

## Source & Attribution

- **Title**: *The Diophantine problem for systems of algebraic equations with exponents*
- **Author(s)**: Richard Mandel, Alexander Ushakov
- **Copyright**: Copyright © 2023 Richard Mandel, Alexander Ushakov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00086 (`arXiv:2210.00086v2`), published in *Journal of Algebra* 635 (2023), DOI: https://doi.org/10.1016/j.jalgebra.2023.08.025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

Every compiled section (§1–§7) and mathematical statement of `arXiv:2210.00086v2` (`main.tex`) is formalized in `namespace Papers.arxiv_2210_00086` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`AlgebraicClosure ℚ`, `TauCeti.primitiveMinpoly`, Mathlib's multi-stack Turing machine complexity classes `Computability.InP`, `Computability.InNP`, `Computability.IsNPHard`, `Computability.IsNPComplete`, and Presburger semilinear sets `_root_.IsSemilinearSet`).

Three minor statement discrepancies in `arXiv:2210.00086v2` (permutation non-uniqueness in Proposition 2.5, a missing $\sum_{i=1}^k$ in Theorem 3.8(a), and exponent $k$ vs. $s - t$ in Equation `(16)` and Section 7) are documented alongside counterexamples and adjusted formulations in `## Formalization Notes`.

---

## Module Architecture

| Module | Lines | Contents |
|---|---:|---|
| [`Defs.lean`](Papers/arxiv_2210_00086/Defs.lean) | 781 | §1 `ExpSystem`, `ExpEquation`, `homogenize`, bit-sizes (`uniformSize`, `fixedBaseSize`), `RawExpSystemInput`, `encodeRawExpSystem`, `uniformExpSystemLanguage`, `fixedBaseSingleEqLanguage`, primitive-element reduction (`single_eq_over_ext_iff_system`), blocks, clusters, `gapEq`, and `maxSpanEq`/`maxSpanSys` |
| [`CheckSolution.lean`](Papers/arxiv_2210_00086/CheckSolution.lean) | 1,471 | §3.1 Denominator clearing (`clearDenomSystem`), `shiftedEvalPoly`, divisibility by `primitiveMinpoly`, and coefficient height bounds |
| [`EvalPolyTime.lean`](Papers/arxiv_2210_00086/EvalPolyTime.lean) | 1,401 | §1.2 & §3.1 Framed bitstring decoding (`decodeBinaryIntList`), polynomial pseudo-division (`polyPseudoDivIsZero`), cyclotomic root-of-unity order detection (`detectROUOrder`), and raw cursor extractors |
| [`SolutionVerifier.lean`](Papers/arxiv_2210_00086/SolutionVerifier.lean) | 1,486 | §3 Lemma 3.1 (`le:check-sol`): `uniformSize_le_length_encodeRawExpSystem`, lacunary gap compression (`compExp`), and polynomial-time solution verifier `checkExpSystemSol` |
| [`InputValidation.lean`](Papers/arxiv_2210_00086/InputValidation.lean) | 876 | §1.2 Binary GCD (`steinIsCoprime`), canonical re-encoder `candRawInput`, uniform structural validator `isWellFormedSysBytes`, and fixed-base validator `isWellFormedFixedBaseBytes` |
| [`Hardness.lean`](Papers/arxiv_2210_00086/Hardness.lean) | 1,486 | §2.1 Root-of-unity Partition reduction (`rouPartitionToExpEq`), Proposition 2.1, Corollary 2.2 hardness (`fixedBaseSingleEqLanguage_isNPHard_of_isOfFinOrder`), and `uniformExpSystemLanguage_isNPHard` |
| [`HardnessNonROU.lean`](Papers/arxiv_2210_00086/HardnessNonROU.lean) | 1,266 | §2.2 Non-root-of-unity separation (`lenstraSeparationConstant`), Proposition 2.3 (`unique_solution_exp_equality`), Lemma 2.4 (`lenstra_lacunary_split_iff`), Proposition 2.5 (`threePartToExpEq_hasSolution_iff`), and counterexample `threePartToExpEq_not_perm_unique_example` |
| [`HardnessNonROUPolyTime.lean`](Papers/arxiv_2210_00086/HardnessNonROUPolyTime.lean) | 1,227 | §2.2 Polynomial-time 3-Partition Karp reduction (`computableInPolyTime_threePartToRawInput`, `polyTimeManyOneReducible_threePartition_fixedBaseSingleEq`) and Corollary 2.6 (`fixedBaseSingleEqLanguage_isNPHard`) |
| [`SingleEquationBounds.lean`](Papers/arxiv_2210_00086/SingleEquationBounds.lean) | 1,056 | §3.2–§3.4 Block decomposition, Lemma 3.2 (`le:shift-blocks`), Lemma 3.3 (`le:gap-bound`), Lemma 3.4 (`le:max-span`), and Theorem 3.5 (`th:Semenov-NP`) |
| [`RationalBase.lean`](Papers/arxiv_2210_00086/RationalBase.lean) | 1,404 | §3.5 Rational-base optimization: Lemma 3.9 (`le:aux1`), Lemma 3.10 (`aux2`), Proposition 3.11 (`pr:block-length` across all 4 sign/magnitude cases), Theorem 3.8(a)–(b) (`th:sol-bound-rational`), and `erratum1_counterexample` |
| [`HomogeneousBounds.lean`](Papers/arxiv_2210_00086/HomogeneousBounds.lean) | 853 | §4 Cluster decomposition, Lemma 4.1 (`le:shift-blocks2`), Lemma 4.2 (`le:non-separable-length`), Lemma 4.3 (`le:non-separable-blocks`), Proposition 4.4 (`pr:cluster-length-bound`), Corollary 4.5 (`co:mspan-poly`), and Theorem 4.6 (`th:Semenov-NP2`) |
| [`GeneralSystems.lean`](Papers/arxiv_2210_00086/GeneralSystems.lean) | 1,381 | §5 Mixed-base systems (`rouOrderLcm`, `logb_rouOrderLcm_le_two_mul_uniformSize_sq`, `erratum3_rouOrderLcm_counterexample`), Lemma 5.1 (`le:shift-blocks3`), Theorem 5.2 (`th:non-homogeneous-system-with-1`), `exists_exp_bounded_solution_general`, and $\mathrm{NP}$-membership / $\mathrm{NP}$-completeness Corollaries 2.2, 3.6, 3.7, 4.7, 5.3, and 5.4 |
| [`SolutionSet.lean`](Papers/arxiv_2210_00086/SolutionSet.lean) | 449 | §6 Period subgroups and shift cosets (`clusterCoset_eq_vadd_subgroup`, `isLinearSet_clusterCoset`), Proposition 6.1 (`solutionSet_eq_biUnion_clusterCoset`), non-homogeneous dehomogenization (`dehomogHom_image_clusterCoset`), and semilinearity (`isSemilinearSet_solutionSet`, `isSubgroupCosetSemilinear_solutionSet`) |
| [`ParameterizedComplexity.lean`](Papers/arxiv_2210_00086/ParameterizedComplexity.lean) | 1,114 | §7 Certificate search box (`boundedCertBox`, `card_boundedCertBox_le_repaired`), superpolynomial $k = 2$ ROU disproofs (`erratum3_min_solution_superpoly_for_two_vars`, `erratum3_certBox_superpoly_for_two_vars`), deterministic grid solver `decideBoundedBox`, Proposition 7.1 & Corollary 7.2 (`exists_polyTime_decide_pureNonROU_boundedVar`, `exists_polyTime_decide_boundedROU_boundedVar`, `fixedBaseBoundedVarLanguage_inP`) |

---

## Complete Statement Correspondence (`main.tex` ↔ Lean 4)

| Paper Item (`main.tex`) | Lean 4 Declaration(s) (`namespace Papers.arxiv_2210_00086`) | Module |
|---|---|---|
| §1 Eq. `(1)`–`(2)`, `\size(E)`, encoding (`se:encoding`) | `ExpSystem`, `ExpEquation`, `uniformSize`, `fixedBaseSize`, `RawExpSystemInput`, `encodeRawExpSystem`, `uniformExpSystemLanguage`, `fixedBaseSingleEqLanguage` | `Defs.lean` |
| §1 Eq. `(3)` ↔ `(4)` (extension-field reduction) | `single_eq_over_ext_iff_system` | `Defs.lean` |
| §2.1 Proposition (unlabelled, `main.tex:334`) | `rouPartitionToExpEq_hasSolution_iff`, `polyTimeManyOneReducible_posPartition_fixedBaseSingleEq` | `Hardness.lean` |
| §2.1 Corollary 2.2 (`\label{pr:ROU}`) | `exists_bounded_solution_of_isOfFinOrder`, `fixedBaseSingleEqLanguage_isNPHard_of_isOfFinOrder`, `fixedBaseSingleEqLanguage_inNP_of_isOfFinOrder`, `fixedBaseSingleEqLanguage_isNPComplete_of_isOfFinOrder` | `Hardness.lean`, `GeneralSystems.lean` |
| §2.2 Proposition 2.3 (`\label{pr:unique_solution_exp_eq}`) | `lenstraSeparationConstant`, `unique_solution_exp_equality_of_le`, `unique_solution_exp_equality` | `HardnessNonROU.lean` |
| §2.2 Lemma 2.4 (`\label{le:Lenstra}`) | `lenstra_lacunary_split_iff` | `HardnessNonROU.lean` |
| §2.2 Proposition 2.5 (`\label{pr:3-part}`) | `threePartToExpEq_hasSolution_iff`, `computableInPolyTime_threePartToRawInput`, `threePartToExpEq_not_perm_unique_example` | `HardnessNonROU.lean`, `HardnessNonROUPolyTime.lean` |
| §2.2 Corollary 2.6 (`\label{co:semenov-NP-hard}`) | `fixedBaseSingleEqLanguage_isNPHard_of_not_isOfFinOrder`, `fixedBaseSingleEqLanguage_isNPHard`, `uniformExpSystemLanguage_isNPHard` | `HardnessNonROUPolyTime.lean`, `Hardness.lean` |
| §3 Lemma 3.1 (`\label{le:check-sol}`) | `computableInPolyTime_checkExpSystemSol`, `checkExpSystemSol_eq_true_iff`, `checkExpSystemSol_eq_true_iff_list` | `SolutionVerifier.lean` |
| §3.1 Lemma 3.2 (`\label{le:shift-blocks}`) | `exists_isBlockStructure_of_isSolution`, `isBlockStructure_add_sum_blockDelta`, `isSolution_add_sum_blockDelta` | `SingleEquationBounds.lean` |
| §3.2 Lemma 3.3 (`\label{le:gap-bound}`) | `gapEq_le_uniformSize_cube_of_hasIntCoeffs`, `gapEq_le_uniformSize_pow_six`, `gapEq_le_fixedBaseSize_of_hasIntCoeffs`, `gapEq_le_fixedBaseSize_of_ratBase` | `SingleEquationBounds.lean` |
| §3.2 Lemma 3.4 (`\label{le:max-span}`) | `maxSpanEq_le_mul_gapEq`, `maxSpanEq_le_uniformSize_pow_four_of_hasIntCoeffs`, `maxSpanEq_le_uniformSize_pow_eight`, `maxSpanEq_le_fixedBaseSize_of_ratBase` | `SingleEquationBounds.lean` |
| §3.3 Theorem 3.5 (`\label{th:Semenov-NP}`) | `exists_bounded_solution_of_isHomogeneous` | `SingleEquationBounds.lean` |
| §3.3 Corollary 3.6 (`\label{co:Semenov-NP}`) | `fixedBaseSingleEqLanguage_inNP` | `GeneralSystems.lean` |
| §3.3 Corollary 3.7 (`\label{co:Semenov-NP-complete}`) | `fixedBaseSingleEqLanguage_isNPComplete`, `uniformSingleEqLanguage_isNPComplete` | `GeneralSystems.lean` |
| §3.4 Theorem 3.8(a)–(b) (`\label{th:sol-bound-rational}`) | `maxSpanEq_le_sum_log_rational`, `maxSpanEq_rational_linear_fixedBaseSize`, `erratum1_counterexample` | `RationalBase.lean` |
| §3.4 Lemma 3.9 (`\label{le:aux1}`) | `aux1_sum_le`, `aux1_opt_feasible_and_tight` | `RationalBase.lean` |
| §3.4 Lemma 3.10 (`\label{aux2}`) | `aux2_delta_le`, `aux2_blockSpan_le` | `RationalBase.lean` |
| §3.4 Proposition 3.11 (`\label{pr:block-length}`) | `blockSpan_univ_le_sum_abs_log_rational`, `blockSpan_le_sum_abs_log_rational` | `RationalBase.lean` |
| §4 Lemma 4.1 (`\label{le:shift-blocks2}`) | `exists_isClusterStructure_of_isSolution`, `isClusterStructure_add_sum_clusterDelta`, `isSolution_add_sum_clusterDelta` | `HomogeneousBounds.lean` |
| §4.1 Lemma 4.2 (`\label{le:non-separable-length}`) | `non_separable_length` | `HomogeneousBounds.lean` |
| §4.1 Lemma 4.3 (`\label{le:non-separable-blocks}`) | `exists_compatible_blockStructure`, `non_separable_blocks` | `HomogeneousBounds.lean` |
| §4.1 Proposition 4.4 (`\label{pr:cluster-length-bound}`) | `maxSpanSys_le_mul_sup_eqAt` | `HomogeneousBounds.lean` |
| §4.1 Corollary 4.5 (`\label{co:mspan-poly}`) | `maxSpanSys_le_poly_uniformSize`, `maxSpanSys_le_poly_uniformSize_of_hasIntCoeffs` | `HomogeneousBounds.lean` |
| §4.2 Theorem 4.6 (`\label{th:Semenov-NP2}`) | `exists_bounded_solution_of_isPureNonROU` | `HomogeneousBounds.lean` |
| §4.2 Corollary 4.7 (`\label{co:Semenov-NP2}`) | `uniformHomPureNonROULanguage_inNP` | `GeneralSystems.lean` |
| §5.1 Homogenization (`eq:semenov5` ↔ `eq:semenov6`) | `ExpSystem.homogenize`, `ExpSystem.homogenize_hasSolution_iff`, `uniformSize_homogenize`, `dehomogenize_isSolution` | `Defs.lean`, `GeneralSystems.lean` |
| §5.2 Eqs. `(15)`–`(17)` (`\label{eq:n-bound}`–`\label{eq:N-bound}`) | `orderOf_base_lt_two_mul_uniformSize_sq`, `rouOrderLcm_lt_exp_uniformSize`, `logb_rouOrderLcm_le_two_mul_uniformSize_sq`, `erratum3_rouOrderLcm_counterexample` | `GeneralSystems.lean` |
| §5.2 Lemma 5.1 (`\label{le:shift-blocks3}`) | `isSolution_add_rouOrderLcm_mul_clusterDelta` | `GeneralSystems.lean` |
| §5.2 Theorem 5.2 (`\label{th:non-homogeneous-system-with-1}`) | `exists_bounded_solution_of_isSplitROU_with_cluster`, `exists_bounded_solution_of_isSplitROU`, `exists_exp_bounded_solution_general` | `GeneralSystems.lean` |
| §5.2 Corollary 5.3 (`\label{co:Semenov-NP3}`) | `uniformExpSystemLanguage_inNP` | `GeneralSystems.lean` |
| §5.2 Corollary 5.4 (`\label{co:Semenov-NP-complete2}`) | `uniformExpSystemLanguage_isNPComplete` | `GeneralSystems.lean` |
| §6 Proposition 6.1 (`\label{pr:completeness}`) | `clusterCoset_eq_vadd_subgroup`, `finite_boundedClusterPairs`, `solutionSet_eq_biUnion_clusterCoset` | `SolutionSet.lean` |
| §6 Semilinearity corollary & non-homogeneous extension | `isSemilinearSet_solutionSet_of_isSplitROU`, `dehomogHom_image_clusterCoset`, `isSemilinearSet_solutionSet`, `isSubgroupCosetSemilinear_solutionSet` | `SolutionSet.lean` |
| §7 Proposition 7.1 (`\label{pr:complexity}`) | `card_boundedCertBox`, `card_boundedCertBox_le_repaired`, `card_boundedCertBox_le_of_isPureNonROU`, `computableInPolyTime_decideBoundedBox`, `erratum3_min_solution_superpoly_for_two_vars`, `erratum3_certBox_superpoly_for_two_vars` | `ParameterizedComplexity.lean` |
| §7 Corollary 7.2 (`\label{co:bounded-Semenov-polynomial-time}`) | `exists_polyTime_decide_pureNonROU_boundedVar`, `exists_polyTime_decide_boundedROU_boundedVar`, `fixedBaseBoundedVarLanguage_inP` | `ParameterizedComplexity.lean` |
