# `arxiv-2203.11567`: The $b$-Symbol Weight Distribution of Irreducible Cyclic Codes and Related Consequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hongwei Zhu and Minjia Shi, *"The $b$-symbol weight distribution of irreducible cyclic codes and related consequences"* (`arXiv:2203.11567v1`), corresponding to the compiled document in `main.tex` (lines `1–1294`; lines `1295–1402` follow `\end{document}` and are uncompiled).

## Source & Attribution

* **Title**: The b-symbol weight distribution of irreducible cyclic codes and related consequences
* **Authors / Creators**: Hongwei Zhu, Minjia Shi
* **Copyright / Dedication**: Public domain dedication under CC0 1.0 Universal (`arxiv_metadata.json`, `SOURCE_LICENSE.txt`)
* **Source**: `arXiv:2203.11567v1`, <https://arxiv.org/abs/2203.11567> (submitted 2022-03-22; categories `cs.IT`, `math.IT`; no DOI)
* **License**: CC0 1.0 Universal — <https://creativecommons.org/publicdomain/zero/1.0/> (legalcode: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
* **Warranties**: Provided as-is without warranties of any kind (see CC0 1.0 §4(b) at <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
* **Adaptation & Non-Endorsement**: Adapted AI-generated Lean 4 formalization and documentation derived from the `arXiv:2203.11567v1` LaTeX source; no endorsement by the original authors is implied.

## Scope

* All declarations live in `namespace Papers.arxiv_2203_11567` and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.LinearCode`, `TauCeti.IsCyclicCode`, `TauCeti.cyclicEvalCode`, `TauCeti.bSymbolWeight`, `TauCeti.bSymbolMinDist`, `TauCeti.bSymbolWeightPolynomial`, `TauCeti.generalizedHammingWeight`, `TauCeti.shorten`, `TauCeti.griesmerBound`, `TauCeti.simplexCode`, `TauCeti.IsMonomialEquivalent`, `Matrix.rowCirculant`, `FiniteField.traceAddChar`, `MulChar.normLift`, `AddChar.traceLift`, `quadraticChar`).
* Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including an unconditional proof of the paper's Circulant Invertibility Conjecture (`Papers.arxiv_2203_11567.circulantInvertibilityConjecture_holds`).
* All compiled definitions, lemmas, propositions, theorems, corollaries, concrete examples (`Example 3`, `Example 25`), `Example 11` / `Table 1` (`L496–525`, distinguishing the `4` valid rows and `8` rows violating `b ≤ k₀`), and `Example 34` / `Table 2` (`L1152–1188`, all `15` rows) are formalized.
* Where compiled statements in `arXiv:2203.11567v1` omit hypotheses (`k₀ = m`, `b ≤ m`, `b ≤ k₀`, `N₁ = 1`, linear independence of cyclic shifts, characteristic-`2` or `p % 8` sign/index branches) or contain index typos, both literal counterexamples on canonical carriers (including `Papers.arxiv_2203_11567.lem7_one_two_counterexample` for Lemma 10(1)–(2)) and sharp repaired theorems are formalized; see [Formalization Notes](#formalization-notes).
* Compiled prose remarks/open problems not stated as theorems (`Open Problem 13` at `main.tex:549–551` on determining `#U(b, i, N₁)` generally; `Remark 27` at `main.tex:1058–1060` on `#U(b, 0, N₁)` maximality; `main.tex:827` omission of small Gaussian period orders `5, 6, 8, 12` for brevity) are outside theorem claims.

## Module Map

| Module | Coverage (`main.tex`) |
| --- | --- |
| `Papers.arxiv_2203_11567.Defs` | Parameters `n1Param` (`N₁`), `qOrderMod` (`k₀`), `IsPrimitiveElem`, `irrCyclicWord`, `irrCyclicCode`, `cyclotomicClass`, `gaussianPeriod`, Def 9 `uSet`, Def 28 `bSymbolSupport` |
| `Papers.arxiv_2203_11567.CyclicBSymbol` | Section 1 Thm 1, Thm 2, Sec 2.1 Ex 3 (`L224–240`), Sec 3 Lem 7 ( + counterexample & repair), Sec 5 Prop 30 ( + counterexample & repair), Thm 31 ( Griesmer bound) |
| `Papers.arxiv_2203_11567.GaussianPeriods` | Section 2.3 Lem 4 ( (1)–(4) + (2) counterexamples & repair), Lem 5 ( (1)–(4) + (3) counterexample & repair) |
| `Papers.arxiv_2203_11567.WeightEnumerator` | Section 3 Lem 6, Thm 8, Cor 12 (`L528–542` + unshifted index counterexample & repair) |
| `Papers.arxiv_2203_11567.WeightEnumeratorLemSix` | Section 3 Lem 10 ( (1)–(6) + counterexamples & sharp repairs), Example 11 / Table 1 (`L496–525`, 4 valid & 8 invalid rows) |
| `Papers.arxiv_2203_11567.ConstantWeightCirculant` | Section 3 Thm 14, `N₁ = 1` remark (`L639`), Conjecture 15 (`L641–645`, proved unconditionally) |
| `Papers.arxiv_2203_11567.WeightEnumeratorCases` | Sections 3.1–3.3 Thms 16–19 (, , ,  with counterexamples & repairs) |
| `Papers.arxiv_2203_11567.WeightEnumeratorSemiPrimitive` | Section 3.4 even-`γ` bound `N₁ ≤ √Q`, Thm 20 (, `1 ≤ b ≤ m` repair + `b > m` counterexample) |
| `Papers.arxiv_2203_11567.HammingWeightHierarchy` | Section 4 double-counting (`L908–910`), Cor 21 ( for `N₁ = 1`) |
| `Papers.arxiv_2203_11567.WeightHierarchyN1Two` | Section 4.2 Thm 23 (, generalized Hamming weight hierarchy for `N₁ = 2`) |
| `Papers.arxiv_2203_11567.WeightHierarchyExample` | Section 4.2 Example 25 `C(3^{10}, 2)` (`L1011–1013`: existence for `α₀ = x^7` and primitive-element dependence witness for `α' = x`) |
| `Papers.arxiv_2203_11567.ShortenedCodes` | Section 1 Eq (1), Section 5 Thm 32, Remark 33 (`L1146–1149` + `N₁ = 1` repair & counterexample) |
| `Papers.arxiv_2203_11567.SimplexTableTwo` | Section 5 Example 34 & Table 2 (`L1152–1188`: general formula + all `15` parameter rows) |
| `Papers.arxiv_2203_11567.WeightHierarchy` | Section 4.1 Cor 22 (`L915–919`), Sec 4.2 Thm 24 (`L933–948`), Sec 4.3 Thm 26 (, `1 ≤ b ≤ m` repair + `b > m` counterexample) |
| `Papers.arxiv-2203.11567` | Top-level umbrella module re-exporting all 14 modules above |

## Key Declarations

* **Section 1**:
  * Eq (1): `bSymbolMinDist_lt_succ_of_lt_finrank`, `bSymbolMinDist_strictMonoOn`, `bSymbolMinDist_hierarchy_cyclic`
  * Theorem 1: `bSymbolMinDist_eq_card_of_finrank_le`, `bSymbolMinDist_eq_generalizedHammingWeight_one_or_finrank`
  * Theorem 2: `generalizedHammingWeight_le_bSymbolMinDist`
* **Section 2**:
  * Example 3 (`L224–240`): `bSymbolWeight_example_fourteen`
  * Lemma 4: `sum_gaussianPeriod`, `neg_one_mem_cyclotomicClass_iff`, `sum_gaussianPeriod_mul_shift`, `exists_gaussianPeriod_ne_iff`, `gaussianPeriodCirculant`, `isUnit_gaussianPeriodCirculant_iff`
  * Lemma 5: `gaussianPeriod_two`, `gaussianPeriod_three`, `gaussianPeriod_four_repaired`, `gaussianPeriod_semiprimitive`
* **Section 3**:
  * Lemma 6: `hammingNorm_irrCyclicWord`
  * Lemma 7: `card_mul_bSymbolWeight_eq_sum_hammingNorm_comb`, `bSymbolWeight_eq_sum_span_cyclicShift`
  * Theorem 8 & Corollary 12 (`L528–542`): `bSymbolWeight_irrCyclicWord`, `bSymbolWeight_irrCyclicWord_eq_sum_card_uSet`
  * Lemma 10 & Example 11 / Table 1: `biUnion_uSet_eq_erase_zero`, `sum_card_uSet_eq`, `lem7_one_two_counterexample`, `uSet_one_zero`, `uSet_one_ne_zero`, `card_uSet_qOrderMod_general`, `card_uSet_qOrderMod`, `card_uSet_zero_ge`, `card_uSet_le`, `card_uSet_zero_eq_of_n1Param`, `uSet_embed_subset`, `uSet_qOrderMod_bij_cyclotomicClass`, `table1_valid_rows`, `table1_invalid_rows_qOrderMod_lt`
  * Theorem 14, `N₁ = 1`, & Conjecture 15 (`L641–645`): `isConstantBSymbolWeight_irrCyclicCode_iff`, `bSymbolWeight_eq_of_isConstantBSymbolWeight_irrCyclicCode`, `bSymbolWeight_irrCyclicWord_eq_of_n1Param_eq_one`, `circulantInvertibilityConjecture_holds`, `isUnit_gaussianPeriodCirculant`
  * Sections 3.1–3.4 (Theorems 16–20): `bSymbolWeightPolynomial_of_n1Param_eq_two_mu`, `bSymbolWeightPolynomial_of_n1Param_eq_two`, `bSymbolWeightPolynomial_of_n1Param_eq_three`, `bSymbolWeightPolynomial_of_n1Param_eq_four`, `bSymbolWeightPolynomial_semiprimitive`
* **Section 4**:
  * Corollary 21 & Theorem 23: `generalizedHammingWeight_irrCyclicCode_of_n1Param_eq_one`, `generalizedHammingWeight_irrCyclicCode_of_n1Param_eq_two`
  * Section 4.1–4.3 hierarchies (`Corollary 22`, `Theorem 24`, `Example 25`, `Theorem 26`): `bSymbolMinDist_irrCyclicCode_of_n1Param_eq_one`, `bSymbolMinDist_irrCyclicCode_of_n1Param_eq_two`, `bSymbolMinDist_eq_generalizedHammingWeight_iff_of_n1Param_eq_two`, `example_3pow10_bridge`, `example_3pow10_exists`, `bSymbolMinDist_irrCyclicCode_semiprimitive`
* **Section 5**:
  * Proposition 30: `shorten_bSymbolSupport_params`, `finrank_shorten_bSymbolSupport_eq`
  * Theorem 31: `griesmer_bound_linearCode`
  * Theorem 32 & Remark 33 (`L1147`): `short1`, `irrCyclicCode_isMonomialEquivalent_simplexCode`
  * Example 34 & Table 2 (`L1152–1188`): `shortened_cyclic_simplex_table_entry` and all `15` `table2_*` theorems

## Formalization Notes

This file records discrepancies identified during formalization between statements in `main.tex` (`arXiv:2203.11567v1`, compiled lines `1–1294`) and their exact mathematical conditions. Each discrepancy below is a repairable missing hypothesis, sign/index adjustment, or parameter caveat: the formalization commits both a literal counterexample on canonical carriers and a sharp repaired theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Lemma 4(2) ( (2), `main.tex:297–307`)

* **Discrepancy**: The Storer orthogonality identity omits the shift `j` in the second Gaussian period factor, writing `∑_{i=0}^{k-1} (η_i^{(k, Q)})^2` instead of `∑_{i=0}^{k-1} η_i^{(k, Q)} η_{i+j}^{(k, Q)}`, and omits the characteristic-`2` case (`p = 2`, where `-1 = 1 ∈ C_0^{(k, Q)}`) in the specification of `θ_j`.
* **Counterexamples**:
  * `Papers.arxiv_2203_11567.lemeta_two_literal_counterexample` (`GaussianPeriods.lean`): over `ZMod 3` with `k = 2, j = 1, α = 2`, `-1 ∈ C_1` (`θ_1 = 1`), yet `∑ i < 2, η_i^2 = -1 ≠ 2` (`3 * 1 - (3 - 1) / 2 = 2`).
  * `Papers.arxiv_2203_11567.lemeta_two_charTwo_theta_counterexample` (`GaussianPeriods.lean`): over `GaloisField 2 4` with `k = 3, j = 0`, `Odd ((16 - 1) / 3)` and `0 ≠ 3 / 2`, yet `-1 = 1 ∈ C_0` and `∑ i < 3, η_i η_{i+0} = 11 ≠ -5`.
* **Sharp repairs**: `Papers.arxiv_2203_11567.neg_one_mem_cyclotomicClass_iff`, `Papers.arxiv_2203_11567.sum_gaussianPeriod_mul_shift`.

### 2. Lemma 5(3) ( (3) / , `main.tex:377–382`)

* **Discrepancy**: For `k = 4`, `p ≡ 3 (mod 4)`, and `Q = p^{s m}` with `s m / 2` odd, the stated formulas swap `η_0^{(4, Q)}` and `η_2^{(4, Q)}` whenever `p ≡ 3 (mod 8)` (where `-1 ∈ C_2^{(4, Q)}`, so `η_2` carries the `+3√Q` term and `η_0` carries `-3√Q`, whereas `p ≡ 7 (mod 8)` matches the literal assignment).
* **Counterexample**: `Papers.arxiv_2203_11567.lem1_three_literal_counterexample` (`GaussianPeriods.lean`) over `GaloisField 3 2` (`p = 3`, `s m = 2`).
* **Sharp repair**: `Papers.arxiv_2203_11567.gaussianPeriod_four_repaired`.

### 3. Lemma 7 (, `main.tex:409–412`; citing `\cite[Lemma 16]{BUG}`)

* **Discrepancy**: States `w_b(c) = (1 / (q - 1)) ∑_{(a_1, ..., a_b) ∈ F_q^b} w_H(∑ a_j τ^{j-1} c)` rewritten over `V_b(c)` without assuming `{c, τ c, ..., τ^{b-1} c}` is linearly independent over `𝔽_q`. When `dim V_b(c) < b`, each codeword in `V_b(c)` appears `q^{b - dim V_b(c)}` times rather than once.
* **Counterexample**: `Papers.arxiv_2203_11567.lem3_literal_counterexample` (`CyclicBSymbol.lean`) in the `[4, 3]_2` cyclic code over `ZMod 2` with `c = ![1, 0, 1, 0]` and `b = 3`: `w_3(c) = 4`, the unweighted sum over `V_3(c)` equals `8` so the literal divided formula `8 / (2^2 * (2 - 1))` evaluates to `2 ≠ 4`, and `rank G_3(c) = 2 < 3` (also falsifying `\cite[Lemma 16]{BUG}`).
* **Sharp repairs**: `Papers.arxiv_2203_11567.card_mul_bSymbolWeight_eq_sum_hammingNorm_comb`, `Papers.arxiv_2203_11567.card_mul_bSymbolWeight_eq_sum_span_cyclicShift`, `Papers.arxiv_2203_11567.bSymbolWeight_eq_sum_span_cyclicShift`.

### 4. Lemma 10(1)–(2) ( (1)–(2), `main.tex:465–466`)

* **Discrepancy**: States `F_q^b = {0} ∪ ⋃_{i=0}^{N₁-1} U(b, i, N₁)` and `∑_{i=0}^{N₁-1} #U(b, i, N₁) = q^b - 1` without assuming `b ≤ k₀`. Whenever `b > k₀` admits a nonzero tuple `u` with `∑ u_r (α^N)^r = 0`, `u` belongs to no `U(b, i, N₁)` and the sum of cardinalities is strictly smaller than `q^b - 1`.
* **Counterexample**: `Papers.arxiv_2203_11567.lem7_one_two_counterexample` (`WeightEnumeratorLemSix.lean`) over `(ZMod 2, GaloisField 2 4, N = 5, b = 3)`: `5 ∣ 15`, `N₁ = 5`, `k₀ = 2 < 3 = b`, `![1, 1, 1] ≠ 0`, `![1, 1, 1] ∉ ⋃_{i < 5} U(3, i, 5)`, `⋃_{i < 5} U(3, i, 5) ≠ Finset.univ.erase 0`, and `∑_{i < 5} #U(3, i, 5) = 6 ≠ 7 = 2^3 - 1`.
* **Sharp repairs**: `Papers.arxiv_2203_11567.biUnion_uSet_eq_erase_zero`, `Papers.arxiv_2203_11567.sum_card_uSet_eq`.

### 5. Lemma 10(4) & Lemma 10(6) Equality (, `main.tex:468, 472–473`)

* **Discrepancy**: Claims `#U(k₀, 0, N₁) = (q^{k₀} - 1) / N₁`, `#U(k₀, i, N₁) = (q^{k₀} - 1) / N₁`, and `U(k₀, j, N₁) = C_j^{(N₁, q^{k₀})}` without assuming `k₀ = m`. When `k₀ < m`, `(Q - 1) / (q^{k₀} - 1)` divides `N₁` (so `N₁ ∤ q^{k₀} - 1`) and `#U(k₀, 0, N₁) = (Q - 1) / N₁ ≠ (q^{k₀} - 1) / N₁`.
* **Counterexample**: `Papers.arxiv_2203_11567.lem7_four_counterexample` (`WeightEnumeratorLemSix.lean`) over `(ZMod 2, GaloisField 2 4, N = 5)` where `k₀ = 2 < 4 = m`, `N₁ = 5`, `#U(2, 0, 5) = 3`, and `(2^2 - 1) / 5 = 0` in `ℕ` (`5 ∤ 3`).
* **Sharp repairs**: `Papers.arxiv_2203_11567.card_uSet_qOrderMod_general`, `Papers.arxiv_2203_11567.card_uSet_qOrderMod`, `Papers.arxiv_2203_11567.uSet_qOrderMod_bij_cyclotomicClass`.

### 6. Lemma 10(6) Strict Inclusion & Typo (, `main.tex:471–473`)

* **Discrepancy**: Writes `N₂` instead of `N₁` and claims strict inclusion `U(1, j, N₁) ⊂ U(2, j, N₁)` for every `j ∈ {1, ..., N₁ - 1}`; in fact both `U(1, j, N₁)` and `U(2, j, N₁)` can be empty (even when `k₀ = m`).
* **Counterexamples**: `Papers.arxiv_2203_11567.uSet_embed_strict_counterexample` (`ZMod 2`, `GaloisField 2 4`, `N = 5`, `j = 1`) and `Papers.arxiv_2203_11567.uSet_embed_strict_counterexample_of_qOrderMod_eq_finrank` (`ZMod 2`, `GaloisField 2 4`, `N = 3`, where `k₀ = m = 4`).
* **Sharp repair**: `Papers.arxiv_2203_11567.uSet_embed_subset` (non-strict inclusion).

### 7. Example 11 & Table 1 (`main.tex:496–525`)

* **Discrepancy**: Line `497` prints `N₁ = (Q - 1) / (q - 1)` instead of `N₁ = (Q - 1) / ((q - 1) b)` in the criterion for `#U(b, 0, N₁) = (q - 1) b`, and Table 1 includes `8` parameter rows violating `b ≤ k₀` alongside `4` valid rows (`b ≤ k₀`). For instance, row 1 (`Q = 16, q = 2, b = 3, N = 5`) has `k₀ = 2 < 3 = b` and `#U(3, 0, 5) = 6 ≠ 3`.
* **Counterexamples**: `Papers.arxiv_2203_11567.table1_invalid_row_sixteen_counterexample`, `Papers.arxiv_2203_11567.table1_invalid_rows_qOrderMod_lt` (`WeightEnumeratorLemSix.lean`).
* **Sharp repairs**: `Papers.arxiv_2203_11567.card_uSet_zero_eq_of_n1Param`, `Papers.arxiv_2203_11567.table1_valid_rows`.

### 8. Corollary 12 (`main.tex:528–542`, line `534`)

* **Discrepancy**: Line `534` shadows the outer index `i` and omits the `i + j` shift, writing `η_i^{(N₁, Q)}` instead of `η_{i+j}^{(N₁, Q)}` inside the sum over `j`.
* **Counterexample**: `Papers.arxiv_2203_11567.cor_l534_literal_counterexample` (`WeightEnumerator.lean`) over `(ZMod 3, GaloisField 3 2, N = 2, b = 1, i = 1)` where `w_1(c(β)) = 4` while the unshifted expression gives `2 ≠ 4`.
* **Sharp repair**: `Papers.arxiv_2203_11567.bSymbolWeight_irrCyclicWord_eq_sum_card_uSet`.

### 9. Theorem 16 (, `main.tex:648–685`, line `653`)

* **Discrepancy**: Line `653` defines `\mathcal{P}(b)` with tuple length `(x_1, ..., x_j) ∈ F_q^j` instead of `(x_1, ..., x_{b-j}) ∈ F_q^{b-j}` (needed so the leading block of `b` coordinates has `j - 1` trailing zeros after a nonzero entry and `b - j` free coordinates in `F_q^{b-j}`).
* **Sharp repair**: `Papers.arxiv_2203_11567.pSet`, `Papers.arxiv_2203_11567.card_pSet_eq`, `Papers.arxiv_2203_11567.card_uSet_zero_two_eq_mul_muParam`, `Papers.arxiv_2203_11567.bSymbolWeightPolynomial_of_n1Param_eq_two_mu` (`WeightEnumeratorCases.lean`).

### 10. Theorem 18 (, `main.tex:728–757`)

* **Discrepancy**: Omits the dimension hypothesis `k₀ = m` (`qOrderMod q ((Q - 1) / N) = Module.finrank Fq FQ`).
* **Counterexample**: `Papers.arxiv_2203_11567.thm11_literal_counterexample` (`WeightEnumeratorCases.lean`) over `(ZMod 2, GaloisField 2 2, N = 3, b = 1)` where `N₁ = 3`, `k₀ = 1 < 2 = m`, `A_1(T) = 1 + T`, and `A_1(1) = 2 ≠ 4`.
* **Sharp repairs**: `Papers.arxiv_2203_11567.bSymbolWeight_irrCyclicWord_of_n1Param_eq_three`, `Papers.arxiv_2203_11567.bSymbolWeightPolynomial_of_n1Param_eq_three`.

### 11. Theorem 19 (, `main.tex:778–808`)

* **Discrepancy**: (a) Omits `k₀ = m`, and (b) uses the index condition `i + j ≡ 0 (mod 4)` unconditionally for all `p ≡ 3 (mod 4)`; when `p ≡ 3 (mod 8)` and `(s m) / 2` is odd, `η_2^{(4, Q)}` carries the distinguished `+3√Q` value (inherited from Lemma 5(3)), so the `i + j ≡ 2 (mod 4)` index shift is required.
* **Counterexamples**: `Papers.arxiv_2203_11567.thm1717_literal_k0_counterexample` (`ZMod 3`, `GaloisField 3 2`, `N = 4, b = 1`) and `Papers.arxiv_2203_11567.thm1717_literal_mod8_counterexample` (`Fq = 𝔽_{27}`, `FQ = 𝔽_{729}`, `N = 4, b = 1`, where `w_1(c(1)) = 182 ≠ 156`).
* **Sharp repairs**: `Papers.arxiv_2203_11567.bSymbolWeight_irrCyclicWord_of_n1Param_eq_four`, `Papers.arxiv_2203_11567.bSymbolWeightPolynomial_of_n1Param_eq_four`.

### 12. Theorem 20 (, `main.tex:832–900`)

* **Discrepancy**: Omits the upper bound `b ≤ m` (required when expressing `w_b(c(β))` via `#U(b, j, N₁)` using Theorem 8).
* **Counterexample**: `Papers.arxiv_2203_11567.thm16_literal_b_gt_m_counterexample` (`WeightEnumeratorSemiPrimitive.lean`) over `(ZMod 2, GaloisField 2 4, N = 3, j = 1, γ = 2, b = 5 > 4 = m)`: `w_5(c(1)) = 5`, `#U(5, 0, 3) = 10`, `96 ∤ 492`, and the formula yields `492 / 96 = 41 / 8 ≠ 5`.
* **Sharp repairs**: `Papers.arxiv_2203_11567.bSymbolWeight_irrCyclicWord_semiprimitive`, `Papers.arxiv_2203_11567.bSymbolWeightPolynomial_semiprimitive`.

### 13. Example 25 `C(3^{10}, 2)` (`main.tex:1011–1013`)

* **Discrepancy**: States `#U(2, 0, 2) = 8` and `d_2(C(3^{10}, 2)) = 26136` without specifying the primitive element `α` of `𝔽_{3^{10}}`. Both `#U(2, 0, 2)` and `d_2(C(3^{10}, 2))` depend on `α` (even though `dd_2(C(3^{10}, 2)) = 26136` is independent of `α`).
* **Witnesses**: In `𝔽_3[X] / (X^{10} + X^3 + X + 2)` (`WeightHierarchyExample.lean`), `α₀ = x^7` satisfies `#U(2, 0, 2) = 8` and `d_2 = dd_2 = 26136` (`Papers.arxiv_2203_11567.example_3pow10_exists`), whereas `α' = x` yields `#U(2, 0, 2) = 6` and `d_2 = 26190 ≠ 26136` (`Papers.arxiv_2203_11567.example_3pow10_primitive_dependence_erratum`).

### 14. Theorem 26 (, `main.tex:1015–1031`)

* **Discrepancy**: Omits the upper bound `b ≤ m` inherited from Theorem 20.
* **Counterexample**: `Papers.arxiv_2203_11567.thm25_literal_b_gt_m_counterexample` (`WeightHierarchy.lean`) over `(ZMod 2, GaloisField 2 4, N = 3, j = 1, γ = 2, b = 5 > 4 = m)`: `d_5(C(16, 3)) = 5`, `min_i #U(5, i, 3) = 10`, `96 ∤ 492`, and the formula yields `492 / 96 = 41 / 8 ≠ 5`.
* **Sharp repair**: `Papers.arxiv_2203_11567.bSymbolMinDist_irrCyclicCode_semiprimitive` (for `1 ≤ b ≤ m`).

### 15. Proposition 30 (, `main.tex:1077–1079`)

* **Discrepancy**: Claims `dim(C_{\overline{I_b(c)}}) = b` unconditionally for any minimum-`b`-symbol-weight nonzero codeword `c`, whereas in general only `b ≤ dim(C_{\overline{I_b(c)}})` holds.
* **Counterexample**: `Papers.arxiv_2203_11567.prop1_literal_counterexample` (`CyclicBSymbol.lean`) in the `[15, 8]_2` cyclic code generated by `g(X) = 1 + X + X^2 + X^5 + X^6 + X^7` at `b = 3`: `d_3(C) = w_3(c) = 10` and `4 ≤ dim(C_{\overline{I_3(c)}})`.
* **Sharp repairs**: `Papers.arxiv_2203_11567.shorten_bSymbolSupport_params`, `Papers.arxiv_2203_11567.finrank_shorten_bSymbolSupport_eq` (exact equality under `b = K` or `d_b(C) < dd_{b+1}(C)`).

### 16. Remark 33 & Example 34 / Table 2 (`main.tex:1146–1188`)

* **Discrepancy**: Remark 33 (`main.tex:1147`) states `C(Q, q - 1)` is the Simplex code `S(m, q)` unconditionally, omitting `N₁ = gcd(m, q - 1) = 1`. At `q = 3, m = 4, N = 2` (`Q = 81`), `N₁ = 2` and `C(81, 2)` is a two-weight `[40, 4, 24]_3` code (Hamming weights `24` and `30`) rather than `S(4, 3)` (`[40, 4, 27]_3`). Consequently, the `[39, 3, 27]_3` and `[36, 2, 27]_3` rows of Example 34 / Table 2 (`main.tex:1174–1175`) arise from shortening a negacyclic reindexing of `S(4, 3)` directly rather than `C(81, 2)`.
* **Counterexample**: `Papers.arxiv_2203_11567.remark_simplex_counterexample` (`ShortenedCodes.lean`).
* **Sharp repairs**: `Papers.arxiv_2203_11567.n1Param_eq_gcd_finrank_of_eq_card_sub_one`, `Papers.arxiv_2203_11567.irrCyclicCode_isMonomialEquivalent_simplexCode` (`ShortenedCodes.lean`), and `Papers.arxiv_2203_11567.table2_m4_q3_b3`, `Papers.arxiv_2203_11567.table2_m4_q3_b2` (`SimplexTableTwo.lean`).
