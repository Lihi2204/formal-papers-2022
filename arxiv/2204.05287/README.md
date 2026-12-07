# On monochromatic arithmetic progressions in binary words associated with pattern sequences (`arxiv-2204.05287`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Bartosz Sobolewski, *On monochromatic arithmetic progressions in binary words associated with pattern sequences* (`arXiv:2204.05287`, published in *Theoretical Computer Science*, DOI `10.1016/j.tcs.2024.114815`).

## Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, and benchmark tables in `Monochromatic_arithmetic_progressions.tex` (Sections 1–7, including the cited Thue–Morse theorems of Morgenbesser–Shallit–Stoll, Parshina, and Aedo–Grimm–Nagai–Staynova) are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms. The five open conjectures from Section 6 are stated formally as `Prop` definitions in `Papers/arxiv_2204_05287/PatternConstants.lean`.

Seven mathematical discrepancies in literal statements of the source preprint (in Theorem 1.1, Remark 2 / Equation (17), Lemma 3.4, Proposition 3.7, Theorem 1.4(iii) / Proposition 3.12, Proposition 5.3, and Proposition 7.2) were identified during formalization. For every discrepancy, this formalization proves both an explicit counterexample theorem and the sharp repaired statement under standard Lean axioms; see [Formalization Notes](#formalization-notes) for exact file/line citations and Lean theorem names. (The three figures in the source are empirical scatter/histogram plots of experimental data and do not define mathematical objects or proofs.)

## Source & Attribution

- **Title**: *On monochromatic arithmetic progressions in binary words associated with pattern sequences*
- **Author(s)**: Bartosz Sobolewski
- **Copyright**: Copyright © 2024 Bartosz Sobolewski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.05287 (`arXiv:2204.05287v2`); DOI: https://doi.org/10.1016/j.tcs.2024.114815; *Theoretical Computer Science*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2204_05287` and are exported via `Papers/arxiv_2204_05287.lean`:

| Module | Source Sections / Results |
| :--- | :--- |
| `Defs.lean` | Section 1–2 definitions: binary words `[w]_2`, `(n)_2`, `\ell(n)`, `D(p, s)`, pattern counts `e_v(n)`, pattern words `\mathbf{g}_v`, `A_v(n, d)`, `A_v(d)`, admissible pairs, `C_v`, `B_v`, `L_{0,v}`, `L_v`, and `2^{|v|-1}`-aligned blocks `G_v(n)` on canonical `TauCeti.thueMorse`, `TauCeti.rudinShapiro`, `TauCeti.InfiniteWord`, and `TauCeti.UniformMorphism` carriers. |
| `ThueMorseGlobal.lean` | Theorems 1.2 and 1.3, `A_{\mathbf{t}}(2d) = A_{\mathbf{t}}(d)`, and Remark 2 / Equation (17) counterexample (`d = 6`) and sharp odd-part criteria. |
| `ThueMorseZero.lean` | Theorem 1.1 (`A_{\mathbf{t}}(0, d) ≤ d + 4`, equality classification (i)–(iv), counterexamples at `d = 1, 2` for `s_2(n) = 3` and sharp `s_2(n) ≤ 3` repair) and `L_{0, 1} = 1`. |
| `GeneralPatternBound.lean` | Lemma 5.1, Theorem 1.7, Corollary 5.2, finiteness of `A_v(n, d)` and `A_v(d)`, and Proposition 5.3 (counterexample `A_0(9) ≥ 11 > 10 = A_{\mathbf{t}}(9)`, valid inequality `A_{\mathbf{t}}(d) ≤ A_0(d)`, dyadic bounds, and `A_0(2d) = A_0(d)`). |
| `AdmissiblePairs.lean` | Propositions 3.1–3.2 (including `d = 39`), Example 1, Proposition 3.3, Lemma 3.4 (counterexample `p = s = 101` and sharp repair), and kernel checker `checkMainIdea`. |
| `RudinShapiroTree.lean` | Proposition 3.5, Proposition 3.6 (via kernel-checked certificate tree), Proposition 3.7 (counterexample `d = 73` and `2^{\ell-2}+1` repair), Proposition 3.8, Lemma 3.9, Table 1 (`R`), Proposition 3.10, and Cases III–VI of Proposition 3.11. |
| `RudinShapiroZero.lean` | Remaining cases of `R` (Proposition 3.11, including the omitted Case IIe subcase `p = 1^{5+2l}01`), Proposition 3.12 (counterexamples at `d = 3, 4` and sharp repair), Theorem 1.4, and `L_{0, 11} = 1/2`. |
| `RudinShapiroMorphisms.lean` | Proposition 4.1 (`2`-uniform pair substitutions `\rho, \sigma` and reversal identities) and Lemma 4.2. |
| `RudinShapiroSubwords.lean` | Lemmas 4.3–4.6 and Proposition 6.1 (`A_{\mathbf{r}}(2d) = A_{\mathbf{r}}(d)`). |
| `RudinShapiroSpecialDiffs.lean` | Theorems 1.5 and 1.6: exact values of `A_{\mathbf{r}}(2^k + 1)` and `A_{\mathbf{r}}(2^k - 1)` for all `k ≥ 1`. |
| `LimitPoints.lean` | Proposition 5.4, Corollary 5.5 (limit points `C_v / (2^l m^2)`), and exact verification of all 25 entries of Table 4. |
| `PatternConstants.lean` | Propositions 5.6–5.7, Section 6 bounds `C_v ≤ L_{0,v} ≤ L_v ≤ 2^{|v|}` and finiteness/positivity of `L_{0,v}, L_v`, and the five Section 6 conjectures (`ConjectureLimitPoints`, `ConjectureUpperBound`, `ConjectureThueMorseBound`, `ConjectureRudinShapiroBound`, `ConjectureRudinShapiroDyadicMax`). |
| `BlockSubstitution.lean` | Section 7: Proposition 7.1, Proposition 7.2 (counterexample `v = 1, d = 6` and sharp repair, filtering and negation-halving variants), Proposition 7.3 (stabilization and termination of `\mathrm{Sub}_2` for `2`-uniform morphism fixed points), and Proposition 7.4 (for `v = 0^i`). |

## Formalization Notes

This section records mathematical discrepancies found in the compiled source `Monochromatic_arithmetic_progressions.tex` (`arXiv:2204.05287`, DOI `10.1016/j.tcs.2024.114815`), where a literal compiled statement fails under all standing hypotheses of the paper. For each item below, the formalization proves both an explicit counterexample theorem under standard Lean axioms and the corresponding sharp repaired statement, and all downstream results are proved unconditionally.

1. **Theorem 1.1 (`Monochromatic_arithmetic_progressions.tex:85`) — `s_2(n) = 3` vs. `s_2(n) ≤ 3` for small `d`.**
   - *Source statement*: "Furthermore, for any $d \in \mathbb{N}_{+}$ there exists $n \le d + 4$ such that $t_{dn} = 1$ and $s_2(n) = 3$."
   - *Counterexamples*: For $d = 1$ ($d + 4 = 5$) and $d = 2$ ($d + 4 = 6$), every integer $n \le 6$ satisfies $s_2(n) \le 2$ (the smallest positive integer with $s_2(n) = 3$ is $n = 7$), so no such $n \le d + 4$ exists (`Papers.arxiv_2204_05287.not_exists_thueMorse_mul_true_digitSum_eq_three_one`, `Papers.arxiv_2204_05287.not_exists_thueMorse_mul_true_digitSum_eq_three_two`).
   - *Sharp repair*: Replacing $s_2(n) = 3$ by $s_2(n) \le 3$ (matching the cited result of Morgenbesser, Shallit, and Stoll) holds for all $d \ge 1$ (`Papers.arxiv_2204_05287.exists_thueMorse_mul_true_digitSum_le_three`).

2. **Remark 2 (`Monochromatic_arithmetic_progressions.tex:178-180`) and Equation (17) (`Monochromatic_arithmetic_progressions.tex:1321-1323`) — $\nu_2(d)$-weighted bound for $v = 1$.**
   - *Source statement*: Remark 2 states that Theorem 1.7 (i.e. $A_1(d) \le 2^{k - \nu_2(d)}$ for $1 \le d < 2^k$) holds in the Thue–Morse case $v = 1$ whenever $k$ is odd; Section 7 (Equation (17), lines 1321–1323) similarly claims $A_1(d) \le 2^{\ell(d) - \nu_2(d)}$ for all $d \ne 2^k - 1$.
   - *Counterexample*: When $\nu_2(d) \ge 1$, removing the factor $2^{\nu_2(d)}$ can change exponent parity so that the odd part $d / 2^{\nu_2(d)}$ equals $2^m - 1$ with $m \ge 2$ even. For $k = 3$ (odd) and $d = 6 = 2(2^2 - 1)$ ($\ell(6) = 3$, $\nu_2(6) = 1$, $6 \ne 2^k - 1$), we have $A_1(6) = A_{\mathbf{t}}(3) = 8 > 4 = 2^{3 - \nu_2(6)}$ (`Papers.arxiv_2204_05287.not_patternProgLen_singleton_true_le_general_bound_three_six`, and for every $k \ge 2$ at $d = 3 \cdot 2^{k-2}$ in `Papers.arxiv_2204_05287.not_patternProgLen_singleton_true_le_general_bound_three_mul_two_pow`).
   - *Sharp repair*: For odd $k \ge 1$, the unweighted bound $\max_{1 \le d < 2^k} A_1(d) \le 2^k$ holds (`Papers.arxiv_2204_05287.sup_patternProgLen_singleton_true_Ico_le_two_pow_of_odd`), and the $\nu_2(d)$-weighted bound $A_1(d) \le 2^{k - \nu_2(d)}$ (resp. $A_{\mathbf{t}}(d) \le 2^{\ell(d) - \nu_2(d)}$) holds if and only if $d$ is not of the form $2^j(2^m - 1)$ with $m \ge 2$ even and $j + m = k$ (resp. $d / 2^{\nu_2(d)} \ne 2^m - 1$ for even $m \ge 2$; `Papers.arxiv_2204_05287.patternProgLen_singleton_true_le_general_bound_iff`, `Papers.arxiv_2204_05287.thueMorse_progLen_le_two_pow_binLength_sub_padicValNat`).

3. **Lemma 3.4 (`Monochromatic_arithmetic_progressions.tex:287-296`) — missing boundary guard at $d = [p]_2$ when $p = s$.**
   - *Source statement*: Conditions (a)–(c) on $(p, s, i, j)$ imply that $(i, j)$ is an admissible pair for $(p, s)$, i.e., (A1) and (A2) hold for all $d \in D(p, s)$.
   - *Counterexample*: For $p = s = 101$, $i = 2$, $j = 1$, all hypotheses of Lemma 3.4 hold ($|s| \ge |p| > i$, $j$ odd, $\ell(1) = 1 = i - 1$ with $2^{-1} \cdot 1 = 1/2 < 5/8 = 2^{-3} \cdot 5$, $\sigma = 101$, $\gamma = 1111$, $|p|_{11} + |\sigma|_{11} + |\gamma|_{11} = 3$, and no carry enters the leftmost bit of $\sigma$), yet $d = 5 \in D(101, 101)$ violates (A1) since $2(2^{3-2}\cdot 1 + 1) = 6 \not< 5$, and indeed $A_{\mathbf{r}}(0, 5) = 3 \not< 5/2$ (`Papers.arxiv_2204_05287.not_isAdmissiblePair_main_idea_counterexample`).
   - *Sharp repair*: Under the original hypotheses (a)–(c), (A1) and (A2) hold for every $d \in D(p, s) \setminus \{[p]_2\}$ (`Papers.arxiv_2204_05287.main_idea_conditions_of_ne_binWordVal`), hence for all $d \in D(p, s)$ whenever $p \ne s$ (`Papers.arxiv_2204_05287.isAdmissiblePair_of_main_idea_of_ne`) or when $p = s \implies 2(2^{|p|-i} j + 1) < [p]_2$ (`Papers.arxiv_2204_05287.isAdmissiblePair_of_main_idea`).

4. **Proposition 3.7 (`Monochromatic_arithmetic_progressions.tex:396-408`) — exponent typo $2^{\ell-1} + 1$ for $2^{\ell-2} + 1$.**
   - *Source statement*: For all $d \in D(100, 001) \setminus \{2^k + 1 : k \ge 3\}$, $r_{(2^{\ell-1} + 1)d} = 1$, and line 407 asserts $d/2 > 2^{\ell-1} + 1$.
   - *Counterexample*: Since $d < 2^\ell$, the inequality $d/2 > 2^{\ell-1} + 1$ is impossible for every $d$, and at $d = 73 = [1001001]_2 \in D(100, 001) \setminus \{2^k + 1\}$ ($\ell = 7$) we have $r_{(2^6 + 1)\cdot 73} = r_{4745} = 0$ (`Papers.arxiv_2204_05287.rudinShapiro_problematic1_counterexample`).
   - *Sharp repair*: The binary addition tableau in lines 402–406 corresponds to $(2^{\ell-2} + 1)d$. Replacing $2^{\ell-1} + 1$ by $2^{\ell-2} + 1$ gives $r_{(2^{\ell-2} + 1)d} = 1$ and $2(2^{\ell-2} + 1) < d$ for all $d \in D(100, 001) \setminus \{2^k + 1 : k \ge 3\}$, yielding the intended conclusion $A_{\mathbf{r}}(0, d) < d/2$ (`Papers.arxiv_2204_05287.rudinShapiro_two_pow_sub_two_add_one_mul_of_mem_D100_001`, `Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_lt_of_mem_D100_001`).

5. **Theorem 1.4(iii) (`Monochromatic_arithmetic_progressions.tex:127-136`) and Proposition 3.12 (`Monochromatic_arithmetic_progressions.tex:606-617`) — exception $d = 4$ and typo $A_{\mathbf{r}}(d)$ for $A_{\mathbf{r}}(0, d)$.**
   - *Source statement*: Theorem 1.4(iii) claims that for all integers $d \ge 3$ outside $\{2^k - 1 : k \ge 3 \text{ odd}\} \cup \{2^k + 1 : k \ge 2\} \cup \{39\}$, $A_{\mathbf{r}}(0, d) < d/2$; Proposition 3.12 (line 609) prints $A_{\mathbf{r}}(d) < d/2$ on the same set, and line 614 asserts $A_{\mathbf{r}}(0, 2^k) = 3 < 2^k/2$ for all $k \ge 2$.
   - *Counterexamples*:
     - At $d = 4 = 2^2$, $r_0 = r_4 = r_8 = 0$ and $r_{12} = 1$, so $A_{\mathbf{r}}(0, 4) = 3$, violating $A_{\mathbf{r}}(0, 4) < 4/2 = 2$ (`Papers.arxiv_2204_05287.monoProgLenFrom_rudinShapiro_zero_four`, `Papers.arxiv_2204_05287.not_two_mul_monoProgLenFrom_lt_four`).
     - For the literal $A_{\mathbf{r}}(d) < d/2$ in line 609, at $d = 3$ we have $A_{\mathbf{r}}(3) = 5 \not< 3/2$ (`Papers.arxiv_2204_05287.not_two_mul_monoProgLen_lt_three`).
   - *Sharp repair*: The upper bound $A_{\mathbf{r}}(0, d) \le (d + 3)/2$ and parts (i)–(ii) of Theorem 1.4 hold for all $d \ge 3$; part (iii) and Proposition 3.12 (for $A_{\mathbf{r}}(0, d)$) hold sharply for all $d \ge 3$ with $d \ne 4$ (`Papers.arxiv_2204_05287.two_mul_monoProgLenFrom_lt_of_not_exceptional`, `Papers.arxiv_2204_05287.main1_rudinShapiro_zero`).

6. **Proposition 5.3 (`Monochromatic_arithmetic_progressions.tex:940-960`, also cited on lines 180, 1207, 1323, and 1386) — $A_0(d) = A_{\mathbf{t}}(d)$ fails at $d = 9$.**
   - *Source statement*: "For all positive integers $d$ we have $A_0(d) = A_{\mathbf{t}}(d)$."
   - *Counterexample*: At $d = 9$ and $n = 5$, the $11$ consecutive terms $5 + 9i$ ($0 \le i \le 10$: $5, 14, 23, 32, 41, 50, 59, 68, 77, 86, 95$) each have an odd number of zeros in their canonical binary expansions, whereas $5 + 9 \cdot 11 = 104 = [1101000]_2$ has four zeros, giving $A_0(5, 9) = 11$ and $A_0(9) \ge 11 > 10 = A_{\mathbf{t}}(9)$ (`Papers.arxiv_2204_05287.patternProgLenFrom_singleton_false_five_nine`, `Papers.arxiv_2204_05287.patternProgLen_singleton_true_nine`, `Papers.arxiv_2204_05287.patternProgLen_singleton_false_nine_ne_singleton_true`). In the proof on line 954, prepending $2^l$ adds $l - \ell(n + id)$ padding zeros, so $e_0(2^l + m) = l - e_1(m)$ yields $A_{\mathbf{t}}(d) \le A_0(d)$ rather than equality when $\ell(n + id)$ crosses powers of $2$.
   - *Sharp repair*: The inequality $A_{\mathbf{t}}(d) \le A_0(d)$ holds for all $d \ge 1$ (`Papers.arxiv_2204_05287.patternProgLen_singleton_true_le_singleton_false`), and both displayed dyadic consequences of Proposition 5.3 (`Papers.arxiv_2204_05287.sup_patternProgLen_singleton_false_Icc_le_two_pow`, `Papers.arxiv_2204_05287.patternProgLen_singleton_false_two_pow_sub_one`) as well as the doubling identity $A_0(2d) = A_0(d)$ (`Papers.arxiv_2204_05287.patternProgLen_singleton_false_two_mul`) hold unconditionally.

7. **Proposition 7.2 (`Monochromatic_arithmetic_progressions.tex:1327-1329`) — missing even-power multiples of $2^m - 1$ for $v = 1$.**
   - *Source statement*: For $v \in \{0, 1\}^*$ containing a $1$ and every $d \ge 1$ (except $d = 2^k - 1$ when $v = 1$), $A_v(d)$ equals the maximal length of a monochromatic arithmetic progression of difference $d$ in the words $\gamma_v^s(GH)$ with $GH \in \mathrm{Sub}_2(\mathbf{G}_v)$ and $s = 2\ell(d) - \nu_2(d)$.
   - *Counterexample*: For $v = 1$ and $d = 6$ ($6 \ne 2^k - 1$, $\ell(6) = 3$, $\nu_2(6) = 1$, $s = 5$), every flattened block $\gamma_1^5(GH)$ ($GH \in \mathrm{Sub}_2(\mathbf{G}_1)$) has maximal monochromatic difference-$6$ progression length at most $7$, strictly less than $A_1(6) = 8$ (`Papers.arxiv_2204_05287.six_ne_two_pow_sub_one`, `Papers.arxiv_2204_05287.patternProgLen_singleton_true_six`, `Papers.arxiv_2204_05287.blockSubwordMaxProgLen_singleton_true_six_le_seven`, `Papers.arxiv_2204_05287.not_prop_progressions_in_subwords_singleton_true_six`).
   - *Sharp repair*: The characterization holds for all $|v| \ge 2$ containing a $1$ and all $d \ge 1$ (`Papers.arxiv_2204_05287.patternProgLen_eq_blockSubwordMaxProgLen_of_two_le_length`), and for $v = 1$ whenever the odd part $d / 2^{\nu_2(d)}$ is not of the form $2^m - 1$ with $m \ge 2$ even (`Papers.arxiv_2204_05287.patternProgLen_singleton_true_eq_blockSubwordMaxProgLen`).
