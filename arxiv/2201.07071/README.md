# Counting Characters of Small Degree in Upper Unitriangular Groups (`arXiv:2201.07071v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor statement discrepancies found while formalizing Maria Loukaki, *Counting characters of small degree in upper unitriangular groups*, `arXiv:2201.07071v1` (`main.tex`). Each entry cites the exact compiled source location, describes the discrepancy and its sharp correction, and references a compiling Lean counterexample on genuine upper-unitriangular matrix groups together with the verified amended theorem.

---

### 1. Sign discrepancy in the `i₁ < i₂` Case 2 stabilizer condition (`arXiv:2201.07071v1`, Section 3, line 380)

- **Source location**: `main.tex`, Section 3 (`Case 2`), line 380.
- **Note**: For the length-2 quasimonomial matrix $T_{i_1, i_2} = f_1 E_{i_1, 1} + f_2 E_{i_2, 2}$ with $1 \le i_1 < i_2 \le n - 2$ and $f_1, f_2 \in \mathbf{F}^\times$, the paper writes that $(A, B) \in H_{n, 2, T_{i_1, i_2}} \le U_{n - 2} \times U_2$ satisfies
  $$a_{i_1, i_2} = -\frac{f_1}{f_2}\, b_{1, 2}.$$
  Under the group action $T^{(A, B)} = A^{-1} T B$ (Theorem 1 and Proposition 1), the stabilizer condition $A^{-1} T B = T$ is equivalent to $T B = A T$. Comparing the $(i_1, 2)$ entry gives $f_1 b_{1, 2} = a_{i_1, i_2} f_2$, so the exact relation is
  $$a_{i_1, i_2} = +\frac{f_1}{f_2}\, b_{1, 2}.$$
  Because $b_{1, 2}$ is uniquely determined by $a_{i_1, i_2}$ in either sign convention, the isomorphism $H_{n, 2, T_{i_1, i_2}} \cong Q_{n - 2, i_1, i_2}$ and all subsequent character-counting equations (Eq. (3.7) onward) remain unaffected.
- **Lean counterexample**: `Papers.arxiv_2201_07071.stabilizer_lengthTwo_sign_counterexample` in `Papers/arxiv_2201_07071/CaseTwoOrbit.lean` exhibits $s = 2$, $i_1 = 0$, $i_2 = 1$, $f_1 = f_2 = 1$ over $\mathbb{F}_3 = \mathrm{ZMod}\ 3$, $A = I + (-1) E_{0, 1} \in Q_{2, 0, 1}$, and $B = I + E_{0, 1} \in U_2(\mathbb{F}_3)$ satisfying $a_{0, 1} = -(f_1 / f_2) b_{0, 1}$ yet $(A, B) \notin \mathrm{Stab}(T)$.
- **Amended Lean statement**: `Papers.arxiv_2201_07071.mem_unitriangularStabilizer_lengthTwo_lt_iff` in `Papers/arxiv_2201_07071/CaseTwoOrbit.lean`.

---

### 2. Index-range discrepancy for linear characters of $Q_{n, i, j}$ (`arXiv:2201.07071v1`, Section 4, lines 449–458, Eq. (4.2))

- **Source location**: `main.tex`, Section 4, lines 449–458 (Eq. (4.2)).
- **Note**: Preceding Eq. (4.2), the text states that for $Q_{n, i, i+1}$ with $2 \le i \le n - 2$ there are $n - 1$ minimal pairs, and for $Q_{n, i, j}$ with
  $$1 < i < j - 1 \le n - 1$$
  (1-indexed) there are $n$ minimal pairs $(k, k+1)$ ($k \ne i - 1, j - 1$, $1 \le k \le n - 1$) together with $(i - 1, i + 1)$, $(i, j)$, and $(j - 1, j + 1)$, concluding
  $$N_1(Q_{n, i, j}) = \begin{cases} q^{n - 1} & \text{if } i = j - 1, \\ q^n & \text{if } i < j - 1. \end{cases}$$
  There are two boundary/endpoint discrepancies in the stated range:
  1. **Upper endpoint $j = n$**: Since $j - 1 \le n - 1$ is equivalent to $j \le n$, the literal inequality $1 < i < j - 1 \le n - 1$ includes $j = n$. When $j = n$, the pair $(j - 1, j + 1) = (n - 1, n + 1)$ lies outside $\{1, \dots, n\}$, so there are only $n - 1$ minimal pairs (not $n$) and $N_1(Q_{n, i, n}) = q^{n - 1} \ne q^n$ when $i < n - 1$ (and similarly $N_1(Q_{n, n - 1, n}) = q^{n - 2} \ne q^{n - 1}$ when $i = n - 1$ and $n \ge 3$).
  2. **Lower endpoint $i = 1$**: Requiring $1 < i$ excludes $i = 1$, although Eq. (4.2) holds for $i = 1 < j \le n - 1$ (including $j = 2$, where $Q_{n, 1, 2} = U_n$ has $N_1(U_n) = q^{n - 1}$, and $j > 2$, where $(i - 1, i + 1)$ and the skipped pair $(0, 1)$ both drop out, leaving $n$ minimal pairs) and is applied at $i = 1$ later in the paper to $Q_{n - 2, 1, 3}$ (Eq. (5.2)) and $Q_{n - 2, 1, 4}$ (Eq. (7.2)).
- **Lean counterexamples**:
  - `Papers.arxiv_2201_07071.numIrredChar_one_qSubgroup_five_one_four` in `Papers/arxiv_2201_07071/SmallDegreeOneTwo.lean` proves over every nontrivial finite ring $F$ of order $q$ that $Q_{5, 2, 5}$ (0-indexed `Q_{5, 1, 4}`), which satisfies every literal inequality $1 < 2 < 5 - 1 \le 5 - 1$ on line 451, has $N_1(Q_{5, 2, 5}) = q^4 \ne q^5$.
  - `Papers.arxiv_2201_07071.numIrredChar_one_qSubgroup_four_zero_three` in `SmallDegreeOneTwo.lean` (and `index_commutator_qSubgroup_four_zero_three` in `PatternGroup.lean`) shows similarly that $N_1(Q_{4, 1, 4}) = q^3 \ne q^4$ over every nontrivial finite ring $F$.
- **Amended Lean statements**:
  - `Papers.arxiv_2201_07071.numIrredChar_one_qSubgroup` in `Papers/arxiv_2201_07071/SmallDegreeOneTwo.lean` (and `index_commutator_qSubgroup` in `PatternGroup.lean`) establishes Eq. (4.2) on the sharp interior range $1 \le i < j \le n - 1$.
  - `Papers.arxiv_2201_07071.numIrredChar_one_qSubgroup_last` in `Papers/arxiv_2201_07071/SmallDegreeOneTwo.lean` (and `index_commutator_qSubgroup_last` in `PatternGroup.lean`) gives the exact boundary count $N_1(Q_{n, i, n}) = q^{n - 2}$ (if $i = n - 1$) and $q^{n - 1}$ (if $i < n - 1$) for $n \ge 3$.

## Source & Attribution

- **Title**: *Counting characters of small degree in upper unitriangular groups*
- **Author**: Maria Loukaki
- **Copyright**: Copyright © 2011 Maria Loukaki (retained under the Creative Commons license)
- **Source**: <https://arxiv.org/abs/2201.07071> (`arXiv:2201.07071v1`; *Journal of Pure and Applied Algebra* 215, no. 2 (2011), 154–160)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL <https://creativecommons.org/licenses/by/4.0/>, legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: Both the original preprint and this adapted formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2201_07071.lean` and `Papers/arxiv_2201_07071/*.lean`) along with `README.md` is an AI-generated adapted work translating and formalizing the mathematical definitions, statements, and proofs of `arXiv:2201.07071v1` in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Maria Loukaki's paper `arXiv:2201.07071v1`, proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using the canonical upper unitriangular group carrier `TauCeti.upperUnitriangularGroup (Fin n) F` and character degree counter `Papers.arxiv_2201_07071.numIrredCharOfDegree G k`. All formalization declarations live inside `namespace Papers.arxiv_2201_07071`.

Every definition, theorem, proposition, lemma, and displayed counting formula in Sections 2–7 of the paper is proved unconditionally from first principles—including the cited auxiliary tools from Marjoram (1999) on $\mathrm{Irr}(M_{n,t})$, Clifford–Gallagher theory for semidirect products with an abelian normal subgroup, and Isaacs (2007) Theorem 2.1 on commutator subgroups of pattern groups. Background remarks in Section 1 concerning general character degrees $\{q^e : 0 \le e \le \mu(n)\}$ (Isaacs 1995, Huppert 1998) and the open $e \ge 4$ cases of Lehrer's and Isaacs's conjectures are outside the paper's proofs and are not asserted as axioms.

## Source Correspondence

| Paper section / labels | Module | Key declarations (in `Papers.arxiv_2201_07071`) |
|:--- |:--- |:--- |
| Sec. 1 (Introduction: `N_k(G)`, $e = 0$, Lehrer & Isaacs conjectures for $e \le 3$) | `CliffordCount.lean`, `CaseOneReduction.lean`, `DegreeThree.lean` | `numIrredCharOfDegree`, `numIrredChar_one_upperUnitriangularGroup_all`, `lehrerSmallDegPoly`, `isaacsSmallDegPoly`, `lehrer_conjecture_le_three`, `isaacs_conjecture_le_three` |
| Sec. 2 (Definition 1, Eq. (2.1), Theorem 1) | `Quasimonomial.lean` | `IsQuasimonomial`, `quasimonomialLength`, `exists_standardForm_of_isQuasimonomial`, `existsUnique_isQuasimonomial_mem_unitriangularOrbit` |
| Sec. 3 (`M_{n,t}`, `H_{n,t}`, Eq. (3.1), Proposition 1, Eq. (3.2), unnumbered `N_k(G)` display, Eq. (3.3)) | `CliffordCount.lean`, `DualAction.lean` | `numIrredCharOfDegree_eq_sum_of_abelian_normal_complement`, `blockAbelianSubgroup`, `blockComplementSubgroup`, `traceCharEquiv`, `traceChar_conjNormal`, `quasimonomialFinset`, `numIrredCharOfDegree_upperUnitriangularGroup_eq_sum` |
| Sec. 3 Case 1 (`P_{n,i}`, Eq. (3.4), Eq. (3.5), $N_1(U_n)$) | `PatternGroup.lean`, `CaseOneReduction.lean` | `trivialColSubgroup`, `numIrredChar_case1`, `numIrredChar_case1_split`, `numIrredChar_one_succ`, `numIrredChar_one_upperUnitriangularGroup` |
| Sec. 3 Case 2 (`Q_{n,i_1,i_2}`, Eq. (3.6), Eq. (3.7), Eq. (3.8), Eq. (3.9)) | `CaseTwoOrbit.lean`, `CaseTwoReduction.lean` | `qSubgroup`, `mem_unitriangularStabilizer_lengthTwo_lt_iff`, `stabilizer_lengthTwo_sign_counterexample`, `numIrredChar_case2_eq_s3`, `sum_qSubgroup_last`, `numIrredChar_case2_eq_s4` |
| Sec. 4 (Section 4, Eq. (4.1), Eq. (4.2)) | `PatternGroup.lean`, `SmallDegreeOneTwo.lean` | `IsClosedPattern`, `patternSubgroup`, `minimalPairs`, `commutator_patternSubgroup_eq`, `numIrredChar_one_trivialColSubgroup`, `numIrredChar_one_qSubgroup`, `numIrredChar_one_qSubgroup_last` |
| Sec. 5 (Eq. (5.1), Eq. (5.2), Eq. (5.3), Eq. (5.4), Eq. (5.5), Eq. (5.6)) | `IntValuedPoly.lean`, `SmallDegreeOneTwo.lean` | `numIrredChar_card_upperUnitriangularGroup_rec`, `numIrredChar_card_upperUnitriangularGroup`, `numIrredChar_sq_upperUnitriangularGroup_rec`, `numIrredChar_sq_upperUnitriangularGroup_eq_eval_degTwoPoly`, `numIrredChar_sq_eq_rec_trivialColSubgroup`, `numIrredChar_card_trivialColSubgroup_four_one`, `numIrredChar_card_trivialColSubgroup_pred_one` |
| Sec. 6 (Eq. (6.1), Eq. (6.2), Eq. (6.3)) | `QOneThree.lean`, `SmallDegreeOneTwo.lean` | `numIrredChar_qSubgroup_zero_two`, `numIrredChar_qSubgroup_four_zero_two`, `numIrredChar_card_qSubgroup_five_zero_two`, `numIrredChar_card_qSubgroup_zero_two_of_six_le` |
| Sec. 7 ($n < 5$, $n = 5, 6$, Eq. (7.1), Eqs. (7.2)–(7.5), Lemma 1) | `IntValuedPoly.lean`, `DegreeThree.lean` | `mem_intValuedInt_of_eval_consecutive`, `degThreeCoeffAInt`–`FInt`, `numIrredChar_cube_upperUnitriangularGroup_of_lt_five`, `numIrredChar_cube_upperUnitriangularGroup_seven`, `numIrredChar_cube_upperUnitriangularGroup_rec`, `numIrredChar_cube_upperUnitriangularGroup` |

## Intended-Domain Non-Vacuity

Over concrete finite fields $\mathbb{F}_2 = \mathrm{ZMod}\ 2$ and $\mathbb{F}_3 = \mathrm{ZMod}\ 3$, `Papers/arxiv_2201_07071/DegreeThree.lean` evaluates the headline formulas explicitly on non-abelian unitriangular groups:

- $N_8(U_5(\mathbb{F}_2)) = 6$ (`numIrredChar_cube_upperUnitriangularGroup_five_zmod_two`)
- $N_{27}(U_5(\mathbb{F}_3)) = 30$ (`numIrredChar_cube_upperUnitriangularGroup_five_zmod_three`)
- $N_8(U_7(\mathbb{F}_2)) = 316$ (`numIrredChar_cube_upperUnitriangularGroup_seven_zmod_two`)
- $N_8(U_8(\mathbb{F}_2)) = 1208$ (`numIrredChar_cube_upperUnitriangularGroup_eight_zmod_two`)

See `## Formalization Notes` for two minor statement discrepancies in `arXiv:2201.07071v1` and their verified Lean repairs and counterexamples.
