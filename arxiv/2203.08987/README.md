# Formalization of `arxiv-2203.08987` — *Integer partitions with large Dyson rank*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference: Colin Alberts (spelled `Colin Albert` in `main.tex`), Olivia Beckwith, Irfan Demetoglu, Robert Dicks, John H. Smith, and Jasmine Wang, *Integer partitions with large Dyson rank*, [arXiv:2203.08987v2](https://arxiv.org/abs/2203.08987v2) (submitted `2022-03-16`, revised `2022-06-28`; compiled text of `main.tex` strictly preceding `\end{document}`).

---

### Note 1: Sign discrepancy in the Equal-$a_i$ Congruence Remark (Section 1, Line 121)

1. **Location**: `arXiv:2203.08987v2`, Section 1 (*Introduction*), `main.tex`, line 121.
   The printed remark states:
   > Note that if the $a_i$ are all equal, one has $r_1 \equiv r_3 \equiv -r_4 \equiv -r_2 \equiv -r_3 \pmod{m}$, and the statement is not interesting.

2. **Note**:
   When $a_1 = a_2 = a_3 = a_4 = a$, reducing Equations (1.2)–(1.5) modulo $m$ yields:
   - $r_1 \equiv r_3 \pmod{m}$ from Equation (1.2),
   - $r_1 \equiv -r_4 \pmod{m}$ from Equation (1.3),
   - $-r_2 \equiv r_4 \pmod{m}$, i.e., $r_2 \equiv -r_4 \pmod{m}$ from Equation (1.4),
   - $r_2 \equiv r_3 \pmod{m}$ from Equation (1.5).

   Thus the conditions force $r_1 \equiv r_3 \equiv -r_4 \equiv r_2 \pmod{m}$, rather than $-r_4 \equiv -r_2 \equiv -r_3 \pmod{m}$. In particular, neither $-r_4 \equiv -r_2 \pmod{m}$ nor $r_3 \equiv -r_3 \pmod{m}$ holds in general. For example, taking $m = 3$, $a = 1$, and $(r_1, r_2, r_3, r_4) = (1, 1, 1, 2)$ satisfies all positivity hypotheses and all four Equations (1.2)–(1.5) identically, while $-r_4 = -2 \not\equiv -1 = -r_2 \pmod{3}$ and $r_3 = 1 \not\equiv -1 = -r_3 \pmod{3}$. Note that the qualitative conclusion of the remark still holds under the corrected chain $r_1 \equiv r_3 \equiv -r_4 \equiv r_2 \pmod{m}$, since $N^+(r_1, m, 2mn + a) = N^+(r_3, m, 2mn + a)$ and $N^+(r_2, m, 2mn + a) = N^+(-r_4, m, 2mn + a) = N^+(r_4, m, 2mn + a)$.

3. **Lean counterexample**:
   - `Papers.arxiv_2203_08987.erratum_equal_a_congruence_counterexample` in `Papers/arxiv_2203_08987/ResClasses.lean` (proved under standard Lean axioms).

4. **Formalized statement**:
   - `Papers.arxiv_2203_08987.equal_a_congruence_repaired` ($r_1 \equiv r_3 \equiv -r_4 \equiv r_2 \pmod{m}$) and `Papers.arxiv_2203_08987.equal_a_trivial_identity` in `Papers/arxiv_2203_08987/ResClasses.lean`.

---

### Note 2: Omitted `n +` in the Index-Shift Condition for `S_i^- = S_j^+` (Section 3, Line 309)

1. **Location**: `arXiv:2203.08987v2`, Section 3 (*Proof of Theorem 1*), `main.tex`, line 309.
   After reindexing $S_i^-$ with $v = k - s_{ij}$ to obtain the lower limit $v \ge n + \lceil (a_i - 2r_i)/(2m) \rceil - s_{ij}$ on line 307, line 309 states:
   > This is equal to $S_j^+$ if $\lceil \frac{a_i - 2r_i}{2m} \rceil - s_{ij} = n + \lceil \frac{a_j + 2r_j}{2m} \rceil$. Therefore $S_1^+ = S_4^-$ and $S_2^- = S_4^+$ follow from (1.3)–(1.4).

2. **Note**:
   The left-hand side of the displayed condition on line 309 omits the summand $n +$ present on line 307. Without $n +$ on the left-hand side, the equality fails whenever $n \neq 0$ even under Equation (1.4): for instance, using $(m, a_2, r_2, a_4, r_4) = (19, 22, 5, 29, 7)$ from the Section 1 example at $n = 1$, we have $s_{24} = (22 - 5 - (29 + 7))/19 = -1$, so $\lceil (22 - 10)/38 \rceil - s_{24} = 1 - (-1) = 2 \neq 3 = 1 + \lceil (29 + 14)/38 \rceil$. Additionally, the equality $S_1^+ = S_4^-$ corresponds to $S_4^- = S_1^+$ (i.e. $(i, j) = (4, 1)$ rather than $(1, 4)$) under Equation (1.3).

3. **Lean counterexample**:
   - `Papers.arxiv_2203_08987.erratum_shift_lower_bound_counterexample` in `Papers/arxiv_2203_08987/ResClasses.lean` (proved under standard Lean axioms).

4. **Formalized statement**:
   - `Papers.arxiv_2203_08987.shift_lower_bound_repaired` ($m \mid a_i - r_i - (a_j + r_j)$ and $n + \lceil (a_i - 2r_i)/(2m) \rceil - s_{ij} = n + \lceil (a_j + 2r_j)/(2m) \rceil$) and `Papers.arxiv_2203_08987.shift_lower_bound_repaired_symm` in `Papers/arxiv_2203_08987/ResClasses.lean`.

---

### Domain Conventions and Scope Notes

- **Boundary domain hypothesis on Fine–Dyson symmetry (`Papers/arxiv_2203_08987/Defs.lean`, Equation (2.1))**: Because Section 1 defines $P(0) = \emptyset$, the Fine–Dyson symmetry identity $h(n, r) = h(n + r - 1, 2 - r)$ is formalized in `fine_dyson_symmetry` with the explicit boundary hypothesis $2 - n \le r$ (excluding $r = 1 - n$, where $n + r - 1 = 0$ and $P(0) = \emptyset$ gives $h(0, n + 1) = 0$, whereas for $n \ge 1$ the partition $(1, \dots, 1) \in P(n)$ has rank $1 - n$ and gives $h(n, 1 - n) = 1$).
- **Standing $n \ge 1$ domain in Section 4 (`main.tex`, lines 329–330)**: Section 1 defines $p(n) = |P(n)|$ for $n \ge 1$ (with $P(n) = \emptyset$ for $n \le 0$), and the Section 4 interval rank count identity $|\{\lambda \in P(n) : \mathrm{rk}(\lambda) \in [a, b]\}| = p(n - \lceil a \rceil - 1) - p(n - \lfloor b \rfloor - 2)$ for $b \ge a \ge n / 2 - 2$ is formalized with explicit hypothesis $1 \le n$ (`rankIntervalCount_eq_sub_partCount`); `rankIntervalCount_zero_counterexample` notes the $n = 0, a = -2, b = -1$ boundary behavior where $P(0) = \emptyset$ while $p(1) - p(-1) = 1$.
- **Uncompiled draft blocks**: The `%`-commented `thm:largerank` blocks at `main.tex` lines 142–148 and 335–349 lie outside the compiled document and are excluded.

## Source & Attribution

- **Title**: *Integer partitions with large Dyson rank*
- **Author(s)**: Colin Alberts, Olivia Beckwith, Irfan Demetoglu, Robert Dicks, John H. Smith, Jasmine Wang
- **Copyright**: Copyright © 2022 Colin Alberts, Olivia Beckwith, Irfan Demetoglu, Robert Dicks, John H. Smith, Jasmine Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.08987 (`arXiv:2203.08987v2`, submitted `2022-03-16`, revised `2022-06-28`); arXiv math.NT, math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Bibliographic note: the arXiv metadata lists the first author as `Colin Alberts`, whereas `main.tex` line 54 prints `Colin Albert`; the preprint was submitted on `2022-03-16` and updated on `2022-06-28` as `arXiv:2203.08987v2`.)*

## Mathematical Scope & Verification Status

- **Root umbrella**: `Papers/arxiv_2203_08987.lean` (`Papers.arxiv_2203_08987`)
- **Axiom profile**: Verified in Lean 4 (`v4.36.0`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with `0` `sorry`s and zero custom or external axioms.
- **Covered scope**: Formalizes all compiled mathematical definitions, examples, propositions, theorems, and asymptotic formulas in `main.tex` strictly before `\end{document}`:
  - Section 1: partition sets $P(n)$, extended partition function $p(x)$, Dyson rank $\mathrm{rk}(\lambda)$ (including the `(6, 3, 3, 2)` example), rank counts $N(m, n)$, $N(r, m, n)$, and $N^+(r, m, n)$, Theorem 1 (Equations (1.2)–(1.5)), the three worked examples for $m \in \{19, 21, 23\}$, Proposition 2 (and Equation (1.6)), exact count $\#\{\lambda \in P(n) : \mathrm{rk}(\lambda) \ge n / 2\} = p(\lfloor n / 2 \rfloor - 1)$, numerical evaluation $p(40) = 37338$ and $\#\{\lambda \in P(40) : \mathrm{rk}(\lambda) \ge 20\} = 490$, and the Hardy–Ramanujan asymptotic ratio $\sim 2 \exp(\pi (1 - \sqrt{2}) \sqrt{n / 3})$.
  - Section 2: partition union $\lambda \cup \mu$ (including $(4, 2, 2, 1) \cup (7, 4, 2)$), conjugate rank symmetry $\mathrm{rk}(\lambda') = -\mathrm{rk}(\lambda)$ and $N(m, n) = N(-m, n)$, cumulative rank count $h(n, r)$, combinatorial Fine–Dyson symmetry $h(n, r) = h(n + r - 1, 2 - r)$ (Equation (2.1)), part-count partitions $g(k)$, the bijection $g(k) = p(k - 1) - p(k - 2)$ (Equation (2.2)), and the alternative combinatorial proof of Proposition 2.
  - Section 3: auxiliary sums $S_j^-$ (Equation (3.1)) and $S_j^+$ (Equation (3.2)), decomposition $N^+(r_j, m, 2mn + a_j) = S_j^- + S_j^+$, and termwise proof of Theorem 1.
  - Section 4: the interval rank count formula $|\{\lambda \in P(n) : \mathrm{rk}(\lambda) \in [a, b]\}| = p(n - \lceil a \rceil - 1) - p(n - \lfloor b \rfloor - 2)$ for $n \ge 1$ and $b \ge a \ge n / 2 - 2$.
- **Exclusions**: The `%`-commented `thm:largerank` draft blocks (`main.tex` lines 142–148 and 335–349) are uncompiled TeX and excluded; the external histogram image `rankspartitions40.pdf` referenced at line 162 is not included in the source archive.
- **Supporting reusable foundations**: Uses `PaperLib.Combinatorics.Enumerative.PartitionStats` (`Nat.Partition.largestPart` conjugation duality), `PaperLib.Combinatorics.Enumerative.Partition` (`Nat.Partition.card_partition_eq_sum_pentagonal`), `PaperLib.Combinatorics.HardyRamanujan.Asymptotic` (`Nat.Partition.isEquivalent_card_partition_hardyRamanujan`), and `TauCeti.Combinatorics.Enumerative.Partition.Small`.

## Section-to-Module Correspondence

| Compiled Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2 ($P(n)$, $p(x)$, $\mathrm{rk}(\lambda)$, `(6, 3, 3, 2)`, $N(m,n)$, $N(r,m,n)$, $N^+(r,m,n)$, $h(n,r)$, $\lambda \cup \mu$, conjugation symmetry, Fine–Dyson Eq. (2.1)) | `Papers/arxiv_2203_08987/Defs.lean` | `partSet`, `partCount`, `dysonRank`, `dysonRank_example_6332`, `rankCount`, `rankModCount`, `largeRankModCount`, `rankAtMostCount`, `rankAtMostCount_eq_sum_rankCount`, `rankCount_eq_sub_rankAtMostCount`, `partitionUnion`, `partitionUnion_example`, `dysonRank_conjugate`, `rankCount_neg`, `fine_dyson_symmetry`, `fine_dyson_symmetry_witness` |
| Sec. 1 & Sec. 2.1 ($g(k)$, Eq. (2.2), Prop. 2, Eq. (1.6)) | `Papers/arxiv_2203_08987/Symmetry.lean` | `partsCardMemCount`, `partsCardMemCount_eq_sub_partCount`, `rankCount_le_partsCardMemCount`, `rankCount_eq_partsCardMemCount`, `rankCount_le_sub_partCount`, `rankCount_eq_sub_partCount`, `proposition_symmetry_witness` |
| Sec. 1 & Sec. 3 (Thm. 1, Eqs. (1.2)–(1.5), $m \in \{19, 21, 23\}$ Examples, $S_j^-$ Eq. (3.1), $S_j^+$ Eq. (3.2), formalization notes repairs) | `Papers/arxiv_2203_08987/ResClasses.lean` | `resMinusSum`, `resPlusSum`, `resMinusSum_eq_sum_Icc`, `resPlusSum_eq_sum_Icc`, `largeRankModCount_eq_resMinusSum_add_resPlusSum`, `resclasses_theorem`, `resclasses_example_19`, `resclasses_example_21`, `resclasses_example_23`, `resclasses_example_19_nonempty_witness`, `erratum_equal_a_congruence_counterexample`, `equal_a_congruence_repaired`, `erratum_shift_lower_bound_counterexample`, `shift_lower_bound_repaired` |
| Sec. 1 & Sec. 4 ($\#\{\mathrm{rk}(\lambda) \ge n/2\} = p(\lfloor n/2 \rfloor - 1)$, $n=40$ values, Hardy–Ramanujan ratio, Sec. 4 interval count) | `Papers/arxiv_2203_08987/Asymptotics.lean` | `largePosRankCount`, `rankIntervalCount`, `rankIntervalCount_eq_sub_partCount`, `card_filter_rank_mem_Icc_eq_sub_partCount`, `largePosRankCount_eq_partCount`, `largePosRankCount_eq_partCount_floor_real`, `partCount_40`, `largePosRankCount_40`, `largePosRankCount_div_partCount_isEquivalent`, `partCount_floor_half_sub_one_div_partCount_isEquivalent` |
