# Semi-overlap Functions and Novel Fuzzy Reasoning Algorithms with Applications (`arXiv:2203.00437v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaohong Zhang, Mei Wang, Benjamín Bedregal, Mengyuan Li, and Rong Liang,
*"Semi-overlap Functions and Novel Fuzzy Reasoning Algorithms with Applications"*,
`arXiv:2203.00437v1` (2022).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing
Xiaohong Zhang, Mei Wang, Benjamín Bedregal, Mengyuan Li, and Rong Liang,
*"Semi-overlap Functions and Novel Fuzzy Reasoning Algorithms with Applications"*,
`arXiv:2203.00437v1` (March 2022, https://arxiv.org/abs/2203.00437; compiled source
`3-1.tex`), covering Theorem 3.6(6), Table 1 Rows (4) and (8), Definition 4.7(4),
Algorithm 1 / Theorem 4.9 under duplicate rule antecedents, Step 3 trapezoidal fuzzification,
and the upper-right residual branch of $SO_4$. Every item below affects the mathematical truth
of a compiled statement or displayed formula under standard real/fuzzy-set semantics and is
accompanied by a Lean 4 counterexample on the paper's genuine carriers (`unitInterval` and
`FuzzySet`) together with a proved repaired characterization.

---

### 1. Section 3.1, Theorem 3.6 — One-Sided Continuity Direction of $f + g$

- **Source location**: `3-1.tex`, lines 403–452 (`arXiv:2203.00437v1`),
  specifically condition `(6)` (line 420) and step `(S5)` of the $(\Leftarrow)$ proof (line 451).
- **Note**: Theorem 3.6 characterizes semi-overlap functions as quotients
  $SO(u, v) = \frac{f(u, v)}{f(u, v) + g(u, v)}$ where condition `(6)` states that $f$ is
  left-continuous and $f + g$ is right-continuous. Line 451 argues that right-continuity of $f + g$
  implies left-continuity of $\frac{1}{f + g}$. Because $t \mapsto 1 / t$ on $(0, \infty)$ is
  strictly decreasing and continuous (rather than order-preserving), composing a right-continuous
  map (limits from above in the domain) with $t \mapsto 1 / t$ yields a map continuous from the
  right in the domain, not from the left. Thus $(\Leftarrow)$ does not hold under printed `(1)–(6)`:
  define $f(u, v) = u v$ and
  $$g(u, v) = \begin{cases} 0, & (u, v) = (1, 1), \\ 1/2, & (u, v) \ne (1, 1) \land \min(u, v) \ge 1/2, \\ 1, & \min(u, v) < 1/2. \end{cases}$$
  Then $f(u, v) + g(u, v) > 0$ across all of $[0, 1]^2$ (at $(1, 1)$ one has $f + g = 1 + 0 = 1$,
  and elsewhere $g \ge 1/2 > 0$), and all six printed conditions `(1)–(6)` hold (with $f + g$ both
  jointly and coordinatewise right-continuous), yet for $w < 1/2$ one has
  $SO(1, w) = \frac{w}{w + 1} \le \frac{1}{3}$ whereas $SO(1, 1/2) = \frac{1/2}{1/2 + 1/2} =
  \frac{1}{2}$, failing left-continuity at $(1, 1/2)$. Meanwhile, the paper's $(\Rightarrow)$
  construction $f = SO$, $g = 1 - SO$ has $f + g \equiv 1$, which is continuous on both sides.
- **Lean counterexample**: `Papers.arxiv_2203_00437.thm36CounterexampleF`, `Papers.arxiv_2203_00437.thm36CounterexampleG`,
  `Papers.arxiv_2203_00437.thm36Counterexample_add_ne_zero`, `Papers.arxiv_2203_00437.thm36CounterexampleSO`,
  `Papers.arxiv_2203_00437.not_isSemiOverlap_thm36CounterexampleSO`, and
  `Papers.arxiv_2203_00437.exists_div_add_printed_and_not_isSemiOverlap` in
  `Papers/arxiv_2203_00437/SemiOverlap.lean`.
- **Amended statements**: Forward direction under the printed conditions `(1)–(6)` in
  `Papers.arxiv_2203_00437.IsSemiOverlap.exists_div_add_printed`, and two exact bidirectional `iff`
  characterizations: `Papers.arxiv_2203_00437.isSemiOverlap_iff_exists_div_add` (requiring second-variable
  left-continuity of both $f$ and $f + g$) and
  `Papers.arxiv_2203_00437.isSemiOverlap_iff_exists_div_add_leftContinuous` (requiring second-variable
  left-continuity of both $f$ and $g$).

---

### 2. Section 3.2, Table 1, Row (4) — Harmonic-Overlap Residual Cutoff and Clamping

- **Source location**: `3-1.tex`, lines 530–540 (`arXiv:2203.00437v1`).
- **Note**: For the harmonic overlap function
  $SO(u, v) = 0$ if $u + v = 0$ and $\frac{2 u v}{u + v}$ otherwise (`Papers.arxiv_2203_00437.harmonicSemiOverlap`),
  Table 1 Row (4) lists the residual implication as $1$ when $u = 0$ and
  $\max\left\{0, \frac{u v}{2 u - v}\right\}$ otherwise. Solving
  $\frac{2 u w}{u + w} \le v$ for $w \in [0, 1]$ gives $(2 u - v) w \le u v$. Whenever
  $2 u - v \le 0$ (for example at $(u, v) = (1/4, 3/4)$, where $2 u - v = -1/4 \ne 0$), every
  $w \in [0, 1]$ satisfies $SO(u, w) \le v$, so $I_{SO}(1/4, 3/4) = 1$ whereas the printed formula
  gives $\max\{0, -3/4\} = 0$. Moreover, when $0 < 2 u - v < u v$ (for example at
  $(u, v) = (1/2, 3/4)$, where $2 u - v = 1/4 > 0$), every $w \in [0, 1]$ again satisfies
  $(2 u - v) w \le u v$, so $I_{SO}(1/2, 3/4) = 1$ whereas the printed formula evaluates to
  $\frac{3/8}{1/4} = \frac{3}{2} \notin [0, 1]$. The exact boundary for $I_{SO}(u, v) = 1$ on
  $[0, 1]^2$ is $2 u \le (u + 1) v$.
- **Lean counterexamples**: `Papers.arxiv_2203_00437.table1Row4PrintedResid_ne_residualImplication` and
  `Papers.arxiv_2203_00437.table1Row4PrintedResid_notMem_Icc` in
  `Papers/arxiv_2203_00437/ResidualImplication.lean`.
- **Formalized statement**: `Papers.arxiv_2203_00437.coe_residualImplication_harmonicSemiOverlap` proves that on
  $[0, 1]^2$, $I_{SO}(u, v) = 1$ if $2 u \le (u + 1) v$ and $\frac{u v}{2 u - v} \in [0, 1)$
  otherwise (where $2 u - v > 0$ holds strictly on the second branch).

---

### 3. Section 3.2, Table 1, Row (8) — Arithmetic Mean Boundary Failure and Lower Clamping

- **Source location**: `3-1.tex`, lines 563–568 (`arXiv:2203.00437v1`).
- **Note**: Table 1 lists $A(u, v) = \frac{u + v}{2}$ under the column of
  semi-overlap functions with residual $1$ if $u \le 2 v - 1$ and $2 v - u$ otherwise. First, at
  $(u, v) = (1, 0)$ one has $u v = 0$ while $A(1, 0) = 1/2 \ne 0$, so $A$ does not satisfy the
  semi-overlap boundary condition `(S2)` (nor is it a fuzzy conjunction or residuated on $[0, 1]$:
  the set $\{w \in [0, 1] \mid A(1, w) \le 1/4\}$ is empty). Second, when $u > 2 v$ (for example
  at $(u, v) = (1, 1/4)$), the printed expression $2 v - u = -1/2$ lies outside $[0, 1]$, whereas
  the lattice supremum $\sup\{w \in [0, 1] \mid \frac{u + w}{2} \le v\}$ in $[0, 1]$ evaluates to
  $\sup \emptyset = 0$.
- **Lean counterexamples**: `Papers.arxiv_2203_00437.not_isSemiOverlap_arithMeanBinaryOp`,
  `Papers.arxiv_2203_00437.not_isConjunctor_arithMeanBinaryOp`,
  `Papers.arxiv_2203_00437.not_isResidualAdjoint_arithMeanBinaryOp`, and
  `Papers.arxiv_2203_00437.table1Row8PrintedResid_notMem_Icc` in
  `Papers/arxiv_2203_00437/ResidualImplication.lean`.
- **Formalized statement**: `Papers.arxiv_2203_00437.coe_residualImplication_arithMeanBinaryOp` proves the exact
  three-region evaluation of $\sup\{w \in [0, 1] \mid \frac{u + w}{2} \le v\}$ on $[0, 1]^2$: $1$
  when $u \le 2 v - 1$, $\max(0, 2 v - u)$ otherwise.

---

### 4. Section 4.2, Definition 4.7 — Order Direction in Axiom `(4)` of Similarity Measures

- **Source location**: `3-1.tex`, lines 1032–1044
  (`arXiv:2203.00437v1`), citing H. Bustince, E. Barrenechea, and M. Pagola, *Pattern Recognition
  Letters* 29 (2008), 525–536 (`\cite{Bustince4}`).
- **Note**: Condition `(4)` is printed on line 1041 as
  $A \le B \le C \le D \implies S(A, B) \le S(C, D)$, whereas the standard similarity-measure axiom
  of Bustince et al. (2008) requires $A \le B \le C \le D \implies S(A, D) \le S(B, C)$ (larger
  enclosing interval yields smaller similarity). On any nonempty universe $U$, instantiating the
  printed condition `(4)` at $A = B = C = \bot$ and $D = \top$ together with condition `(3)`
  ($S(X, Y) = 1 \iff X = Y$) forces $1 = S(\bot, \bot) \le S(\bot, \top) \le 1$, hence
  $S(\bot, \top) = 1$ and $\bot = \top$, which is impossible on nonempty $U$; in particular, the
  normalized Hamming similarity of Example 4.8 would violate printed `(4)` on every nonempty finite
  universe.
- **Lean counterexample**: `Papers.arxiv_2203_00437.not_isLiteralDef47Similarity` in
  `Papers/arxiv_2203_00437/QuintupleImplication.lean`.
- **Formalized statement**: `Papers.arxiv_2203_00437.IsBustinceSimilarity` formulates the Bustince et al. (2008)
  axiom $A \le B \le C \le D \implies S(A, D) \le S(B, C)$, and
  `Papers.arxiv_2203_00437.isBustinceSimilarity_hammingFuzzySimilarity` proves that Example 4.8 satisfies all
  five axioms on every nonempty finite universe.

---

### 5. Section 4.2, Algorithm 1 & Theorem 4.9 — Reducibility Under Duplicate Rule Antecedents

- **Source location**: `3-1.tex`, lines 1057–1090
  (`arXiv:2203.00437v1`), specifically the proof of Theorem 4.9 on line 1089 (alongside routine
  index typoes in Algorithm 1 on lines 1065–1078 where $x \in X$ denotes $x \in U_j$, the union in
  $B^*_i$ ranges over the $n$ attributes $j$, and $S$ / $I$ range over the $m$ rules $i$).
- **Note**: Theorem 4.9 states that if every $A_{ij}$ is normal and
  $A^*_j = A_{i_0 j}$ for all $j$, then Algorithm 1 outputs $B^* = B_{i_0}$. On line 1089, the proof
  deduces from $S = S_{i_0} = 1$ that $w_i = \frac{1 - S}{2} = 0$ for all $i \ne i_0$. However, by
  Definition 4.7(3), $S_i = 1$ holds for every rule $i$ whose antecedent tuple coincides with that
  of rule $i_0$ ($\forall j,\, A_{ij} = A_{i_0 j}$). Any such rule belongs to the argmax set
  $I = \{i \mid S_i = S\}$ and receives weight $w_i = \frac{1 + S}{2} = 1$, so Algorithm 1 produces
  $\bigsqcup_{\{i \mid \forall j,\, A_{ij} = A_{i_0 j}\}} B_i$, which strictly exceeds $B_{i_0}$
  whenever a second rule shares rule $i_0$'s normal antecedents with $B_i \not\le B_{i_0}$.
- **Lean counterexample**: `Papers.arxiv_2203_00437.exists_alg1Output_at_rule_ne` in
  `Papers/arxiv_2203_00437/QuintupleImplication.lean`.
- **Amended statements**: `Papers.arxiv_2203_00437.IsSemiOverlap.alg1Output_at_rule_eq_iSup` proves the exact
  unconditional output formula $B^* = \bigsqcup_{\{i \mid \forall j,\, A_{ij} = A_{i_0 j}\}} B_i$;
  `Papers.arxiv_2203_00437.IsSemiOverlap.alg1Output_at_rule_eq_iff` characterizes $B^* = B_{i_0}$ via
  $\forall i,\, (\forall j,\, A_{ij} = A_{i_0 j}) \implies B_i \le B_{i_0}$; and
  `Papers.arxiv_2203_00437.IsSemiOverlap.alg1Output_at_rule_eq_of_distinct_antecedents` recovers $B^* = B_{i_0}$
  under distinct antecedent tuples (covering Example 4.6 in `Papers.arxiv_2203_00437.alg1Output_ex46_eq`).

---

### 6. Section 5.2, Step 3 — Printed Trapezoidal Fuzzifier Ramp Slope and Falling-Branch Domain

- **Source location**: `3-1.tex`, lines 1256–1263
  (`arXiv:2203.00437v1`), compared with Tables 3 and 6 (lines 1330–1378 and 1492–1527).
- **Note**: For a crisp interval $[a, b]$ from Rule Set (II), Tables 3 and 6
  consistently parameterize the trapezoidal fuzzy set as
  $\mathrm{Tra}(a - 0.25,\, a + 0.1,\, b - 0.1,\, b + 0.25)$, whose rising and falling supports have
  width $(a + 0.1) - (a - 0.25) = 0.35 = \frac{7}{20}$ and therefore slope $\frac{20}{7}$. In the
  piecewise display on lines 1258–1260, the factor $0.1$ was omitted when inverting $0.35$, yielding
  printed slopes $\pm \frac{2}{7}$ instead of $\pm \frac{20}{7}$ (so the rising expression reaches
  only $\frac{1}{10} \ne 1$ at the left core endpoint $u = a + 0.1$), and the right endpoint of the
  third branch was printed as $a + 0.25$ instead of $b + 0.25$ (making $\{u \mid b - 0.1 \le u \le
  a + 0.25\}$ empty on rules with $b - a > 0.35$, such as Rule 1's $u_1$-interval $[-2.41, -1.26]$).
- **Lean counterexamples**: `Papers.arxiv_2203_00437.printedStep3RisingRamp_ne_one` and
  `Papers.arxiv_2203_00437.printedStep3FallingDomain_rule1_empty` in
  `Papers/arxiv_2203_00437/Classification.lean`.
- **Formalized statement**: `Papers.arxiv_2203_00437.majorPremiseTrapezoid` formalizes
  $\mathrm{Tra}(a - 1/4,\, a + 1/10,\, b - 1/10,\, b + 1/4)$, with exact four-branch piecewise
  evaluation in `Papers.arxiv_2203_00437.coe_majorPremiseTrapezoid_piecewise` and verification against all 26
  tabulated entries of Tables 3 and 6 (`Papers.arxiv_2203_00437.bananaTable3U1Params` and
  `Papers.arxiv_2203_00437.bananaTable3U2Params`) in `Papers.arxiv_2203_00437.bananaTable3Params_eq`.

---

### 7. Section 5.3, $SO_4$ Residual Implication $\to_4$ — Upper-Right Branch Formula

- **Source location**: `3-1.tex`, lines 1471–1487
  (`arXiv:2203.00437v1`).
- **Note**: On $u, w \in (0.5, 1]$,
  $u \odot_4 w = \frac{1 + \min(2 u - 1, 2 w - 1)\max((2 u - 1)^2, (2 w - 1)^2)}{2}$. Writing
  $x = 2 u - 1 > 0$, $y = 2 w - 1 > 0$, and $t = 2 v - 1 \ge 0$ for $v \in [0.5, 1]$, one has
  $\min(x, y)\max(x^2, y^2) = \max(x^2 y, x y^2)$, so $u \odot_4 w \le v$ is equivalent to the
  conjunction $x^2 y \le t \land x y^2 \le t$, i.e.,
  $y \le \min\left(\sqrt{\frac{2 v - 1}{2 u - 1}},\, \frac{2 v - 1}{(2 u - 1)^2}\right)$. The
  displayed formula on line 1482 prints $\max$ instead of $\min$ and numerator $v$ instead of
  $2 v - 1$ in the second fraction:
  $\min\left\{1,\, \max\left\{\frac{\sqrt{2 v - 1}}{2\sqrt{2 u - 1}},\,
  \frac{v}{2(2 u - 1)^2}\right\} + \frac{1}{2}\right\}$. In particular, since $1$ is neutral for
  $SO_4$, any residual implication must satisfy $I_{SO_4}(1, 3/4) = 3/4$, whereas the printed
  formula evaluates at $(1, 3/4)$ to $\max\left(\frac{\sqrt{2}}{4}, \frac{3}{8}\right) + \frac{1}{2}
  = \frac{7}{8} \ne \frac{3}{4}$.
- **Lean counterexample**: `Papers.arxiv_2203_00437.so4PrintedResid_ne_residualImplication` (with
  `Papers.arxiv_2203_00437.so4PrintedResid_one_threeQuarters` and
  `Papers.arxiv_2203_00437.coe_residualImplication_so4Op_one_threeQuarters`) in
  `Papers/arxiv_2203_00437/Classification.lean`.
- **Formalized statement**: `Papers.arxiv_2203_00437.coe_residualImplication_so4Op` and
  `Papers.arxiv_2203_00437.coe_residualImplication_so4Op_eq_ite` prove the exact closed-form evaluation of
  $I_{SO_4}(u, v)$ across $[0, 1]^2$: $1$ when $u \le v$, $v$ when $v < 1/2 < u$ (or $v < u \le
  1/2$), and $\frac{1}{2} + \frac{1}{2}\min\left(\sqrt{\frac{2 v - 1}{2 u - 1}},\,
  \frac{2 v - 1}{(2 u - 1)^2}\right)$ when $1/2 \le v < u$.

## Source & Attribution

- **Title**: *Semi-overlap Functions and Novel Fuzzy Reasoning Algorithms with Applications*
- **Authors**: Xiaohong Zhang, Mei Wang, Benjamín Bedregal, Mengyuan Li, and Rong Liang
- **Copyright**: Copyright © 2022 Xiaohong Zhang, Mei Wang, Benjamín Bedregal, Mengyuan Li, and
  Rong Liang (retained under the source license)
- **Source**: https://arxiv.org/abs/2203.00437 — formalized from `arXiv:2203.00437v1` (submitted
  March 1, 2022; compiled source `3-1.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (Legal Code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original source preprint is licensed "as-is" and without
  warranties or representations of any kind, as set forth in Section 5 (Disclaimer of Warranties and
  Limitation of Liability) of the CC BY 4.0 Legal Code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 files (`Papers/arxiv_2203_00437.lean` and
  `Papers/arxiv_2203_00437/*.lean`), together with `Papers/arxiv_2203_00437/README.md` and
  `## Formalization Notes`, constitute an AI-generated formalization adapted from
  `arXiv:2203.00437v1`, translating the paper's definitions, propositions, theorems, examples, and
  fuzzy reasoning/classification algorithms into Lean 4 and supplying verified refinements where
  displayed formulas in `v1` contain statement discrepancies. No endorsement by, or affiliation
  with, the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Covers Sections 2, 3, 4, and 5 of `arXiv:2203.00437v1` on the real unit
  interval `unitInterval` ($[0, 1]$) and `FuzzySet` carriers:
  - Overlap, $n$-dimensional general overlap, binary general overlap, quasi-overlap, and t-norm
    hierarchies, Król's residuation and left-continuity characterizations, and implication postulates
    `(NP)`, `(EP)`, `(IP)`, `(LOP)`, `(ROP)`, `(OP)`, `(CB)`, `(SIB)`, and `(IB)` (Section 2).
  - Semi-overlap functions, joint vs coordinatewise left-continuity, residual adjointness, strict
    separation from general overlaps and quasi-overlaps, parametric examples, deflationary and
    inflationary classes, rational representation $f / (f + g)$, convex combinations, inflationary
    fuzzy-implication generation, closed-form residuals for all nine rows of Table 1, and Galois
    duality characterizations in Proposition 3.10 `(1)`–`(11)` (Section 3).
  - Single-rule quintuple implication principle (`QIP`) of `FMP` generated by semi-overlap functions
    and their residual implications (including non-associative witnesses), normal-antecedent
    reduction (`GMP4`), multi-rule `FITA` inference and its non-reducibility witness (Example 4.6),
    Bustince fuzzy similarity measures and normalized Hamming similarity, and similarity-weighted
    multi-rule reasoning (`Algorithm 1` and Theorem 4.9) (Section 4).
  - Two-attribute fuzzy association rule-based classification ($\mathbf{FARC\text{-}HD}$,
    `Algorithm 2`) and semi-overlap quintuple-implication fuzzy rule-based classification
    ($\mathbf{SO5I\text{-}FRC}$, `Algorithm 3`), the 13 crisp and fuzzified Banana rule bases
    (Rule Sets (I)–(III), Tables 3 and 6), trapezoidal and triangular membership fuzzifiers,
    experimental overlap operators $O_a\text{--}O_e$, semi-overlap pairs $SO_1\text{--}SO_4$
    (including non-associativity and the closed-form residual of $SO_4$), and classifier well-posedness
    and normal-core reduction guarantees (Section 5).
- **External empirical dataset boundary**: Tables 2, 4, 5, and 7 in Section 5 report empirical
  classification accuracy percentages over the external 5,300-row KEEL Banana CSV benchmark dataset,
  which is not included in the arXiv source distribution; empirical CSV accuracy percentages are
  therefore not computed in Lean, whereas all mathematical algorithms, rule sets, fuzzifiers, and
  connectives used in Section 5 are formalized.

## Module Structure

| Module | Source Coverage (`3-1.tex`) | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_00437/SemiOverlap.lean` | Sections 2.1, 2.2, 3.1 (ll. 153–466) | Overlap/general-overlap/quasi-overlap/semi-overlap hierarchy (`IsSemiOverlap`), Król's residuation theorems (Thms. 2.9–2.10), strict class separations (Rem. 3.2), Examples 3.3 & 3.5, rational representation $f/(f+g)$ (Thm. 3.6), convex combinations (Thm. 3.7) |
| `Papers/arxiv_2203_00437/ResidualImplication.lean` | Section 3.2 (ll. 468–679) | Inflationary semi-overlap fuzzy implications (Lem. 3.8, Prop. 3.9), closed-form residual evaluations for Table 1 Rows `(1)`–`(9)`, algebraic postulate characterizations in Proposition 3.10 `(1)`–`(11)` |
| `Papers/arxiv_2203_00437/QuintupleImplication.lean` | Section 4.1, 4.2 (ll. 681–1090) | Semi-overlap `QIP` supremum formula and non-associative witness (Def. 4.1, Thm. 4.2, Ex. 4.3), normal-antecedent reduction (Thm. 4.4, Ex. 4.5), multi-rule `FITA` and Example 4.6, Bustince similarity (`IsBustinceSimilarity`, Ex. 4.8), `Algorithm 1` and Theorem 4.9 |
| `Papers/arxiv_2203_00437/Classification.lean` | Section 5.1, 5.2, 5.3 (ll. 1093–1560) | $\mathbf{FARC\text{-}HD}$ (`Algorithm 2`) and $\mathbf{SO5I\text{-}FRC}$ (`Algorithm 3`), Banana Rule Sets (I)–(III), trapezoidal/triangular fuzzifiers, overlaps $O_a\text{--}O_e$, semi-overlaps $SO_1\text{--}SO_4$ and $I_{SO_4}$, Banana classifier guarantees |
| `Papers/arxiv_2203_00437.lean` | Umbrella (`arXiv:2203.00437v1`) | Public re-export of all four modules (`namespace Papers.arxiv_2203_00437`) |
