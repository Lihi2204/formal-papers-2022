# A New Construction of Nonlinear Codes via Algebraic Function Fields (`arXiv:2208.14569v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shu Liu, Liming Ma, Ting-Yi Wu, and Chaoping Xing, *A New Construction of
Nonlinear Codes via Algebraic Function Fields* (`arXiv:2208.14569v1`, published in *IEEE
Transactions on Information Theory*, 2023, DOI `10.1109/tit.2023.3280345`).

All paper-specific definitions, lemmas, propositions, theorems, corollaries, worked examples, and
numerical comparison tables from the compiled TeX source (`main.tex`)
are formalized inside `namespace Papers.arxiv_2208_14569` **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional
conjecture hypotheses.

## Formalization Notes

The notes below record boundary and table-evaluation discrepancies observed while formalizing the
compiled TeX source `main.tex` of Shu Liu, Liming Ma, Ting-Yi Wu,
and Chaoping Xing, *A New Construction of Nonlinear Codes via Algebraic Function Fields*
(`arXiv:2208.14569v1`, DOI `10.1109/tit.2023.3280345`). Each item below identifies the compiled
location, exhibits a compiling counterexample on canonical algebraic function field and code
carriers inside `namespace Papers.arxiv_2208_14569`, and states the sharp condition proved in the
formalization.

### 1. Genus-$0$ Boundary Condition $0 \le m + s$ in Theorem 3.3

- **Source location**: `main.tex`, Theorem 3.3 (lines 483–490) and proof line 496.
- **Note**: Theorem 3.3 assumes $m \ge 2g - 1$, $s \ge 0$, and $n - m - 2s > 0$,
  and asserts minimum Hamming distance $d(C) \ge n - m - 2s$. On line 496 of the proof, the Hamming
  distance between an evaluation codeword $c(f)$ ($f \in \mathcal{L}_D(G)$, $\deg(G) \le s$) and the
  all-$\infty$ codeword $(\infty, \dots, \infty)$ is bounded below via
  $$n - \deg(G) \ge n - s \ge n - m - 2s,$$
  where the second inequality is equivalent to $0 \le m + s$. When $g \ge 1$, $m \ge 2g - 1 \ge 1$
  and $s \ge 0$ imply $0 \le m + s$ automatically; when $g = 0$, the single corner $(m, s) = (-1, 0)$
  satisfies $m = -1 \ge 2g - 1 = -1$, $s = 0 \ge 0$, and $n - m - 2s = n + 1 > 0$, while
  $0 \le m + s$ fails and no nontrivial code of length $n$ can have minimum distance $n + 1$.
- **Compiling counterexample**: `Papers.arxiv_2208_14569.thm3_3_counterexample_ratFunc_zmod_two`
  ([`Construction.lean`](Papers/arxiv_2208_14569/Construction.lean)) instantiates $F = \mathbb{F}_2(X)$ over $\mathbb{F}_2$
  ($g = 0$, $N_1(F) = 3$, $n = 3$, $m = -1$, $s = 0$, $D = -(R_1 - R_2)$ avoiding all rational
  places) and verifies both `((constructionCode P hP D 0 : Set _).hammingMinDist : ℤ) = 3 < 4` and
  that no code `C : Finset (Fin 3 → Option (ZMod 2))` with `2 ≤ C.card` has minimum distance at
  least `4`.
- **Formalization**: `constructionCode_card_and_hammingMinDist` and `exists_code_construction`
  ([`Construction.lean`](Papers/arxiv_2208_14569/Construction.lean)) include the sharp hypothesis `(hms : 0 ≤ m + (s : ℤ))`.
  In Corollary 3.4 (`exists_code_construction_exact_dist`), $d \ge 2$ and $d \le n - m$ already force
  $0 \le m' + \lfloor(n - d - m') / 2\rfloor$ for every $m' \in [2g - 1, n - d]$ without extra
  hypotheses.

### 2. Out-of-Range $m = 0$ Row in Table I ($d = 8$) and Table II ($d = 14$)

- **Source location**: `main.tex`, Example 4.4 (lines 617–619) with Table I (line 646, $d = 8$,
  printed value `42`), and Example 4.5 (lines 655–658) with Table II (line 687, $d = 14$, printed
  value `130`).
- **Table-evaluation discrepancy**: On genus-$1$ function fields ($2g - 1 = 1$), Examples 4.4 and
  4.5 state the lower bound
  $$M \ge 1 + \sum_{i = 0}^{\lfloor(n - d - m) / 2\rfloor} (q - 1)^i q^m A_i \quad (1 \le m \le n - d).$$
  At $n - d = 2$ ($d = 8$ in Table I with $q = 5, n = 10$; $d = 14$ in Table II with $q = 9, n = 16$),
  the maximum over the valid range $1 \le m \le 2$ is attained at $m = 2, s = 0$, giving
  $1 + 5^2 = 26$ in Table I and $1 + 9^2 = 82$ in Table II. The printed entries `42` and `130` arise
  from substituting $m = 0 \notin [1, 2]$ ($s = 1$) into the $m \ge 1$ formula
  ($1 + 1 + 4 \cdot 10 = 42$ and $1 + 1 + 8 \cdot 16 = 130$), where Riemann–Roch equality
  $\ell(D) = \deg(D) + 1 - g$ does not apply to $D = 0$ ($\ell(0) = 1 \ne 0$). Moreover, for $D = 0$
  and $s = 1$ on any elliptic function field, every $f \in \mathcal{L}(Q)$ ($Q$ rational) is constant,
  so `constructionCode P hP 0 1` consists only of the $q + 1$ constant/all-$\infty$ repetition words
  (size $6$ for $q = 5$ and $10$ for $q = 9$).
- **Compiling counterexamples & repairs**: `Papers.arxiv_2208_14569.ex4_4_d8_boundary` and
  `Papers.arxiv_2208_14569.ex4_5_d14_boundary` ([`EllipticExamples.lean`](Papers/arxiv_2208_14569/EllipticExamples.lean))
  verify on the elliptic function fields of Examples 4.4 and 4.5 that:
  1. the valid maxima over $1 \le m \le 2$ equal `26` (`ex4_4Bound 8 2 = 26`) and `82`
     (`ex4_5Bound 14 2 = 82`), strictly exceeding all comparison columns (`25, 11, 6` in Table I and
     `81, 27` in Table II);
  2. `ex4_4Bound 8 0 = 42` and `ex4_5Bound 14 0 = 130`; and
  3. `(constructionCode P hP 0 1).card = 6` on `Ex4_4Field` and `(constructionCode P hP 0 1).card = 10`
     on `Ex4_5Field`.

### 3. Logarithmic Threshold in the Rational Function Field Inequality (Subsection 5.3)

- **Source location**: `main.tex`, Subsection 5.3, lines
  766–768 (unnumbered example on $\mathbb{F}_q(x)$).
- **Note**: Line 767 displays
  $$M \ge 1 + q^{n + 1 - d} > (q + 1)^n / (q + 2)^{d - 1}$$
  for $n = q + 1$ without repeating Proposition 5.2's distance threshold
  $d \ge 1 + n \frac{\ln(1 + 1/q)}{\ln(1 + 2/q)}$ (referenced in the immediately following sentence on
  line 768). For small minimum distance $d$ below that threshold, the strict inequality reverses.
- **Compiling counterexample & repair**: `Papers.arxiv_2208_14569.ratFunc_ineq_counterexample_q2_d2`
  ([`MaximalExamples.lean`](Papers/arxiv_2208_14569/MaximalExamples.lean)) instantiates $k = \mathbb{F}_2$, $n = 3$, $d = 2$
  and verifies $1 + 2^{3 + 1 - 2} = 5 < 27 / 4 = (2 + 1)^3 / (2 + 2)^{2 - 1}$. Conversely,
  `exists_code_ratFunc_example` proves $M \ge 1 + q^{n + 1 - d}$ unconditionally for $2 \le d \le n$,
  and `ratFunc_size_gt_alphabetRestriction_of_log` proves the strict inequality under Proposition
  5.2's logarithmic bound.

### 4. Rational Function Field Specialization at $D = 0$ vs. `[JMX21]` (Subsection 5.3)

- **Source location**: `main.tex`, Subsection 5.3, lines
  769–772.
- **Note**: Lines 769–772 state that setting $D = 0$ on $F = \mathbb{F}_q(x)$ ($n =
  q + 1$) in Theorem 3.3 yields the same nonlinear code as `[JMX21, Theorem III.5]` of cardinality
  $q^{2s + 1} + q^{2s} - 2q^s + 2$ and rate–distance trade-off $n < \log_{q + 1} M + d \le n + 1$
  ($d = q + 1 - 2s$). However, since $\deg((u/v)_\infty) = \max(\deg u, \deg v)$ for coprime
  polynomials $u, v$, the shell union $\mathcal{L}_s(0) = \bigcup_{\deg(G) \le s} \mathcal{L}_0(G)
  = \{u(x) / v(x) : \deg u \le s,\; \deg v \le s\}$ has size $q^{2s + 1}$: at $s = 1$,
  $|\mathcal{L}_1(0)| = q^3$ so `constructionCode P hP 0 1` has cardinality $q^3 + 1$, strictly
  smaller than `[JMX21, Theorem III.5]`'s `jmx21CodeSize q 1` $= q^3 + q^2 - 2q + 2$ for every
  finite field $\mathbb{F}_q$.
- **Compiling counterexample & formalization**: In [`MaximalExamples.lean`](Papers/arxiv_2208_14569/MaximalExamples.lean),
  `ncard_constructionShellUnion_ratFunc_zero_one` proves `(constructionCode P hP 0 1).card =
  Nat.card k ^ 3 + 1 < jmx21CodeSize (Nat.card k) 1` for every finite field `k`, and
  `ratFunc_zero_divisor_ne_jmx21_q2_s1` shows over $\mathbb{F}_2$ ($q = 2, n = 3, s = 1, d = 1$)
  that `(constructionCode P hP 0 1).card = 9 ≠ 10 = jmx21CodeSize 2 1` and
  `Real.logb 3 9 + 1 = 3`, so `n < Real.logb (q + 1) |C| + d` fails at $D = 0$. The `[JMX21]`
  cardinality inequalities and rate–distance trade-off are proved directly for `jmx21CodeSize` in
  `jmx21_size_gt_pow` and `jmx21_rate_tradeoff`.

### 5. Out-of-Range $m = 24 - d < 5$ Entries in Table III ($d \in \{20, 21, 22\}$)

- **Source location**: `main.tex`, Example 5.4 (lines 783–785) and Table III (lines 826–832).
- **Table-evaluation discrepancy**: For the Hermitian function field $H = \mathbb{F}_9(x, y)$
  ($y^3 + y = x^4$, $g = 3$, $n = 28$), Example 5.4 states the lower bound
  $$M \ge 1 + \sum_{i = 0}^{\lfloor(28 - d - m) / 2\rfloor} 8^i \cdot 9^{m - 2} A_i \quad (5 \le m \le 28 - d),$$
  reflecting Theorem 3.3's condition $m \ge 2g - 1 = 5$. Across Table III, the column labeled
  `Example 5.4` prints the $s = 2$ specialization $m = 24 - d$ (`ex5_4TableFormula d =
  ex5_4Bound d (24 - d)`). For $6 \le d \le 19$, $24 - d \ge 5$ lies inside $[5, 28 - d]$; for
  $d \in \{20, 21, 22\}$, $m = 24 - d \in \{4, 3, 2\} < 5$ falls outside Example 5.4's stated range
  and exceeds the true maximum `ex5_4MaxBound d` over $5 \le m \le 28 - d$ (specifically, at $d = 21$
  Table III prints `235,882` whereas `ex5_4MaxBound 21 = 164,026`, and at $d = 22$ Table III prints
  `26,210` whereas `ex5_4MaxBound 22 = 6,562`).
- **Compiling verification & repair**: `Papers.arxiv_2208_14569.ex5_4_codes` and
  `Papers.arxiv_2208_14569.ex5_4_table_three` ([`MaximalExamples.lean`](Papers/arxiv_2208_14569/MaximalExamples.lean))
  verify on the Hermitian function field over `GaloisField 3 2` that `ex5_4MaxBound d <
  ex5_4TableFormula d` for $d \in \{20, 21, 22\}$ (`ex5_4MaxBound 21 = 164026`,
  `ex5_4TableFormula 21 = 235882`; `ex5_4MaxBound 22 = 6562`, `ex5_4TableFormula 22 = 26210`), while
  confirming that the valid bound `ex5_4MaxBound d` still strictly dominates both comparison columns
  ($9^{26 - d}$ and $\lceil 11^{26 - d} (10 / 11)^{28} \rceil$) for every $6 \le d \le 22$.

## Source & Attribution

- **Title**: *A New Construction of Nonlinear Codes via Algebraic Function Fields*
- **Author(s)**: Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping Xing
- **Copyright**: Copyright © 2023 Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping Xing (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14569 (`arXiv:2208.14569`, version `arXiv:2208.14569v1`); DOI: https://doi.org/10.1109/tit.2023.3280345; *IEEE Transactions on Information Theory* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

The paper constructs $(q + 1)$-ary nonlinear codes of block length $n$ over the extended alphabet
$\mathbb{F}_q \cup \{\infty\}$ (modeled canonically as `Fin n → Option k` for a finite constant
field `k` of cardinality $q$) by evaluating pairwise disjoint Riemann–Roch shells
$$\mathcal{L}_D(G) = \mathcal{L}(D + G) \setminus \bigcup_{Q \in \mathrm{supp}(G)} \mathcal{L}(D + G - Q)$$
at $n$ distinct rational places of an algebraic function field $F / k$ (`TauCeti.IsFunctionField`,
`TauCeti.Place`, `TauCeti.Divisor`, `TauCeti.riemannRochSpace`, `TauCeti.genus`,
`TauCeti.zetaPolynomial`), together with the all-infinity word `fun _ ↦ none`.

Reusable paper-independent prerequisites are formalized under standard Lean axioms in five
`PaperLib` leaf modules:

- `PaperLib.InformationTheory.Coding.Propagation` — Hamming minimum distance on arbitrary codes,
  Singleton bound, distance-adjusting subcodes, and alphabet extension, restriction, and
  multiplication propagation rules (`Coding.alphabetRestrictFiber`, `Coding.alphabetMulCode`,
  `Coding.repetitionFinset`).
- `PaperLib.Combinatorics.Additive.EllipticPairSum` and
  `PaperLib.Combinatorics.Additive.EllipticSubsetSum` — additive combinatorics on finite abelian
  groups with bounded $2$-torsion supporting Munuera's subset-sum criterion.
- `PaperLib.FieldTheory.FunctionField.EllipticMDS` — functional Goppa evaluation codes
  (`TauCeti.Divisor.goppaEvalCode`) and Munuera's bound $n \le q + 1 + \lfloor 2\sqrt{q} \rfloor$ on
  nontrivial elliptic Goppa MDS codes (`TauCeti.IsMDS`).
- `PaperLib.NumberTheory.FunctionField.EllipticCount` — Deuring–Waterhouse characterization of
  the maximum number $N_q(1)$ of rational places on genus-one function fields over $\mathbb{F}_q$,
  comparing Honda–Tate/Frobenius trace divisibility obstruction cases with Serre's refined Hasse–Weil
  bound.

For minor boundary and table-evaluation discrepancies in `arXiv:2208.14569v1` (accompanied by
compiling counterexamples and sharp guards), see `## Formalization Notes`.

## Module Map

- [`Papers/arxiv-2208.14569.lean`](Papers/arxiv_2208_14569/) — Umbrella module re-exporting all ten
  paper modules.
- [`Preliminaries.lean`](Papers/arxiv_2208_14569/Preliminaries.lean) — Subsections 2.1–2.2: extended rational-place
  evaluation `evalOption` into `Option k`, Riemann–Roch lattice identities
  (`riemannRochSpace_add_le_riemannRochSpace_sup`, `divisor_inf_add_sup_eq`), Riemann–Roch
  cardinality above $2g - 1$, and Lemma 2.1
  (`sub_mem_riemannRochSpace_add_sub_ofPoint_of_evalOption_eq`,
  `sub_mem_riemannRochSpace_add_add_sub_ofPoint_of_evalOption_eq`).
- [`CodePreliminaries.lean`](Papers/arxiv_2208_14569/CodePreliminaries.lean) — Subsections 2.3–2.5: $L$-polynomial expansion
  of effective divisor counts $A_i$ (`intCast_card_sub_one_mul_effectiveDivisorCount_eq_sum_lpoly`,
  `effectiveDivisorCount_eq_sum_lpoly`, Lemma 2.2), Singleton bound (`singleton_bound_finite`,
  `singleton_bound_option`, Lemma 2.3), alphabet propagation rules (`alphabetExtension_code`,
  `alphabetRestriction_code`, `alphabetMultiplication_code`, Lemma 2.4), Goppa code parameters
  (`goppaEvalCode_dimension_and_distance`), Hasse–Weil bound
  (`abs_closedPointCount_sub_le_two_mul_genus_mul_sqrt`, Lemma 2.5), Munuera's elliptic MDS bound
  (`elliptic_goppa_mds_length_gt_card_add_one`, Lemma 2.6), and the genus-one rational-place maximum
  $N_q(1)$ (`maxRationalPlaceCount_genus_one`, Lemma 2.7).
- [`Shells.lean`](Papers/arxiv_2208_14569/Shells.lean) — Section 3 (first half): Riemann–Roch shells `riemannRochShell`,
  exact inclusion–exclusion cardinality and lower bound (`ncard_riemannRochShell_eq_and_le`,
  `ncard_riemannRochShell_ge`, `ncard_riemannRochShell_sum_ofPoint_eq_and_le`, Proposition 3.1), and
  pairwise disjointness of distinct effective shells (`disjoint_riemannRochShell_of_ne`, Lemma 3.2).
- [`Construction.lean`](Papers/arxiv_2208_14569/Construction.lean) — Section 3 (second half): auxiliary degree-$m$ divisor
  avoiding rational places (`exists_constructionDivisor`), shell union `constructionShellUnion`,
  evaluation map `constructionEvalMap`, nonlinear code `constructionCode`, Theorem 3.3
  (`constructionCode_card_and_hammingMinDist`, `exists_code_construction`, and boundary
  counterexample `thm3_3_counterexample_ratFunc_zmod_two`), and exact-distance Corollary 3.4
  (`exists_code_construction_exact_dist`).
- [`MaximalFields.lean`](Papers/arxiv_2208_14569/MaximalFields.lean) — Section 5 setup: Hasse–Weil maximal function fields
  `IsMaximalFunctionField`, squareness of $q$ for $g \ge 1$
  (`exists_sq_eq_card_of_isMaximalFunctionField_of_one_le_genus`), genus-$0$ rationality
  (`nonempty_algEquiv_ratFunc_of_isMaximalFunctionField_of_genus_eq_zero`), maximal $L$-polynomial
  `(1 + √q t)^(2g)` (`zetaPolynomial_eq_pow_of_isMaximalFunctionField`), and rational-place count
  $q^3 + 1$ and maximality of Hermitian function fields (`closedPointCount_hermitian_eq`,
  `isMaximalFunctionField_of_isHermitianCoordinates`).
- [`EllipticCodes.lean`](Papers/arxiv_2208_14569/EllipticCodes.lean) — Section 4 setup and Subsection 4.1: elliptic
  $L$-polynomials, exact-distance elliptic nonlinear codes (`exists_code_elliptic_exact_dist`,
  `exists_code_weierstrass_exact_dist`, Proposition 4.1), and strict superiority over alphabet
  extension of elliptic Goppa codes (`exists_code_elliptic_gt_pow`,
  `exists_code_weierstrass_gt_pow`, `not_isMDS_elliptic_goppaEvalCode_of_card_add_three_le`,
  `exists_code_elliptic_gt_goppa_alphabetExtension`, Proposition 4.2).
- [`EllipticRestriction.lean`](Papers/arxiv_2208_14569/EllipticRestriction.lean) — Subsection 4.2: equivalence of the
  alphabet-restriction inequality (`elliptic_prop4_3_ineq_iff`), Proposition 4.3
  (`exists_code_elliptic_gt_alphabetRestriction`, `exists_code_weierstrass_gt_alphabetRestriction`,
  `exists_code_weierstrass_gt_alphabetRestriction_of_code`), and Remark 1 comparing elliptic
  nonlinear codes against restricted $(q + a)$-ary rational Goppa MDS codes
  (`elliptic_remark_ineq_iff`, `exists_code_elliptic_gt_mds_alphabetRestriction`,
  `exists_code_weierstrass_gt_mds_alphabetRestriction`,
  `exists_code_elliptic_gt_rational_goppa_alphabetRestriction`,
  `exists_code_elliptic_gt_rational_goppa_hasseWeil`).
- [`EllipticExamples.lean`](Papers/arxiv_2208_14569/EllipticExamples.lean) — Subsection 4.3: birational Kummer quartic
  coordinates (`quarticEllipticCurve`, `exists_quarticCoordinates_quarticEllipticCurve`), Example
  4.4 and Table I over $\mathbb{F}_5$ (`ex4_4_quarticModel`, `ex4_4_invariants`,
  `zetaPolynomial_ex4_4`, `effectiveDivisorCount_ex4_4`, `ex4_4_codes`, `ex4_4_d4_propagation`,
  `ex4_4_table_one`, `ex4_4_d8_boundary`), and Example 4.5 and Table II over $\mathbb{F}_9$
  (`ex4_5_quarticModel`, `ex4_5_invariants`, `zetaPolynomial_ex4_5`, `effectiveDivisorCount_ex4_5`,
  `ex4_5_codes`, `ex4_5_table_two`, `ex4_5_d14_boundary`).
- [`MaximalCodes.lean`](Papers/arxiv_2208_14569/MaximalCodes.lean) — Subsections 5.1–5.2: Proposition 5.1 comparing maximal
  function field nonlinear codes against alphabet extension of Goppa codes
  (`exists_code_maximal_gt_pow`, `exists_code_maximal_gt_goppa_alphabetExtension`,
  `exists_code_maximal_gt_goppaSubcode_alphabetExtension`), and Proposition 5.2 comparing against
  alphabet restriction of $(q + 2)$-ary codes (`maximal_prop5_2_ineq_iff`,
  `exists_code_maximal_gt_alphabetRestriction`,
  `exists_code_maximal_gt_alphabetRestriction_of_code`).
- [`MaximalExamples.lean`](Papers/arxiv_2208_14569/MaximalExamples.lean) — Subsection 5.3: rational function field example
  over $\mathbb{F}_q(x)$ (`ratFunc_zetaPolynomial_and_effectiveDivisorCount`,
  `exists_code_ratFunc_example`, `ratFunc_size_gt_alphabetRestriction_of_log`,
  `ratFunc_ineq_counterexample_q2_d2`, `jmx21_size_gt_pow`, `jmx21_rate_tradeoff`,
  `ncard_constructionShellUnion_ratFunc_zero_one`, `ratFunc_zero_divisor_ne_jmx21_q2_s1`) and
  Example 5.4 with Table III on the Hermitian function field $y^3 + y = x^4$ over $\mathbb{F}_9$
  (`hermitian_nine_invariants`, `ex5_4_codes`, `ex5_4_table_three`).
