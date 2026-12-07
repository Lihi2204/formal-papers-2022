# Radial Projection Theorems in Finite Spaces (`arXiv:2205.07431v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ben Lund, Thang Pham, and Vu Thi Huong Thu, *Radial projection theorems in
finite spaces* (`arXiv:2205.07431v2`, *Proceedings of the American Mathematical Society*, 2025).

## Formalization Notes

Source: Ben Lund, Thang Pham, and Vu Thi Huong Thu, *Radial projection theorems in finite spaces*,
`arXiv:2205.07431v2` (`main.tex`), *Proceedings of the American
Mathematical Society* (2025), DOI: https://doi.org/10.1090/proc/17195.

All main theorems of the paper hold as stated (with the standard `+ 1` / large-threshold clause on
the asymptotic planar bounds in Theorems 1.9 and 1.10). During formalization, five statement or
intermediate-lemma discrepancies in the compiled preprint were identified, verified by concrete
counterexamples in Lean 4, and paired with sharp amended statements.

---

### 1. Line Multiplicity $t(\ell) = \lvert \ell \cap T \rvert$ vs. Radial Multiplicity when $E \cap T \neq \emptyset$

- **Compiled location**: Section 2 (`main.tex`, lines 287–290), Section 4.1 (Lemma 4.2, lines
  441–461), and Section 4.2 (Lemma 4.4, lines 492–532).
- **Observation**: Section 2 defines $L$ as the set of lines meeting both $T$ and $E$ and sets
  $t(\ell) = \lvert \ell \cap T \rvert$. The proofs of Lemma 4.2 (line 448) and Lemma 4.4
  (line 502) use $\sum_{\ell \in L} t(\ell) \le M \lvert T \rvert$ (and
  $\sum_{\ell \in L : e(\ell) = 1} t(\ell) \le \sum_{y \in T} \lvert \pi^y(E) \rvert \le M \lvert T \rvert$)
  on the grounds that each $y \in T$ is incident to at most $M$ lines of $L$. When
  $y \in E \cap T$, however, every line in $\mathbb{F}_q^d$ passing through $y$ already contains a
  point of $E$ and a point of $T$ (namely $y$), so $y$ lies on $\binom{d}{1}_q$ lines of $L$ rather
  than only the lines of $\pi^y(E)$.
- **Counterexamples**:
  - `Papers.arxiv_2205_07431.counterexample_largeEUpperBound_literal`
    (`Papers/arxiv_2205_07431/FiniteSpaceVariance.lean`): in $\mathbb{F}_3^2$, taking $E$ to be a
    full affine line ($\lvert E \rvert = 3$) and $M = 1$ gives $T = E$,
    $\sum_{\ell \in L} e(\ell) t(\ell) = 18$, and right-hand side
    $(M q^{-1}) \lvert E \rvert \lvert T \rvert + \sqrt{(M \lvert T \rvert + \lvert T \rvert^2) \lvert E \rvert \binom{2}{1}_3} = 15 < 18$.
  - `Papers.arxiv_2205_07431.counterexample_largeTUpperBound_literal`
    (`Papers/arxiv_2205_07431/FiniteSpaceVariance.lean`): in $\mathbb{F}_{2503}^2$, taking a
    two-point set $E$ and $M = 1$ satisfies $(1 - b) / a = 2503 / 4 > 1$ and gives
    $\sum_{\ell \in L} e(\ell) t(\ell) = 4 \cdot 2503$, strictly exceeding the stated bound in
    Lemma 4.4.
- **Resolution**: Replacing $t(\ell)$ on lines with $e(\ell) = 1$ by the radial multiplicity
  $t^*(\ell) = \#\{y \in T : \ell \in \pi^y(E)\}$ (`Papers.arxiv_2205_07431.radialMult`) over
  `radialLineSet` satisfies $\sum_{\ell} t^*(\ell) = \sum_{y \in T} \lvert \pi^y(E) \rvert \le M \lvert T \rvert$,
  agrees with $\lvert \ell \cap T \rvert$ whenever $e(\ell) \ge 2$ or $E \cap T = \emptyset$,
  preserves the lower bound $\sum_{\ell} e(\ell) t^*(\ell) \ge \lvert E \rvert \lvert T \rvert$ for
  $\lvert E \rvert \ge 2$, and yields both the general `radialMult` bounds
  (`sum_pointCount_mul_radialMult_le_largeE`, `sum_pointCount_mul_radialMult_lt_largeT`) and the
  literal `activeLines` bounds when $E \cap T = \emptyset$
  (`sum_pointCount_mul_pointCount_activeLines_le_largeE_of_disjoint`,
  `sum_pointCount_mul_pointCount_activeLines_lt_largeT_of_disjoint`). Theorems 1.1 and 1.4 are
  unaffected.

---

### 2. Omitted Sign Hypothesis $b = M q^{1-d} \le 1$ in Theorem 4.3

- **Compiled location**: Section 4.1, Theorem 4.3 (`main.tex`, lines 465–483).
- **Observation**: Theorem 4.3 assumes $C = (1 - 2b + b^2 - a)^{-1} > 0$, where
  $a = \binom{d}{1}_q \lvert E \rvert^{-1}$ and $b = M q^{1-d}$. In the proof (line 476), squaring
  $(1 - b) \lvert E \rvert \lvert T \rvert \le \sqrt{(M \lvert T \rvert + \lvert T \rvert^2) \lvert E \rvert \binom{d}{1}_q}$
  requires $1 - b \ge 0$. Because $1 - 2b + b^2 = (1 - b)^2$, large values $b > 1$ also satisfy
  $C > 0$ while reversing the inequality upon squaring.
- **Counterexample**: `Papers.arxiv_2205_07431.counterexample_largeE_without_b_le_one`
  (`Papers/arxiv_2205_07431/FiniteSpaceVariance.lean`): in $\mathbb{F}_2^2$ with
  $E = \mathbb{F}_2^2$ ($\lvert E \rvert = 4$) and $M = 10$, one has $a = 3/4$, $b = 5$, and
  $C = (16 - 3/4)^{-1} = 4/61 > 0$, yet $\#\{y \in \mathbb{F}_2^2 : \lvert \pi^y(E) \rvert \le 10\} = 4 > 30/61 = C \binom{2}{1}_2 M \lvert E \rvert^{-1}$.
- **Resolution**: Adding $b = M q^{1-d} \le 1$ proves Theorem 4.3
  (`Papers.arxiv_2205_07431.card_radialExceptionalLe_lt_largeE`). In Theorem 1.1,
  the hypothesis $M \le 4^{-1} q^{d-1}$ gives $b \le 1/4 < 1$
  automatically (`card_radialExceptionalLe_lt_twelve_mul`).

---

### 3. Omitted Positivity Condition $1 - b - a c > 0$ in Theorem 4.5

- **Compiled location**: Section 4.2, Theorem 4.5 (`main.tex`, lines 539–550).
- **Observation**: Theorem 4.5 states
  $\#\{y \in \mathbb{F}_q^d : \lvert \pi^y(E) \rvert \le M\} < 2(1 - b - a c)^{-2}(1 - c^{-1})^{-2} \binom{d}{1}_q$
  for arbitrary $E \subset \mathbb{F}_q^d$ and $M \ge 1$, where $a = \lvert E \rvert q^{1-d}$,
  $b = M \lvert E \rvert^{-1}$, and $c = \sqrt{(1 - b) / a}$. Its proof (lines 547–549) applies
  Lemma 4.4 (requiring $(1 - b) / a > 1$) and divides
  $(1 - b - a c) \lvert T \rvert \lvert E \rvert < (1 - c^{-1})^{-1} \lvert E \rvert \sqrt{2 \binom{d}{1}_q \lvert T \rvert}$
  by $1 - b - a c$ before squaring, which requires $b < 1$ and $1 - b - a c > 0$.
- **Counterexample**: `Papers.arxiv_2205_07431.counterexample_largeT_without_pos_denom`
  (`Papers/arxiv_2205_07431/FiniteSpaceVariance.lean`): in $\mathbb{F}_{11}^2$ with
  $E = \mathbb{F}_{11}^2$ ($\lvert E \rvert = 121$) and $M = 12$, one has $b = 12/121 < 1$ and
  $1 - b - a c < 0$, and $2(1 - b - a c)^{-2}(1 - c^{-1})^{-2} \binom{2}{1}_{11} < 121 = \#\{y \in \mathbb{F}_{11}^2 : \lvert \pi^y(E) \rvert \le 12\}$.
- **Resolution**: Requiring $b < 1$ and $1 - b - a c > 0$ (which implies $(1 - b) / a > 1$) yields
  `Papers.arxiv_2205_07431.card_radialExceptionalLe_lt_largeT`. In Theorem 1.4,
  $\lvert E \rvert \le 100^{-1} q^{d-1}$ and $M = \lfloor 10^{-1} \lvert E \rvert \rfloor$
  satisfy $1 - b - a c \ge 4/5 > 0$ automatically whenever $\lvert E \rvert \ge 10$, while
  $1 \le \lvert E \rvert \le 9$ has at most $1 < 8 q^{d-1}$ exceptional center
  (`card_radialExceptionalLe_tenth_lt_eight_mul`).

---

### 4. Additive $+ O(\lvert E \rvert)$ Term in the Planar Real Bound (Theorems 1.9 and 5.3)

- **Compiled location**: Section 1, Theorem 1.9 (`main.tex`, lines 228–232) and Section 5.1,
  Theorem 5.3 (`main.tex`, lines 594–644).
- **Observation**: In the proof of Theorem 5.3 (lines 637–643), passing from
  $\lvert E \rvert \lvert T \rvert \le (c_1 c_3 + 5^{-1/2}) \lvert E \rvert \lvert T \rvert + O((M \lvert E \rvert \lvert T \rvert)^{2/3} + c_3 \lvert E \rvert \lvert T \rvert + \lvert E \rvert)$
  to $\lvert E \rvert \lvert T \rvert = O((M \lvert E \rvert \lvert T \rvert)^{2/3})$ drops the
  linear $+ O(\lvert E \rvert)$ term inherited from Szemerédi–Trotter (`Theorem 5.1`). In the
  small-threshold regime $M^2 \ll \lvert E \rvert$, the pure expression $O(M^2 \lvert E \rvert^{-1})$
  can be strictly less than $1$ even when a single exceptional center exists.
- **Counterexamples**:
  `Papers.arxiv_2205_07431.counterexample_radial_real_without_additive_one` and
  `Papers.arxiv_2205_07431.not_exists_consts_ncard_radialExceptionalLtSet_le_pure`
  (`Papers/arxiv_2205_07431/RealPlaneBounds.lean`): for any $0 < c_1, c_2 < 1$ and $C > 0$, placing
  $R$ points along each of $m = \lceil 2 / c_1 \rceil + 2$ rays through the origin in $\mathbb{R}^2$
  with $M = m + 1 \ge 3$ and $R$ sufficiently large satisfies $\lvert \ell \cap E \rvert < c_1 \lvert E \rvert$
  for every line $\ell$ and $M \le c_2 \lvert E \rvert$, while
  $\{y \in \mathbb{R}^2 : \lvert \pi^y(E) \rvert < M\} = \{0\}$ has cardinality
  $1 > C M^2 \lvert E \rvert^{-1}$.
- **Resolution**: Retaining $+ O(\lvert E \rvert)$ establishes
  $\#\{y \in \mathbb{R}^2 : \lvert \pi^y(E) \rvert < M\} \le C (M^2 \lvert E \rvert^{-1} + 1)$
  for all $M \le c_2 \lvert E \rvert$ (`ncard_radialExceptionalLtSet_real_le`), the pure bound
  $< C' M^2 \lvert E \rvert^{-1}$ whenever $\lvert E \rvert \le M^2$
  (`ncard_radialExceptionalLtSet_real_lt_of_card_le_sq`), and the linear-visibility corollary
  on line 234 (`exists_mem_card_radialProj_ge_linear`).

---

### 5. Ambient Space and $\lvert E \rvert \ll p^{8/5}$ Condition in Lemma 5.5, and Additive $+ O(\lvert E \rvert)$ Term in Theorem 1.10

- **Compiled location**: Section 1, Theorem 1.10 (`main.tex`, lines 236–240), Section 5.2, Lemma 5.5
  (`main.tex`, lines 656–673), and proof of Theorem 1.10 (`main.tex`, lines 674–733).
- **Observation**:
  1. In Lemma 5.5 (line 657), the statement reads *"for any set $E$ of points in $\mathbb{R}^2$"*
     (copied from Lemma 5.2) inside Subsection 5.2 (*Over prime fields*), whereas its proof
     (line 667) invokes the prime-field Stevens–de Zeeuw bound (`Theorem 5.4`, over
     $\mathbb{F}_p^2$ under $\lvert P \rvert \le p^{8/5}$) and line 695 applies Lemma 5.5 to
     $E \subseteq \mathbb{F}_p^2$. Over $\mathbb{F}_p^2$, Lemma 5.5 requires the size constraint
     $\lvert E \rvert \le C_0 p^{8/5}$ from Theorem 5.4.
  2. In the proof of Theorem 1.10 (lines 716–721), passing from
     $\lvert E \rvert \lvert T \rvert \le (c + 5^{-1/2} + 10^{-1}) \lvert E \rvert \lvert T \rvert + O((M \lvert T \rvert \lvert E \rvert)^{11/15} + \lvert E \rvert)$
     to $\lvert E \rvert \lvert T \rvert = O((M \lvert E \rvert \lvert T \rvert)^{11/15})$ likewise
     omits the additive $+ O(\lvert E \rvert)$ term when $M^{11/4} \ll \lvert E \rvert$.
- **Counterexamples**:
  - `Papers.arxiv_2205_07431.counterexample_szTrSquareBound_ff_unbounded`
    (`Papers/arxiv_2205_07431/PrimePlaneBounds.lean`): for every $c > 0$, choosing a prime
    $p > \max(c^{-4}, c^{-1})$ and $E = \mathbb{F}_p^2$ ($\lvert E \rvert = p^2$) places $k = p$ in
    $[c^{-4/7} \lvert E \rvert^{3/7}, c \lvert E \rvert]$ with $\lvert L_{=p} \rvert = p(p + 1)$,
    giving $\sum k^2 \lvert L_{=k} \rvert = p^4 + p^3 > 10^{-1} \lvert E \rvert^2$.
  - `Papers.arxiv_2205_07431.counterexample_primefields2D_without_additive_one` and
    `Papers.arxiv_2205_07431.not_exists_consts_card_radialExceptionalLt_prime_le_pure`
    (`Papers/arxiv_2205_07431/PrimePlaneBounds.lean`): for every $0 < c < 1$ and $C > 0$, embedding
    the $m$-ray configuration of size $m R$ into $\mathbb{F}_p^2$ for a prime $p > m R + 2$
    satisfies $\lvert E \rvert \le p^{8/5}$, $\lvert \ell \cap E \rvert < c \lvert E \rvert$ for
    all lines $\ell$, and $3 \le M \le c^{11/7} \lvert E \rvert^{4/7}$, while
    $\{y \in \mathbb{F}_p^2 : \lvert \pi^y(E) \rvert < M\} = \{0\}$ has cardinality
    $1 > C M^{11/4} \lvert E \rvert^{-1}$.
- **Resolution**: `PrimePlaneBounds.lean` proves Lemma 5.5 over $\mathbb{F}_p^2$ under
  $\lvert E \rvert \le C_0 p^{8/5}$
  (`exists_const_sum_sq_exactRichLines_lt_tenth_prime_of_finrank_two`,
  `exists_const_sum_sq_exactRichLines_lt_tenth_prime`) as well as the literal $\mathbb{R}^2$
  inequality (`exists_const_sum_sq_exactRichLines_lt_tenth_real_literal`), proves Theorem 1.10
  with the $+ 1$ term (`card_radialExceptionalLt_prime_le`,
  `card_radialExceptionalLt_prime_le_of_finrank_two`), the pure strict bound when
  $\lvert E \rvert \le M^{11/4}$ (`card_radialExceptionalLt_prime_lt_of_card_le_rpow`), and the
  prime-field visibility consequence $\lvert \pi^y(E) \rvert \ge c_{\mathrm{vis}} \lvert E \rvert^{4/7}$
  (`exists_mem_card_radialProj_ge_rpow_four_sevenths`), and refutes the unguarded pure bound for
  the $\lvert E \rvert \ll p$ conjecture (`main.tex`, line 243) via
  `not_primeFieldLinearRadialConjecture_pure` (while formalizing `primeFieldLinearRadialConjecture`
  with $+ 1$ and deriving the pure bound under $\lvert E \rvert \le M^2$ in
  `primeFieldLinearRadialConjecture_implies_pure_of_card_le_sq`).

## Source & Attribution

- **Title**: *Radial projection theorems in finite spaces*
- **Author(s)**: Ben Lund, Thang Pham, Vu Thu (Vu Thi Huong Thu)
- **Copyright**: Copyright © 2025 Ben Lund, Thang Pham, Vu Thu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.07431 (`arXiv:2205.07431v2`); DOI: https://doi.org/10.1090/proc/17195; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every proved definition, lemma, proposition, theorem, corollary, sharpness witness,
  and counterexample in `Papers.arxiv_2205_07431` compiles with zero `sorry`s under **standard
  Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — zero external `megatheorem` axioms
  are used. In particular, both cited planar incidence inputs — the Szemerédi–Trotter theorem in
  $\mathbb{R}^2$ (Theorem 5.1) and the Stevens–de Zeeuw / Lund–Petridis prime-field incidence
  theorem in $\mathbb{F}_p^2$ (Theorem 5.4) — are proved from first principles under standard Lean
  axioms in `PaperLib.Geometry.Incidence.PointLine`.
- **Open conjectures**: Conjecture 1.2 (`supercriticalRadialConjecture`), Conjecture 1.3
  (`liuOrponenRadialConjecture`), Conjecture 1.6 (`finiteFieldRadialConjecture`), and the
  prime-field linear-size ($\lvert E \rvert \ll p$) conjecture (`primeFieldLinearRadialConjecture`,
  `main.tex` line 243) are formalized as `Prop` definitions (re-exported from
  `PaperLib.Geometry.Incidence.PointLine.RadialProjection` and
  `PaperLib.Geometry.Incidence.PointLine.Basic`), together with proved low-dimensional /
  small-threshold base cases and affine-subspace sharpness bounds.
- **Formalization notes**: Five minor statement or intermediate-proof boundary conditions in the
  preprint (radial multiplicity when $E \cap T \neq \emptyset$ in Lemmas 4.2 and 4.4, sign
  hypotheses in Theorems 4.3 and 4.5, the ambient-plane typo and $\lvert E \rvert \ll p^{8/5}$
  condition in Lemma 5.5, and the additive $+ 1$ / $\lvert E \rvert \le M^{\alpha}$ threshold clause
  in Theorems 1.9, 5.3, and 1.10 and the $\lvert E \rvert \ll p$ conjecture) are documented with
  compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

All paper declarations reside inside `namespace Papers.arxiv_2205_07431` and are exported via
`Papers/arxiv_2205_07431.lean`:

| Module | Contents | Source Coverage |
|:--- |:--- |:--- |
| `Papers/arxiv_2205_07431/Defs.lean` | Exceptional radial projection loci (`radialExceptionalLeSet`, `radialExceptionalLtSet`, `radialExceptionalLe`, `radialExceptionalLt`), `activeLines`, `radialLineSet`, `radialMult`, Gaussian binomial identities, open conjectures (`supercriticalRadialConjecture`, `liuOrponenRadialConjecture`, `finiteFieldRadialConjecture`, `primeFieldLinearRadialConjecture`), and continuous/finite-field affine-subspace sharpness (`dimH_radialProj_le_pred_of_subset_subspace`, `card_radialProj_le_qBinom_of_subset_affineSubspace`) | Sections 1–2, Conjectures 1.2, 1.3, 1.6, line 243, and Eq. (7) |
| `Papers/arxiv_2205_07431/CauchySchwarzBounds.lean` | Collinear-triple Cauchy–Schwarz bounds off a line and on a line, finite-field Cauchy–Schwarz exceptional-set bound, general quadratic bound $< 4 M^2$ over arbitrary fields, $\mathbb{F}_p^2 \subset \mathbb{F}_{p^2}^2$ subfield subplane sharpness, single-exceptional-point threshold bound $\le 1$, and parabola witnesses | Theorems 1.5, 1.7, 1.8, Section 3 (Lemmas 3.1, 3.2) |
| `Papers/arxiv_2205_07431/FiniteSpaceVariance.lean` | Point–line second-moment identity and variance bound over $\mathbb{F}_q^d$, supercritical and subcritical weighted radial-incidence bounds, supercritical ($\lvert E \rvert \ge 6 q^{d-1}$) and subcritical ($\lvert E \rvert \le 100^{-1} q^{d-1}$) exceptional-set bounds, and sharpness counterexamples | Theorems 1.1, 1.4, Section 4 (Lemmas 4.1, 4.2, 4.4; Theorems 4.3, 4.5) |
| `Papers/arxiv_2205_07431/RealPlaneBounds.lean` | Planar Szemerédi–Trotter incidence, rich-line, and truncated $L^2$ moment bounds in $\mathbb{R}^2$, planar real radial projection theorem, linear-visibility corollary, star-of-rays counterexample, and square-grid specialization | Theorem 1.9, Section 5.1 (Theorem 5.1, Lemma 5.2, Theorem 5.3) |
| `Papers/arxiv_2205_07431/PrimePlaneBounds.lean` | Prime-field Stevens–de Zeeuw incidence, rich-line, and truncated $L^2$ moment bounds in $\mathbb{F}_p^2$, prime-field planar radial projection theorem, $\lvert E \rvert^{4/7}$ visibility corollary, unbounded-size and star-of-rays counterexamples, $\lvert E \rvert \ll p$ conjecture boundary checks, and prime-grid specialization | Theorem 1.10, line 243 conjecture, Section 5.2 (Theorem 5.4, Lemma 5.5) |

Shared point–line incidence and radial-projection infrastructure is developed in:

- `PaperLib/Geometry/Incidence/PointLine/Basic.lean`
- `PaperLib/Geometry/Incidence/PointLine/RadialProjection.lean`
- `PaperLib/Geometry/Incidence/PointLine/SzemerediTrotter.lean`
- `PaperLib/Geometry/Incidence/PointLine/StevensDeZeeuw.lean`
