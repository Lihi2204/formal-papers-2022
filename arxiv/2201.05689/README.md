# New Fixed Point Theorems for $(\phi, F)$-Contractions on Rectangular $b$-Metric Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Mohamed Rossafi and Abdelkarim Kari, *New fixed point
theorems for $(\phi, F)$-contraction on rectangular $b$-metric spaces* (`arXiv:2201.05689v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified when formalizing Mohamed Rossafi and
Abdelkarim Kari, *New fixed point theorems for $(\phi, F)$-contraction on rectangular $b$-metric
spaces* (`arXiv:2201.05689v1`, `main.tex`), together with the
corresponding Lean counterexamples and amended statements proved under standard Lean axioms in
[`Errata.lean`](Papers/arxiv_2201_05689/Errata.lean).

### 1. Lemma 2.3(a) (`arXiv:2201.05689v1`): Missing Eventual Distinctness $x_n \ne y_n$

- **Source location**: `main.tex` (`arXiv:2201.05689v1`), Lemma 2.3(a), lines 126–129.
- **Note**: Lemma 2.3(a) states that if $x_n \to x$ and $y_n \to y$ with $x \ne y$,
  $x_n \ne x$, and $y_n \ne y$ for all $n$, then
  $\frac{1}{s} d(x, y) \le \liminf_{n \to \infty} d(x_n, y_n) \le \limsup_{n \to \infty} d(x_n, y_n) \le s\,d(x, y)$.
  While the upper bound holds unconditionally, the lower bound requires $x_n \ne y_n$ eventually
  so that the quadrilateral inequality applies to $(x, y, x_n, y_n)$. In Branciari's complete
  $1$-rectangular metric space (`RectangularBMetric.BranciariPt`, `branciariDist`), the sequence
  $x_n = y_n = \mathrm{inr}\,n$ converges simultaneously to the distinct points
  $\mathrm{inl}\,\mathrm{false}$ and $\mathrm{inl}\,\mathrm{true}$ while avoiding both limits, yet
  $d(x_n, y_n) = 0$ for all $n$, giving
  $\liminf_{n \to \infty} d(x_n, y_n) = 0 < \frac{1}{s} d(\mathrm{inl}\,\mathrm{false}, \mathrm{inl}\,\mathrm{true})$
  for every $s \ge 1$.
- **Lean counterexample**: `Papers.arxiv_2201_05689.erratum_lemma23a_counterexample`.
- **Formalized statement**: `Papers.arxiv_2201_05689.lemma23a_repaired` (wrapping
  `RectangularBMetric.IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_ne`), which adds
  `∀ᶠ n in atTop, x n ≠ y n`.

### 2. Lemma 2.4 (`arXiv:2201.05689v1`): Missing Injectivity Hypothesis on $(x_n)$

- **Source location**: `main.tex` (`arXiv:2201.05689v1`), Lemma 2.4, lines 137–147.
- **Note**: Lemma 2.4 states that any non-Cauchy sequence $(x_n)$ in a $b$-rectangular
  metric space satisfying $\lim_{n \to \infty} d(x_n, x_{n+1}) = \lim_{n \to \infty} d(x_n, x_{n+2}) = 0$
  admits $\varepsilon > 0$ and index sequences $(m(k)), (n(k))$ such that all four cross-step
  distances $d(x_{m(k)}, x_{n(k)})$, $d(x_{n(k)}, x_{m(k)+1})$, $d(x_{m(k)}, x_{n(k)+1})$, and
  $d(x_{m(k)+1}, x_{n(k)+1})$ have $\liminf \ge \varepsilon$ (or $\ge \varepsilon / s$). Without
  injectivity (or eventual pairwise distinctness) of $(x_n)$, repeated values can force one of
  those four cross-step distances to vanish at every index pair: in the star $1$-rectangular metric
  space (`RectangularBMetric.StarPt`, `starDist`), `nonCauchyRepeatSeq` ($x_{3k} = x_{3k+1} = w$,
  $x_{3k+2} = (0, k)$) has $d(x_n, x_{n+1}) \to 0$ and $d(x_n, x_{n+2}) \to 0$ and is non-Cauchy,
  yet at least one of the four cross-step distances equals $0$ for every $(m, n)$.
- **Lean counterexample**: `Papers.arxiv_2201_05689.erratum_lemma24_counterexample`.
- **Formalized statement**: `Papers.arxiv_2201_05689.lemma24_repaired` (wrapping
  `RectangularBMetric.IsRectangularBMetric.exists_nonCauchy_subseq`), which adds
  `Function.Injective x`. (In Theorems 3.2, 3.5, 3.7, and 3.8, non-periodic Picard orbits are
  automatically injective, so those fixed-point theorems require no extra hypothesis.)

### 3. Theorem 3.5 (`arXiv:2201.05689v1`): Standing Parameter $s > 1$ vs. Boundary $s = 1$

- **Source location**: `main.tex` (`arXiv:2201.05689v1`), Definition 3.1 ($s > 1$) vs. Theorem 3.5
  (whose header omits the parameter $s$, relying on Definition 3.1's standing assumption $s > 1$,
  and whose fixed-point step concludes $s\,d(z, Tz) < d(z, Tz)$).
- **Note**: Definition 3.1 defines all four $(\phi, F)$-contraction classes under the standing
  parameter $s > 1$, while Definition 2.1 allows $s \ge 1$ for general $b$-rectangular metric
  spaces and Theorem 3.5 omits $s$ from its header. In the proof of Theorem 3.5, the fixed-point
  step deduces $F(s\,d(z, Tz)) < F(d(z, Tz))$ by subtracting $\lim_{n \to \infty} \phi(d(x_n, z))$
  as $d(x_n, z) \to 0$, even though Definition 2.10(iii) only bounds $\phi$ away from $0$ at
  positive limits $\alpha > 0$. Under Definition 3.1's standing assumption $s > 1$, the
  contraction itself yields $s^2 d(Tx, Ty) < M(x, y)$ and forces $Tz = z$ without needing
  $\liminf_{t \to 0^+} \phi(t) > 0$. At the boundary $s = 1$, however, $\phi(d(x, y))$ can decay
  to $0$ along pairs $(x, y)$ where $d(x, y) \to 0$ while $M(x, y)$ stays bounded away from $0$: on
  the complete metric ($1$-rectangular) space $\{0\} \cup \{2^{-n} \mid n \in \mathbb{N}\}$
  (`Option ℕ` with `thm35CounterDist`), the map `thm35CounterMap` ($0 \mapsto 1/2$,
  $2^{-n} \mapsto 2^{-(n+1)}$) satisfies `IsBRecImContractionWith 1` with $F = \ln \in \Im$ and
  $\phi(t) = \min(t, \frac{1}{2}\ln 2) \in \Phi$, yet has no fixed point.
- **Lean counterexample**: `Papers.arxiv_2201_05689.erratum_theorem35_one_counterexample`.
- **Amended scope**: Theorem 3.5 (`Papers.arxiv_2201_05689.IsBRecImContractionWith.existsUnique_fixedPt`)
  and Corollary 3.9 (`Papers.arxiv_2201_05689.existsUnique_fixedPt_of_linear_contraction`) use the
  standing hypothesis $1 < s$ of Definition 3.1, whereas Theorem 3.2, Corollary 3.3, Corollary 3.6,
  Theorem 3.7, and Theorem 3.8 hold across all $1 \le s$.

### 4. Examples 3.4 and 3.10 (`arXiv:2201.05689v1`): Coefficient $s = 3$ on $\{0, 1/2, 1/3, 1/4\} \cup [1, b]$

- **Source location**: `main.tex` (`arXiv:2201.05689v1`), Example 3.4
  (lines 548–571) and Example 3.10 (lines 917–940).
- **Note**: Both examples state that $(A \cup [1, b], d)$ with $A = \{0, 1/2, 1/3, 1/4\}$
  ($b = 2$ in Example 3.4, $b = 5/2$ in Example 3.10) is a $b$-rectangular metric space with
  coefficient $s = 3$. On the pairwise distinct quadruple $x = 141/100$, $y = 0$, $u = 1$,
  $v = 1/2$, one has $d(x, y) = (141/100)^2 = 1.9881$ and
  $d(x, u) + d(u, v) + d(v, y) = 0.41^2 + 0.5^2 + 0.16 = 0.5781$, so
  $$d(x, y) = 1.9881 > 1.7343 = 3 \cdot 0.5781,$$
  and the $b$-rectangular inequality fails at this quadruple for every $s < 141/41 \approx 3.439$.
- **Lean counterexamples**: `Papers.arxiv_2201_05689.not_isRectangularBMetric_lt_hybridDist34`,
  `Papers.arxiv_2201_05689.not_isRectangularBMetric_three_example34Dist`, and
  `Papers.arxiv_2201_05689.not_isRectangularBMetric_three_example310Dist`.
- **Formalized statement**: `Papers.arxiv_2201_05689.isRectangularBMetric_hybridDist34` and
  `Papers.arxiv_2201_05689.example34_and_example310_repaired` establish that taking $s = 7/2$
  makes $(A \cup [1, b], d)$ a complete $b$-rectangular metric space for all $b \in \mathbb{R}$
  while preserving the $(\phi, F)$-contraction bounds of both Example 3.4 and Example 3.10.

### 5. Section 4 Proof Claim (`arXiv:2201.05689v1`): $b$-Rectangular Constant of $\Vert x - y \Vert_\infty^s$

- **Source location**: `main.tex` (`arXiv:2201.05689v1`), Section 4,
  line 1015 (proof of Theorem 4.1).
- **Note**: In the proof of Theorem 4.1, $C([a, b], \mathbb{R})$ equipped with
  $d_s(x, y) = \Vert x - y \Vert_\infty^s$ ($s > 1$) is treated as a $b$-rectangular metric space
  with constant $s$ (using $s^2 d(Tx, Ty)$ inside $F$ on line 1046). Along the distinct constant
  functions $0, 1, 2, 3 \in C([0, 1], \mathbb{R})$, one has $d_s(0, 3) = 3^s$ and
  $d_s(0, 1) + d_s(1, 2) + d_s(2, 3) = 3$, whereas $3^{s - 1} > s$ for every $s > 1$, so
  $d_s(0, 3) = 3^s > 3 s$.
- **Lean counterexample**: `Papers.arxiv_2201_05689.not_isRectangularBMetric_supDist_rpow_self`.
- **Formalized statement**: `Papers.arxiv_2201_05689.supDist_rpow_isRectangularBMetric_and_isComplete`
  (via `RectangularBMetric.rpow_dist_isRectangularBMetric`) proves that $d_s$ is a complete
  $b$-rectangular metric space with sharp constant $S = 3^{s - 1}$. Using $S = 3^{s - 1}$ in
  Theorem 3.5 (and Theorem 2.12 at $s = 1$) establishes Theorem 4.1
  (`Papers.arxiv_2201_05689.existsUnique_integralEq_solution`) cleanly for all $s \ge 1$.

### Formalization Clarifications (Routine Conventions)

- **Domain guards for $F : (0, \infty) \to \mathbb{R}$ (`arXiv:2201.05689v1`)**: In Definition
  3.1(3) (Kannan-type) and Corollary 3.9, $F$ is applied to $\frac{1}{2}(d(x, Tx) + d(y, Ty))$ and
  $\beta_1 d(x, y) + \beta_2 d(Tx, x) + \beta_3 d(Ty, y) + \beta_4 d(y, Tx)$ whenever
  $d(Tx, Ty) > 0$. Because those inner combinations can vanish even when $Tx \ne Ty$ (for example,
  if $Tx = x$ and $Ty = y$, or if $\beta_1 = 0$), the Lean statements explicitly require the inner
  argument of $F$ to be strictly positive (and Corollary 3.9 also provides an unguarded
  specialization `existsUnique_fixedPt_of_linear_contraction_of_pos` when $\beta_1 > 0$).
- **Family $\mathbb{F}$ vs. $\Im$ in Definition 3.1(4) / Theorem 3.8 (`arXiv:2201.05689v1`)**:
  Definition 3.1(4) writes $F \in \mathbb{F}$ while Theorem 3.8 uses $F \in \Im$;
  `IsBRecReichContractionWith` permits `IsWardowskiPhiPair F φ ∨ IsImPhiPair F φ`, covering both
  statements uniformly across all $s \ge 1$.
- **Explicit parameter range in Section 4 (`arXiv:2201.05689v1`)**: Equation `(4.1)` and Theorem
  4.1 are stated on $C([a, b], \mathbb{R})$ with $a \le b$ and $s \ge 1$, with $\lambda \ne 0$ in
  `Papers.arxiv_2201_05689.existsUnique_integralEq_solution`.

## Source & Attribution

- **Title**: *New fixed point theorems for $(\phi, F)$-contraction on rectangular $b$-metric spaces*
- **Authors / Creators**: Mohamed Rossafi and Abdelkarim Kari
- **Source**: [https://arxiv.org/abs/2201.05689](https://arxiv.org/abs/2201.05689) (`arXiv:2201.05689v1`)
- **Copyright**: Copyright © 2022 the authors (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/),
  full legal text at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)),
  provided without warranties (Section 5).
- **Modifications / Adaptation notice**: These Lean 4 modules (`Papers/arxiv_2201_05689.lean` and
  `Papers/arxiv_2201_05689/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint.
- **Non-endorsement notice**: No endorsement by the original authors or arXiv is implied.

## Scope & Formalization Notes

- **Axioms**: Every result is proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) with zero custom axioms or megatheorems.
- **Shared carriers and paper namespace**: General rectangular $b$-metric spaces, sequence distortion
  and non-Cauchy extraction lemmas, Piri–Kumam functions, $\Phi$-control functions, and metric
  $(\phi, F)$-contractions live in `PaperLib/Topology/BMetricSpace/` and
  `PaperLib/Topology/FixedPoint/`, while all paper-specific definitions, theorems, examples, and
  counterexamples live strictly inside `namespace Papers.arxiv_2201_05689`.
- **Statement discrepancies**: Five statement/proof discrepancies in `arXiv:2201.05689v1` are
  formalized with compiling counterexamples and sharp amended statements in
  [`Errata.lean`](Papers/arxiv_2201_05689/Errata.lean) and documented in `## Formalization Notes`: Lemma 2.3(a) (eventual
  distinctness $x_n \ne y_n$), Lemma 2.4 (injectivity of $(x_n)$), Theorem 3.5 at $s = 1$ (where
  the standing assumption $s > 1$ of Definition 3.1 is essential, whereas Theorem 3.2, Corollaries
  3.3 and 3.6, and Theorems 3.7 and 3.8 hold for all $s \ge 1$), $s = 3$ vs. $s = 7/2$ in Examples
  3.4 and 3.10, and the sharp $b$-rectangular constant $3^{s - 1}$ vs. $s$ for
  $\Vert x - y \Vert_\infty^s$ in Section 4.
- **Domain guards**: Where the source applies $F : (0, \infty) \to \mathbb{R}$ to convex/linear
  combinations of distances that can vanish even when $d(Tx, Ty) > 0$ (Definition 3.1(3) and
  Corollary 3.9), the Lean statements explicitly require positivity of the inner argument of $F$ so
  no totalized `Real.log 0 = 0` values are invoked; an unguarded specialization
  `existsUnique_fixedPt_of_linear_contraction_of_pos` is also provided when $\beta_1 > 0$.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`../../PaperLib/Topology/BMetricSpace/Rectangular.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/BMetricSpace/Rectangular.lean) | Definition 2.1 (`IsRectangularBMetric`), metric/$b$-metric/$s$-power bridges, Branciari & star spaces |
| [`../../PaperLib/Topology/BMetricSpace/RectangularSequences.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/BMetricSpace/RectangularSequences.lean) | Uniqueness of limits, Lemma 2.3(b), amended Lemma 2.3(a), amended Lemma 2.4 |
| [`../../PaperLib/Topology/FixedPoint/PhiContraction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/FixedPoint/PhiContraction.lean) | Definitions 2.6, 2.7, 2.11 (`IsPiriKumamFunction`, `IsPhiControl`, `IsMetricPhiFContraction`) and Theorem 2.12 |
| [`Defs.lean`](Papers/arxiv_2201_05689/Defs.lean) | Example 2.2, Definitions 2.8 & 2.10, Example 2.9, and Definition 3.1(1)–(4) |
| [`TypeFContraction.lean`](Papers/arxiv_2201_05689/TypeFContraction.lean) | Theorem 3.2 and Corollary 3.3 (for all $s \ge 1$) |
| [`TypeImContraction.lean`](Papers/arxiv_2201_05689/TypeImContraction.lean) | Shared $s > 1$ / $s = 1$ contraction engines and Theorem 3.5 ($s > 1$) |
| [`KannanReich.lean`](Papers/arxiv_2201_05689/KannanReich.lean) | Corollary 3.6, Theorem 3.7, Theorem 3.8 (all $s \ge 1$), and Corollary 3.9 ($s > 1$) |
| [`HybridSpace.lean`](Papers/arxiv_2201_05689/HybridSpace.lean) | `(HybridSet34 b, hybridDist34 b)` at $s = 7/2$, `Example34Set`, and `Example310Set` |
| [`ContractionExamples.lean`](Papers/arxiv_2201_05689/ContractionExamples.lean) | Example 3.4, Example 3.10, and joint Kannan/Reich/Corollary 3.9 witness `kannanReichExampleMap` |
| [`IntegralEquation.lean`](Papers/arxiv_2201_05689/IntegralEquation.lean) | Section 4 Fredholm integral equation `(4.1)`, Theorem 4.1, and inhomogeneous witness |
| [`Errata.lean`](Papers/arxiv_2201_05689/Errata.lean) | Compiling counterexamples and amended theorems for all five source discrepancies |
| [`../arxiv_2201_05689.lean`](Papers/arxiv_2201_05689/) | Top-level barrel module re-exporting the formalization |

## Source-to-Lean Correspondence

- **Section 2 (Preliminaries)**:
  - Definition 2.1: `RectangularBMetric.IsRectangularBMetric`
  - Example 2.2: `Papers.arxiv_2201_05689.Example22Set`, `Papers.arxiv_2201_05689.example22Dist`,
    `Papers.arxiv_2201_05689.isRectangularBMetric_three_example22Dist`,
    `Papers.arxiv_2201_05689.not_isBMetric_three_example22Dist`,
    `Papers.arxiv_2201_05689.not_isRectangularBMetric_one_example22Dist`
  - Lemma 2.3(a): `Papers.arxiv_2201_05689.erratum_lemma23a_counterexample`,
    `Papers.arxiv_2201_05689.lemma23a_repaired`,
    `RectangularBMetric.IsRectangularBMetric.limsup_dist_le_mul`
  - Lemma 2.3(b): `RectangularBMetric.IsRectangularBMetric.dist_div_le_liminf_le_limsup_le_mul_of_cauchySeq`
  - Lemma 2.4: `Papers.arxiv_2201_05689.erratum_lemma24_counterexample`,
    `Papers.arxiv_2201_05689.lemma24_repaired`
  - Definitions 2.5–2.7: `IsWardowskiFunction`, `FixedPoint.IsPiriKumamFunction`,
    `FixedPoint.IsPhiControl`, `FixedPoint.IsWardowskiPhiPair`
  - Definition 2.8 & Example 2.9: `Papers.arxiv_2201_05689.IsWardowskiBRecPair`,
    `Papers.arxiv_2201_05689.example29F`, `Papers.arxiv_2201_05689.isWardowskiBRecPair_example29F`
  - Definition 2.10: `Papers.arxiv_2201_05689.IsImFunction`, `Papers.arxiv_2201_05689.IsImPhiPair`
  - Definition 2.11 & Theorem 2.12: `FixedPoint.IsMetricPhiFContraction`,
    `FixedPoint.IsMetricPhiFContraction.existsUnique_fixedPt`
- **Section 3 (Main Results)**:
  - Definition 3.1(1)–(4): `Papers.arxiv_2201_05689.IsBRecPhiFContractionWith`,
    `Papers.arxiv_2201_05689.IsBRecImContractionWith`,
    `Papers.arxiv_2201_05689.IsBRecKannanContractionWith`,
    `Papers.arxiv_2201_05689.IsBRecReichContractionWith` (and existential counterparts)
  - Theorem 3.2 & Corollary 3.3:
    `Papers.arxiv_2201_05689.IsBRecPhiFContractionWith.existsUnique_fixedPt`,
    `Papers.arxiv_2201_05689.existsUnique_fixedPt_of_exp_contraction`
  - Example 3.4: `Papers.arxiv_2201_05689.Example34Set`, `Papers.arxiv_2201_05689.example34Dist`,
    `Papers.arxiv_2201_05689.example34Map`,
    `Papers.arxiv_2201_05689.isBRecPhiFContractionWith_example34`,
    `Papers.arxiv_2201_05689.eq_one_of_isFixedPt_example34Map`
  - Theorem 3.5: `Papers.arxiv_2201_05689.IsBRecImContractionWith.existsUnique_fixedPt` (and
    sharpness at $s = 1$ in `Papers.arxiv_2201_05689.erratum_theorem35_one_counterexample`)
  - Corollary 3.6, Theorems 3.7–3.8 & Corollary 3.9:
    `Papers.arxiv_2201_05689.existsUnique_fixedPt_of_im_const_contraction`,
    `Papers.arxiv_2201_05689.IsBRecKannanContractionWith.existsUnique_fixedPt`,
    `Papers.arxiv_2201_05689.IsBRecReichContractionWith.existsUnique_fixedPt`,
    `Papers.arxiv_2201_05689.existsUnique_fixedPt_of_linear_contraction`,
    `Papers.arxiv_2201_05689.isBRecKannanContractionWith_kannanReichExample`,
    `Papers.arxiv_2201_05689.isBRecReichContractionWith_kannanReichExample`,
    `Papers.arxiv_2201_05689.existsUnique_fixedPt_kannanReichExample_linear`
  - Example 3.10: `Papers.arxiv_2201_05689.Example310Set`,
    `Papers.arxiv_2201_05689.example310Dist`, `Papers.arxiv_2201_05689.example310Map`,
    `Papers.arxiv_2201_05689.isBRecImContractionWith_example310`,
    `Papers.arxiv_2201_05689.eq_one_of_isFixedPt_example310Map`
- **Section 4 (Nonlinear Integral Equations)**:
  - Equation `(4.1)`: `Papers.arxiv_2201_05689.integralOp`,
    `Papers.arxiv_2201_05689.isFixedPt_integralOp_iff`
  - Theorem 4.1: `Papers.arxiv_2201_05689.existsUnique_integralEq_solution_of_le`,
    `Papers.arxiv_2201_05689.existsUnique_integralEq_solution`,
    `Papers.arxiv_2201_05689.existsUnique_integralEq_inhomogeneous_witness`
