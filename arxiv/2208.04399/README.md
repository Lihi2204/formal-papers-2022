# Geometric Structures in Pseudo-Random Graphs (`arXiv:2208.04399`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Geometric structures in pseudo-random graphs* by Thang Pham, Steven Senger,
Michael Tait, and Vu Thi Huong Thu (`arXiv:2208.04399`).

## Formalization Notes

The notes below record statement discrepancies in the compiled source
`main.tex` (`arXiv:2208.04399`), along with the corresponding
counterexamples and amended theorems formalized under standard Lean axioms inside
`namespace Papers.arxiv_2208_04399`.

---

### 1. Section 1, Theorem 1.1 (, `main.tex` lines 96–99)

#### Verbatim Source Statement

```tex
Let $\mathbb{F}_q$ be a finite field of order $q$ where $q$ is a prime power. ...
\begin{theorem}[Iosevich-Rudnev, \cite{EF3}]
Let $E$ be a set in $\mathbb{F}_q^d$. Assume that $|E|\gg q^{\frac{d+1}{2}}$, then $$\Delta(E):=\{||x-y||=(x_1-y_1)^2+\cdots+(x_d-y_d)^2\colon x, y\in E\}=\mathbb{F}_q.$$
\end{theorem}
```

#### Note

When quoting Theorem 1.1 of A. Iosevich and M. Rudnev, *Erdős distance problem in vector spaces over
finite fields*, Trans. Amer. Math. Soc. **359** (2007), no. 12, 6127–6142 (`\cite{EF3}`), the
introductory summary omits two standing hypotheses of `[EF3]`:

1. **Odd characteristic (`ringChar F ≠ 2`)**: In characteristic $2$, squaring is $\mathbb{F}_2$-linear
   and $\mathrm{Tr}_{\mathbb{F}_{2^{2m}}/\mathbb{F}_2}(u^2) =
   \mathrm{Tr}_{\mathbb{F}_{2^{2m}}/\mathbb{F}_2}(u)$, so for every $C > 0$ and $d \ge 2$ the
   trace-zero hyperplane $E \subseteq \mathbb{F}_{2^{2m}}^d$ of cardinality $q^d / 2 \ge C q^{(d+1)/2}$
   (for sufficiently large $m$) has $\mathrm{Tr}(t) = 0$ for all $t \in \Delta(E)$, missing half of
   $\mathbb{F}_{2^{2m}}$.
2. **Dimension $d \ge 2$ (`2 ≤ d`)**: For $d = 1$ over any finite field $\mathbb{F}_q$ of odd
   characteristic, every $(x_1 - y_1)^2 \in \Delta(E)$ is a square in $\mathbb{F}_q$, so even the
   full ambient space $E = \mathbb{F}_q^1$ ($|E| = q = q^{(1+1)/2}$) misses all $(q - 1)/2$
   non-squares of $\mathbb{F}_q$, while for $C > 1$ no subset satisfies $|E| \ge C q$.

None of the paper's new results in Sections 1.1–4 depend logically on .

#### Formalization in `Papers/arxiv_2208_04399/IntroDistance.lean`

* **Counterexamples**: `exists_char_two_quadDistSet_ne_univ`, `quadDistSet_univ_fin_one_ne_univ`,
  `quadDistSet_fin_one_ne_univ`, and `not_exists_const_dim_one_quadDistSet_eq_univ`.
* **Amended theorem and witness**: `quadDistSet_eq_univ_of_two_mul_rpow_le_card` ($C = 2$),
  `exists_const_quadDistSet_eq_univ`, and `quadDistSet_zmod_five_fin_two_witness` on
  `Fin 2 → ZMod 5`.

---

### 2. Section 3.1, Proposition 3.2 (, `main.tex` lines 451–454, 538, 542)

#### Verbatim Source Statement

```tex
\begin{proposition}(First counting lemma)
Let $\mathcal{G}$ be an $(n, d, \lambda)$-graph. For two {non-negative} functions $f, g\colon V\times V\to \mathbb{R}$, we define $F(x)=\sum_{y}f(x, y)$, $G(z)=\sum_{w}g(z, w)$, $F'(y)=\sum_{x}f(x, y)$, and $G'(w)=\sum_{z}g(z, w)$. Then we have 
\[\left\vert \sum_{(x, z)\in E, (y, w)\in E}f(x, y)g(z, w)-\frac{d^2}{n^2}||f||_1||g||_1 \right\vert\le \lambda^2||f||_2||g||_2+\frac{d\lambda}{n^2}\left(||F||_2||G||_2+||F'||_2||G'||_2\right).\]
\end{proposition}
```

#### Note

In the proof on lines 534–538, Parseval's identity yields
$\sum_{j=1}^n \langle g, e_1 \otimes e_j \rangle^2 = \frac{1}{n} \|G'\|_2^2$ and
$\sum_{j=1}^n \langle f, e_1 \otimes e_j \rangle^2 = \frac{1}{n} \|F'\|_2^2$. Taking square roots in
line 515 multiplies by $\frac{1}{\sqrt{n}} \cdot \frac{1}{\sqrt{n}} = \frac{1}{n}$ rather than
$\frac{1}{n^2}$, so the sharp marginal coefficient in  (and on lines 538 and 542)
is $\frac{d \lambda}{n}$ rather than $\frac{d \lambda}{n^2}$. When  is applied in
Section 3.4 (lines 702, 817, and 873, together with a typographical omission of the exponent $2$ on
$P_{k-1}(U)$ on line 873 that is restored on line 877), replacing $\frac{d \lambda}{n^2}$ by
$\frac{d \lambda}{n}$ gives $\frac{2 \lambda |U|^{m-1} d^{m-1}}{n^{m-1}}$, which matches the exact
first error term of Theorem 1.5 without affecting its conclusion.

#### Formalization in `Papers/arxiv_2208_04399/TensorCounting.lean`

* **Counterexample**: `paleyGraph_zmod_17_tensorEdgeBilin_div_sq_counterexample` constructs an
  explicit nonnegative function $f$ supported on `ZMod 17 × {0, 3, 6}` over the
  $(17, 8, (\sqrt{17} + 1)/2)$ Paley graph `FiniteField.paleyGraph (ZMod 17)` for which the
  $\frac{d \lambda}{n^2}$ right-hand side is strictly smaller than
  $|\langle f, (A \otimes A) f \rangle - \frac{d^2}{n^2} \|f\|_1^2| = 576$.
* **Formalized statement**: `IsNdlGraph.abs_tensorEdgeBilin_sub_sum_le` and
  `IsNdlGraph.abs_tensorEdgeBilin_sub_le` establish the sharp bound with $\frac{d \lambda}{n}$.

---

### 3. Section 3.3, Proposition 3.5 (, `main.tex` lines 588–591)

#### Verbatim Source Statement

```tex
\begin{proposition}
Let $\mathcal{G}$ be an $(n, d, \lambda)$-graph, $k\ge 1$ an integer, and $U$ be a vertex set with $\lambda \cdot \frac{n}{d} = o(|U|)$. Let $P_k(U)$ denotes the number of paths of length $k$ in $U$. Then we have 
\[P_k(U)=\left[1 + \Theta\left( \frac{\lambda n}{d|U|}\right) \right]\frac{|U|^{k+1}d^k}{n^k}.\]
\end{proposition}
```

#### Note

In  (and similarly in intermediate displays on lines 684–702, 866–867, 886, 916, and
943), $\Theta(\cdot)$ is written for the signed two-sided big-$O$ error bound
$[1 \pm O(\frac{\lambda n}{d |U|})] \frac{|U|^{k+1} d^k}{n^k}$ derived at the end of the proof on
lines 650 and 653. Under the standard asymptotic two-sided meaning of $\Theta$ (`Asymptotics.IsTheta`),
the discrepancy $|P_k(U) - \frac{|U|^{k+1} d^k}{n^k}|$ cannot be bounded below by a positive multiple
of $\frac{\lambda n}{d |U|} \frac{|U|^{k+1} d^k}{n^k}$ in general: for the full vertex set $U_i = V_i$
along the Paley graph family over $\mathbb{F}_{5^{i+2}}$ (which satisfies every standing hypothesis of
, including $\frac{\lambda_i n_i}{d_i} = o(|U_i|)$ as $i \to \infty$),
$P_k(V_i) = n_i d_i^k = \frac{|V_i|^{k+1} d_i^k}{n_i^k}$ holds identically with zero error while
$\frac{\lambda_i n_i}{d_i |V_i|} \frac{|V_i|^{k+1} d_i^k}{n_i^k} > 0$ for every $i$, refuting
`=Θ[Filter.atTop]` for every $k$.

#### Formalization in `Papers/arxiv_2208_04399/PathCycleCounting.lean`

* **Asymptotic `=Θ[Filter.atTop]` counterexample and zero-discrepancy identities**:
  `paleyGraph_galoisField_five_walkCount_not_isTheta`, `walkCount_univ_of_isRegularOfDegree`, and
  `paleyGraph_zmod_five_walkCount_univ_witness`.
* **Amended quantitative and asymptotic theorems and proper-subset witness**:
  `exists_const_abs_walkCount_sub_le`, `walkCount_sub_isBigO`, `walkCount_sub_isBigO_of_isLittleO`,
  and `paleyGraph_galoisField_five_walkCount_erase_zero_witness`.

---

### 4. Section 3.5 (`main.tex` lines 961–968, Second-Counting-Lemma Step for Even $m = 2k \ge 6$)

#### Verbatim Source Passage

```tex
If $|U| \geq \frac{\lambda n^{(2k-3)/(2k-4)}}{d^{(2k-3)/(2k-4)}}$ then 
\[
\frac{\lambda^{k-1} |U|^{k+1} d^{(2k+1)/2}}{n^{(2k+1)/2}} \leq \frac{\lambda |U|^{2k-1}d^{2k-1}}{n^{2k-1}}.
\]
Otherwise, we have 
\[
\frac{\lambda^{k-1} |U|^{k+1} d^{(2k+1)/2}}{n^{(2k+1)/2}} \leq \frac{\lambda^{2k-2}|U|^2d}{n},
\]
```

#### Formalization Note

Theorem 1.5 holds unconditionally for all $m \ge 3$ (and in particular all
$m \ge 4$) via the first counting lemma in Section 3.4, formalized in
`Papers/arxiv_2208_04399/CycleDistributionFirst.lean` (`exists_const_abs_closedWalkCount_sub_le`,
`closedWalkCount_sub_isBigO_of_isLittleO`). In the alternative Section 3.5 derivation using only the
second counting lemma, the second inequality on line 967 holds when
$|U| \le \lambda (n / d)^{(2k-1)/(2k-2)}$; since $\frac{2k-1}{2k-2} < \frac{2k-3}{2k-4}$ for every
$k \ge 3$, there is an intermediate regime
$\lambda (n / d)^{(2k-1)/(2k-2)} < |U| < \lambda (n / d)^{(2k-3)/(2k-4)}$ in which the cross-term
$\lambda^{k-1} |U|^{k+1} (d / n)^{(2k+1)/2}$ strictly exceeds both two-term error summands. For odd
$m = 2k + 1 \ge 5$ (line 1005), only the coarse upper bound on $C_{2k}(U)$ enters
`|C_{2k+1}(U) - (d / n) P_{2k}(U)| ≤ λ C_{2k}(U)`, so the second counting lemma alone still yields
the unconditional two-term bound for all odd $m \ge 5$.

#### Formalization in `Papers/arxiv_2208_04399/CycleDistributionSecond.lean`

* **Counterexample to line 967**: `tensorProd_paleyGraph_zmod_17_line_967_counterexample` exhibits a
  subset $U$ of cardinality $160$ in the $(289, 64, 4(\sqrt{17} + 1))$-graph
  `(paleyGraph (ZMod 17)).tensorProd (paleyGraph (ZMod 17))` at $k = 3$ ($m = 6$) satisfying
  $\lambda n / d \le |U| < \lambda (n / d)^{(2k-3)/(2k-4)}$ while violating line 967.
* **Amended Section 3.5 bounds**: `exists_const_closedWalkCount_le_second` (coarse bound for all
  $m \ge 4$), `exists_const_abs_closedWalkCount_odd_sub_le_second` (unconditional two-term bound for
  all odd $m = 2k + 1 \ge 5$), `exists_const_abs_closedWalkCount_even_sub_le_second` (unconditional
  three-term bound for even $m = 2k \ge 6$), and
  `exists_const_abs_closedWalkCount_even_sub_le_second_of_regime` (two-term bound outside the gap
  interval).

## Source & Attribution

- **Title**: *Geometric structures in pseudo-random graphs*
- **Author(s)**: Thang Pham, Steven Senger, Michael Tait, Vu Thi Huong Thu
- **Copyright**: Copyright © 2024 Thang Pham, Steven Senger, Michael Tait, Vu Thi Huong Thu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.04399 (`arXiv:2208.04399v1`); DOI: https://doi.org/10.4153/s0008414x24000245; *Canadian Journal of Mathematics* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

Every compiled mathematical definition, proposition, lemma, theorem, corollary, and proof in
`main.tex` (`arXiv:2208.04399`, published in *Canadian Journal of
Mathematics*, 2024) is formalized inside `namespace Papers.arxiv_2208_04399` and exported via
`Papers/arxiv_2208_04399.lean`.

- **Axioms**: All declarations depend solely on standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external `megatheorem`s.
- **Canonical carriers**: Built directly on `SimpleGraph`, `SimpleGraph.boxProd` (`G₁ □ G₂`),
  `SimpleGraph.tensorProd`, `SimpleGraph.Walk`, `SimpleGraph.EdgeLabeling`, `SimpleGraph.IsTree`,
  `SimpleGraph.starGraph`, `SimpleGraph.adjEigenvalues`, `Digraph.IsSpectralExpander`,
  `FiniteField.paleyGraph`, `MeasurableSpace`, and `Asymptotics.IsBigO` / `IsLittleO` / `IsTheta`.
- **Formalization notes**: Four minor statement/proof discrepancies in `main.tex` (omitted
  odd-characteristic and $d \ge 2$ hypotheses in the quoted Iosevich–Rudnev distance theorem
  , a $\frac{d\lambda}{n^2}$ vs $\frac{d\lambda}{n}$ denominator in the first
  counting lemma , $\Theta$ written for two-sided $O$ in , and an
  exponent-ordering gap in the alternative Section 3.5 proof for even $m = 2k \ge 6$) are documented
  with genuine-carrier counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2208_04399/IntroDistance.lean` | Section 1 | `quadDist`, `quadDistSet`, `quadDistSet_eq_univ_of_two_mul_rpow_le_card`, `exists_const_quadDistSet_eq_univ`, char-`2` & dim-`1` counterexamples |
| `Papers/arxiv_2208_04399/Pseudorandom.lean` | Section 1 (`(n, d, \lambda)`-graphs) | `IsNdlGraph`, `isNdlGraph_iff_toDigraph_isSpectralExpander`, eigenvalue & degree bounds |
| `Papers/arxiv_2208_04399/ExpanderMixing.lean` | Lines 100–101, Section 2.3 | `univExpect`, `univL2Norm`, `IsNdlGraph.abs_inner_adjMatrix_sub_le`, `IsNdlGraph.abs_edgeCountBetween_sub_le`, `IsNdlGraph.abs_card_edgeFinset_induce_sub_le` |
| `Papers/arxiv_2208_04399/PaleyColored.lean` | Line 108 & intended-domain families | `IsNdlColored`, `paleyEdgeLabeling`, `isNdlGraph_paleyGraph`, `isNdlColored_paleyEdgeLabeling` |
| `Papers/arxiv_2208_04399/SquareNormRegularity.lean` | Sections 2.1–2.2 | `rectUniformAvg`, `boxNorm2D`, `pow_four_card_div_le_rectUniformAvg_indicator`, `rectUniformAvg_le_min_boxNorm2D`, `measurableAtom`, `sigmaAlgebraComplexity`, `finiteCondExp`, `exists_measurableSpace_boxNorm2D_sub_finiteCondExp_le` |
| `Papers/arxiv_2208_04399/CartesianProduct.lean` | Section 1.1, Sections 2.3–2.4 | `rectEdgeCount`, `rectGraphAvg`, `IsNdlGraph.abs_rectGraphAvg_le_min_boxNorm2D`, `exists_eps_lt_rectEdgeCount_of_max_div_lt`, `exists_boxProd_four_cycle_in_subset`, `exists_paleyGraph_zmod_rectEdgeCount_witness` |
| `Papers/arxiv_2208_04399/TensorCounting.lean` | Section 3.1 | `univL1Norm`, `rowSum`, `colSum`, `tensorEdgeBilin`, `IsNdlGraph.abs_tensorEdgeBilin_sub_le_weak`, `IsNdlGraph.abs_tensorEdgeBilin_sub_le`, `paleyGraph_zmod_17_tensorEdgeBilin_div_sq_counterexample` |
| `Papers/arxiv_2208_04399/PathCycleCounting.lean` | Sections 3.2–3.3 | `pinnedWalkCount`, `walkCount`, `closedWalkCount`, `walkLengthEquivTuple`, `IsNdlGraph.abs_closedWalkCount_odd_sub_sum_pinnedWalkCount_le`, `IsNdlGraph.abs_closedWalkCount_even_sub_sum_pinnedWalkCount_le`, `exists_const_abs_walkCount_sub_le`, `walkCount_sub_isBigO_of_isLittleO`, `paleyGraph_galoisField_five_walkCount_not_isTheta`, `paleyGraph_galoisField_five_walkCount_erase_zero_witness` |
| `Papers/arxiv_2208_04399/CycleDistributionFirst.lean` | Section 1.2, Section 3.4 | `pinnedWalkFunc`, `exists_const_abs_closedWalkCount_sub_le`, `closedWalkCount_sub_isBigO_of_isLittleO`, `paleyGraph_galoisField_five_closedWalkCount_witness` |
| `Papers/arxiv_2208_04399/CycleDistributionSecond.lean` | Line 180, Section 3.5 | `IsNdlGraph.tensorProd`, `exists_const_closedWalkCount_four_le_second`, `exists_const_abs_closedWalkCount_four_sub_le_second`, `exists_const_abs_closedWalkCount_odd_sub_le_second`, `exists_const_abs_closedWalkCount_even_sub_le_second`, `tensorProd_paleyGraph_zmod_17_line_967_counterexample` |
| `Papers/arxiv_2208_04399/ColoredPacking.lean` | Section 1.3 (`\sigma(T)` & colored packing) | `IsColoredCopy`, `HasDisjointColoredCopies`, `maxDisjointColoredCopies`, `stringiness` |
| `Papers/arxiv_2208_04399/ColoredStars.lean` | Section 4.1 | `IsNdlColored.exists_adj_between`, `IsNdlColored.card_filter_degree_lt_le`, `IsNdlColored.le_maxDisjointColoredCopies_starGraph`, `IsNdlColored.le_maxDisjointColoredCopies_edge` |
| `Papers/arxiv_2208_04399/DisjointTrees.lean` | Section 1.3, Section 4.2 | `IsNdlColored.le_maxDisjointColoredCopies_tree_stringiness` |
| `Papers/arxiv_2208_04399/DisjointTreesCard.lean` | Section 1.3, Section 4.3 | `IsNdlColored.le_maxDisjointColoredCopies_tree_card`, `paleyEdgeLabeling_zmod_181_pathGraph_four_witness` |
