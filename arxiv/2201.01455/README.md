# Odd Colorings of Sparse Graphs (`arXiv:2201.01455v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel W. Cranston's paper *"Odd Colorings of Sparse Graphs"*
(`arXiv:2201.01455v1`, submitted January 5, 2022; published in *Journal of Combinatorics*, Vol.
15(4), 2024, pp. 439–450).

## Formalization Notes

**Paper**: Daniel W. Cranston, *"Odd Colorings of Sparse Graphs"*, `arXiv:2201.01455v1`
(*Journal of Combinatorics*, Vol. 15(4), 2024, pp. 439–450)

Below are the three compiled statement discrepancies encountered while formalizing
`draft.tex` (`arXiv:2201.01455v1`), together with their formal
counterexamples on `SimpleGraph` carriers and the corresponding sharp amended theorems.

---

### 1. Characterization of $\chi_o(G) = 2$ (Section 1, Proposition 1, `draft.tex` lines 158–162)

- **Compiled statement** (`draft.tex`, lines 158–162,
  Proposition 1):
  > *"A graph $G$ has $\chi_o(G) = 1$ if and only if $G$ has vertices but no edges. And $G$ has
  > $\chi_o(G) = 2$ if and only if $G$ is bipartite and the degree of each vertex in $G$ is either
  > $0$ or odd."*
- **Note**:
  The first sentence explicitly includes nonempty edgeless graphs ($\chi_o(G) = 1$), and the second
  sentence explicitly permits vertices of degree $0$. When *every* vertex of a nonempty graph $G$
  has degree $0$ (for example $G = K_1$, i.e. `⊥ : SimpleGraph (Fin 1)`), $G$ is bipartite and
  every vertex has degree $0$, yet $\chi_o(G) = 1 \neq 2$ by the first sentence. The condition
  given in the text characterizes $\chi_o(G) \le 2$; equality $\chi_o(G) = 2$ additionally requires
  that $G$ have at least one edge ($G \neq \bot$).
- **Counterexample in Lean**:
  `Papers.arxiv_2201_01455.bot_fin_one_oddChromaticNumber_ne_two`
  (`Papers/arxiv-2201.01455/IntroResults.lean`) verifies on `⊥ : SimpleGraph (Fin 1)` that the
  graph is bipartite and every vertex has degree $0$ or odd degree, while
  `oddChromaticNumber ≠ 2`.
- **Amended statements in Lean**:
  - `Papers.arxiv_2201_01455.oddChromaticNumber_le_two_iff`:
    `G.oddChromaticNumber ≤ 2 ↔ G.IsBipartite ∧ ∀ v : V, G.degree v = 0 ∨ Odd (G.degree v)`.
  - `Papers.arxiv_2201_01455.oddChromaticNumber_eq_two_iff`:
    `G.oddChromaticNumber = 2 ↔ G.IsBipartite ∧ G ≠ ⊥ ∧ ∀ v : V, G.degree v = 0 ∨ Odd (G.degree v)`.

---

### 2. Odd Chromatic Number of $K_n^*$ at $n = 2$ (Section 2, Lemma 5 & Corollary 6, `draft.tex` lines 253–285)

- **Compiled statement** (`draft.tex`, lines 253–257, Lemma 5, and lines 275–285, Corollary 6):
  > *"We have $\chi_o(K_n^*) = n$ and $\mathrm{mad}(K_n^*) = 4 - 8/(n+1)$."*
  >
  > Proof of Corollary 6 (`draft.tex`, lines 282–285): *"Let $\varepsilon_n := 8/(n+1)$ and
  > $G_n := K_n^*$ [for $n \ge 1$]. Now $\chi_o(G_n) = n = (n+1) - 1 = 8/\varepsilon_n - 1$."*
- **Note**:
  While $\mathrm{mad}(K_n^*) = 4 - 8/(n+1)$ holds for all $n \ge 1$ and $\chi_o(K_1^*) = 1$, at
  $n = 2$ the `1`-subdivision $K_2^*$ of $K_2$ is a `3`-vertex path $P_3$. In any odd coloring of
  $K_2^*$, the central subdivision vertex has degree $2$, so its two neighbors must receive
  distinct colors, and properness forces the central vertex to avoid both of those colors; hence
  at least $3$ colors are required and $\chi_o(K_2^*) = 3 \neq 2$. Consequently, the index-$2$
  term in the proof of Corollary 6 satisfies $\chi_o(K_2^*) = 3 \neq 8/\varepsilon_2 - 1 = 2$,
  though the statement of Corollary 6 itself holds unconditionally once the sequence is shifted to
  $G_n := K_{n+2}^*$ and $\varepsilon_n := 8/(n+3)$.
- **Counterexample in Lean**:
  `Papers.arxiv_2201_01455.oddChromaticNumber_subdividedCompleteGraph_two`
  (`Papers/arxiv-2201.01455/SubdivisionBounds.lean`) proves
  `(subdividedCompleteGraph 2).oddChromaticNumber = 3`.
- **Amended statements in Lean**:
  - `Papers.arxiv_2201_01455.maxAverageDegree_subdividedCompleteGraph`:
    `(subdividedCompleteGraph n).maxAverageDegree = 4 - 8 / ((n : ℝ) + 1)` for all `1 ≤ n`.
  - `Papers.arxiv_2201_01455.oddChromaticNumber_subdividedCompleteGraph_one` ($n = 1$, value `1`),
    `Papers.arxiv_2201_01455.oddChromaticNumber_subdividedCompleteGraph_two` ($n = 2$, value `3`),
    and `Papers.arxiv_2201_01455.oddChromaticNumber_subdividedCompleteGraph`:
    `(subdividedCompleteGraph n).oddChromaticNumber = n` for all `3 ≤ n`.
  - `Papers.arxiv_2201_01455.exists_seq_mad_and_oddChromaticNumber_subdivided`: proves
    Corollary 6 unconditionally for all `1 ≤ n` via $\varepsilon_n = 8/(n+3)$ and
    $K_{n+2}^*$.

---

### 3. Upper Range of $\varepsilon$ in Conjecture 1 (Section 2, Conjecture 1, `draft.tex` lines 413–417)

- **Compiled statement** (`draft.tex`, lines 413–417, Conjecture 1):
  > *"Fix $\epsilon$ such that $0 < \epsilon \le 8/5$. If $\mathrm{mad}(G) \le 4 - \epsilon$, then
  > $\chi_o(G) \le \lfloor 8/\epsilon \rfloor - 1$."*
- **Note**:
  For $\epsilon = 8/5$ (and every $\epsilon \in (4/3, 8/5]$), the $5$-cycle $C_5$ satisfies
  $\mathrm{mad}(C_5) = 2 \le 12/5 = 4 - 8/5 \le 4 - \epsilon$, while Proposition 2
  gives $\chi_o(C_5) = 5$. Since $\epsilon > 4/3$ implies $8/\epsilon < 6$,
  we have $\lfloor 8/\epsilon \rfloor - 1 \le 4 < 5 = \chi_o(C_5)$. Thus the compiled statement
  over $0 < \epsilon \le 8/5$ is false, and the parameter range must be restricted to
  $0 < \epsilon \le 4/3$ (where $C_5$ attains equality $\chi_o(C_5) = 5 = \lfloor 8/(4/3) \rfloor - 1$
  at $\epsilon = 4/3$, while Theorem 2(b) and Theorem 2(a) confirm the bound for $\epsilon \in (1, 4/3]$).
- **Counterexamples in Lean**:
  - `Papers.arxiv_2201_01455.cycleGraph_five_refutes_oddColoringMadBound`
    (`Papers/arxiv-2201.01455/MadFour.lean`) proves for every `ε` with `4 / 3 < ε ≤ 2`
    (in particular `ε = 8 / 5`) that `(SimpleGraph.cycleGraph 5).maxAverageDegree ≤ 4 - ε` and
    `¬ ((SimpleGraph.cycleGraph 5).oddChromaticNumber ≤ ⌊8 / ε⌋₊ - 1)`.
  - `Papers.arxiv_2201_01455.not_compiledOddColoringMadConjecture` proves the negation of the
    compiled `0 < ε ≤ 8 / 5` conjecture, and
    `Papers.arxiv_2201_01455.not_oddColoringMadConjecture_gt_four_thirds` shows no upper
    threshold `b > 4 / 3` can replace `4 / 3`.
- **Amended statement in Lean**:
  - `Papers.arxiv_2201_01455.OddColoringMadConjecture` (`Papers/arxiv-2201.01455/MadFour.lean`):
    restricts the open conjecture to `0 < ε ≤ 4 / 3`, with
    `Papers.arxiv_2201_01455.cycleGraph_five_at_four_thirds` verifying equality on $C_5$ at the
    endpoint `ε = 4 / 3`.

## Source & Attribution

- **Title**: *Odd Colorings of Sparse Graphs*
- **Author(s)**: Daniel W. Cranston
- **Copyright**: Copyright © 2022 Daniel W. Cranston (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.01455 (`arXiv:2201.01455`, version `arXiv:2201.01455v1`); Journal of Combinatorics. Vol. 15(4), 2024, pp. 439-450
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, propositions, lemmas, and corollaries of `draft.tex`
are formalized and proved on canonical `SimpleGraph` carriers under **standard Lean axioms**
(`propext`, `Classical.choice`, and `Quot.sound`), with no megatheorems or external hypotheses:

- **Section 1 (Introduction)**:
  - Exact characterizations of finite graphs with $\chi_o(G) = 1$, $\chi_o(G) \le 2$, and
    $\chi_o(G) = 2$ (recording the non-edgeless side condition $G \neq \bot$ in `## Formalization Notes`).
  - Exact odd chromatic number of cycle graphs $C_n$ ($n \ge 3$): $3$ when $3 \mid n$, $5$ when
    $n = 5$, and $4$ otherwise (Proposition 2).
  - Odd $3$-colorability of finite trees, forests, and graphs with $\mathrm{mad}(G) < 2$, sharpness
    at $\mathrm{mad}(C_4) = 2$, and $\chi_o(\mathcal{G}_2) = 3$ (Proposition 3).
  - Planar girth maximum average degree bound $\mathrm{mad}(G) < 2g/(g-2)$ for $g \ge 3$ under both
    topological and straight-line planarity (Proposition 4).
- **Section 2 ($\mathrm{mad}(G) < 4$)**:
  - Exact maximum average degree $\mathrm{mad}(K_n^*) = 4 - 8/(n+1)$ ($n \ge 1$) and odd chromatic
    number of `1`-subdivided cliques $K_n^*$ ($1$ for $n = 1$, $3$ for $n = 2$, and $n$ for
    $n \ge 3$; Lemma 5, with the $n = 2$ case documented in `## Formalization Notes`).
  - Asymptotic sharpness sequence $\varepsilon_n \to 0^+$ with $\mathrm{mad}(G_n) = 4 - \varepsilon_n$
    and $\chi_o(G_n) = 8/\varepsilon_n - 1$ (Corollary 6), unboundedness of
    $\chi_o(\mathcal{G}_\alpha)$ for $\alpha \ge 4$ (Corollary 7), and realization of every
    $n \in \mathbb{N}$ below $\mathrm{mad} = 4$.
  - General discharging bound: for $0 < \varepsilon \le 8/5$ and $\mathrm{mad}(G) \le 4 - \varepsilon$,
    $\chi_o(G) \le \lfloor 8/\varepsilon \rfloor + 2$, paired with infinitely many $\varepsilon \to 0^+$
    attaining $\chi_o(G_\varepsilon) = \lfloor 8/\varepsilon \rfloor - 1$ (Theorem 1).
  - Refutation of the compiled range $0 < \varepsilon \le 8/5$ in Conjecture 1
    on `(4/3, 8/5]` via $C_5$ (`not_compiledOddColoringMadConjecture`, documented in `## Formalization Notes`),
    the repaired sharpness conjecture restricted to $0 < \varepsilon \le 4/3$
    (`OddColoringMadConjecture` as a `Prop` predicate, not assumed by any theorem), and boundary
    refutations beyond $4/3$ and via $C_{3s+1}$ at $\varepsilon = 2$.
- **Section 3 (Odd $6$-Colorings)**:
  - Discharging proof that $\mathrm{mad}(G) < 3 \implies \chi_o(G) \le 6$, planar girth-$6$
    corollaries, sharpness witnesses $K_6^*$ and $K_7^*$, and $\chi_o(\mathcal{G}_3) = 6$
    (Theorem 2(a)).
  - Strengthened Brooks-contraction theorem: $\mathrm{mad}(G) \le 3$ and $K_7^*$-free implies
    $\chi_o(G) \le 6$ (Corollary 9).
- **Section 4 (Odd $5$-Colorings)**:
  - Two-rule discharging proof that $\mathrm{mad}(G) < 20/7 \implies \chi_o(G) \le 5$, planar
    girth-$7$ corollaries, sharpness witnesses $K_5^*$ and $K_6^*$, $\chi_o(\mathcal{G}_{20/7}) = 5$,
    and the combined two-part sharpness summary from Section 1 (Theorem 2(b)).
  - Strengthened Brooks-contraction theorem: $\mathrm{mad}(G) \le 20/7$ and $K_6^*$-free implies
    $\chi_o(G) \le 5$ (Corollary 10).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2201.01455/Basic.lean` | `subdividedCompleteGraph` ($K_n^*$), extremal family predicates (`oddChromaticNumberSetOfMadLt`, `HasMaxOddChromaticNumberOfMadLt`, `OddChromaticNumberMadLtUndefined`), partial odd-coloring predicate `AdmitsOddColorOn`, sequential degree-$2$ extension (`oddColorable_of_extend_degTwo_list`), small-degree and adjacent-$2$-vertex reductions, and discharging pigeonhole helpers |
| `Papers/arxiv-2201.01455/IntroResults.lean` | Characterizations for $\chi_o(G) \in \{1, 2\}$ (and $K_1$ counterexample), cycle graphs $\chi_o(C_n)$, trees/forests/$\mathrm{mad}(G) < 2$ and $\chi_o(\mathcal{G}_2) = 3$, and planar girth $\mathrm{mad}$ bounds |
| `Papers/arxiv-2201.01455/SubdivisionBounds.lean` | Exact $\mathrm{mad}(K_n^*)$ and $\chi_o(K_n^*)$ formulas, asymptotic sharpness sequence, unboundedness for $\alpha \ge 4$, and the general Brooks contraction lemma for $(2, k)$-bipartite $K_{k+1}^*$-free graphs |
| `Papers/arxiv-2201.01455/MadFour.lean` | Discharging proof of $\chi_o(G) \le \lfloor 8/\varepsilon \rfloor + 2$ for $\mathrm{mad}(G) \le 4 - \varepsilon$ ($0 < \varepsilon \le 8/5$), asymptotic sharpness, $C_5$ refutation of Conjecture 1 on $(4/3, 8/5]$, repaired `OddColoringMadConjecture` ($0 < \varepsilon \le 4/3$), and the $C_{3s+1}$ boundary check at $\varepsilon = 2$ |
| `Papers/arxiv-2201.01455/OddSixColoring.lean` | Section 3 minimal-counterexample reductions, discharging proof of $\mathrm{mad}(G) < 3 \implies \chi_o(G) \le 6$, planar girth $6$, sharpness, $\chi_o(\mathcal{G}_3) = 6$, and the $\mathrm{mad}(G) \le 3$ $K_7^*$-free corollary |
| `Papers/arxiv-2201.01455/OddFiveColoring.lean` | Section 4 minimal-counterexample reductions, two-rule discharging proof of $\mathrm{mad}(G) < 20/7 \implies \chi_o(G) \le 5$, planar girth $7$, sharpness, $\chi_o(\mathcal{G}_{20/7}) = 5$, and the combined sharpness theorem |
| `Papers/arxiv-2201.01455/OddFiveCorollary.lean` | Tight-charge structural elimination of $4$- and $3$-vertices and Brooks-contraction proof of $\mathrm{mad}(G) \le 20/7 \implies \chi_o(G) \le 5$ for $K_6^*$-free graphs |
| `Papers/arxiv-2201.01455.lean` | Top-level umbrella re-exporting all modules of `Papers.arxiv_2201_01455` |
