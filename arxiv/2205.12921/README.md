# Monochromatic Products and Sums in $2$-Colorings of $\mathbb{N}$ (`arXiv:2205.12921`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matt Bowen, *"Monochromatic products and sums in $2$-colorings of
$\mathbb{N}$"* (`arXiv:2205.12921`, *Advances in Mathematics*, 2025).

## Source & Attribution

- **Title**: *Monochromatic products and sums in 2-colorings of N*
- **Author(s)**: Matt Bowen
- **Copyright**: Copyright © 2025 Matt Bowen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.12921 (`arXiv:2205.12921v1`); DOI: https://doi.org/10.1016/j.aim.2024.110095; Advances in Mathematics (Rank #18)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries compiled in
`main.tex` are formalized and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

- **Positive integers (`ℕ+`)**: Throughout the paper, $\mathbb{N}$ denotes the positive integers
  $\{1, 2, 3, \dots\}$, represented canonically in Lean as `ℕ+`.
- **Conjecture 1 (`\label{conjecture}`, `main.tex:88-90`)**: Hindman's sum-product conjecture for
  finite colorings of $\mathbb{N}^+$ is stated as a `Prop` predicate `Conjecture1PNat` and proved
  equivalent (`conjecture1PNat_iff_hindmanPairSumProdConjecture`) to
  `Combinatorics.HindmanPairSumProdConjecture`.
- **Tacit nonemptiness in product-of-sums Hindman theorems**: In `Theorem 1.4`, `Proposition 1.5`,
  `Theorem 3.1`, and `Theorem 3.2`, finite index sets $F \subseteq \bigcup_i S_i$ are explicitly
  required to be nonempty (`F.Nonempty`), avoiding the empty product $1$.
- **Repaired typographical discrepancies**: Two minor typographical statement discrepancies in
  `Definition 2.2(3)` and `Theorem 1.6` are formally refuted in their literal readings and proved
  in repaired form with all downstream results intact; see [Formalization Notes](#formalization-notes).
- **Section 4 (`Concluding remarks`)**: Contains informal discussion of multi-color extensions and
  colorings of $\mathbb{Q}$ with no compiled theorem statements.

## Module Structure

- [`Papers/arxiv_2205_12921.lean`](Papers/arxiv_2205_12921/): top-level export module.
- [`Defs.lean`](Papers/arxiv_2205_12921/Defs.lean): predicates `HasMonoQuad`, `HasMonoSumProdChain`,
  `HasMonoMoreiraConfig`, `IsLocallyBalanced`, `IsLocallyBalancedColoring`,
  `HasLiteralLocalConfigZero`, `HasLiteralLocalConfigOne`, `Conjecture1PNat`, the locally
  balanced vs. thick decomposition (`isLocallyBalancedColoring_or_exists_isThickSet`), and the
  Section 1–3 background statements instantiated from
  `PaperLib.Combinatorics.Ramsey.StoneCechSemigroup` and
  `PaperLib.Combinatorics.Ramsey.ProductSumHindman`.
- [`ErrataWitness.lean`](Papers/arxiv_2205_12921/ErrataWitness.lean): counterexamples and standard-Lean-axioms refutations
  for the literal printed statements of `Definition 2.2(3)` and `Theorem 1.6`.
- [`LocallyBalanced.lean`](Papers/arxiv_2205_12921/LocallyBalanced.lean): proofs of `Proposition 1.5`, `Theorem 3.4`
  (following the progression-dilation diagram of `Figure 1`), repaired `Theorem 1.6`, and a
  non-vacuity witness using 2-adic valuation parity.
- [`ThickColoring.lean`](Papers/arxiv_2205_12921/ThickColoring.lean): thick color-class proofs for `Theorem 1.2` and
  `Theorem 1.1`, plus Moreira-to-chain and Moreira-to-quad bridges.
- [`Main.lean`](Papers/arxiv_2205_12921/Main.lean): unconditional proofs of `Theorem 1.2`, `Theorem 1.1`, and infinitely
  many monochromatic `{x, y, x * y, x + y}` configurations.

## Source-to-Lean Correspondence

| Compiled source item | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Abstract (`main.tex:80-82`) | `cor_infinitely_many_quads`, `cor_infinite_monoQuad_sets` | Arbitrarily large distinct pairs and infinitely many 4-element sets |
| `Conjecture 1` (`\label{conjecture}`, `main.tex:88-90`) | `Conjecture1PNat`, `conjecture1PNat_iff_hindmanPairSumProdConjecture` | Open conjecture `Prop` predicate |
| `Theorem 1.1` (`\label{main}`, `main.tex:97-99`) | `thm_1_1_main`, `thm_1_1_main_of_isThickSet` | Arbitrary `n ≥ 1` and lower bound `M` |
| `Theorem 1.2` (`\label{m2}`, `main.tex:106-108`) | `thm_1_2_m2`, `thm_1_2_m2_of_isThickSet` | Monochromatic `{x, y, x * y, x + n * y}` |
| `Theorem 1.3` (`\label{M}`, `main.tex:116-118`) | `thm_1_3_moreira` | Proved in `ProductSumHindman` |
| `Theorem 1.4` (`\label{pos}`, `main.tex:122-124`) | `thm_1_4_pos` | With `F.Nonempty` |
| Locally balanced def (`main.tex:128`) | `IsLocallyBalanced`, `IsLocallyBalancedColoring`, `isLocallyBalancedColoring_or_exists_isThickSet` | Dichotomy between locally balanced and thick color class |
| `Proposition 1.5` (`\label{balanced pos}`, `main.tex:131-137`) | `prop_1_5_balanced_pos`, `prop_1_5_balanced_pos_coloring` | With `F.Nonempty` |
| `Theorem 1.6` (`\label{thm:local}`, `main.tex:141-143`) | `thm_1_6_local_repaired`, `literal_thm_1_6_zero_refutation`, `literal_thm_1_6_one_refutation` | Literal typo refuted; repaired form proved ([Formalization Notes](#formalization-notes)) |
| `Lemma 2.1` (`\label{mi}`, `main.tex:161-163`) | `lem_2_1_mi` | Ellis–Numakura minimal left ideals and idempotents |
| `Definition 2.2` (`main.tex:167-178`) | `def_2_2_repaired`, `def_2_2_3_mul_refutation`, `def_2_2_3_add_refutation` | Thick/syndetic/piecewise syndetic/central; (3) typo refuted ([Formalization Notes](#formalization-notes)) |
| `Lemma 2.3` (`\label{lem:ps}`, `main.tex:182-193`) | `lem_2_3_ps_1`, `lem_2_3_ps_1_cover`, `lem_2_3_ps_2`, `lem_2_3_ps_3` | Partition regularity, dilation invariance, finite sums |
| `Theorem 2.4` (`\label{thm:poly}`, `main.tex:197-200`) | `thm_2_4_ip_vdw` | $\mathrm{IP}^*_r$ van der Waerden on `ℕ+` |
| `Theorem 3.1` (`\label{pos+}`, `main.tex:211-227`) | `thm_3_1_pos_plus` | Central product-of-sums Hindman theorem |
| `Theorem 3.2` (`\label{pos++}`, `main.tex:230-238`) | `thm_3_2_pos_plus_plus` | Two-ultrafilter dichotomy in minimal left ideals |
| `Corollary 3.3` (`\label{central pos}`, `main.tex:242-250`) | `cor_3_3_central_pos` | Equal finite sum and product in central sets |
| `Theorem 3.4` & `Figure 1` (`main.tex:261-279`) | `thm_3_4_balanced_quad`, `thm_3_4_balanced_quad_coloring` | Two-box progression-dilation proof + 2-adic witness |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via scoped
`lake build`, `lake exe runLinter --no-build`,
`lake exe module-system`, and `lake exe axioms --module`.

## Formalization Notes

This section records literal statement discrepancies identified during the Lean 4 formalization of
Matt Bowen, *"Monochromatic products and sums in $2$-colorings of $\mathbb{N}$"*
(`arXiv:2205.12921`, `main.tex`). Both items below are local,
repairable typographical discrepancies: in each case, the literal printed statement is refuted by an
explicit counterexample in [`ErrataWitness.lean`](Papers/arxiv_2205_12921/ErrataWitness.lean) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), the sharp intended statement is proved in full, and
all downstream theorems of the paper are formalized unconditionally.

### 1. Piecewise Syndeticity Definition Wording (`Definition 2.2(3)`, `main.tex:172`)

- **Compiled source text (`main.tex:172`, `arXiv:2205.12921`)**:
  > *"We say $A$ is $\circ$-piecewise syndetic if $A$ is the intersection of a thick set and a
  > piecewise syndetic set. Equavalently, if $\overline{A}\cap L\neq \emptyset$ for some minimal
  > left ideal."*
- **Discrepancy**: In the first sentence, *"piecewise syndetic set"* is a typographical slip for
  *"syndetic set"* (compare Hindman–Strauss Theorem 4.49 and the ultrafilter characterization in
  the second sentence). Because two thick sets can be disjoint while every thick set is piecewise
  syndetic, the intersection of a thick set and a piecewise syndetic set can be empty and therefore
  not piecewise syndetic.
- **Standard-Lean-axioms counterexamples (`ErrataWitness.lean`)**:
  - `Papers.arxiv_2205_12921.def_2_2_3_mul_counterexample` and
    `Papers.arxiv_2205_12921.def_2_2_3_mul_refutation` construct disjoint multiplicatively thick
    sets $T_1, T_2 \subseteq \mathbb{N}^+$ (partitioning $\mathbb{N}^+$ by the parity of
    $\lfloor \log_2 v_2(m) \rfloor$) with $T_2$ multiplicatively piecewise syndetic and
    $T_1 \cap T_2 = \emptyset$ not piecewise syndetic.
  - `Papers.arxiv_2205_12921.def_2_2_3_add_counterexample` and
    `Papers.arxiv_2205_12921.def_2_2_3_add_refutation` give the corresponding disjoint additively
    thick sets $A_1, A_2 \subseteq \mathbb{N}^+$ (by the parity of $\lfloor \log_2 m \rfloor$) with
    $A_2$ additively piecewise syndetic and $A_1 \cap A_2 = \emptyset$ not additively piecewise
    syndetic.
- **Sharp repair and downstream results**:
  `Papers.arxiv_2205_12921.def_2_2_repaired` (`Defs.lean`) establishes the standard
  equivalence characterizing semigroup piecewise syndeticity as the intersection of a syndetic set
  and a thick set, and all downstream background and main results use this canonical notion.

### 2. Transposed Indices and Omitted Quantifiers in `Theorem 1.6` (`\label{thm:local}`, `main.tex:141-143`)

- **Compiled source text (`main.tex:141-143`, `arXiv:2205.12921`)**:
  > *"Any locally balanced $2$-coloring of $\mathbb{N}$ contains a monochromatic set of the form
  > $\{x_i,\prod_{j\leq i}x_i+\sum_{j<i\leq n}c_jx_j: i\leq n, \textnormal{ } 0\leq c_j\leq k\}$."*
- **Discrepancy**: Comparing with Moreira's theorem (`Theorem 1.3`, `main.tex:117`) and the
  induction in the proof (`main.tex:285-315`), the display transposes the variables $i$ and $j$
  ($\prod_{j \le i} x_i + \sum_{j < i \le n} c_j x_j$ in place of
  $\prod_{j \le i} x_j + \sum_{i < j \le n} c_j x_j$) and omits explicit universal quantifiers over
  $n$ and $k$. Under universal quantification over $n$ and $k$, the literal formula requires
  monochromatic pairs $\{x_i, x_i^{i+1}\}$ and terms $x_1^2 + c_0 x_0$ (0-indexed) or
  $x_2^2 + c_1 x_1$ (1-indexed), which can be avoided for $n = 2$ (1-indexed; $n = 1$ 0-indexed)
  and $k = 4$.
- **Standard-Lean-axioms counterexamples (`ErrataWitness.lean`)**:
  - `Papers.arxiv_2205_12921.counterexampleColoring` (`isLocallyBalancedColoring_counterexampleColoring`)
    colors $\mathbb{N}^+$ using $v_2(m) \bmod 3$ when $v_2(m) \not\equiv 0 \pmod 3$, and the parity
    of the iterated square-root depth `sqrtPowTwoDepth` when $v_2(m) \equiv 0 \pmod 3$. Every
    $x \ge 2$ receives a different color from $x^2$, forcing $x_1 = 1$ (0-indexed) or $x_2 = 1$
    (1-indexed) and color $0$; elementary parity/modulo-$4$ obstruction on $1 + x$ and $1 + 4x$
    (`not_both_one_add_and_one_add_four_mul_square`) then rules out all coefficients up to $k = 4$.
  - `Papers.arxiv_2205_12921.literal_thm_1_6_zero_refutation` and
    `Papers.arxiv_2205_12921.literal_thm_1_6_one_refutation` refute both the 0-indexed and
    1-indexed literal readings (`HasLiteralLocalConfigZero` and `HasLiteralLocalConfigOne`).
- **Sharp repair and downstream results**:
  `Papers.arxiv_2205_12921.thm_1_6_local_repaired` (`LocallyBalanced.lean`) proves the intended
  statement for all $n \ge 1$, $k \ge 0$, and lower bounds $M \ge 0$ with the corrected Moreira
  indices (`HasMonoMoreiraConfig`), monochromatic step sizes $c(x_i) = \mathrm{col}$, distinctness
  (`Function.Injective x`), and $x_i > M$, from which `thm_1_1_main`, `thm_1_2_m2`, and
  `cor_infinitely_many_quads` follow unconditionally in [`Main.lean`](Papers/arxiv_2205_12921/Main.lean).
