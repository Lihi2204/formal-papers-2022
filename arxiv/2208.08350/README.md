# Restricted Size Ramsey Number for a Pair of Cycles (`arXiv:2208.08350v1`)

Lean 4 formalization of *On the restricted size Ramsey number for a pair of cycles* (`arXiv:2208.08350v1`, *Discrete Mathematics* 2024, DOI `10.1016/j.disc.2024.113891`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or megatheorems.

## Source & Attribution

- **Title**: *On the restricted size Ramsey number for a pair of cycles*
- **Author(s)**: Tomasz Łuczak, Joanna Polcyn, Zahra Rahimi
- **Copyright**: Copyright © 2024 Tomasz Łuczak, Joanna Polcyn, Zahra Rahimi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.08350 (`arXiv:2208.08350`, staged TeX matching `arXiv:2208.08350v1`); DOI: https://doi.org/10.1016/j.disc.2024.113891; Discrete Mathematics (Rank #107)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every** compiled definition, construction, claim, fact, lemma, and theorem of `main.tex` (`arXiv:2208.08350v1`), with three statement discrepancies documented in [Formalization Notes](#formalization-notes) alongside full quantified counterexamples and sharp repaired Lean 4 formulations (Theorem  and all downstream lemmas remain unaffected):

- Section 1 & Section 2: `r(C_n, C_k) = 2n - 1` and `r^*(C_n, C_k) = \lceil (n + 1)(2n - 1) / 2 \rceil` for odd `3 \le k \le n` and all sufficiently large `n`.
- Section 3: `n`-fit pseudorandom graphs and existence via `G(2n - 1, 1/2)` concentration, surplus-edge pruning, and 2-for-1 switching (, Fig. ).
- Section 4: strongly uniform pairs, simultaneous two-color Szemerédi regularity, unicyclic matching-path lifting, almost-complete degree and Hamiltonicity facts, structural reduced-coloring lemmas (, , proved directly via the Gallai–Edmonds structure theorem and Hall's marriage theorem), and large monochromatic bipartite pairs.
- Section 5: degree concentration, blue pancyclicity, Chvátal–Erdős red cycle extension (, Fig. ), and structured bipartite pancyclicity (, Fig. ).

All results depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms, zero megatheorems, and zero conjecture assumptions. Open questions and remarks discussed in the introduction (`r^*(C_n, C_4) = n^{1/2 + o(1)}`, unbounded size Ramsey numbers `r̂(C_n, C_n)`) are prose context outside the compiled theorem statements.

## Module Map

| Module | Contents | Source labels |
| :--- | :--- | :--- |
| [`Papers/arxiv_2208_08350.lean`](Papers/arxiv_2208_08350/) | Root export umbrella | — |
| [`Defs.lean`](Papers/arxiv_2208_08350/Defs.lean) | `IsNFit`, `IsAlmostComplete`, `HasNonBipartiteMatching`, `reducedGraph`, `reducedColoring` | –, Sec. 4 |
| [`FitRandom.lean`](Papers/arxiv_2208_08350/FitRandom.lean) | Binomial random graph `G(2n - 1, 1/2)` concentration (`IsPreFit`, `exists_isPreFit`) | – |
| [`FitGraph.lean`](Papers/arxiv_2208_08350/FitGraph.lean) | Surplus-edge pruning and 2-for-1 switching (`exists_isNFit`) | ,  |
| [`RegularityCounterexamples.lean`](Papers/arxiv_2208_08350/RegularityCounterexamples.lean) | Full quantified finite-field incidence counterexample for unrepaired Fact 4.1(i) (`fact_stronglyUniform_unrepaired_counterexample`) | `\ref{f5:i}` |
| [`RegularityFacts.lean`](Papers/arxiv_2208_08350/RegularityFacts.lean) | Regularity pair facts, two-color Szemerédi lemma, almost-complete facts & quantified counterexamples | , , ,  |
| [`RegularityBridge.lean`](Papers/arxiv_2208_08350/RegularityBridge.lean) | Multigraph Eulerian walks and trimmed matching-pair path lifting (`lemma_regularity_matching_paths_sharp`, `lemma_regularity_matching_paths`) |  |
| [`ReducedColoring.lean`](Papers/arxiv_2208_08350/ReducedColoring.lean) | Structural bipartiteness for triangle-free or non-matching reduced colorings (`lemma_reducedColoring_bipartite_of_cliqueFree`, `lemma_reducedColoring_bipartite_of_no_matching`) | ,  |
| [`RegularityLemmaRL.lean`](Papers/arxiv_2208_08350/RegularityLemmaRL.lean) | Large monochromatic bipartite pairs in `n`-fit graphs (`lemma_regularity_bipartite_pairs`) |  |
| [`StructuredShortCycles.lean`](Papers/arxiv_2208_08350/StructuredShortCycles.lean) | Degree concentration, blue pancyclicity, and short red cycles (`claim_degree`, `claim_bluecycle`) | , , `\eqref{eq:wi}` |
| [`StructuredLongCycles.lean`](Papers/arxiv_2208_08350/StructuredLongCycles.lean) | Chvátal–Erdős cycle extension and structured bipartite pancyclicity (`claim_redcycle`, `lemma_structured_bipartite_cycles`) | , , ,  |
| [`Main.lean`](Papers/arxiv_2208_08350/Main.lean) | Ramsey number `2n - 1`, edge lower bound, main theorem `restrictedSizeRamseyNumber₂_cycleGraph_odd`, and joint non-vacuity witness `exists_main_joint_witness` | , Sec. 2 |

## Statement Precision and Formalization Notes

- **Fact `\ref{f5:i}` (`main.tex` lines 422–428)**: High-degree trimming of an `ε`-uniform pair to size `≥ (1 - 2 * ε) * |V_i|` preserves `2 * ε`-strong uniformity rather than `ε`-strong uniformity. See [Formalization Notes](#formalization-notes) for the full quantified finite-field counterexample (`fact_stronglyUniform_unrepaired_counterexample` / `not_fact_stronglyUniform_subset_unrepaired`) and repaired formulation (`fact_stronglyUniform_subset`). Downstream uses in  and  absorb the factor `2` cleanly.
- **Lemma  (`main.tex` lines 451–454)**: Partitioning `V` into `s ≥ 1 / ε` nonempty parts requires `⌈1 / ε⌉₊ ≤ |V|`. See [Formalization Notes](#formalization-notes) for the quantified `Fin 1` counterexample (`not_lemma_two_color_regularity_fin1`) and repaired formulation (`lemma_two_color_regularity`).
- **Fact  (`main.tex` lines 503–512)**: The source statement omits the threshold `1 ≤ 2 * √ε * s`, which is falsified on `K₂` at `ε = 1 / 100`. See [Formalization Notes](#formalization-notes) for the compiling counterexample (`not_fact_almostComplete_degree_fin2`) and sharp repair (`fact_almostComplete_degree`).
- **Lemma  (`main.tex` lines 470–474)** and **Property  (`main.tex` line 322)**: `lemma_regularity_matching_paths` enforces `w ≠ w'` for simple paths of length `ℓ ≥ 1`, and `IsPreFit` enforces `v ≠ w` in codegree concentration matching  (line 293).
- **Proof of Lemma  (`main.tex` line 623)**: In the branch where `\Gepp[W₁], \Gepp[W₂] ⊆ R` (`R`-induced parts and `B`-cross edges), the final sentence writes "in red color" for the surviving edges between `V₁` and `V₂` after deleting at most one red edge; those remaining cross edges are blue (`lemma_regularity_bipartite_pairs` chooses `c_bip` universally).

## Formalization Notes

This file records statements in `main.tex` (`arXiv:2208.08350v1`)
that fail as stated under the paper's standing assumptions, together with standard-Lean-axioms
compiling counterexamples and sharp repaired Lean 4 formulations.

1. **Strong uniformity parameter `ε` vs `2 * ε` in Fact 4.1(i) (`\ref{f5:i}`, `main.tex` lines 422–428)**
   - **Source statement (`arXiv:2208.08350v1`, Section 4, lines 422–428)**: For every
     `0 < ε < d / 100`, Fact  asserts there exists `n'` such that every
     `ε`-regular pair `(V₁, V₂)` of density `d` with `|V₁|, |V₂| ≥ n'` contains subsets
     `W₁ ⊆ V₁`, `|W₁| ≥ (1 - 2 * ε) * |V₁|`, and `W₂ ⊆ V₂`, `|W₂| ≥ (1 - 2 * ε) * |V₂|`, such
     that `(W₁, W₂)` is **strongly `ε`-regular** (`G.IsStronglyUniform ε W₁ W₂`).
   - **Why it fails as stated**: Removing up to an `ε`-fraction of low-degree vertices shifts the
     overall pair density `d(W₁, W₂)` relative to `d(V₁, V₂)` by up to `~ε`, which adds to any
     subpair's deviation `|d(S', T') - d(V₁, V₂)| < ε` to allow `|d(S', T') - d(W₁, W₂)| > ε`
     when a small high-loss block `B ⊂ V₁` has edges only into a medium block `Y₁ ⊂ V₂`. Every
     large `(W₁, W₂)` must drop `B` to satisfy the minimum cross-degree bound `d(W₁, W₂) * |W₂| / 10`,
     raising `d(W₁, W₂)` while lowering the relative density on `(W₁ ∩ X₁, W₂ ∩ Y₁)` outside the
     `ε`-uniformity band across arbitrarily large vertex sets (`n'` unbounded).
   - **Compiling counterexample**:
     `Papers.arxiv_2208_08350.fact_stronglyUniform_unrepaired_counterexample` (re-exported as
     `Papers.arxiv_2208_08350.not_fact_stronglyUniform_subset_unrepaired`) proves under standard
     Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that for `ε = 1 / 256`,
     `d = 6291459 / 8388736` (`0 < ε < d / 100`), and **every** `n' : ℕ`, an explicit bipartite
     finite-field incidence block graph on `GF(2^(2k))` (`k = max 43 n'`) yields disjoint
     `V₁, V₂` with `#V₁, #V₂ ≥ n'`, `G.IsUniform ε V₁ V₂`, `(G.edgeDensity V₁ V₂ : ℝ) = d`, and
     `¬G.IsStronglyUniform ε W₁ W₂` for **every** `W₁ ⊆ V₁, W₂ ⊆ V₂` satisfying
     `#W₁ ≥ (1 - 2 * ε) * #V₁` and `#W₂ ≥ (1 - 2 * ε) * #V₂`.
   - **Sharp repair**: `Papers.arxiv_2208_08350.fact_stronglyUniform_subset` (backed by
     `SimpleGraph.exists_isStronglyUniform_subset`) establishes `G.IsStronglyUniform (2 * ε) W₁ W₂`,
     and `Papers.arxiv_2208_08350.exists_stronglyUniform_highDeg_subset` retains the tighter
     size bound `(1 - ε) * #V_i < #W_i` needed downstream. Every downstream application in Lemma
      and Lemma  absorbs the `2 * ε` factor cleanly, so Theorem
      is unaffected.

2. **Missing cardinality lower bound in Lemma 4.2 (, `main.tex` lines 451–454)**
   - **Source statement (`arXiv:2208.08350v1`, Section 4, lines 451–454)**: For every `ε > 0`,
     Lemma  asserts there exists `S` such that **every** 2-colored graph `G = (V, E)`
     admits an `ε`-regular equipartition `V = W₁ ∪ ... ∪ W_s` into `1 / ε ≤ s ≤ S` (nonempty)
     parts, without requiring `|V| ≥ ⌈1 / ε⌉`.
   - **Why it fails as stated**: A partition of `V` into `s` nonempty parts satisfies
     `s ≤ |V|`, so `1 / ε ≤ s` is impossible whenever `|V| < 1 / ε` (in particular, `|V| = 1` at
     `ε = 1 / 2`).
   - **Compiling counterexample**:
     `Papers.arxiv_2208_08350.not_lemma_two_color_regularity_fin1` proves under standard Lean
     axioms that at `ε = 1 / 2`, for every `S : ℕ`, the empty graph on `Fin 1` with the constant
     two-coloring admits no `P : Finpartition univ` satisfying `1 / ε ≤ (#P.parts : ℝ)`.
   - **Sharp repair**: `Papers.arxiv_2208_08350.lemma_two_color_regularity` (backed by
     `SimpleGraph.szemeredi_regularity_two_color_le_bound`) restores the conclusion under the
     explicit hypothesis `⌈1 / ε⌉₊ ≤ Fintype.card V`. All downstream applications in Lemma
      apply Lemma  to `2n - 1` vertices for sufficiently large `n`,
     where `⌈1 / ε⌉₊ ≤ 2n - 1` holds automatically.

3. **Missing lower bound on `2 * √ε * s` in Fact 4.4 (, `main.tex` lines 503–512)**
   - **Source statement (`arXiv:2208.08350v1`, Section 4, lines 501–506)**: For `K_s^ε` obtained
     from `K_s` by deleting at most `ε * s^2` edges, Fact  asserts without any
     lower bound on `s` in terms of `ε` that all but at most `√ε * s` vertices have degree at least
     `(1 - 2 * √ε) * s`. (Contrast Fact  immediately below at line 515, which
     explicitly assumes `s ≥ 1 / √ε`.)
   - **Why it fails as stated**: The proof evaluates the missing-edge bound at `b > √ε * s`
     low-degree vertices, implicitly requiring the integer-cardinality threshold `⌊2 * √ε * s⌋`
     to be bounded away from `0`; when `2 * √ε * s < 1`, every vertex of a graph can have degree
     strictly less than `(1 - 2 * √ε) * s` while missing zero edges.
   - **Compiling counterexample**:
     `Papers.arxiv_2208_08350.not_fact_almostComplete_degree_fin2` (backed by
     `SimpleGraph.almostComplete_small_s_counterexample_fin2`) exhibits `K = (⊤ : SimpleGraph (Fin 2))`
     at `ε = 1 / 100`: `IsAlmostComplete (1 / 100) K` holds (`0 ≤ 1 / 25`), yet both vertices have
     degree `1 < (1 - 2 * √(1 / 100)) * 2 = 8 / 5`, so the low-degree set has cardinality `2`,
     strictly exceeding `√(1 / 100) * 2 = 1 / 5`.
   - **Sharp repair**: `Papers.arxiv_2208_08350.fact_almostComplete_degree` (via
     `SimpleGraph.almostComplete_minDegree_subset`) restores the conclusion under the explicit
     hypothesis `1 ≤ 2 * √ε * Fintype.card W`. All downstream applications in Lemma ,
     Lemma , and Lemma  satisfy `1 / √ε ≤ s`, so Theorem 
     is unaffected.
