# Formalization of *Greedy trees have minimum Sombor indices* (`arXiv:2211.05559v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source paper: Ivan Damnjanović and Dragan Stevanović,
*Greedy trees have minimum Sombor indices*, `arXiv:2211.05559v1` (submitted `2022-11-10`;
published in *Publ. Inst. Math.* 113 (2023) 57–65, DOI `10.2298/PIM2327057D`).

### Note

None. Every theorem and lemma statement in the paper
(Theorem 1 and Lemmas 2–7) holds mathematically as printed under the paper's stated assumptions.

---

### Proof-Step Notes (Valid Statements)

### Section 3, Proof of Lemma 6 (`main_lemma_1`, `main.tex`, lines 411–420): Ancestor-Path Reversal When $\beta$ Is a Proper Ancestor of $\delta$

1. **Source location and verbatim excerpt (`main.tex`, Section 3, Lemma 6, lines 411–420)**:
   - Lines 411–420:
     > *Case $\beta$ is not the parent of $\alpha$.* In this case, let $\delta$ be the parent of
     > $\alpha$ that is located on some level greater than $j-1$. Here, it is clear that the
     > vertices $\alpha, \beta, \gamma, \delta$ are all mutually distinct. Moreover, we have that
     > $\alpha \sim \delta$ and $\beta \sim \gamma$, but $\gamma \nsim \alpha$. However, $\delta$
     > and $\beta$ may or may not be adjacent. It is easy to see that these two vertices are
     > adjacent if and only if $\beta$ is the parent of $\delta$. These two scenarios shall yield
     > two different construction patterns for $T_1$. For this reason, we shall divide the given
     > case into two further subcases.
     >
     > *Subase $\beta$ is not the parent of $\delta$.* In this subcase, we get $\alpha \sim \delta,
     > \beta \sim \gamma, \gamma \nsim \alpha, \beta \nsim \delta$. As in the previous case, if we
     > construct a graph $T_1$ from $T$ by deleting the edges $\{ \alpha, \delta \}$ and
     > $\{ \beta, \gamma \}$ and adding the new edges $\{\gamma, \alpha\}$ and $\{ \beta, \delta \}$,
     > it can be easily seen that this graph must be a tree from the set $\mathcal{T}_D$.

2. **Mathematical explanation**:
   - When $\beta$ (on minimal level $j \ge 1$, with parent $\gamma$ on level $j - 1$) is a proper
     ancestor of $\delta$ at distance at least $2$ (for example $\gamma \to \beta \to x \to \delta
     \to \alpha$), $\beta$ is neither the parent of $\alpha$ nor the parent of $\delta$, and
     $\alpha \sim \delta$, $\beta \sim \gamma$, $\gamma \nsim \alpha$, $\beta \nsim \delta$ all
     hold. However, the unique path between $\beta$ and $\delta$ in $T$ avoids both deleted edges
     $\{\alpha, \delta\}$ and $\{\beta, \gamma\}$, so adding $\{\beta, \delta\}$ creates a cycle on
     the $\beta$–$\delta$ subpath and disconnects that component from the root.
   - Splitting instead on whether $\beta$ is an **ancestor** of $\alpha$ (`SimpleGraph.IsTree.IsAncestor`)
     resolves this case cleanly without changing the statement of Lemma 6: whenever $\beta$ is an
     ancestor of $\alpha$ (covering Case 1, Subcase 2b, and all ancestor distances $\ge 3$
     uniformly), one has $\deg(\alpha) \ge \deg(\beta) \ge 2$, so $\alpha$ has a child $\varepsilon$;
     deleting $\{\alpha, \varepsilon\}$ and $\{\beta, \gamma\}$ and adding $\{\gamma, \alpha\}$ and
     $\{\beta, \varepsilon\}$ reverses the parent links along the $\beta$–$\alpha$ path and yields a
     valid tree $T_1 \in \mathcal{T}_D$ with $\mathrm{pSO}(T_1) < \mathrm{pSO}(T)$. Whenever $\beta$
     is not an ancestor of $\alpha$, $\beta$ is not an ancestor of $\delta$ either, and swapping the
     parents of $\alpha$ and $\beta$ ($T_1 = (T - \{\alpha\delta, \beta\gamma\}) + \{\gamma\alpha,
     \beta\delta\}$) yields a valid tree $T_1 \in \mathcal{T}_D$ with $\mathrm{pSO}(T_1) <
     \mathrm{pSO}(T)$.

3. **Compiling Lean witness (`Papers/arxiv-2211.05559/Examples.lean`)**:
   - On `Fin 8` with non-increasing degree sequence $D = (2, 2, 2, 2, 2, 2, 1, 1)$
     (`Papers.arxiv_2211_05559.pathEightDegreeSeq`) and the 8-vertex path tree
     `7 — 1 — 0 — 3 — 4 — 5 — 2 — 6` rooted at `0` (`Papers.arxiv_2211_05559.pathEightTree`),
     `Papers.arxiv_2211_05559.pathEightTree_subcase_not_isTree` verifies that $j = 1$,
     $\gamma = 0$, $\beta = 3$ (level $1$), $\delta = 5$ (level $3$), and $\alpha = 2$ (level $4$)
     satisfy $\mathrm{scr}(\beta) < \mathrm{scr}(\alpha)$, $\beta$ is neither the parent of $\alpha$
     nor the parent of $\delta$, and $\alpha \sim \delta$, $\beta \sim \gamma$, $\gamma \nsim \alpha$,
     $\beta \nsim \delta$, yet `¬ (pathEightTree.edgeSwitch 2 5 0 3).IsTree` (as `{3, 4, 5}` forms a
     disconnected 3-cycle), whereas with child $\varepsilon = 6$ of $\alpha = 2$ the
     ancestor-reversing switch `pathEightTree.edgeSwitch 2 6 0 3` belongs to $\mathcal{T}_D$ and
     strictly decreases the pseudo-Sombor index.

4. **Verified statement of Lemma 6 (`Papers/arxiv-2211.05559/GreedyOptimality.lean`)**:
   - `Papers.arxiv_2211_05559.exists_pseudoSomborIndex_lt_of_dist_lt_of_vertexScore_lt` and
     `Papers.arxiv_2211_05559.not_isLeast_pseudoSomborValues_of_dist_lt_of_vertexScore_lt` prove
     the printed statement of Lemma 6 in full generality using
     `SimpleGraph.IsTree.edgeSwitch_of_isAncestor_of_isChild` and
     `SimpleGraph.IsTree.edgeSwitch_of_dist_lt_of_not_isAncestor`.

## Source & Attribution

- **Title**: *Greedy trees have minimum Sombor indices*
- **Author(s)**: Ivan Damnjanović and Dragan Stevanović
- **Copyright**: Copyright © 2022 the authors (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2211.05559v1> (`arXiv:2211.05559v1`, submitted `2022-11-10`;
  published in *Publ. Inst. Math.* 113 (2023) 57–65, DOI `10.2298/PIM2327057D`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>, legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source paper and this adapted formalization are provided
  without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2211.05559.lean`,
  `Papers/arxiv-2211.05559/*.lean`, `Papers/arxiv-2211.05559/README.md`, and
  `## Formalization Notes`) is an AI-generated adaptation translating and verifying the
  definitions, figure, lemmas, and theorems of the preprint in Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Formalizes every definition, figure, lemma, and theorem in Sections 1–3 of the paper,
  proving that for every $n \in \mathbb{N}$ and every non-increasing degree sequence $D$ with
  $\mathcal{T}_D \neq \varnothing$, the greedy tree $GT_D$ attains the minimum Sombor index
  $\mathrm{SO}(G) = \sum_{u \sim v} \sqrt{\deg(u)^2 + \deg(v)^2}$ over $\mathcal{T}_D$, together
  with the uniqueness of $GT_D$ as the minimizer of the perturbed pseudo-Sombor index for $n \ge 2$
  and the isomorphism-invariant specialization to arbitrary finite simple trees with degree
  multiset $D$.
- **Statements and proof notes**: All theorem and lemma statements in the paper (Theorem
  1 and Lemmas 2–7) hold as printed without additional hypotheses. A minor subcase-split note in
  the proof of Lemma 6 is recorded with a compiling 8-vertex Lean witness
  in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Source section | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Section 1 | Sombor index $\mathrm{SO}(G)$ and additive edge-degree sums | `PaperLib.Combinatorics.TopologicalIndex.Degree` |
| Sections 1 & 3 | Degree-prescribed trees `treesWithDegreeSeq`, greedy tree `greedyTree`, ordered BFS traversal `bfsOrder`, uniqueness criteria | `PaperLib.Combinatorics.SimpleGraph.GreedyTree` |
| Section 3 | Two-edge switching `edgeSwitch`, degree invariance, edge-weight sum differences, rooted-tree rewiring theorems | `PaperLib.Combinatorics.SimpleGraph.EdgeSwitch` |
| Section 2 | $Z_D$, $z_D^{(1)}$, $z_D^{(2)}$, step $q_D$, vertex score (Eq. (1)), Lemma 2, pseudo-Sombor index $\mathrm{pSO}$, Lemma 3, Lemma 4 | [`PseudoSombor.lean`](Papers/arxiv_2211_05559/PseudoSombor.lean) |
| Sections 1 & 3 | Lemma 5, Lemma 6, Lemma 7, uniqueness of the $\mathrm{pSO}$ minimizer, Theorem 1, degree-multiset corollary | [`GreedyOptimality.lean`](Papers/arxiv_2211_05559/GreedyOptimality.lean) |
| Section 1 (Figure 1) & Section 3 | Figure 1 realization on `Fin 10` for $D = (4, 3, 3, 2, 1, 1, 1, 1, 1, 1)$, $|Z_D| \ge 2$ and inversion witnesses, `Fin 8` proof-step witness | [`Examples.lean`](Papers/arxiv_2211_05559/Examples.lean) |
| Umbrella | Public re-export of all paper modules | [`../arxiv-2211.05559.lean`](Papers/arxiv_2211_05559/) |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2211_05559'
```
