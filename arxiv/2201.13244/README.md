# Formalization of *A generalization of a question asked by B. H. Neumann* (`arXiv:2201.13244v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrea Lucchini, *"A generalization of a question asked by B. H. Neumann"* ([arXiv:2201.13244](https://arxiv.org/abs/2201.13244), `arXiv:2201.13244v1`, submitted 2022-01-28).

## Formalization Notes

Two minor typographical and hypothesis discrepancies in the compiled source `main.tex` (`arXiv:2201.13244v1`, Andrea Lucchini, *"A generalization of a question asked by B. H. Neumann"*, submitted 2022-01-28) are documented below together with compiling counterexamples and amended statements under standard Lean axioms.

### 1. Missing upper bound $\gamma < 1$ in Theorem 1 (, lines 140–146)

- **Compiled source text**: Theorem 1 (, line 142) assumes only that $\gamma$ is a positive real number ("suppose that there exists a real positive number $\gamma$ with the following property: if $X$ is a finite group and the probability that two randomly chosen elements of $X$ generate a group in $\mathfrak{X}$ is greater than $\gamma$, then $X$ is in $\mathfrak{X}$"), while concluding $|G| \le \left(\frac{2}{1 - \gamma}\right)^m (n - 1)$ whenever $G \notin \mathfrak{X}$. By contrast, Theorem 4 (, line 166) explicitly states $\gamma < 1$.
- **Why $\gamma < 1$ is needed**: For every group class $\mathfrak{X}$ and every finite group $X$, the pairwise subgroup-generation probability satisfies $\mathrm{Pr}_{\mathfrak{X}}^{(2)}(X) \le 1$. Thus any $\gamma \ge 1$ makes the gap hypothesis vacuously true for every finite group $X$ (even when $\mathfrak{X}$ is proper). For $\gamma > 1$ with $m$ even (so $\frac{2}{1 - \gamma} \neq 0$ and $\left(\frac{2}{1 - \gamma}\right)^m > 0$), the stated upper bound fails on finite groups outside $\mathfrak{X}$.
- **Counterexample (`Papers.arxiv_2201_13244.counterexample_mem_class_or_card_le_without_gamma_lt_one`)**:
  In [`WordProperty.lean`](Papers/arxiv_2201_13244/WordProperty.lean), taking $\mathfrak{X}$ to be the isomorphism-closed class of commutative groups, $\gamma = 3 > 0$ (so $1 - \gamma = -2 \neq 0$), $m = 2$, $n = 6$ ($1 \le m \le n$), and $G = \mathfrak{S}_3 = \mathrm{Equiv.Perm}\ (\mathrm{Fin}\ 3)$ of order $6$:
  1. Every $2$-element and $6$-element subset of $\mathfrak{S}_3$ contains a commuting pair (so $\langle x, y \rangle \in \mathfrak{X}$), and $\mathrm{Pr}_{\mathfrak{X}}^{(2)}(X) \le 1 < 3$ holds vacuously for all finite $X$.
  2. Yet $\mathfrak{S}_3$ is non-abelian and $|G| = 6 > 5 = \left(\frac{2}{1 - 3}\right)^2 (6 - 1)$.
- **Formalized statement**: `Papers.arxiv_2201_13244.mem_class_or_card_le_of_forall_finset_closure` adds the intended hypothesis `hγ_lt : γ < 1`.

### 2. Repeated subset symbol $y \in M$ instead of $y \in N$ in Definition 3 (lines 160–163; Abstract lines 115–117)

- **Compiled source text**: Both the Abstract (line 116) and Definition 3 (line 161) define the $w_{m,n}$-property by writing: "however a set $M$ of $m$ elements and a set $N$ of $n$ elements of the group is chosen, there exist at least one element of $x \in M$ and at least one element of $y \in M$ such that $w(x,y) = 1$."
- **Why $y \in N$ is intended**: In Neumann's problem (lines 128–129), Theorem 1 (line 144), and the proof of Theorem 4 (line 190, excluding $\vec{K}_{m, n}$ in $\Gamma_w(G)$), the condition pairs $x \in M$ with $y \in N$. Under the literal $y \in M$ reading, every word satisfying $w(x, x) = 1$ (such as the commutator word $[x, y]$ and the $2$-Engel word $[x, y, y]$) satisfies the literal condition automatically whenever $m \ge 1$ by choosing $y = x \in M$, rendering Theorem 4 and Corollary 6 false without correcting $y \in M$ to $y \in N$.
- **Verified counterexamples (`Papers.arxiv_2201_13244.literal_wordProperty_engelWord_two_perm_fin_three_prod_zmod`, `Papers.arxiv_2201_13244.exists_finite_group_literal_wordProperty_engelWord_two_card_gt`)**:
  In [`WordProperty.lean`](Papers/arxiv_2201_13244/WordProperty.lean), for $(m, n) = (1, 2)$ and $w = [x, y, y]$, every direct product $G_k = \mathfrak{S}_3 \times \mathbb{Z}/k\mathbb{Z}$ ($k \ge 1$) of order $6k$ is finite, satisfies the literal $y \in M$ condition, and does not satisfy the $2$-Engel identity; letting $k \to \infty$ produces finite counterexamples exceeding any real bound $B$.
- **Formalized statement**: `Papers.arxiv_2201_13244.satisfiesWordProperty` formalizes the intended bipartite condition `∃ x ∈ M, ∃ y ∈ N, FreeGroup.evalWord w ![x, y] = 1`.

## Source & Attribution

- **Title**: *A generalization of a question asked by B. H. Neumann*
- **Author(s)**: Andrea Lucchini
- **Copyright**: Copyright © 2022 Andrea Lucchini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.13244 (`arXiv:2201.13244`, formalized version `arXiv:2201.13244v1`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate constructions, and numbered results in the compiled source `main.tex` — including the directed Kővári–Sós–Turán / Zarankiewicz theorem and the unconditional `95 / 96` verbal probability gap for the `2`-Engel word — are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

Two minor typographical/hypothesis discrepancies in `arXiv:2201.13244v1` (omitting `γ < 1` in Theorem 1, and printing `y ∈ M` in place of `y ∈ N` in Definition 3) are resolved in the main statements and documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers.arxiv_2201_13244`)

| Module | Contents | Source items |
|:--- |:--- |:--- |
| [`Papers/arxiv_2201_13244.lean`](Papers/arxiv_2201_13244/) | Root export umbrella | `arXiv:2201.13244v1` |
| [`WordProperty.lean`](Papers/arxiv_2201_13244/WordProperty.lean) | $(m, n)$-word property, $\Gamma_w(G)$, directed KST/Zarankiewicz bounds, group-class & word order bounds, `5 / 8` specialization, non-vacuity and formalization notes counterexamples | Theorem 1, Corollary 2, Definition 3, Theorem 4, Theorem 5 |
| [`TwoEngel.lean`](Papers/arxiv_2201_13244/TwoEngel.lean) | Explicit (`τ = 192`) and existential `2`-Engel order bounds, nilpotency-class corollary, `Equiv.Perm (Fin 3)` / `DihedralGroup 4` / `DihedralGroup 8` witnesses | Corollary 6 |

### Reusable Mathematical Infrastructure (`PaperLib`)

Built on canonical `Mathlib` / `TauCeti` / `PaperLib` carriers (`FreeGroup`, `FreeGroup.evalWord`, `Group.SatisfiesIdentity`, `engelCommutator`, `Group.IsBoundedEngel`, `GroupClass`, `commProb`, `Digraph`):

- [`PaperLib.Combinatorics.Digraph.KovariSosTuran`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/KovariSosTuran.lean): one-way complete directed bipartite graphs $\vec{K}_{U, W}$, copy/rectangle freeness, directed star counting, and the asymmetric Zarankiewicz and directed Kővári–Sós–Turán upper bounds.
- [`PaperLib.GroupTheory.VerbalProbability.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Commutator/VerbalProbability/Basic.lean): finitary verbal satisfaction probabilities $\mathrm{Pr}_w(G)$, Engel word identity equivalence, pairwise subgroup-generation probabilities $\mathrm{Pr}_{\mathfrak{C}}^{(2)}(G)$, commutator reductions, and exact evaluations on `DihedralGroup 4` and `Equiv.Perm (Fin 3)`.
- [`PaperLib.GroupTheory.VerbalProbability.TwoEngelGap`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Commutator/VerbalProbability/TwoEngelGap.lean): Delizia–Jezernik–Moravec–Nicotera `95 / 96` probability gap for non-`2`-Engel finite groups via three-point commutator shift, nine explicit bijections on $G^4$, double central-quotient descent (`5 / 8`), class-`3` trilinearity (`7 / 8`), and finite benchmarks (`DihedralGroup 8`, `Equiv.Perm (Fin 3)`).

## Main Theorems

- `Papers.arxiv_2201_13244.mem_class_or_card_le_of_forall_finset_closure` (Theorem 1, with `γ < 1` explicit)
- `Papers.arxiv_2201_13244.card_le_of_forall_finset_commute_of_not_isMulCommutative` (Corollary 2)
- `Papers.arxiv_2201_13244.satisfiesWordProperty` (Definition 3, intended `y ∈ N`)
- `Papers.arxiv_2201_13244.satisfiesIdentity_or_card_le_of_satisfiesWordProperty` (Theorem 4)
- `Papers.arxiv_2201_13244.kovariSosTuran_directed`, `Papers.arxiv_2201_13244.zarankiewicz_directed` (Theorem 5)
- `Papers.arxiv_2201_13244.engelTwo_or_card_le_explicit`, `Papers.arxiv_2201_13244.exists_const_engelTwo_or_card_le` (Corollary 6)
