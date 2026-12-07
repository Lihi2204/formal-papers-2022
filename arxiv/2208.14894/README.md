# Quasiperfect Graph (`arXiv:2208.14894`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two proof-step discrepancies in Section 3, Subsection *Graphs created from odd cycles* of Veronica Phan, *"Quasiperfect graph"* (`arXiv:2208.14894`, `main.tex`, lines 66 and 72), together with formal Lean 4 counterexamples in [`RemarksAndErrata.lean`](Papers/arxiv_2208_14894/RemarksAndErrata.lean) and repaired constructions in [`OddCycleConstruction.lean`](Papers/arxiv_2208_14894/OddCycleConstruction.lean).

The main theorem of Subsection 3.2—that every graph $G$ constructed from an odd cycle $C_n$ ($n \ge 5$) by attaching $1 \le o \le n$ pendant triangles is imperfect and quasiperfect—holds unconditionally, as established in `not_isPerfect_oddCycleWithTriangles` and `isQuasiperfect_oddCycleWithTriangles` ([`OddCycleConstruction.lean`](Papers/arxiv_2208_14894/OddCycleConstruction.lean)).

---

### 1. Prime Clique Choice in Subsection 3.2 (Line 66)

#### Source Statement

In `main.tex` (Section 3, Subsection *Graphs created from odd cycles*, line 66), given $G$ obtained from $C_n$ ($n \ge 5$ odd, vertices $v_1 = v_{n+1}, v_2, \dots, v_n$) by adding vertices $w_{k_1}, \dots, w_{k_o}$ ($1 \le k_p \le n$) adjacent to $v_{k_p}$ and $v_{k_p+1}$, the preprint writes:

> *"We can choose prime clique $PK=\{w_{k_1},v_{k_1},v_{k_1+1}\}$ then it's easy to see that $G[V-PK]$ is a block graph (a graph which every biconnected component is a clique), so is perfect and also quasiperfect."*

#### Note

By Definition 1 (line 26), a clique $PK \subseteq V$ is a prime clique of $G$ only if **every** vertex of $PK$ belongs to at least one maximum independent set of $G$. The triangle $\{w_{k_1}, v_{k_1}, v_{k_1+1}\}$ does not satisfy this condition in general:

1. **Case $n = 5$, $o = 1$ ($K = \{1\}$, or `{0}` in `Fin 5`)**: The independence number of $G$ is $\alpha(G) = 3$, and $\{w_1, v_3, v_5\}$ is the unique maximum independent set of $G$ (any independent set containing $v_1$ or $v_2$ can include at most one additional cycle vertex and cannot include $w_1$, so its cardinality is at most $2$). Hence neither $v_1$ nor $v_2$ belongs to any maximum independent set of $G$, so $\{w_1, v_1, v_2\}$ is not a prime clique.
2. **Case $n = 5$, $o = 5$ ($K = \{1, 2, 3, 4, 5\}$, or `Finset.univ` in `Fin 5`)**: The independence number of $G$ is $\alpha(G) = 5$, and $\{w_1, w_2, w_3, w_4, w_5\}$ is the unique maximum independent set of $G$. No cycle vertex $v_i$ lies in any maximum independent set, so $\{w_1, v_1, v_2\}$ fails to be a prime clique (while the singleton $\{w_1\}$ is a prime clique).

#### Lean Counterexamples and Repaired Construction

- **Counterexamples** ([`RemarksAndErrata.lean`](Papers/arxiv_2208_14894/RemarksAndErrata.lean)):
  - `not_isPrimeClique_triangle_oddCycle_five_singleton`: proves that `{.inr k₀, .inl 0, .inl 1}` is not a prime clique of `oddCycleWithTriangles 5 {0}`.
  - `not_isPrimeClique_triangle_oddCycle_five_univ`: proves that `{.inr k₀, .inl 0, .inl 1}` is not a prime clique of `oddCycleWithTriangles 5 Finset.univ`.
- **Repaired construction** ([`OddCycleConstruction.lean`](Papers/arxiv_2208_14894/OddCycleConstruction.lean), `exists_isPrimeClique_oddCycleWithTriangles`):
  - If $o = n$ ($K = V(C_n)$), take $PK = \{w_{k_1}\}$. Because $\{w_1, \dots, w_n\}$ is the unique maximum independent set, $PK$ is a prime clique and $G[V - PK]$ is isomorphic to the $(n - 1)$-triangle construction on $C_n$, reducing to the case $o < n$.
  - If $o < n$ and at least one cycle vertex of some attached triangle $\{w_k, v_k, v_{k+1}\}$ lies in a maximum independent set of $G$, set $PK = \{w_k, v_k, v_{k+1}\} \cap U_{\max}$, where $U_{\max}$ is the union of all maximum independent sets of $G$. Since every maximum independent set meets the maximal clique $\{w_k, v_k, v_{k+1}\}$, $PK$ is a clique meeting every maximum independent set with every vertex in $U_{\max}$, and it contains at least one cycle vertex $v_0$. Deleting any cycle vertex leaves a chordal induced subgraph (`isChordal_oddCycleWithTriangles_induce_compl_inl`), so $G[V - PK]$ is perfect and quasiperfect (`isQuasiperfect_of_isChordal`).
  - If $o < n$ and no cycle vertex of any attached triangle lies in any maximum independent set of $G$, then every maximum independent set $I$ contains all $w_j$ ($j \in K$). Picking $k \in K$ such that $k + 1 \notin K$, every maximum independent set $I$ must contain $v_{k+2}$ (otherwise $(I \setminus \{w_k\}) \cup \{v_{k+1}\}$ would be an independent set of cardinality $|I|$ containing $v_{k+1}$). Thus $PK = \{v_{k+2}\}$ is a prime clique consisting of a single cycle vertex, and $G[V - PK]$ is again chordal and quasiperfect.

---

### 2. Prime Independent Set Deletion Rule for $o < n$ in Subsection 3.2 (Line 72)

#### Source Statement

In `main.tex` (Section 3, Subsection *Graphs created from odd cycles*, line 72), for the case $o < n$, the preprint writes:

> *"If $o<n$, we taking the set $P=\{v_{k_1},v_{k_2},...,v_{k_o}\}$, if there exists $l$ such that $v_{l-1},v_l,v_{l+1}\in P$ and $v_l,v_{l+1}$ are joined but $v_l,v_{l-1}$ are not, delete $v_l$ from the set, in the end we have a prime independent set $PI$ (because $o<n$). It's easy to see that $G[V-PI]$ is a forest, so is perfect and also quasiperfect."*

#### Note

In $C_n$, consecutive vertices $v_{l-1}$ and $v_l$ are always adjacent, so the stated deletion condition ($v_{l-1}, v_l, v_{l+1} \in P$ with $v_l, v_{l+1}$ adjacent and $v_l, v_{l-1}$ non-adjacent) never triggers. Moreover, neither the literal rule nor a direct forward-deletion variant produces a prime independent set in all cases:

1. **Literal three-consecutive-vertices condition ($n = 5$, $o = 2$, $K = \{1, 2\}$, or `{0, 1}` in `Fin 5`)**: Because no vertex satisfies the deletion condition, $P = \{v_1, v_2\}$ is unchanged, but $v_1$ and $v_2$ are adjacent in $C_5$, so $P$ is not an independent set.
2. **Greedy forward deletion along $P$ ($n = 5$, $o = 3$, $K = \{1, 2, 4\}$, or `{0, 1, 3}` in `Fin 5`)**: Starting from $P = \{v_1, v_2, v_4\}$ and deleting $v_2$ because it is adjacent to $v_1$ yields $\{v_1, v_4\}$. This set is independent in $C_5$, yet it fails to intersect the maximum clique $\{w_2, v_2, v_3\}$ of the second attached triangle and is therefore not a prime independent set.

#### Lean Counterexamples and Repaired Construction

- **Counterexamples** ([`RemarksAndErrata.lean`](Papers/arxiv_2208_14894/RemarksAndErrata.lean)):
  - `not_isIndepSet_oddCycle_five_pair`: proves that `{.inl 0, .inl 1}` is not an independent set of `oddCycleWithTriangles 5 {0, 1}`.
  - `not_intersects_maxClique_oddCycle_five_triple`: proves that `{.inl 0, .inl 3}` does not intersect the maximum clique `{.inr k₁, .inl 1, .inl 2}` of `oddCycleWithTriangles 5 {0, 1, 3}`.
- **Repaired construction** ([`OddCycleConstruction.lean`](Papers/arxiv_2208_14894/OddCycleConstruction.lean), `exists_isPrimeIndepSet_and_isAcyclic_oddCycleWithTriangles`):
  - Since $o < n$, choose an uncovered index $r_0 \notin K$ and enumerate the cycle vertices along the open path $u_t = v_{r_0 + 1 + t}$ for $0 \le t < n$ (so $u_{n-1} = v_{r_0}$). Define $f : \mathbb{N} \to \mathrm{Bool}$ recursively by $f(0) = \mathrm{false}$ and $f(t + 1) = (u_t \in K) \land \neg f(t)$, and take $PI = \{u_t \mid 0 \le t < n,\, f(t) = \mathrm{true}\}$.
  - Because $f(0) = \mathrm{false}$ and consecutive indices cannot both satisfy $f = \mathrm{true}$, no two vertices of $PI$ are adjacent along the open path, and $u_0 \notin PI$ rules out adjacency between $u_{n-1}$ and $u_0$; thus $PI$ is an independent set.
  - For every $k \in K$ (writing $v_k = u_t$, where $t < n - 1$ since $r_0 \notin K$), either $f(t) = \mathrm{true}$ (so $v_k \in PI$) or $f(t) = \mathrm{false}$ and hence $f(t + 1) = \mathrm{true}$ (so $v_{k+1} \in PI$). Hence $PI$ intersects every maximum clique $\{w_k, v_k, v_{k+1}\}$.
  - Conversely, every $u_{t+1} \in PI$ has $u_t \in K$ by definition of $f(t + 1)$, so $u_{t+1}$ belongs to the maximum clique $\{w_{u_t}, u_t, u_{t+1}\}$.
  - Finally, since $K$ is nonempty, $PI$ contains at least one cycle vertex and meets every attached triangle, so $G[V - PI]$ is acyclic (`isAcyclic_oddCycleWithTriangles_induce_compl_of_hit`), hence a forest and quasiperfect (`isQuasiperfect_of_isAcyclic`).

## Source & Attribution

- **Title**: *Quasiperfect graph*
- **Author(s)**: Veronica Phan
- **Copyright**: Copyright © 2022 Veronica Phan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14894 (`arXiv:2208.14894v3`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

All definitions, theorems, constructions, and counterexamples in Sections 1–4 of Veronica Phan's preprint *Quasiperfect graph* (`arXiv:2208.14894`, `main.tex`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including an unconditional standard-Lean-axioms proof of Lovász's Replication Lemma and Weak Perfect Graph Theorem (`SimpleGraph.IsPerfect.compl_of_weakPerfect`) used in Section 3.1.

Two proof-step discrepancies in Section 3.2 (`main.tex`, lines 66 and 72) are accompanied by formal Lean counterexamples and repaired constructions proving that the main theorem of Section 3.2 holds unconditionally; see `## Formalization Notes` for details.

Section 4 of the preprint also poses three open research questions, which are open problems rather than theorems in the paper:

1. **Hereditary induced subgraphs under color-class deletion** (Section 4, line 78): whether deleting a single color class from a minimum coloring of a quasiperfect graph always produces a quasiperfect induced subgraph.
2. **Algebraic graph families** (Section 4, line 80): whether enhanced power graphs of finite groups and essential annihilating-ideal graphs of commutative rings are quasiperfect.
3. **Minimum-order quasiperfect induced supergraphs** (Section 4, line 82): whether every finite graph occurs as an induced subgraph of a quasiperfect graph, and what the minimum order of such a supergraph is for a fixed vertex count.

---

## Section-to-Module Mapping

| Source Section (`main.tex`) | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (lines 16–28) | Inductive definition of quasiperfect graphs, prime independent sets, prime cliques, isomorphism & complement symmetries | [`Basic.lean`](Papers/arxiv_2208_14894/Basic.lean) | `IsQuasiperfect`, `IsPrimeIndepSet`, `IsPrimeClique`, `isQuasiperfect_iff_exists_isPrime`, `Iso.isQuasiperfect_iff`, `isPrimeIndepSet_compl_iff`, `isPrimeClique_compl_iff` |
| Section 2 (lines 29–54) | Equality $\omega(G) = \chi(G)$ for quasiperfect graphs, concrete witnesses (`K₀`, `⊥`, `⊤`, `C₄`, `¬IsQuasiperfect C₅`), complement closure | [`Basic.lean`](Papers/arxiv_2208_14894/Basic.lean) | `colorable_cliqueNum_of_isQuasiperfect`, `chromaticNumber_eq_cliqueNum_of_isQuasiperfect`, `isQuasiperfect_cycleGraph_four`, `not_isQuasiperfect_cycleGraph_five`, `isQuasiperfect_compl`, `isQuasiperfect_compl_iff` |
| Section 3.1 (*The perfect graphs*, lines 57–62) | Prime cliques and prime independent sets in perfect graphs; subsumption of perfect, chordal, acyclic, and `2`-colorable graphs | [`PerfectSubsumption.lean`](Papers/arxiv_2208_14894/PerfectSubsumption.lean) | `exists_isPrimeClique_of_isPerfect`, `exists_isPrimeIndepSet_of_isPerfect`, `isQuasiperfect_of_isPerfect`, `isQuasiperfect_of_isChordal`, `isQuasiperfect_of_isAcyclic`, `isQuasiperfect_of_colorable_two` |
| Section 3.2 (*Graphs created from odd cycles*, lines 63–74) | Odd cycle $C_n$ ($n \ge 5$) with $1 \le o \le n$ attached triangles; imperfection, maximum cliques, chordality after cycle-vertex deletion, repaired prime sets, quasiperfection | [`OddCycleConstruction.lean`](Papers/arxiv_2208_14894/OddCycleConstruction.lean) | `oddCycleWithTriangles`, `not_isPerfect_oddCycleWithTriangles`, `isMaximumClique_oddCycleWithTriangles_iff`, `isChordal_oddCycleWithTriangles_induce_compl_inl`, `exists_isPrimeIndepSet_and_isAcyclic_oddCycleWithTriangles`, `exists_isPrimeClique_oddCycleWithTriangles`, `isQuasiperfect_oddCycleWithTriangles`, `exists_isQuasiperfect_not_isPerfect` |
| Section 4 (*Further remarks*, line 76) & Section 3.2 formalization notes | Failure of cycle-vertex clique expansion on `C₅` with a pendant triangle ($\omega < \chi$); equivalence of strictly positive-weight clique-replication preservation with perfection; counterexamples to the unamended prime-set constructions in lines 66 and 72 | [`RemarksAndErrata.lean`](Papers/arxiv_2208_14894/RemarksAndErrata.lean) | `cycleBlowupWeight`, `cliqueExpandedOddCycle`, `cliqueNum_cliqueExpandedOddCycle_five_singleton`, `seven_lt_chromaticNumber_cliqueExpandedOddCycle_five_singleton`, `not_cliqueNumber_eq_chromaticNumber_cliqueExpandedOddCycle_five`, `not_isQuasiperfect_cliqueExpandedOddCycle_five`, `isPerfect_iff_forall_isQuasiperfect_cliqueReplication`, `not_isPrimeClique_triangle_oddCycle_five_singleton`, `not_isPrimeClique_triangle_oddCycle_five_univ`, `not_isIndepSet_oddCycle_five_pair`, `not_intersects_maxClique_oddCycle_five_triple` |
