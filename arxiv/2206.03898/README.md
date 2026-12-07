# Formalization of *Ramsey Equivalence for Asymmetric Pairs of Graphs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *Ramsey Equivalence for Asymmetric Pairs of Graphs* (`arXiv:2206.03898v1`, DOI `10.1137/23m1558239`, SIAM Journal on Discrete Mathematics, 2024) by Simona Boyadzhiyska, Dennis Clemens, Pranshu Gupta, and Jonathan Rollin.

Every definition, construction, claim, lemma, proposition, theorem, and open problem in `paper.tex` is formalized in Lean 4 and proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero conjecture axioms. Two minor literal statement omissions in Section 1.2 and Section 4.1 (Theorem 1.7(b) at `paper.tex:253` and Theorem 4.1 at `paper.tex:687-699`) are verified with explicit counterexamples, formal disproof theorems, standing-hypothesis non-vacuity witnesses, and sharp amended theorems under standard Lean axioms; see [Formalization Notes](#formalization-notes).

## Formalization Notes

This section records minor statement discrepancies between the literal compiled text of `paper.tex` (`arXiv:2206.03898v1`, DOI `10.1137/23m1558239`) and the sharp hypotheses under which the affected theorems hold. All counterexamples, formal disproof theorems, non-vacuity witnesses, and sharp repaired proofs below are verified in Lean 4 strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Missing Diameter Lower Bound and Non-Isomorphism Hypothesis in Theorem 4.1

- **Source location**: `paper.tex:687-699` (Theorem 4.1 and the definition of `𝒯'` in Section 4.1, `arXiv:2206.03898v1`).
- **Note**: Unlike Section 1.2's definition of `𝒯` (`paper.tex:233`), which explicitly requires `diam(T) ≥ 3`, the definition of the enlarged class `𝒯'` at `paper.tex:687-691` omits `diam(T) ≥ 3`, and the statement of Theorem 4.1 (`paper.tex:696-699`) omits both `diam(T) ≥ 3` and `H ≠ K_t` (equivalently `(T, H) ≠ (T, K_t)` from Theorem 1.7 at `paper.tex:249`). Even assuming `|E(T)| ≥ 2` (from the standing assumption at `paper.tex:204`) and `H ≄g K_t`, every star `K_{1, s}` with `s ≥ 2` has diameter `2` (even), a central vertex of degree `s`, and neighbors all of degree `1 ≤ 2`, so `K_{1, s} ∈ 𝒯'` literally by `paper.tex:687-691`. However, by Theorem 1.6(a) (`paper.tex:218`), `(K_{1, s}, K_t) ~ (K_{1, s}, K_t · K_2)` for every `t ≥ 3`.
- **Lean formalization (`DiameterTreesEven.lean`, under standard Lean axioms)**:
  - Counterexample: `Papers.arxiv_2206_03898.thm_nonEquivalentTrees_counterexample` exhibits `T = starGraph (0 : Fin 3)` (`K_{1, 2}`), `t = 3`, and `H = cliqueAttachedCliques 3 1 2` (`K_3 · K_2`), proving `InClassT' T`, `H.Connected`, `IsEmpty (H ≃g (⊤ : SimpleGraph (Fin 3)))`, and `AreRamseyEquiv T (⊤ : SimpleGraph (Fin 3)) T H`.
  - Formal disproof of the literal universal statement: `Papers.arxiv_2206_03898.thm_nonEquivalentTrees_literal_false` proves that the literal quantification (even with `3 ≤ t`, `H.Connected`, and `H ≄g K_t` added) is false.
  - Non-vacuity witness: `Papers.arxiv_2206_03898.thm_nonEquivalentTrees_nonvacuous` proves joint satisfiability of the amended hypotheses (`t = 3`, `T = pathGraph 4` of diameter `3`, `H = K_3 · K_2`).
  - Adjusted formulation: `Papers.arxiv_2206_03898.thm_nonEquivalentTrees` proves `(T, K_t) ≁ (T, H)` under the amended hypotheses `3 ≤ t`, `InClassT' T`, `3 ≤ T.diam`, `H.Connected`, and `IsEmpty (H ≃g (⊤ : SimpleGraph (Fin t)))`, from which Theorem 1.7(a) (`Papers.arxiv_2206_03898.thm_diameterTrees`) follows directly.

---

### 2. Single-Vertex Intersection in Theorem 1.7(b)

- **Source location**: `paper.tex:253` (Theorem 1.7(b), `arXiv:2206.03898v1`).
- **Note**: Part (b) of Theorem 1.7 states that `(T, K_t) ≁ (G, H)` whenever "`H` contains a copy `K` of `K_t`, and `H` contains a cycle with vertices from both `V(K)` and `V(H) \ V(K)`." When a cycle outside `K` meets `V(K)` in only a single vertex (for instance, `H = K_t · K_3`, obtained by attaching a triangle at one vertex of `K_t`), all standing hypotheses of Theorem 1.7 (`T` a tree with `|E(T)| ≥ 2`, `t ≥ 3`, `G` and `H` connected, `(G, H) ≠ (T, K_t)`) and the literal hypothesis of `paper.tex:253` hold. Yet for `T = G = K_{1, 2}` and sufficiently large `t` (in particular `t = 10`), Theorem 1.6(b) (Proposition 3.1) yields `(K_{1, 2}, K_t) ~ (K_{1, 2}, K_t · K_3)`. Both the surrounding prose (`paper.tex:243`), Table 1 (`paper.tex:269`, requiring `< t` components in `H - E(K_t)`), and the proof at `paper.tex:818` rely on a cycle meeting `K` in at least two distinct vertices (so that an external path joins two vertices of `K`, placing a cycle across distinct `K_t`-hyperedges in the primal graph).
- **Lean formalization (`NoExternalCycle.lean`, under standard Lean axioms)**:
  - Counterexample: `Papers.arxiv_2206_03898.thm_noExternalCycle_counterexample` constructs `T = G = starGraph (0 : Fin 3)` (`K_{1, 2}`), `t = 10`, and `H = cliqueAttachedCliques 10 1 3` (`K_{10} · 1 K_3`) with an explicit `3`-cycle `c` meeting `K` at `.inl 0` and `V(H) \setminus K` at `.inr (0, 0)`, while proving `AreRamseyEquiv T (⊤ : SimpleGraph (Fin 10)) T H`.
  - Formal disproof of the literal statement: `Papers.arxiv_2206_03898.thm_noExternalCycle_literal_false` provides a counterexample to the literal single-vertex condition under all standing hypotheses (`3 ≤ t`, `T.IsTree`, `3 ≤ Nat.card W`, `G.Connected`, `H.Connected`, and `(G, H) ≠ (T, K_t)`).
  - Non-vacuity witness: `Papers.arxiv_2206_03898.thm_noExternalCycle_nonvacuous` proves joint satisfiability of the sharp hypotheses (`t = 3`, `T = G = pathGraph 4`, `H = K_4 - e`, `K = {0, 1, 2}`, and `3`-cycle `0 - 3 - 1 - 0`).
  - Adjusted formulation: `Papers.arxiv_2206_03898.thm_noExternalCycle` (and part (b) of `Papers.arxiv_2206_03898.thm_nonEquivalentPairs`) proves `(T, K_t) ≁ (G, H)` under the sharp condition that the cycle `c` contains two distinct vertices `x₁ ≠ x₂` of `K` and at least one vertex `y ∉ K`.

## Source & Attribution

- **Title**: *Ramsey Equivalence for Asymmetric Pairs of Graphs*
- **Author(s)**: Simona Boyadzhiyska, Dennis Clemens, Pranshu Gupta, Jonathan Rollin
- **Copyright**: Copyright © 2024 Simona Boyadzhiyska, Dennis Clemens, Pranshu Gupta, Jonathan Rollin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.03898 (`arXiv:2206.03898v1`); DOI: https://doi.org/10.1137/23m1558239; SIAM Journal on Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2206_03898` under [`Papers/arxiv_2206_03898/`](Papers/arxiv_2206_03898/), reusing canonical graph, tree, hypergraph, Ramsey-arrow, graph-factorization, and caterpillar carriers from `Mathlib` and `PaperLib`.

- [`PaperLib/Combinatorics/Ramsey/CliqueFreeRamsey.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Ramsey/CliqueFreeRamsey.lean): Reusable proof of the Nešetřil–Rödl clique-preserving edge-Ramsey theorem (`SimpleGraph.exists_cliqueFree_isEdgeRamsey₂`, `SimpleGraph.exists_cliqueNum_eq_isEdgeRamsey₂`, and multicolor/witness companions) via the relational partite construction under standard Lean axioms.
- [`Defs.lean`](Papers/arxiv_2206_03898/Defs.lean): Asymmetric and symmetric Ramsey equivalence (`AreRamseyEquiv`, `AreSymmRamseyEquiv`), Ramsey-minimal graphs (`IsRamseyMinimal`, `exists_isRamseyMinimal_le`, `areRamseyEquiv_iff_ramseyMinimal`, `IsRamseyMinimal.exists_adj`), attached cliques `K_t · a K_b` (`cliqueAttachedCliques`), `s`-suitable caterpillars (`IsSuitableCaterpillarFor`, `IsSuitableCaterpillar`, isomorphism to `SimpleGraph.caterpillarGraph ![s, s', s]`), `k`-woven graphs (`IsKWoven`), tree classes `𝒯` and `𝒯'` (`InClassT`, `InClassT'`, `OnLongestPath`), determiners (`IsDeterminer`, `IsWellBehavedDeterminer`), and open questions (`QuestMain`, `QuestClique`).
- [`Stars.lean`](Papers/arxiv_2206_03898/Stars.lean): Section 2 star Ramsey characterization: Belck's odd `p`-factor obstruction (`belck_odd_kfactor_obstruction`), construction of `r`-regular graphs with a `q`-factor and no `p`-factor (`exists_regular_has_kfactor_not_kfactor`), König's regular embedding (`exists_isRegularOfDegree_embedding`), Burr–Erdős–Faudree–Rousseau–Schelp odd-star equivalence via Petersen's theorem (`odd_star_ramsey_equiv`), and Theorem 1.5 (`thm_stars`).
- [`StarClique.lean`](Papers/arxiv_2206_03898/StarClique.lean): Section 3.1 proof of Theorem 1.6(a) (`thm_starClique`): `(K_{1, s}, K_t) ~ (K_{1, s}, K_t · K_2)` for all `s ≥ 2` and `t ≥ 3`.
- [`WovenProp.lean`](Papers/arxiv_2206_03898/WovenProp.lean): Section 3.2 proof that `K_{1, s}` (`s ≥ 2`) is `1`-woven (`starGraph_isKWoven`) and Proposition 3.1 (`prop_woven`) with intersection and size bounds for `(G, K_t) ~ (G, K_t · a K_b)`.
- [`WovenCaterpillar.lean`](Papers/arxiv_2206_03898/WovenCaterpillar.lean): Proof that every `s`-suitable caterpillar is `2(s + 1)²`-woven (`suitableCaterpillar_isKWoven`), Theorem 1.6(b) (`thm_starCaterpillar`), and bundled Theorem 1.6 (`thm_equivalentPairs`).
- [`TreeGadgets.lean`](Papers/arxiv_2206_03898/TreeGadgets.lean): Nešetřil–Rödl clique-number theorem and Ramsey-equivalence invariance (`nr_cliqueNumber`, `max_cliqueNum_eq_of_areRamseyEquiv`), Erdős–Hajnal high-girth minimum-degree uniform hypergraphs (`erdos_hajnal_high_girth_minDegree`), Folkman's clique-free vertex-Ramsey graphs (`folkman_vertex_ramsey_cliqueFree`), `k`-ary rooted trees `U_{k, i}` (`kAryTree`, `rootedTree_isContained_kAryTree`), and the Section 4.1 gadgets `Λ_i` and `C` (`obs_lambdaRamsey`, `obs_cRamsey`).
- [`TreeDeterminers.lean`](Papers/arxiv_2206_03898/TreeDeterminers.lean): Greedy tree embedding under minimum degree (`greedy_tree_embedding_of_minDegree`) and direct construction of well-behaved `(T, K_t, uv)`-determiners (`exists_wellBehaved_tree_determiner`, Proposition 4.4).
- [`NoExternalCycle.lean`](Papers/arxiv_2206_03898/NoExternalCycle.lean): Section 4.2 Theorem 1.7(b): sharp repaired external-cycle theorem (`thm_noExternalCycle`), explicit single-intersection counterexample (`thm_noExternalCycle_counterexample`), formal disproof of the literal text (`thm_noExternalCycle_literal_false`), and non-vacuity witness (`thm_noExternalCycle_nonvacuous`).
- [`ConnectedPartner.lean`](Papers/arxiv_2206_03898/ConnectedPartner.lean): Section 4.3 Theorem 1.7(c) (`thm_connectedG`): `(T, K_t) ≁ (G, K_t)` for any connected `G ≄g T` and `t ≥ 3`.
- [`DiameterTrees.lean`](Papers/arxiv_2206_03898/DiameterTrees.lean): Center/branch structural characterization for even-diameter trees (`even_diam_tree_structure`) and distinguishing graph construction for odd-diameter trees (`exists_distinguishing_of_odd_diam`).
- [`DiameterTreesEven.lean`](Papers/arxiv_2206_03898/DiameterTreesEven.lean): Even-diameter distinguishing graph (`exists_distinguishing_of_even_diam`), `K_{1, 2}` counterexample and literal disproof (`thm_nonEquivalentTrees_counterexample`, `thm_nonEquivalentTrees_literal_false`), non-vacuity witness (`thm_nonEquivalentTrees_nonvacuous`), sharp repaired Section 4.1 theorem (`thm_nonEquivalentTrees`), and Theorem 1.7(a) (`thm_diameterTrees`).
- [`NonEquivalentPairs.lean`](Papers/arxiv_2206_03898/NonEquivalentPairs.lean): Bundled Theorem 1.7 (`thm_nonEquivalentPairs`) and the exact path characterization (`path_ramseyEquiv_iff`: `(P, K_t) ~ (P, K_t · K_2)` iff `P` has `2` or `4` edges, for `m ≥ 2` and large `t`).

## Statement-to-Declaration Correspondence

| Source Statement (`paper.tex`) | Lean Declaration (`Papers.arxiv_2206_03898.*`) | Module |
|:--- |:--- |:--- |
| Definition 1.1 (lines 147–149, symm.) | `AreSymmRamseyEquiv` | [`Defs.lean`](Papers/arxiv_2206_03898/Defs.lean) |
| Question 1.2 (lines 156–158) | `QuestMain` | [`Defs.lean`](Papers/arxiv_2206_03898/Defs.lean) |
| Definition 1.3 (lines 169–173, asymm./minimal) | `AreRamseyEquiv`, `IsRamseyMinimal`, `areRamseyEquiv_iff_ramseyMinimal` | [`Defs.lean`](Papers/arxiv_2206_03898/Defs.lean) |
| Theorem 1.4 (lines 179–183) | `nr_cliqueNumber`, `max_cliqueNum_eq_of_areRamseyEquiv` | [`TreeGadgets.lean`](Papers/arxiv_2206_03898/TreeGadgets.lean) |
| Theorem 1.5 (lines 193–195) | `thm_stars` | [`Stars.lean`](Papers/arxiv_2206_03898/Stars.lean) |
| Lemma 2.1 (lines 321–327) | `exists_regular_has_kfactor_not_kfactor` | [`Stars.lean`](Papers/arxiv_2206_03898/Stars.lean) |
| Theorem 2.2 (lines 334–337) | `belck_odd_kfactor_obstruction` | [`Stars.lean`](Papers/arxiv_2206_03898/Stars.lean) |
| Theorem 1.6 (lines 216–222) | `thm_equivalentPairs` | [`WovenCaterpillar.lean`](Papers/arxiv_2206_03898/WovenCaterpillar.lean) |
| Theorem 1.6(a) (line 218) | `thm_starClique` | [`StarClique.lean`](Papers/arxiv_2206_03898/StarClique.lean) |
| Theorem 1.6(b) (lines 219–220) | `thm_starCaterpillar` | [`WovenCaterpillar.lean`](Papers/arxiv_2206_03898/WovenCaterpillar.lean) |
| Proposition 3.1 (lines 525–528) | `prop_woven`, `starGraph_isKWoven` | [`WovenProp.lean`](Papers/arxiv_2206_03898/WovenProp.lean) |
| Claims 3.2 & 3.3 | Proved inside `prop_woven` | [`WovenProp.lean`](Papers/arxiv_2206_03898/WovenProp.lean) |
| `s`-suitable caterpillar wovenness (lines 623–675) | `suitableCaterpillar_isKWoven` | [`WovenCaterpillar.lean`](Papers/arxiv_2206_03898/WovenCaterpillar.lean) |
| Theorem 1.7 (lines 248–257) | `thm_nonEquivalentPairs` | [`NonEquivalentPairs.lean`](Papers/arxiv_2206_03898/NonEquivalentPairs.lean) |
| Theorem 1.7(a) (line 251) | `thm_diameterTrees` | [`DiameterTreesEven.lean`](Papers/arxiv_2206_03898/DiameterTreesEven.lean) |
| Theorem 1.7(b) (line 253) | `thm_noExternalCycle` (repaired; see [Formalization Notes](#formalization-notes)) | [`NoExternalCycle.lean`](Papers/arxiv_2206_03898/NoExternalCycle.lean) |
| Theorem 1.7(c) (line 255) | `thm_connectedG` | [`ConnectedPartner.lean`](Papers/arxiv_2206_03898/ConnectedPartner.lean) |
| Path dichotomy (line 260) | `path_ramseyEquiv_iff` | [`NonEquivalentPairs.lean`](Papers/arxiv_2206_03898/NonEquivalentPairs.lean) |
| Theorem 4.1 (lines 696–699) | `thm_nonEquivalentTrees` (repaired; see [Formalization Notes](#formalization-notes)) | [`DiameterTreesEven.lean`](Papers/arxiv_2206_03898/DiameterTreesEven.lean) |
| Claim 4.2 (lines 720–723) | `obs_lambdaRamsey` | [`TreeGadgets.lean`](Papers/arxiv_2206_03898/TreeGadgets.lean) |
| Claim 4.3 (lines 768–770) | `obs_cRamsey` | [`TreeGadgets.lean`](Papers/arxiv_2206_03898/TreeGadgets.lean) |
| Erdős–Hajnal (line 814) | `erdos_hajnal_high_girth_minDegree` | [`TreeGadgets.lean`](Papers/arxiv_2206_03898/TreeGadgets.lean) |
| Folkman (lines 761–762) | `folkman_vertex_ramsey_cliqueFree` | [`TreeGadgets.lean`](Papers/arxiv_2206_03898/TreeGadgets.lean) |
| Proposition 4.4 (lines 829–832) | `exists_wellBehaved_tree_determiner` | [`TreeDeterminers.lean`](Papers/arxiv_2206_03898/TreeDeterminers.lean) |
| Question 5.1 (lines 869–871) | `QuestClique` | [`Defs.lean`](Papers/arxiv_2206_03898/Defs.lean) |

## Proof Adaptation Notes

1. **Literal statement discrepancies ([Formalization Notes](#formalization-notes))**:
   - In Theorem 4.1 (`paper.tex:687-699`), the literal definition of `𝒯'` and statement omit `3 ≤ T.diam` and `H ≄g K_t` (`T = K_{1, 2}`, `t = 3`, `H = K_3 · K_2` gives a counterexample).
   - In Theorem 1.7(b) (`paper.tex:253`), the literal statement asks only for a cycle meeting both `V(K)` and `V(H) \ V(K)`, admitting single-vertex intersections such as `T = G = K_{1, 2}`, `t = 10`, `H = K_{10} · 1 K_3`. Both theorems are proved under their sharp amended hypotheses and accompanied by compiling counterexamples, literal disproofs, and non-vacuity witnesses in [Formalization Notes](#formalization-notes).
2. **Proof-level boundary adaptations (statements unaffected)**:
   - **Lemma 2.1 (`paper.tex:396-410`, [`Stars.lean`](Papers/arxiv_2206_03898/Stars.lean))**: When `r` is even and `r = 2q` (`t = 1`), identifying `U_{t+1} := U_1` in the paper's construction gives `U₁ ∪ U₂ = U₁`, leaving `d₁` and each `u^i` at degree `r - 1`. Taking an edgeless cutset `D` of size `2` joined completely to `2q` copies of `H` gives an exact `r`-regular graph with a `q`-factor and `q_F(D) ≥ 2q > 2p = p|D|`.
   - **Theorem 1.6(a) (`paper.tex:462-510`, [`StarClique.lean`](Papers/arxiv_2206_03898/StarClique.lean))**: The paper's greedy alternating-walk extension can terminate at a vertex of a previously visited blue `K_t` other than its existing walk vertex; instead, choosing a maximum-length alternating chain of disjoint blue `K_t`s handles a red edge back to a non-tip vertex by extracting an even alternating cycle directly and switching along the cycle.
   - **Even-diameter `r = 2` case (`paper.tex:798-800`, [`DiameterTreesEven.lean`](Papers/arxiv_2206_03898/DiameterTreesEven.lean))**: When `r = 2`, a red `4`-path in the distinguishing graph can either pass through two branches at a root `u` in `K'`, stay inside a `Λ_{r-1}` or `C` branch (blocked by degree `< 3` on every vertex), or pass through a secondary root `r'_{u, j}` (where all length-2 paths starting at `r'_{u, j}` terminate at `u`). Both cases are ruled out explicitly in `evenPhi_red_free`.
