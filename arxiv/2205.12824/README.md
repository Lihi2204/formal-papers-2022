# Formalization of arXiv:2205.12824 — *A note on classes of subgraphs of locally finite graphs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Florian Lehner, *A note on classes of subgraphs of locally finite graphs* ([arXiv:2205.12824v1](https://arxiv.org/abs/2205.12824))
- **Umbrella module**: `Papers/arxiv-2205.12824.lean` (`Papers.arxiv_2205_12824`)
- **Supporting library**: `PaperLib.Combinatorics.LocalGraphTopology` (`RootedBall.lean`, `PlanarTree.lean`, `LocalMetric.lean`, `Completeness.lean`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); `sorry`-free.

## Formalization Notes

One statement discrepancy in Florian Lehner, *A note on classes of subgraphs of locally finite
graphs* ([arXiv:2205.12824v1](https://arxiv.org/abs/2205.12824)), was noted during formalization,
together with Lean counterexamples and corrected theorems.

---

### Note 1 — Omitted Local Finiteness (or Choice of Gluing Maps) in Lemma 2.1

1. **Source location**: `arXiv:2205.12824v1`, Section 2, lines 150–160
   (Lemma 2.1):
   > *"Note that from an infinite path $p = (B_0, B_1, B_2, B_3, \dots)$ starting at the root of
   > $T(\mathcal{G})$ we can construct a rooted graph $(G_p, v_p)$ as follows: Find
   > $(G_i, v_i) \in \mathcal{G}$ with $B_i = B_{G_i}(v_i, i)$, take a disjoint union of all
   > $B_{G_i}(v_i, i)$ and identify $B_{G_{i-1}}(v_{i-1}, i-1)$ and $B_{G_i}(v_i, i-1)$ via an
   > automorphism...*
   > ***Lemma 2.1:*** *Let $\mathcal{G}$ be a class of countable rooted
   > graphs. A rooted graph $(G, v)$ is in the closure $\overline{\mathcal{G}}$ of $\mathcal{G}$
   > if and only if it is of the form $(G_p, v_p)$ for some infinite path $p$ in $T(\mathcal{G})$
   > as above."*

2. **Statement discrepancy and counterexample**:
   - First (terminological note on line 150): $B_{G_{i-1}}(v_{i-1}, i-1)$ and $B_{G_i}(v_i, i-1)$
     live in potentially distinct graphs $G_{i-1}$ and $G_i$, so they are identified via a pointed
     *isomorphism* rather than an automorphism.
   - Second (omitted local-finiteness hypothesis): Unlike Lemma 2.2 (line 166),
     which explicitly restricts to $\mathcal{G} \subseteq \mathcal{G}_\infty^\bullet$, Lemma 2.1 is
     stated for an arbitrary class $\mathcal{G}$ of countable rooted graphs, and its proof on line
     159 concludes $(G, v) \cong (G_p, v_p)$ solely from $B_G(v, i) \cong B_{G_i}(v_i, i)$ for all
     $i$. Without local finiteness, the Benjamini–Schramm distance $d$ on isomorphism classes of
     countable connected rooted graphs is only a **pseudometric**, not a metric:
     - Let $T_1$ (`bouquetGraph`) be the countable tree obtained by attaching to a root $o$ one
       finite path of length $k + 1$ for every $k \in \mathbb{N}_0$.
     - Let $T_2$ (`bouquetRayGraph`) be obtained from $T_1$ by attaching one additional infinite
       ray at $o$.
     For every radius $r \in \mathbb{N}_0$, both $B_{T_1}(o, r)$ and $B_{T_2}(o, r)$ consist of one
     path of each length $1, \dots, r - 1$ together with countably infinitely many paths of length
     $r$ attached to $o$, so $B_{T_1}(o, r) \cong B_{T_2}(o, r)$ for all $r$ and
     $d([(T_1, o)], [(T_2, o)]) = 0$. Yet $(T_1, o) \not\cong (T_2, o)$, since $T_2$ contains an
     infinite ray starting at $o$ whereas $T_1$ does not.
     Taking $\mathcal{G} = \{[(T_1, o)]\}$, the ball tree $T(\mathcal{G})$ has a **unique** vertex
     at each depth $r$ and hence a **unique** infinite rooted ray $p_0$, while
     $\overline{\mathcal{G}}$ contains both distinct classes $[(T_1, o)] \neq [(T_2, o)]$.
     Therefore **no** single-valued construction $p \mapsto (G_p, v_p)$ (including `pathLimit`)
     can parameterize $\overline{\mathcal{G}}$ on arbitrary countable rooted graph classes.

3. **Lean counterexamples** (`Papers/arxiv-2205.12824/Compactness.lean`):
   - `Papers.arxiv_2205_12824.exists_ne_localDist_eq_zero`: proves
     `∃ c₁ c₂ : RootedCountableClass, c₁ ≠ c₂ ∧ localDist c₁ c₂ = 0` via `bouquetGraph` and
     `bouquetRayGraph`.
   - `Papers.arxiv_2205_12824.exists_countable_rooted_class_not_single_ray_closure`: proves there exists a
     class `𝒢 : Set RootedCountableClass` admitting no map
     `L : ∀ (p : ℕ → ballTreeVerts 𝒢), IsBallTreeRay p → RootedCountableClass` such that
     `∀ c, c ∈ closure 𝒢 ↔ ∃ p hp, c = L p hp`.
   - `Papers.arxiv_2205_12824.not_forall_mem_closure_iff_exists_pathLimit`: specifically refutes
     `∀ (𝒢 : Set RootedCountableClass) (c : RootedCountableClass), c ∈ closure 𝒢 ↔ ∃ p hp, c = pathLimit p hp`.

4. **Corrected theorems** (`Papers/arxiv-2205.12824/Compactness.lean`):
   - **General gluing-choice formulation (arbitrary countable rooted graphs)**:
     `Papers.arxiv_2205_12824.mem_closure_iff_exists_gluedRayLimit` proves for **all**
     `𝒢 : Set RootedCountableClass` and `c : RootedCountableClass` that `c ∈ closure 𝒢` holds if
     and only if `c = gluedRayLimit p hp B hB φ` for some ray `p` in `ballTree 𝒢`, ball
     representatives `B`, and step pointed isomorphisms `φ`.
   - **Locally finite single-valued repair (all downstream uses in Lehner's paper)**:
     `Papers.arxiv_2205_12824.mem_closure_locallyFiniteRootedClass_iff_exists_pathLimit` and
     `Papers.arxiv_2205_12824.mem_closure_iff_exists_ballTreeRay` prove that for locally finite rooted classes,
     every ray has a canonical isomorphism-invariant limit `pathLimit p hp` (by König compactness)
     and `c ∈ closure 𝒢 ↔ ∃ p hp, c = pathLimit p hp`.

## Source & Attribution

- **Title**: *A note on classes of subgraphs of locally finite graphs*
- **Author(s)**: Florian Lehner
- **Source**: [https://arxiv.org/abs/2205.12824](https://arxiv.org/abs/2205.12824) (latest arXiv record: [`arXiv:2205.12824v1`](https://arxiv.org/abs/2205.12824v1), 2022-05-25)
- **Copyright**: Copyright © 2022 Florian Lehner (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2205.12824.lean` and `Papers/arxiv-2205.12824/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Module Organization

### Supporting Infrastructure (`PaperLib/Combinatorics/LocalGraphTopology/`)

| Module | Lines | Reusable Theory Formalized |
|:--- | ---: |:--- |
| `RootedBall.lean` | 950 | `SimpleGraph.IsLocallyFinite`, closed-ball induced subgraphs (`closedBallGraph`, `closedBallRoot`), universe-polymorphic pointed morphisms (`PointedCopy`, `PointedEmbedding`, `PointedIso`), König compactness (`exists_pointedEmbedding_of_forall_closedBall`, `exists_pointedIso_of_forall_closedBall_iso`), small `Type 0` carriers (`CountableGraph`, `RootedCountableGraph`, `RootedCountableClass`), finiteness/countability of bounded-order classes |
| `PlanarTree.lean` | 700 | Proof via polar-wedge subdivision and radial shells that every locally finite tree admits a locally finite topological planar drawing in $\mathbb{C}$ (`IsTree.isLocallyFinitePlanar`), hence is topologically planar and Kuratowski-planar, with infinite binary tree example `binaryTreeGraph` |
| `LocalMetric.lean` | 900 | Benjamini–Schramm local ultrametric `localDist`, `PseudoMetricSpace RootedCountableClass` and `MetricSpace LocallyFiniteRootedClass`, clopen radius-`r` cylinder sets, ball tree `ballTree` distinguishing distinct radii, level rays `IsBallTreeRay`, direct-limit graphs `pathLimit`, closure characterizations |
| `Completeness.lean` | 549 | Coherent ball projective limits (`existsUnique_locallyFiniteRootedClass_of_coherent`), `CompleteSpace` and `SeparableSpace` on `LocallyFiniteRootedClass`, ball-tree root distances and bounded-degree planarity (`ballTree_dist_root`, `ballTree_isLocallyFinitePlanar_of_degree_le`), ray-to-closure bijection (`ballTreeRayClosureEquiv`), compactness of uniformly bounded-degree classes (`isCompact_locallyFiniteRootedClass_degree_le`) |

### Paper Modules (`Papers/arxiv-2205.12824/`)

| Module | Lines | Paper Sections & Main Results |
|:--- | ---: |:--- |
| `Defs.lean` | 993 | Sections 1–3 definitions & equivalences: `IsIsoClosed`, `ContainsClass`, `StronglyContainsClass`, `IsUniversalFor`, `IsStronglyUniversalFor`, `toRootedClass`, `IsClosedBallClass` (`IsClosedBallClass.isIsoClosed`, `isClosedBallClass_iff_forall_not_mem`), $T_\infty$ (`infRegTree`, `IsInfRegTree.nonempty_iso_infRegTree`, `HasSubdivInfRegTree`), $\mathcal{G}_\infty$, $\mathcal{G}_d$ & $d$-leaf star exclusion (`starGraph`, `mem_boundedDegreeClass_iff_not_starGraph_isContained`), polynomial growth (`HasPolyGrowth`, $\mathcal{G}(a,b)$ & `Polynomial ℝ` equivalences), locally finite planar class |
| `Compactness.lean` | 1,449 | Section 2: metric vs ball closedness (`isClosedBallClass_iff_isClosedRootedClass`), Lemma 2.1 unconditional gluing-choice theorem (`mem_closure_iff_exists_gluedRayLimit`), locally finite `pathLimit` forms, **Note 1** counterexample (`bouquetGraph`, `bouquetRayGraph`, `exists_ne_localDist_eq_zero`, `exists_countable_rooted_class_not_single_ray_closure`), and Lemma 2.2 compactness & $\sigma$-compactness criteria (`isCompact_iff_isLocallyFinite_ballTree`, `isSigmaCompact_iff_not_hasSubdivInfRegTree`) |
| `Universal.lean` | 992 | Sections 1 & 3: Theorem 3.1 (`exists_locallyFinite_containsClass_tfae`, `exists_countableGraph_locallyFinite_containsClass_tfae`), Corollaries 3.2–3.4 (`exists_locallyFinite_stronglyContains_boundedDegreeClass`, `..._iUnion_boundedDegreeClass`, `..._polyGrowthClass`, `..._of_countable_growth_bound`), Theorem 3.5 & Theorem 1.1 (`exists_locallyFinite_containsClass_of_isClosedBallClass_tfae`, `universal_locallyFinite_closed_tfae`), de Bruijn & planar non-universality corollaries |
| `BoundedDegree.lean` | 667 | Sections 1 & 4: Theorem 1.2 via `Measure.infinitePi` on dyadic block permutations (`unbounded_degree_of_containsClass_boundedDegreeClass_four`, `not_containsClass_boundedDegreeClass_four_of_bdd_degree`, `unbounded_degree_of_contains_maxDegree_lt_four`), plus $d \ge 4$ generalizations (`unbounded_degree_of_containsClass_boundedDegreeClass`, `not_exists_boundedDegreeClass_containsClass_of_four_le`, `not_exists_isUniversalFor_boundedDegreeClass_of_four_le`) |

## Building

```bash
lake build
```
