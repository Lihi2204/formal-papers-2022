# On Algorithms Based on Finitely Many Homomorphism Counts

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2022.32`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *On Algorithms Based on Finitely Many Homomorphism Counts* by Yijia Chen, Jörg Flum, Mingjun Liu, and Zhiyang Xun (MFCS 2022). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no `admit`, and no megatheorem axioms.

## Source & Attribution

- **Title**: *On Algorithms Based on Finitely Many Homomorphism Counts*
- **Author(s)**: Yijia Chen, Jörg Flum, Mingjun Liu, Zhiyang Xun
- **Copyright**: Copyright © Yijia Chen, Jörg Flum, Mingjun Liu, Zhiyang Xun (retained under CC BY 4.0).
- **Source**: `lipics-mfcs-2022-32`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.32; LIPIcs MFCS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All declarations live in `namespace Papers.lipics_mfcs_2022_32` and are exported through the root module [`Papers/lipics_mfcs_2022_32.lean`](Papers/lipics_mfcs_2022_32/). Following Section 2 of the paper, graphs are finite, simple, undirected graphs with nonempty vertex sets (`FinGraph`), and graph classes are isomorphism-closed predicates (`IsIsoClosed`).

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/lipics_mfcs_2022_32/Defs.lean) | Graph constructions (`disjointCopy`, `tensorProd`, `starGraph`), morphism classes (`StrongHom`, `Epi`, `StrongEpi`), morphism counts (`homCount`, `embCount`, `epiCount`, `sHomCount`, `sEmbCount`, `sEpiCount`, `autCount`), Equations (1), (2), and (6), `FinGraph`, `GraphEnumeration`, query algorithm predicates (`HasHomAlgorithm`, `HasEmbAlgorithm`, `HasSHomAlgorithm`, `HasSEmbAlgorithm`, `HasAdaptiveHomAlgorithm`, `HasRightHomAlgorithm`, `HasAdaptiveRightHomAlgorithm`), and named graph classes. |
| [`MorphismEquiv.lean`](Papers/lipics_mfcs_2022_32/MorphismEquiv.lean) | Independent-partition and twin-partition quotient decompositions, Equation (4), Lovász Isomorphism Theorem (Theorem 2.2), Chaudhuri–Vardi right isomorphism theorem, Proposition 3.4 and Remark 3.5 (equivalence of `hom`, `emb`, `s-hom`, `s-emb`, and complement `hom` algorithms preserving maximum query order), Remark 3.2, and Examples 3.3 (a)–(c). |
| [`FirstOrder.lean`](Papers/lipics_mfcs_2022_32/FirstOrder.lean) | Section 4: Lemma 4.1 (`Forb(F)` has an `s-emb` and `hom` algorithm), Lemma 4.2 (Boolean closure), Lemma 4.3 (universal FO sentences vs. forbidden induced subgraphs, for both the paper's `∧`/`∨`/`∀` fragment `IsUniversalFO` and Mathlib's prenex `BoundedFormula.IsUniversal`), Theorem 4.4, and Remark 4.5 (3-regular graphs `C(3)`). |
| [`PlanarHelpers.lean`](Papers/lipics_mfcs_2022_32/PlanarHelpers.lean) | Disjoint-union closure of topological planarity (`isTopologicallyPlanar_sum`), straight-line planar drawings of finite acyclic graphs (`isTopologicallyPlanar_of_isAcyclic`), and `(m + 1)`-subdivisions of `K₅` (non-planar via topological minor permanence, yet every `≤ m`-vertex subgraph is acyclic). |
| [`HighGirth.lean`](Papers/lipics_mfcs_2022_32/HighGirth.lean) | Self-contained finite probabilistic-alteration proof of Erdős's high-girth non-3-colorable graph theorem (`exists_highGirth_not_threeColorable`). |
| [`NegativeLeft.lean`](Papers/lipics_mfcs_2022_32/NegativeLeft.lean) | Sections 5–6: Lemma 5.1 (reduction to connected `emb` queries), abstract inductive non-decidability criterion, Theorem 5.2 (no query algorithm for `planarClass` or `threeColorableClass`, using `PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski` via `PlanarHelpers.lean` and `HighGirth.lean`), and Theorem 6.1 (no query algorithm for `C(∀ x ∃ y E x y)` via an explicit binomial clique construction). |
| [`LovaszCancellation.lean`](Papers/lipics_mfcs_2022_32/LovaszCancellation.lean) | Section 7 foundations: Lemma 7.8 (a)–(f) (with counterexample witnesses for the literal phrasing of part (f)), and an unconditional proof of Theorem 7.9 (Lovász Cancellation Law) via `C₆ × H ≅ (2 K₃) × H`, odd-cycle subdivided multigraphs, weighted Lovász isomorphism, and real-symmetric spectral odd-root uniqueness. |
| [`Adaptive.lean`](Papers/lipics_mfcs_2022_32/Adaptive.lean) | Section 7 upper bounds: star homomorphism formula, Proposition 7.1 (degree sequence determination via `hom(Sᵣ, G)`), 2-adaptive algorithm for `noIsolatedClass`, Lemma 7.7 (Equation (5) prime-factorization combination), Lemma 7.10, Theorem 7.4, Theorem 7.3 (every isomorphism-closed class has a 3-adaptive `hom` algorithm), and Corollary 7.5. |
| [`AdaptiveLowerBound.lean`](Papers/lipics_mfcs_2022_32/AdaptiveLowerBound.lean) | Section 7 lower bound: Theorem 7.6 (2 adaptive `hom` queries cannot determine isomorphism). |
| [`RightHom.lean`](Papers/lipics_mfcs_2022_32/RightHom.lean) | Section 8: 3-colorability 1-query right `hom` algorithm, Definition 8.1 pairwise characterization, Equation (10), Proposition 8.2 (`K(3)` has no `k`-adaptive right `hom` algorithm, using `PaperLib.Combinatorics.SimpleGraph.Mycielskian`), FO vertex-count remark, Theorem 8.3 (every bounded-edge isomorphism-closed class has a right `hom` algorithm), isolated-vertex no-right-hom remark, and joint non-vacuity witnesses. |

## Main Results

- **Theorem 2.2 (Lovász Isomorphism Theorem)**: `lovasz_isomorphism_theorem`
- **Chaudhuri–Vardi Isomorphism Theorem**: `chaudhuri_vardi_isomorphism_theorem`
- **Remark 3.2 & Examples 3.3 (a)–(c)**: `exists_small_graph_same_homCount`, `remark_3_2_canonical_accepting_set`, `example_3_3_a`, `example_3_3_b`, `example_3_3_c`
- **Proposition 3.4 & Remark 3.5**: `proposition_3_4_bounded`, `proposition_3_4`
- **Lemmas 4.1–4.3, Theorem 4.4 & Remark 4.5**: `lemma_4_1_sEmb`, `lemma_4_1`, `lemma_4_2_neg`, `lemma_4_2_inter`, `lemma_4_2_union`, `lemma_4_3`, `lemma_4_3_prenex`, `theorem_4_4`, `remark_4_5_hasHomAlgorithm`, `remark_4_5_fo_definable`, `remark_4_5_not_existsForall`, `remark_4_5_not_boolCombOfUniversal`
- **Lemma 5.1 & Theorem 5.2**: `lemma_5_1`, `theorem_5_2_planar`, `theorem_5_2_threeColorable`, `theorem_5_2`
- **Theorem 6.1**: `foClass_noIsolatedSentence`, `theorem_6_1`, `theorem_6_1_fo`
- **Proposition 7.1**: `homCount_starGraph`, `proposition_7_1_sharp`, `proposition_7_1`, `proposition_7_1_ceil`, `noIsolatedClass_hasTwoAdaptiveHomAlgorithm`
- **Lemma 7.7, Lemma 7.8, Theorem 7.9 & Lemma 7.10**: `lemma_7_7`, `lemma_7_8_a`–`lemma_7_8_f`, `lovasz_cancellation_right`, `lovasz_cancellation_law`, `lemma_7_10`
- **Theorems 7.3, 7.4, Corollary 7.5 & Theorem 7.6**: `theorem_7_4`, `corollary_7_5`, `theorem_7_3`, `theorem_7_6`
- **Section 8 (Definition 8.1, Eq. (10), Proposition 8.2, Theorem 8.3 & Remarks)**: `threeColorableClass_hasRightHomAlgorithm`, `hasRightHomAlgorithm_iff_pairwise`, `homCount_eq_zero_of_card_lt_chromaticNumber`, `foClass_hasTriangleSentence`, `proposition_8_2`, `not_hasRightHomAlgorithm_hasTriangleClass`, `not_exists_foSentence_forces_card_eq`, `theorem_8_3`, `noIsolatedClass_not_hasRightHomAlgorithm`

## Conventions

- **Nonempty graphs & isomorphism closure**: Following Section 2, graphs are finite, simple, undirected graphs with nonempty vertex sets (`FinGraph`), and graph classes are isomorphism-closed predicates (`IsIsoClosed`). Accordingly, Theorems 7.3 and 8.3 carry `(hC : IsIsoClosed C)` explicitly.
- **Star-order logarithm base in Proposition 7.1**: The paper writes $S_{n \cdot \log n}$ without fixing rounding or logarithm base. Under base-2 logarithm ($\log_2$), both $r = \lfloor n \log_2 n \rfloor$ (`proposition_7_1`) and $r = \lceil n \log_2 n \rceil$ (`proposition_7_1_ceil`) satisfy the sharp separation criterion $n (n - 2)^{r - 1} < (n - 1)^{r - 1}$ for all $n \ge 2$ (`floor_mul_logb_two_satisfies_criterion`, `proposition_7_1_sharp`).

## Formalization Notes

1. **Lemma 7.8 (f) (Section 7, `paper.md:339`, DOI `10.4230/LIPIcs.MFCS.2022.32`)**: The paper states that if $G$ is bipartite, then $G$ is determined up to isomorphism by the values $\mathrm{hom}(F, G)$ for bipartite $F \le G$ (citing Theorem 2.2 and Lemma 7.8 (e)). Two additional conditions are required for this determination statement to hold, as witnessed by compiling standard-Lean-axiom counterexamples:
   - *Comparison graph must also be bipartite*: `Papers.lipics_mfcs_2022_32.lemma_7_8_f_counterexample_nonbipartite` proves that $G = C_6$ (bipartite) and $H = 2 K_3$ (non-bipartite) satisfy $\mathrm{hom}(F, C_6) = \mathrm{hom}(F, 2 K_3)$ for **every** bipartite graph $F$ (since $C_6 \times K_2 \cong (2 K_3) \times K_2$), yet $C_6 \not\cong 2 K_3$.
   - *Vertex-count bound rather than the edge-count preorder $F \le G$*: `Papers.lipics_mfcs_2022_32.lemma_7_8_f_counterexample_edgeOrder` proves that even when both $G$ and $H$ are bipartite, $G = E_2$ and $H = K_2$ agree on $\mathrm{hom}(F, \cdot)$ for every bipartite graph $F \le E_2$ (namely $K_1$ and $E_2$), yet $E_2 \not\cong K_2$.
   - *Sharp statement*: `Papers.lipics_mfcs_2022_32.lemma_7_8_f` proves the intended claim directly from Theorem 2.2 and Lemma 7.8 (e): any two bipartite graphs $G$ and $H$ agreeing on $\mathrm{hom}(F, \cdot)$ for all bipartite $F$ with $|V(F)| \le \min(|V(G)|, |V(H)|)$ are isomorphic. No downstream theorem in the paper relies on the literal phrasing of Lemma 7.8 (f).
