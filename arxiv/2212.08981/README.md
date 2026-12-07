# A Layered Architecture for Universal Causality (`arXiv:2212.08981v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, theorems, examples, and
proofs in Sridhar Mahadevan, *A Layered Architecture for Universal Causality* (`arXiv:2212.08981v1`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source of Sridhar
Mahadevan, *A Layered Architecture for Universal Causality* (`arXiv:2212.08981v1`,
`uci.tex`), together with the compiling Lean 4 counterexamples and
amended formulations proved in `namespace Papers.arxiv_2212_08981` under standard Lean axioms.

### 1. Quantifier Domain in the Definition of Category of Fractions (`uci.tex`, lines 347–353)

- **Source location**: Section 2, Subsection *The Category of Fractions*, Definition 6
  (`uci.tex`, lines 347–353, `arXiv:2212.08981v1`), citing Gabriel &
  Zisman (1967) and Borceux (1994).
- **Note**: Given a category $\mathcal{C}$ and a class $\Sigma$ of morphisms of
  $\mathcal{C}$, condition (1) writes "$\forall f,\; \phi(f)$ is an isomorphism" without restricting
  $f$ to $\Sigma$, whereas condition (2) quantifies over morphisms $f \in \Sigma$. If condition (1)
  is read literally over all morphisms $f$ of $\mathcal{C}$ (`IsLiteralAllIsoFractions` in
  `Defs.lean`), applying the universal property (2) to the identity functor
  $\mathrm{Id}_{\mathcal{C}}$ with $\Sigma = \emptyset$ forces every morphism of $\mathcal{C}$ to
  already be an isomorphism (`isIso_of_isLiteralAllIsoFractions_bot` in `UniversalLifting.lean`).
- **Counterexample**: `not_exists_isLiteralAllIsoFractions_fin2_bot` in
  `Papers/arxiv_2212_08981/UniversalLifting.lean` proves that on the two-object poset category
  `Fin 2` ($0 \to 1$) with $\Sigma = \bot$, no category $\mathcal{L}$ and functor
  $\phi : \mathrm{Fin}\,2 \to \mathcal{L}$ satisfy `IsLiteralAllIsoFractions ⊥ φ`.
- **Formalized statement**: `IsCategoryOfFractions` in `Papers/arxiv_2212_08981/Defs.lean` restricts
  condition (1) to morphisms in $\Sigma$ (`Sigma.IsInvertedBy φ`), matching Gabriel–Zisman and
  Borceux; `isCategoryOfFractions_localization` (and `isCategoryOfFractions_fin2_bot`) in
  `Papers/arxiv_2212_08981/UniversalLifting.lean` proves unconditional existence via
  `CategoryTheory.Localization` (`Sigma.Q : C ⥤ Sigma.Localization`).

### 2. Codegeneracy Piecewise Formula in the Simplex Category (`uci.tex`, lines 510–534)

- **Source location**: Section 3 (*Layers 1 and 2: Simplicial Objects and Causal Interventions*),
  displayed definition of $\sigma_j : [n+1] \to [n]$ and cosimplicial identities (`uci.tex`,
  lines 510–534, `arXiv:2212.08981v1`), citing May (1992) and Richter (2020).
- **Note**: In lines 510–517, the first branch of the codegeneracy map
  $\sigma_j : [n+1] \to [n]$ is printed as the constant $\sigma_j(k) = j$ for $0 \le k \le j$
  instead of $\sigma_j(k) = k$ (whereas line 439 describes $\sigma_i$ as repeating $i$ twice in the
  codomain). Under the constant first branch, $\sigma_j$ collapses $\{0, \dots, j\}$ to $j$ and
  fails the diagonal cosimplicial identity $\sigma_j \circ \delta_j = \mathrm{id}_{[n]}$ printed on
  line 530 whenever $j \ge 1$. (In addition, lines 529 and 531 typeset $\sigma \circ \sigma$ in
  place of $\delta \circ \sigma$ on the off-diagonal branches of $\sigma_j \circ \delta_i$, which
  would map into $[n-1]$ rather than $[n]$.)
- **Counterexample**: `literalPrintedCodegeneracy_comp_coface_ne_id` in
  `Papers/arxiv_2212_08981/SimplicialSurgery.lean` defines `literalPrintedCodegeneracy` directly
  from the displayed formula and proves that for $n = 1, j = 1$,
  $\sigma_1(\delta_1(0)) = 1 \ne 0$, so $\sigma_1 \circ \delta_1 \ne \mathrm{id}_{[1]}$.
- **Formalized statement**: `codegeneracy_toOrderHom_val` in
  `Papers/arxiv_2212_08981/SimplicialSurgery.lean` proves the standard piecewise formula
  $\sigma_j(k) = k$ for $k \le j$ and $\sigma_j(k) = k - 1$ for $k > j$ on `SimplexCategory.σ`, and
  `cosimplicial_δ_comp_δ`, `cosimplicial_σ_comp_σ`, `cosimplicial_σ_comp_δ_lt`,
  `cosimplicial_σ_comp_δ_eq`, `cosimplicial_σ_comp_δ_gt`, and
  `simplicialObject_face_degeneracy_identities` establish the full cosimplicial and contravariant
  simplicial identities.

### 3. Pullback of Categories of Elements Along a Schema Functor (`uci.tex`, lines 1028–1042)

- **Source location**: Section 4, Subsection *Modeling Causal Interventions as Kan Extension*,
  Theorem 4 and its proof (`uci.tex`, lines 1028–1042, `arXiv:2212.08981v1`), restating a
  proposition of Spivak (2013).
- **Note**: Given a functor $F : S \to T$, the theorem introduces two arbitrary
  set-valued functors $\delta : S \to \mathbf{Set}$ and $\varepsilon : T \to \mathbf{Set}$ without
  requiring $\delta = \Delta_F(\varepsilon) = \varepsilon \circ F$ (or a natural transformation
  $\delta \Longrightarrow \varepsilon \circ F$), and asserts a commutative pullback diagram
  exhibiting $\int \delta$ as the fiber product $S \times_T \int \varepsilon$ (printed with a
  typographical repetition as $S \times_T \int \delta$ on line 1041). For unrelated instances
  $\delta$ and $\varepsilon$, neither a commuting functor $\int \delta \to \int \varepsilon$ over
  $F$ nor an equivalence $\int \delta \simeq \int (\varepsilon \circ F)$ exists in general.
- **Counterexamples**: In `Papers/arxiv_2212_08981/ElementsKanMigration.lean`,
  `isEmpty_functor_elements_const_unit_to_empty` proves that for $\delta = \mathrm{const}(\{\bullet\})$
  and $\varepsilon = \mathrm{const}(\emptyset)$ on `Discrete PUnit`, no functor
  $\int \delta \to \int \varepsilon$ exists. Moreover, on nonempty finite relational instances along
  the edge-deletion intervention `edgeDeletionFunctor : Discrete Bool ⥤ Fin 2`,
  `isEmpty_equiv_elements_edgeDeletion_const_bool_unit` proves that for
  $\delta = \mathrm{const}(\mathrm{Bool})$ and $\varepsilon = \mathrm{const}(\{\bullet\})$, no
  equivalence $\int \delta \simeq \int (\varepsilon \circ F)$ exists.
- **Formalized statement**: In `Papers/arxiv_2212_08981/ElementsKanMigration.lean`,
  `migrationNatTransEquivElementsSquare` proves that functors $G : \int \delta \to \int \varepsilon$
  satisfying $\pi_\varepsilon \circ G = F \circ \pi_\delta$ correspond bijectively to natural
  transformations $\delta \Longrightarrow \Delta_F(\varepsilon)$; when
  $\delta = \Delta_F(\varepsilon)$ (`causalPullback F`), `pullbackElementsIsoStrictPullback` and
  `isPullback_causalPullback_elements_in_cat` prove both the strict isomorphism
  $\int \Delta_F(\varepsilon) \cong S \times_T \int \varepsilon$ and the strict pullback square
  (`CategoryTheory.IsPullback`) in `Cat`.

### 4. Coordinate Nonnegativity and Boundary Summation Range in Singular Homology (`uci.tex`, lines 1185–1220)

- **Source location**: Section 5, Subsection *Singular Homology* (`uci.tex`,
  lines 1185–1220, `arXiv:2212.08981v1`), displayed definition of $|\Delta_n|$ (line 1187) and
  Example 16 (lines 1210–1220).
- **Note**: Line 1187 defines the topological $n$-simplex as
  $|\Delta_n| = \{t_0, t_1, \dots, t_n \in \mathbb{R}^{n+1} : t_0 + t_1 + \dots + t_n = 1\}$ without
  imposing the nonnegativity condition $0 \le t_i$ (which appears via $t_i \in [0, 1]$ only later in
  Example 16, line 1218). In addition, Example 16 repeats $\mathbf{Z}(\mathrm{Sing}_2(X))$ in line
  1210, writes $\sum_{i=0}^4$ on line 1214, and writes $\sigma : |\Delta^4| \to X$ on line 1218
  for a general $n$-simplex with four vertices $t_0, t_1, t_2, t_3$ and faces $d_0, d_1, d_2, d_3$.
- **Counterexample**: `stdSimplex_nonneg_coords_errata_witness` in
  `Papers/arxiv_2212_08981/ClassifyingCausalEffect.lean` shows that $(-1, 2) \in \mathbb{R}^2$
  satisfies $(-1) + 2 = 1$ yet does not lie in `Convexity.StdSimplex ℝ (Fin 2)`.
- **Formalized statement**: `stdSimplex_range_weights` and `causalSingularChainComplex_d_on_generator`
  in `Papers/arxiv_2212_08981/ClassifyingCausalEffect.lean` use `Convexity.StdSimplex ℝ (Fin (n + 1))`
  (requiring both $0 \le t_i$ and $\sum_{i=0}^n t_i = 1$) and prove the general boundary sum
  $\partial(\sigma) = \sum_{i=0}^{n+1} (-1)^i d_i \sigma$ on singular $(n + 1)$-simplices.

### 5. Categorical Non-Isomorphism vs. Topological Causal Effect Biconditionals (`uci.tex`, lines 1264–1273)

- **Source location**: Section 5, Subsection *Defining Causal Effect*, Definitions 32 and 33
  (`uci.tex`, lines 1264–1273, `arXiv:2212.08981v1`).
- **Note**: Definition 32 (`uci.tex:1265`) asserts *"A causally non-isomorphic
  effect exists between categories $\mathcal{C}_1$ and $\mathcal{C}_0$, or $\mathcal{C}_1 \not\cong
  \mathcal{C}_0$ if and only if there is no invertible morphism $f: |N_\bullet \mathcal{C}_1| \to
  |N_\bullet \mathcal{C}_0|$"*, and Definition 33 (`uci.tex:1271`) makes the analogous
  $\mathcal{C}_1 \not\cong \mathcal{C}_0 \iff$ non-invertibility assertion for homotopy colimits
  $|N_\bullet(\int \delta_1)| \to |N_\bullet(\int \delta_0)|$ (also printing $N_\bullet(\mathcal{C}_0|$
  on line 1265 and $|N_\bullet(\delta_0)|$ on line 1271). Both biconditionals fail:
  1. For Definition 32, non-equivalent (hence non-isomorphic) categories can have homeomorphic
     classifying spaces. For any category $\mathcal{C}$, `classifyingSpaceOpIso` proves
     $|N_\bullet \mathcal{C}^{\mathrm{op}}| \cong |N_\bullet \mathcal{C}|$, so taking a category not
     equivalent to its opposite yields $\mathcal{C}_1 \not\simeq \mathcal{C}_0$ with
     $|N_\bullet \mathcal{C}_1| \cong |N_\bullet \mathcal{C}_0|$.
  2. For Definition 33, distinct dataset functors $\delta_1, \delta_0$ over the **same** category
     $\mathcal{C}_1 = \mathcal{C}_0$ can have non-homeomorphic homotopy colimits
     $|N_\bullet(\int \delta_1)| \not\cong |N_\bullet(\int \delta_0)|$.
- **Counterexamples**: In `Papers/arxiv_2212_08981/ClassifyingCausalEffect.lean`:
  - `isEmpty_equiv_intervenedCollider_causalFork` and
    `classifyingSpace_intervenedCollider_iso_causalFork` prove that the intervened collider
    $B \to C \leftarrow A$ (`IntervenedColliderPoset`) and causal fork $A \leftarrow B \to C$
    (`CausalForkPoset`) are non-equivalent categories (`nodeC` is terminal in the collider while the
    fork has no terminal object), yet their classifying spaces are strictly isomorphic in `TopCat`,
    yielding `not_forall_catNonEquiv_iff_hasClassifyingCausalEffect`.
  - `hasHocolimCausalEffect_sameCategory_datasets` and
    `not_forall_catNonEquiv_iff_hasHocolimCausalEffect` prove that on the fixed category
    $\mathcal{C}_1 = \mathcal{C}_0 = \mathrm{Fin}\,2$, the constant `Unit` and `Bool` dataset
    functors have non-isomorphic homotopy colimits while $\mathcal{C}_1 \simeq \mathcal{C}_0$.
- **Formalized statement**: `HasClassifyingCausalEffect C₁ C₀` and `HasHocolimCausalEffect δ₁ δ₀` in
  `Papers/arxiv_2212_08981/ClassifyingCausalEffect.lean` formalize the topological causal-effect
  definitions cleanly via `IsEmpty (classifyingSpace C₁ ≅ classifyingSpace C₀)` and
  `IsEmpty (causalHocolim δ₁ ≅ causalHocolim δ₀)` (and equivalently non-existence of a both-sided
  invertible continuous map), without equating them to categorical non-isomorphism
  $\mathcal{C}_1 \not\cong \mathcal{C}_0$.

## Source & Attribution

- **Title**: *A Layered Architecture for Universal Causality*
- **Author(s)**: Sridhar Mahadevan
- **Copyright**: Copyright © 2022 Sridhar Mahadevan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.08981 (`arXiv:2212.08981v1`); arXiv cs.AI (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version**: `arXiv:2212.08981v1` (`uci.tex`).
- **Mathematical scope**: Covers the categorical, simplicial, string-diagrammatic / Bayesian-network,
  Grothendieck category-of-elements / Kan-migration, Yoneda / presheaf-density / Causal Reproducing
  Property, and classifying-space / singular-homology / homotopy-colimit architecture of the source
  preprint. Purely narrative prose comparisons in Section 6 (comparing the categorical framework at a
  high level to Pearl's do-calculus, potential outcomes, algorithmic information causality, and causal
  discovery surveys without stating new mathematical propositions) are expository context rather than
  formalized theorems; five statement discrepancies in compiled definitions/theorems are documented
  with compiling counterexamples and amended forms in `## Formalization Notes`.

## Module Map

All Lean declarations reside inside `namespace Papers.arxiv_2212_08981` and are re-exported by
`Papers/arxiv_2212_08981.lean`:

| Module | Contents & Key Results |
|:--- |:--- |
| `Papers/arxiv_2212_08981/Defs.lean` | Quiver composable pairs (`QuiverEdge`, `ComposableQuiverPairs`), $(\mathbb{Z}, +)$ single-object groupoid (`IntSingleObj`), left-and-right invertibility and causal isomorphism / non-isomorphic effect predicates (`IsBothInvertible`, `IsCausallyIsomorphicChange`, `IsCausalNonIsomorphicEffect`), universal arrows (`IsUniversalArrow`), category of fractions (`IsCategoryOfFractions`, `IsLiteralAllIsoFractions`), lifting problems and LLP/RLP (`IsLiftingSolution`, `HasLeftLiftingWrtClass`, `HasRightLiftingWrtClass`), and CDU symmetric monoidal categories and functors (`CDUCategory`, `IsCDUFunctor`, `CDUFunctor`). |
| `Papers/arxiv_2212_08981/UniversalLifting.lean` | Universal arrows for adjunction units (`isUniversalArrow_adjunction_unit`), free categories (`isUniversalArrow_freeCategory`), and free modules/vector spaces (`isUniversalArrow_freeModule`, `isUniversalArrow_freeVectorSpace`); hom-functors (`covariantHomFunctor`, `contravariantHomFunctor`); Gabriel–Zisman localization (`isCategoryOfFractions_localization`) and `Fin 2` counterexample to unrestricted arrow inversion (`not_exists_isLiteralAllIsoFractions_fin2_bot`); RLP characterizations of surjectivity and injectivity (`hasLiftingProperty_emptyToUnitMap_iff_surjective`, `hasLiftingProperty_twoToUnitMap_iff_injective`); universal-arrow Hom bijection (`universalArrowHomEquiv`, `isUniversalArrow_iff_exists_coyonedaIso`); covariant and contravariant Yoneda lemmas (`covariantYonedaEquiv`, `contravariantYonedaEquiv`); limit/colimit universal factorizations; density of representables (`presheafIsColimitOfRepresentables`); and the Causal Reproducing Property (`causalReproducingEquiv`). |
| `Papers/arxiv_2212_08981/SimplicialSurgery.lean` | Simplex category coface/codegeneracy piecewise formulas (`coface_toOrderHom_val`, `codegeneracy_toOrderHom_val`), epi-mono factorization (`simplexCategory_epi_mono_factorization`), cosimplicial and simplicial identities (`simplicialObject_face_degeneracy_identities`), full faithfulness of `SimplicialObject.const`, counterexample to the constant codegeneracy branch (`literalPrintedCodegeneracy_comp_coface_ne_id`), nerve face/degeneracy surgery formulas (`nerve_δ_zero_eq_δ₀`, `nerve_δ_last_eq_δlast`, `nerve_δ_interior_map_comp`, `nerve_σ_map_self`), degenerate nerve simplex characterization (`mem_nerve_degenerate_iff_hasIdentityStep`), simplicial subsets/boundaries/horns, unique inner $2$-horn filling (`nerve_innerHorn2_existsUnique_filler`), and outer $2$-horn intervention criteria (`exists_filler_outerHorn22_iff`, `exists_filler_outerHorn20_iff`, `outerHorn2_solvable_and_unsolvable_examples`). |
| `Papers/arxiv_2212_08981/KanNerveImsets.lean` | Object and morphism retracts (`IsObjectRetract`, `IsMorphismRetract`, `IsClosedUnderRetracts`), cylinder homotopies (`CylinderHomotopy`, `cylinderHomotopyEquivSSetHomotopy`), Kan fibrations and Kan complexes (`IsKanFibration`, `isKanFibration_iff_fibration`, `kanComplex_iff_isKanFibration_toStdSimplexZero`, `isClosedUnderRetracts_kanFibrationProperty`), quasicategories and Properties K/C (`quasicategory_iff_innerHornFilling`, `hasPropertyK_iff_kanComplex`, `hasPropertyC_nerve`), Studený's DAG imsets (`Imset`, `StructuralImset`, `elementaryImset`, `standardImset`) and three-node Markov equivalence (`standardImset_serialDigraph3_eq_reverseSerialDigraph3`, `standardImset_serialDigraph3_eq_divergerDigraph3`, `standardImset_colliderDigraph3_ne_serialDigraph3`), and full faithfulness of the nerve on `Cat` and CDU categories (`nerveHomEquiv`, `nerveFunctorFullyFaithful`, `cduFunctorNerveEmbedding`). |
| `Papers/arxiv_2212_08981/CDUSyntax.lean` | Category `FinStoch` of finite nonempty sets and column-stochastic real matrices with Kronecker product, `SymmetricCategory`, `CopyDiscardCategory`, `MarkovCategory`, and `CDUCategory` instances, topological linear ordering of finite DAGs (`exists_linearOrder_of_isAcyclic`), and the free syntactic CDU category `SynCat D` generated by node mechanisms `mechanismHom D v`. |
| `Papers/arxiv_2212_08981/CDUBayesian.lean` | Universal CDU functor evaluation (`cduFunctorOfMechanisms`), Jacobs–Kissinger–Zanasi equivalence between finite Bayesian networks on `D` and canonical CDU functors `SynCat D → FinStoch` (`bayesianNetworkEquivCDUFunctor`, `cptFamilyEquivAnchoredCDUFunctor`), monoidal coherence for arbitrary CDU functors (`cduFunctorCoherenceIso`), joint distribution factorization (`bayesianJointDist_eq_prod_cduMechanism`), and non-degenerate three-node XOR collider instantiation (`colliderXorBayesianNetwork`, `exists_nontrivial_cduBayesian_collider`). |
| `Papers/arxiv_2212_08981/ElementsKanMigration.lean` | Universal elements and quotient-map universality (`IsUniversalElement`, `isUniversalElement_quotient`), Grothendieck category of elements fiber discreteness and opfibration lifting (`elements_fiber_eq_of_proj_eqToHom`, `isStronglyCocartesian_opcartesianLift`), California climate-change dataset instance (`climateInstance`, `exists_commuting_paths_in_climateElements`), directed-graph lifting queries (`forall_srcEdge_lift_iff_surjective`, `colliderLiftEquiv`), left/right Kan extensions and Spivak's causal migration adjunctions (`causalPullback`, `causalSigmaAdjunction`, `causalPiAdjunction`), pullback square of migrated categories of elements (`pullbackElementsIsoStrictPullback`, `isPullback_causalPullback_elements_in_cat`, `migrationNatTransEquivElementsSquare`) with counterexamples for unmigrated instances, and pointed-set pullback presentation (`existsUnique_elements_lift_over_pointed`). |
| `Papers/arxiv_2212_08981/ClassifyingCausalEffect.lean` | Classifying spaces (`classifyingSpace`, `classifyingSpaceMap`) and homotopy colimits (`causalHocolim`, `causalHocolimMap`), singular simplices and singular chain/homology functors (`causalSingularSimplexEquiv`, `causalSingularChainComplex`, `causalSingularHomology`) with nonnegativity witness (`stdSimplex_nonneg_coords_errata_witness`), three-variable discrete imset space homology over $\mathbb{Z}$ and $\mathbb{R}$ (`imsetThreeSingularHomologyZeroIntIso`, `imsetThreeSingularHomologyZeroRealIso`), discrete category and ordinal poset classifying space homeomorphisms (`classifyingSpaceDiscreteIso`, `classifyingSpaceOrdinalIsoTopSimplex`), opposite-category classifying space isomorphism (`sSetToTopOpIso`, `classifyingSpaceOpIso`), CDU classifying spaces (`dagCDUClassifyingSpace`, `cduClassifyingSpaceMap`, `composedHocolim`), and topological causal effects (`HasClassifyingCausalEffect`, `HasHocolimCausalEffect`, `hasClassifyingCausalEffect_edgeDeletion`, `hasHocolimCausalEffect_edgeDeletion`, `not_hasClassifyingCausalEffect_arrowReversal`, plus refutations `not_forall_catNonEquiv_iff_hasClassifyingCausalEffect` and `not_forall_catNonEquiv_iff_hasHocolimCausalEffect`). |
