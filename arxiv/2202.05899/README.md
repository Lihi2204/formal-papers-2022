# Sheaves over Complexes of Groups and Developability (`arXiv:2202.05899v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This note records two closely related quantifier/dimension statement discrepancies in the
compiled LaTeX source of Joshua L. Faber, *Sheaves over complexes of groups and developability*
(`arXiv:2202.05899v1`, dated 2022-02-11).

1. **Lemma 3.7 omitted finite-dimensionality hypothesis (`developability.tex`, lines 414–418, )**:
   - **Compiled claim**: Let $\Lambda$ be a developable complex of groups witnessed by
     $\mathrm{GL}(V)$ via a morphism $\phi : \Lambda \to \Theta(\mathrm{GL}(V))$ that is
     injective on local groups. Then $\widehat{\Psi}_{\mathrm{GL}(V)}^* \mathcal{Z}^V_{\mathrm{taut}}$
     is a sheaf over $C\Lambda$ satisfying the dev-properties (which include constant finite rank
     $\exists n \in \mathbb{N}$ with $\dim \mathcal{F}(\sigma) = n$, Definition 3.2).
   - **Note**: The lemma does not assume that $V$ is finite-dimensional. Every stalk of
     $\widehat{\Psi}_{\mathrm{GL}(V)}^* \mathcal{Z}^V_{\mathrm{taut}}$ equals $V$, so when
     $\dim_{\mathbb{K}} V = \infty$ the pullback sheaf does not have finite rank
     $n \in \mathbb{N}$. Moreover, `Papers.arxiv_2202_05899.counterexample_infinite_dim`
     (`Main.lean`) shows that for $\Lambda = \Theta((\mathbb{Z}/2\mathbb{Z})^{(\oplus\mathbb{N})})$
     and $V = \mathbb{N} \to_0 \mathbb{Q}$, $\mathrm{GL}(V)$ witnesses developability via
     coordinate sign flips while no constant-finite-rank sheaf over $C\Lambda$ satisfies the
     dev-properties.
   - **Adjusted formulations proved (`Papers.arxiv_2202_05899.Sheaves`)**:
     - `onedirection_general`: for an arbitrary (possibly infinite-dimensional) $\mathbb{K}$-vector
       space $V$, $\widehat{\Psi}_{\mathrm{GL}(V)}^* \mathcal{Z}^V_{\mathrm{taut}}$ satisfies
       `SatisfiesDevPropertiesOfSpace` (every stalk is isomorphic to $V$, every morphism is
       invertible, and the sheaf is injective on local groups).
     - `onedirection_withRank`, `onedirection`, and `exists_sheaf_devProperties_of_witnesses`:
       under the explicit hypothesis `[FiniteDimensional K V]`,
       $\widehat{\Psi}_{\mathrm{GL}(V)}^* \mathcal{Z}^V_{\mathrm{taut}}$ satisfies
       `SatisfiesDevPropertiesWithRank` with rank `Module.finrank K V` and hence
       `SatisfiesDevProperties`.

2. **Theorem A fixed-`V` vs. existential constant rank (`developability.tex`, lines 106–108 and 666–670,  and )**:
   - **Compiled claim**: For a complex of groups $\Lambda$, the group $\mathrm{GL}(V)$ is a
     witness to the developability of $\Lambda$ if and only if there exists a sheaf $\mathcal{F}$
     over $C\Lambda$ satisfying the dev-properties (meaning $\mathcal{F}$ has constant finite rank
     $\exists n \in \mathbb{N}$ with $\dim \mathcal{F}(\sigma) = n$, maps every morphism to an
     invertible linear map, and is injective on local groups).
   - **Note**: In the literal statement, the vector space $V$ on the left-hand side is
     unbound to the rank $n$ of $\mathcal{F}$ on the right-hand side and is not restricted to be
     finite-dimensional:
     1. When $V$ is finite-dimensional of dimension too small to admit a faithful representation of
        the local groups, a higher-rank sheaf satisfying the dev-properties can exist even though
        $\mathrm{GL}(V)$ does not witness developability. Formally,
        `Papers.arxiv_2202_05899.counterexample_fixed_small_dim` (`Main.lean`) exhibits
        $\Lambda = \Theta(S_3)$ and $V = \mathbb{Q}$: the 3-dimensional permutation representation
        induces a rank-$3$ sheaf satisfying the dev-properties, while $\mathrm{GL}(\mathbb{Q})$ is
        abelian and cannot receive an injective homomorphism from $S_3$.
     2. When $V$ is infinite-dimensional, $\mathrm{GL}(V)$ can witness developability via an
        infinite-dimensional faithful representation of a group having no faithful
        finite-dimensional representation, so no constant-rank (finite-dimensional) sheaf
        satisfying the dev-properties exists. Formally,
        `Papers.arxiv_2202_05899.counterexample_infinite_dim` (`Main.lean`) exhibits
        $\Lambda = \Theta((\mathbb{Z}/2\mathbb{Z})^{(\oplus\mathbb{N})})$ and
        $V = \mathbb{N} \to_0 \mathbb{Q}$: coordinate sign flips embed
        $(\mathbb{Z}/2\mathbb{Z})^{(\oplus\mathbb{N})} \hookrightarrow \mathrm{GL}(V)$, whereas
        every elementary abelian $2$-group embedding into $\mathrm{GL}(W)$ for finite-dimensional
        $\mathbb{Q}$-vector spaces $W$ is finite.
   - **Adjusted formulations proved (`Papers.arxiv_2202_05899.Main`)**:
     - `main_exists_finiteDim_space`, `main_exists_space`, and `main_connected`: quantifying
       existentially over finite-dimensional $\mathbb{K}$-vector spaces $V$ (or $\mathbb{K}^n$,
       $n \in \mathbb{N}$) makes the equivalence hold unconditionally (and on connected nonempty
       scwols via a maximal tree).
     - `main_fixed_finiteDim`: keeping $V$ fixed with `[FiniteDimensional K V]` and replacing
       existential constant rank by `SatisfiesDevPropertiesWithRank F (Module.finrank K V)`
       yields an exact equivalence.
     - `main_fixed_arbitrary`: keeping an arbitrary (possibly infinite-dimensional) space $V$
       fixed and requiring every stalk to be isomorphic to $V$ (`SatisfiesDevPropertiesOfSpace F V`)
       yields an exact equivalence without finite-dimensionality.
     - Non-vacuity of the amended hypotheses is witnessed by
       `Papers.arxiv_2202_05899.non_vacuity_theoremA` on a connected 2-vertex, 1-edge complex of
       groups with non-abelian local groups $S_3$ and $V = \mathbb{Q}^3$.

## Source & Attribution

- **Title**: *Sheaves over complexes of groups and developability*
- **Author(s)**: Joshua L. Faber
- **Copyright**: Copyright © 2022 Joshua L. Faber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.05899 (`arXiv:2202.05899`, v1 dated 2022-02-11); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, theorems, counterexamples, and repaired main
characterizations in this formalization are proved in `namespace Papers.arxiv_2202_05899`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`
and zero extra axioms. The Bridson–Haefliger prerequisites cited by the paper—including the
fundamental group isomorphism $\pi_1(\Lambda) \cong \pi_1(C\Lambda)$ (III.C.A.12) and the
developability characterization (III.C.2.15)—are proved directly under standard Lean axioms in
`PaperLib.GroupTheory.Geometric.ComplexOfGroups`.

**Statement discrepancy note (Lemma 3.7 and Theorem A)**: In the source preprint
(`developability.tex`), Lemma 3.7 (, lines 414–418) states that
$\widehat{\Psi}_{\mathrm{GL}(V)}^* \mathcal{Z}^V_{\mathrm{taut}}$ satisfies the dev-properties
(including constant finite rank) without assuming $\dim_{\mathbb{K}} V < \infty$, and Theorem A
(, lines 106–108 and 666–670) is stated with a fixed vector space $V$ on the left
("The group $\mathrm{GL}(V)$ is a witness to the developability of $\Lambda$") while only
requiring constant finite rank $\exists n \in \mathbb{N}$ on the right ("there exists a sheaf
$\mathcal{F}$ over $C\Lambda$ satisfying the dev-properties"). These literal statements admit
counterexamples when $\dim V$ is smaller than the rank needed for a faithful representation
(`counterexample_fixed_small_dim`) or when $V$ is infinite-dimensional
(`counterexample_infinite_dim`). The adjusted formulations of Lemma 3.7 (`onedirection_general`,
`onedirection_withRank`, `onedirection`, `exists_sheaf_devProperties_of_witnesses` in
`Papers.arxiv_2202_05899.Sheaves`) and all sharp amended versions of Theorem A
(`main_exists_space`, `main_exists_finiteDim_space`, `main_connected`, `main_fixed_finiteDim`,
`main_fixed_arbitrary`), together with both counterexamples and a non-vacuity witness
(`non_vacuity_theoremA`), are proved in `Papers.arxiv_2202_05899.Main`; see
`## Formalization Notes`.

## Module Map

### Supporting Reusable Theory (`PaperLib`)

All reusable Bridson–Haefliger foundations live in `namespace GeometricGroupTheory`:

- `PaperLib.GroupTheory.Geometric.ComplexOfGroups.Scwol`: scwols (`IsScwol`), composable
  arrow sequences $E^{(k)}(\mathcal{X})$ (`IsScwol.ComposableSeq`), trivial/poset/digraph
  barycentric scwols (`TrivialScwol`, `PosetScwol`, `Digraph`, `DigraphBarycentric`),
  non-degenerate scwol functors (`IsNonDegenerateScwolFunctor`), oriented edges, edge paths and
  backtracking reduction, loops/circuits, trees, unique reduced tree paths
  (`ScwolTree.uniqueTreePath`), and existence of maximal trees in connected nonempty scwols
  (`ScwolTree.exists_maximalTree`).
- `PaperLib.GroupTheory.Geometric.ComplexOfGroups.Basic`: complexes of groups
  (`ComplexOfGroups`), morphisms and isomorphisms (`ComplexOfGroups.Hom`, `ComplexOfGroups.Iso`,
  `ComplexOfGroups.Hom.IsInjectiveOnLocalGroups`), Bridson–Haefliger category `CΛ`
  (`BHCategory`), bijection with B.H. functors (`homEquivBHFunctor`), group complexes `Θ(G)`
  (`ofGroup`), delooping isomorphism `CΘ(G) ≃ SingleObj G` (`bhToHat`, `bhOfGroupEquivSingleObj`),
  and local full subcategory identifications `S_σ ≃ CΘ(Aut(σ)) ≃ CΘ(G_σ) ≃ SingleObj G_σ`
  (`localSubcategoryEquivBHAut`, `localSubcategoryEquivBHLocal`, `localSubcategoryEquivSingleObj`).
- `PaperLib.GroupTheory.Geometric.ComplexOfGroups.FundamentalGroup`: categorical and
  complex-of-groups fundamental groups (`CategoryFundamentalGroup`,
  `ComplexOfGroups.fundamentalGroup`) and their canonical isomorphism
  (`ComplexOfGroups.fundamentalGroupEquivBH`, Bridson–Haefliger III.C.A.12).
- `PaperLib.GroupTheory.Geometric.ComplexOfGroups.Developability`: scwol actions without
  inversions (`ScwolAction`), quotient scwols (`QuotientScwol`), complex of groups of an action
  (`ComplexOfGroups.ofAction`), development scwol $D(\mathcal{Y}, \phi)$ (`developmentScwol`,
  `developmentIso`), and the developability theorem (`IsDevelopable`, `isDevelopable_iff`,
  Bridson–Haefliger III.C.2.15).

### Paper Formalization (`Papers.arxiv_2202_05899`)

| Source Section / Item | Content | Module / Declarations |
|---|---|---|
| Section 1, Section 2 | Sheaves over categories and $C\Lambda$, polyhedral complex scwol, Friedman sheaves, $\pi_1$ isomorphism, $\widehat{\Psi}_G$, $\widehat{\Psi}_{G_\sigma}$, `WitnessesDevelopability`, pullback sheaf, rank, invertibility, dev properties, $\mathcal{Z}^V_{\mathrm{taut}}$ | `Defs`: `Sheaf`, `SheafOnComplexOfGroups`, `polyhedralComplexToScwol`, `FriedmanSheaf`, `pi1EquivBH`, `catToHat`, `localCatToHat`, `WitnessesDevelopability`, `pullbackSheaf`, `HasRank`, `HasConstantRank`, `AllMorphismsInvertible`, `IsInjectiveOnLocalGroups`, `SatisfiesDevProperties`, `SatisfiesDevPropertiesWithRank`, `SatisfiesDevPropertiesOfSpace`, `tautologicalSheaf` |
| Section 2, Section 3 (Example 3.5, Lemma 3.7) | Restriction $\widehat{\Psi}_G\rvert_{S_\sigma} = \widehat{\Psi}_{G_\sigma}$, equivalence with Friedman sheaves on digraphs and `Rep K G` on `SingleObj G`, forward direction via $\widehat{\Psi}_G^* \mathcal{Z}^V_{\mathrm{taut}}$ | `Sheaves`: `catToHat_restrict_eq_localCatToHat`, `friedmanSheafEquiv`, `sheafOnGroupCatEquivRep`, `isInjectiveOnLocalGroups_sheaf_iff`, `onedirection_general`, `onedirection_withRank`, `onedirection`, `exists_sheaf_devProperties_of_witnesses` |
| Section 4.2–4.3 (Definitions 4.7–4.15, Lemmas 4.12–4.13, 4.16–4.18) | Conjugation functor $\widehat{L}$ and natural isomorphism $\eta^L$, local functor $\widehat{I}_\sigma$ and pullback diagram, sheaf paths $M_w$ and $\eta^{M_w}$, local group functor $\widehat{\phi}_\sigma$ and $\phi_\sigma$, arrow elements $\phi_g(a)$, BH composition relations, morphism $\phi : \Lambda \to \Theta(\mathrm{GL}(V))$ trivial on a maximal tree | `FunctorsAndPaths`: `conjGLFunctor`, `conjGLNatIso`, `localGLFunctor`, `localGLFunctor_pullback_eq`, `localGLNatIso`, `arrowEquiv`, `orientedEdgeEquiv`, `sheafPath`, `treeSheafPath`, `sheafPathNatIso`, `localGroupFunctor`, `localGroupHom`, `arrowGLElem`, `comp_relation_a`, `comp_relation_b`, `sheafDevelopabilityHom`, `sheafDevelopabilityHom_elem_mem_tree_eq_one`, `sheafDevelopabilityHom_isInjectiveOnLocalGroups` |
| Section 4.3–4.4 (Theorem 4.19, Theorem A) | Reverse direction (`otherdirection*`), amended Theorem A equivalences (`main_*`), fixed-`V` counterexamples (`counterexample_*`), and non-vacuity witness on a 2-vertex `S₃` complex (`non_vacuity_theoremA`) | `Main`: `otherdirection_connected_tree`, `otherdirection_connected`, `otherdirection_fixed_arbitrary`, `otherdirection_fixed_finiteDim`, `otherdirection_witness`, `otherdirection`, `main_exists_space`, `main_exists_finiteDim_space`, `main_fixed_finiteDim`, `main_fixed_arbitrary`, `main_connected`, `counterexample_fixed_small_dim`, `counterexample_infinite_dim`, `twoVertexDigraph`, `twoVertexS3Complex`, `non_vacuity_theoremA` |
