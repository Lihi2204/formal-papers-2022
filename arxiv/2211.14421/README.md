# Formalization of *Introducción a la teoría de categorías, lógica y topos elementales para una mente curiosa* (`arXiv:2211.14421`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled LaTeX source `Sanchez-Zunniga-Articulo-Teoria-de-Cat-y-Topos-para-Filo-Arxiv.tex` (`arXiv:2211.14421`, submitted 2022-11-25). Compiling Lean 4 counterexamples and amended statements on genuine carriers are formalized in `Papers/arxiv_2211_14421/Errata.lean`.

### 1. Multiplicative Axiom for Rings (`Section 2`, `line 475`)

- **Compiled source text**: In the description of $\mathrm{Rng}$ (`\textbf{La categoría de los anillos $Rng$:}`), lines 473–476 state that a ring has two binary operations $+$ and $*$ and that *"Por separado con cada operación, el conjunto debe se un grupo"* (separately under each operation, the set must be a group).
- **Note**: Requiring $(R, *)$ to be a group requires a multiplicative inverse for every element including $0$, which implies $0 = 1$ in any ring and forces $R$ to be trivial.
- **Lean counterexample**:
  - `Papers.arxiv_2211_14421.subsingleton_of_ring_with_mul_inv`: any `[Ring R]` in which every element has a right multiplicative inverse is a `Subsingleton`.
  - `Papers.arxiv_2211_14421.int_ring_not_mul_group`: `ℤ` is a nontrivial `Ring` (`(0 : ℤ) ≠ 1`) in which `∀ x : ℤ, 0 * x ≠ 1`.
- **Formalized statement**: `Papers.arxiv_2211_14421.ring_addCommGroup_and_mul_monoid` confirms that a (unital) ring forms an `AddCommGroup` under `+` and a `Monoid` under `*`.

### 2. Isomorphisms vs. Monomorphisms in $\mathrm{Set}$ (`Subsection 2.1`, `line 614`)

- **Compiled source text**: At the end of the paragraph introducing monomorphisms in $\mathrm{Set}$ (`lines 609–614`), line 614 reads *"En $Set$, los isomorfismos son exactamente las funciones inyectivas."*
- **Note**: Earlier (`lines 567–571`) isomorphisms in $\mathrm{Set}$ are rightly described as bijections; on infinite sets, injective functions need not be surjective and hence need not be isomorphisms. Line 614 is a typographical slip for *monomorfismos*.
- **Lean counterexample**:
  - `Papers.arxiv_2211_14421.natSucc_mono_not_isIso`: in `Type 0`, `TypeCat.ofHom Nat.succ : (ℕ : Type 0) ⟶ ℕ` is a monomorphism (`Mono`) yet not an isomorphism (`¬ IsIso`).
- **Formalized statement**: `Papers.arxiv_2211_14421.set_mono_iff_injective` (`Mono f ↔ Function.Injective f`) and `Papers.arxiv_2211_14421.set_isIso_iff_bijective` (`IsIso f ↔ Function.Bijective f`).

### 3. Initial Object vs. Quantified Parameter in Prouté's Topos Definition (`Subsection 3.1`, `line 964`)

- **Compiled source text**: Lines 961–965 summarize Prouté's definition of an elementary topos as a category with all finite limits where, for any object, the functor assigning to an arbitrary object $X$ the set of subobjects of *"el producto cartesiano de él con el objeto inicial"* ($X \times 0$) is representable.
- **Note**: Forming the product with the initial object $0$ collapses to $0$ whenever $0$ is strict (having a unique subobject), so representability of $X \mapsto \mathrm{Sub}(X \times 0)$ holds trivially even in categories that are not elementary topoi. Prouté's definition requires representability of $X \mapsto \mathrm{Sub}(B \times X)$ (the power object $\mathcal{P}(B)$) for every parameter object $B$.
- **Lean counterexample**:
  - `Papers.arxiv_2211_14421.erratum_initialProd_not_topos`: the two-element thin category `Fin 2` has all finite limits (`HasFiniteLimits (Fin 2)`), an initial object `⊥_ (Fin 2)`, and a representable functor `initialProdSubobjectPresheaf (Fin 2)` (`X ↦ Subobject (X ⨯ ⊥_ (Fin 2))`), yet `¬ HasSubobjectClassifier (Fin 2)` and `¬ IsElementaryTopos (Fin 2)`.
- **Formalized statement**: `Papers.arxiv_2211_14421.isElementaryTopos_iff_hasPowerObjects` and `Papers.arxiv_2211_14421.isElementaryTopos_iff_forall_powerSubobject_isRepresentable` establish equivalence with `IsElementaryTopos C` when representability is required for `powerSubobjectPresheaf C B` across all `B : C`.

### Minor Typographical Notes (Non-Formalization notes)

- In `fig-cat-01` (`lines 380–408`), diagram labels `#3`, `#4`, and `#5` correspond to caption descriptions Type 5 ($A \leftrightarrow B$), Type 3 ($A \to B, A \to C$), and Type 4 ($A \to B, A \to C, B \to C$), respectively; all six three-object preorder categories are formalized in `Papers.arxiv_2211_14421.Categories`.
- In `fig-cat-02` (`line 543`), the identity arrow at vertex `S` is printed as `1_T` in the diagram while the caption (`line 551`) correctly prints `$1_S$`.

## Source & Attribution

- **Title**: *Introducci\'on a la teor\'ia de categor\'ias, l\'ogica y topos elementales para una mente curiosa*
- **Author(s)**: J. E. Sánchez-Guevara, R. A. Zúñiga-Rojas
- **Copyright**: Copyright © 2022 J. E. Sánchez-Guevara, R. A. Zúñiga-Rojas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.14421 (`arXiv:2211.14421v1`); arXiv math.CT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This project formalizes the mathematical content of `arXiv:2211.14421` (`Sanchez-Zunniga-Articulo-Teoria-de-Cat-y-Topos-para-Filo-Arxiv.tex`, submitted 2022-11-25) in Lean 4 using standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

### Formalized Scope
1. **Categories, examples, words, and special morphisms (`Section 2`, `Subsection 2.1`)**:
   - Category axioms, the six three-object thin preorder categories (`fig-cat-01`), and obstructions for irreflexive or non-transitive relations.
   - Standard concrete categories (`Type u` for $\mathrm{Set}$, `PartOrd` for $\mathrm{Pos}$, `GrpCat` for $\mathrm{Grp}$, `RingCat` for $\mathrm{Rng}$, `ModuleCat k` for $\mathrm{Vect}$, and `TopCat` for $\mathrm{Top}$).
   - The word category `WordCat` ($\mathrm{Mots}$) over an alphabet with identity empty words and concatenation composition (`fig-cat-02`).
   - Isomorphisms, monomorphisms, and epimorphisms, together with their characterizations in $\mathrm{Set}$ (bijective, injective, and surjective functions).
2. **Functors, natural transformations, and Yoneda's lemma (`Subsections 2.2–2.4`)**:
   - Covariant and contravariant functors, opposite categories $\mathcal{C}^{\mathrm{op}}$, and mono–epi duality.
   - Constant functors, forgetful functors, the discrete topology functor (`TopCat.discrete`, finer than any topology on the underlying set), and the Alexandrov upper-set topology functor `PartOrd ⥤ TopCat`.
   - Natural transformations, functor categories, and Yoneda's lemma for covariant set-valued functors (`(coyoneda.obj (op X) ⟶ F) ≃ F.obj X`), including naturality and unique element-based encoding.
3. **Subobject functors and elementary topoi (`Subsection 3.1` & `Subsection 3.2`)**:
   - The subobject presheaf `Subobject.presheaf` and representability via `Subobject.Classifier`, instantiated explicitly by `{false, true}` (`Bool`) on $\mathrm{Set}$.
   - Elementary topoi (`IsElementaryTopos`), finite limits, power objects, and equivalence between `HasFiniteLimits C ∧ HasPowerObjects C` and `IsElementaryTopos C`.
4. **The five-valued graph topos and non-classical logic (`Abstract` & `Subsection 3.2`)**:
   - The presheaf category of directed multigraphs `GraphTopos := WalkingParallelPairᵒᵖ ⥤ Type 0`, shown equivalent to bundled directed multigraphs `DirectedGraph` and proved to be an elementary topos and Heyting category.
   - Explicit construction of the five-valued subobject classifier `omegaGraph` (`OmegaVertex` with 2 truth values, `OmegaEdge` with 5 truth values matching the five edge states relative to a subgraph), `graphClassifier : Subobject.Classifier GraphTopos`, and isomorphism with `Functor.sieves WalkingParallelPair`.
   - Order isomorphism `Subobject arrowGraph ≃o OmegaEdge` identifying the subobject lattice of a single directed edge with the five-element Heyting algebra of truth values, together with explicit proofs that all three intermediate truth values violate the law of excluded middle (`S ⊔ Sᶜ ≠ ⊤`) and that `bothEndsOnly` violates double-negation elimination (`Sᶜᶜ ≠ S`), as well as failure of excluded middle on the terminal graph `⊤_ GraphTopos`.
5. **Source discrepancies (`Errata.lean` & `## Formalization Notes`)**:
   - Lean counterexamples and amended statements for three statement discrepancies in the compiled preprint (`lines 475, 614, 964`).

### Out of Scope
- Purely informal pedagogical analogies (categories of people and postures, stress-ball deformation metaphors) and missing external figure files (`fig-cat-04`–`fig-cat-09` are referenced in the TeX source without accompanying image assets in the source archive).
- High-level concluding prose remarks on Benabou–Mitchell internal language, Kripke–Joyal semantics, and excluded middle/choice (`lines 1010–1033`), which contain no formal definitions or proofs in the paper beyond the concrete graph-topos model.

## Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Subsection 2.1 (`lines 357–625`) | `Papers.arxiv_2211_14421.Categories` | `ThreeObjType`, `WordCat`, `Mots.AM_comp_MAT`, `types_isIso_iff_bijective`, `types_mono_iff_injective`, `types_epi_iff_surjective` |
| Subsections 2.2–2.4 (`lines 627–864`) | `Papers.arxiv_2211_14421.FunctorsAndYoneda` | `mono_iff_op_epi`, `discrete_forget_finer`, `alexandrovFunctor`, `natTrans_naturality`, `yonedaBijection`, `yoneda_encoding_unique` |
| Section 3, Subsection 3.1–3.2 (`lines 866–974`) | `Papers.arxiv_2211_14421.ElementaryTopoi` | `boolClassifier`, `typesSubobjectEquivPred`, `isElementaryTopos_iff_hasPowerObjects`, `types_isElementaryTopos`, `presheaf_isElementaryTopos` |
| Abstract, Subsection 3.2 (`lines 296–315, 975–1008`) | `Papers.arxiv_2211_14421.GraphsTopos` | `GraphTopos`, `DirectedGraph`, `directedGraphEquivalenceGraphTopos`, `OmegaEdge`, `omegaGraph`, `graphClassifier`, `subobjectArrowGraphOrderIsoOmegaEdge`, `graphTopos_not_lem_intermediate`, `exists_not_em_graphTopos`, `exists_not_dne_graphTopos` |
| Statement discrepancies (`lines 475, 614, 964`) | `Papers.arxiv_2211_14421.Errata` | `subsingleton_of_ring_with_mul_inv`, `int_ring_not_mul_group`, `natSucc_mono_not_isIso`, `erratum_initialProd_not_topos` |
| Umbrella module | `Papers.arxiv_2211_14421` | Re-exports all modules above |
