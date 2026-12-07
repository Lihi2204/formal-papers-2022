# Basic Elements of Logical Graphs (`arXiv:2208.03194`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Lucas Dixon, *"Basic Elements of Logical Graphs"*
(`arXiv:2208.03194`, `paper.md`), verified strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external axioms.

## Source & Attribution

- **Title**: *Basic Elements of Logical Graphs*
- **Author(s)**: Lucas Dixon
- **Copyright**: Copyright © 2022 Lucas Dixon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.03194 (`arXiv:2208.03194v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

This formalization builds directly on canonical `Mathlib` and `Cslib` carriers:

- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`): underlying directed edge relation on
  labelled graphs.
- `Cslib.Foundations.Relation.Defs` (`Relation.Acyclic`, `Relation.Normal`): acyclic strictness
  characterization (`LabelledGraph.isStrict_iff_acyclic`) and conclusion (normal-form / sink)
  characterization (`LabelledGraph.isConclusion_iff`).
- `Mathlib.Logic.Relation` (`Relation.TransGen`, `Relation.ReflTransGen`, `Relation.EqvGen`):
  transitive reachability, assumption graphs, and undirected connected components.
- `Mathlib.Data.Finsupp.Basic`, `Mathlib.Data.Multiset.Basic`, `Mathlib.Data.Finset.*`:
  additive `ℤ`-weight invariant on MILL sequents and finite-set graph carriers.

## Module Overview

All declarations live in `namespace Papers.arxiv_2208_03194` and are re-exported by
`Papers.arxiv_2208_03194` (`Papers/arxiv_2208_03194.lean`).

| Module | Paper Section | Key Definitions & Results |
| :--- | :--- | :--- |
| `MILL.lean` | §1 Eq (4), §2 | `Formula`, `Term`, `HasType`, `Provable`, `MillEquiv`, `intro_eq4_interderivable`, `Formula.weight`, `Provable.weight_eq`, `not_millEquiv_atom_lolli_one`, `Formula.OneFree`, `Formula.ValidUnit`, `Formula.stripOne`, `Formula.millEquiv_stripOne` |
| `Graphs.lean` | §3 Def 1, Prop 1; §4 Defs 2–6 | `LabelledGraph`, `IsStrict`, `isStrict_iff_acyclic`, `LiteralWellFormed`, `IsWellFormed`, `IsStrongWellFormed`, `IsLogicalGraph`, `IsStrongLogicalGraph`, `AlphaEquiv`, `isAlphaEquiv_equivalence`, `IsVertexSubgraph`, `IsStrictVertexSubgraph`, `IsConclusion`, `conclusions`, `IsAssumptionGraph`, `vertexAssumptionGraph`, `existsUnique_assumptionGraph_conclusions_eq_singleton`, `fullAssumptionGraph`, `fullAssumptionGraph_eq_union` |
| `Operations.lean` | §5 Defs 7–12, Eqs (5)–(12) | `VertexNameSpace`, `empty`, `singleton`, `VertexEquiv`, `add`, `sub`, `implies`, `addSum`, `impliesSum`, `eq5_sub_add_ne`–`eq12_sub_self`, `implies_assoc_curry`, `addList` |
| `Traversal.lean` | §3.1.3–3.1.4 | `Action`, `traverseDfs`, `traverseDfsPure`, `traverseDfs_eq_traverseDfsPure`, `PartialVMap`, `vertexMatchPerms`, `isoTrav`, `mkGraphIsoRaw`, `mkGraphIso`, `mkGraphIso_sound`, `mkGraphIso_complete` |
| `Translation.lean` | §6 Eqs (14)–(21) | `toGraph`, `toGraph_isLogicalGraph`, `intro_eq4_toGraph_alphaEquiv`, `strongWF_conclusions_disjoint_or_sameAssumptions`, `conclusionCliques`, `strongWF_clique_decomposition` (Eq 18), `toFormulaClique` (Eqs 19–20), `toGraph_toFormulaClique` (Eq 21) |
| `Components.lean` | §6 | `sameComp`, `connectedComponents`, `topImplicationSources`, `topPremiseVerts`, `topConclusionVerts`, `topSplit_implies`, `TensorEquiv`, `toFormulaFull`, `toFormulaFull_congr` |
| `NormalForm.lean` | §6 Eqs (21)–(22) | `toFormulaFull_add_equiv`, `toFormulaFull_implies_equiv`, `Formula.uncurry`, `toFormulaFull_toGraph_equiv` (Eq 22), `toFormulaClique_toGraph_equiv` (Eq 22), `millEquiv_of_toGraph_isAlphaEquiv`, `IsMillGraph`, `toGraph_toFormulaFull` (Eq 21) |
| `Examples.lean` | §6 Fig 1 & Notes | `graphN_isLogicalGraph_not_clique_decomposable`, `graphC6_isLogicalGraph_not_in_toGraph_range`, `no_left_inverse_toGraph_with_one`, `toGraph_curry_one_not_alphaEquiv`, `figure1_graphA_verified`, `figure1_graphB_verified` |

## Formalization Notes

During formalization of `arXiv:2208.03194` (`paper.md`), several
subtle points in the source definitions and Section 6 statements were identified, checked with
compiling witnesses under standard Lean axioms, and paired with sharp positive formulations:

1. **Definition 1 well-formedness (`paper.md:107`)**:
   The text states well-formedness as a biconditional
   `∀ x, y, z ∈ V_G. (x → y ∧ x → z) ↔ ∀ w. (y → w ↔ z → w)`.
   Under strictness (acyclicity), instantiating `x = y = z = v` forces `v → v`, so only the empty
   graph satisfies this literal biconditional (`LabelledGraph.literalWellFormed_imp_verts_empty`);
   even restricting to `y ≠ z` excludes two isolated vertices `a ⊗ b`
   (`LabelledGraph.literalWellFormed_distinct_counterexample`).
   - *Sharp formulation*: Weakening the biconditional to the forward implication
     `LabelledGraph.IsWellFormed` (`(x → y ∧ x → z) → ∀ w, y → w ↔ z → w`) yields the exact class
     `LabelledGraph.IsLogicalGraph` closed under `singleton`, `+`, `-`, `→`, and `toGraph`.
     Adding the dual incoming condition `LabelledGraph.IsInWellFormed`
     (`(y → x ∧ z → x) → ∀ w, y → w ↔ z → w`) defines `LabelledGraph.IsStrongLogicalGraph`, which
     is the exact condition supporting Section 6's conclusion-clique decomposition.

2. **Section 3.1.4 `mk_graph_iso` root-label guard (`paper.md:222-223`)**:
   The ML sketch initializes `traverse_dfs` with `[VMap.add v1 v2 VMap.empty]` without checking
   that the root labels `l₁(v₁)` and `l₂(v₂)` agree, so on two singletons with distinct labels it
   returns a non-label-preserving map (`mkGraphIsoRaw_unsound_diff_labels`).
   - *Sharp formulation*: Guarding the root entry with `l₂(v₂) = l₁(v₁) ∧ v₁ ∈ V₁ ∧ v₂ ∈ V₂`
     (`mkGraphIso`) gives both soundness (`mkGraphIso_sound`) and completeness
     (`mkGraphIso_complete`) for rooted assumption-graph alpha-equivalences sending `v₁ ↦ v₂`.

3. **Section 6 conclusion-clique decomposition (Eq (18)) and Eq (21) (`paper.md:355-362, 375`)**:
   Under one-way well-formedness `IsLogicalGraph` alone, two distinct obstructions occur:
   - The MILL graph `G_N = ⟦a ⊸ (b ⊗ (c ⊸ d))⟧_G = {a → b, a → d, c → d}` satisfies
     `IsLogicalGraph` and `IsMillGraph`, yet its conclusions `b` and `d` have overlapping unequal
     assumption graphs `{a}` and `{a, c}`, and `G_N` cannot be written in the Equation (18) sum
     form `∑ (H_i → K_i)` with nonempty edgeless `K_i`
     (`graphN_isLogicalGraph_not_clique_decomposable`).
   - The oriented 6-cycle `G_6` (`a → x, a → y, b → y, b → z, c → z, c → x`) satisfies
     `IsLogicalGraph`, yet is not vertex alpha-equivalent to `⟦F⟧_G` for *any* MILL formula `F`
     (with or without `1`), refuting Equation (21) on arbitrary one-way well-formed graphs
     (`graphC6_isLogicalGraph_not_in_toGraph_range`).
   - *Sharp formulations*:
     - On `IsStrongLogicalGraph`, Section 6's exact conclusion-clique decomposition Eq (18)
       (`LabelledGraph.strongWF_clique_decomposition`), Eq (21) (`toGraph_toFormulaClique`), and
       Eq (22) (`toFormulaClique_toGraph_equiv`) all hold, including on Figure 1's Graphs `A` and
       `B` (`figure1_graphA_verified`, `figure1_graphB_verified`).
     - On the full image `IsMillGraph` (strictly containing `IsStrongLogicalGraph`, including
       `G_N`), the connected-component and top-level implication-source decoder `toFormulaFull`
       satisfies both Eq (21) (`toGraph_toFormulaFull`) and Eq (22)
       (`toFormulaFull_toGraph_equiv`).

4. **Section 6 Equation (22) and currying with unrestricted unit `1` (`paper.md:347-350, 376`)**:
   Under Equations (14), (16), and (17), `⟦a ⊸ 1⟧_G = singleton(a) → 0 ≃ singleton(a) = ⟦a⟧_G`
   (`toGraph_atom_lolli_one_alphaEquiv`), whereas `a ⊸ 1` and `a` are not provably equivalent in
   MILL (`not_millEquiv_atom_lolli_one`, distinguished by the additive `ℤ`-weight invariant
   `Provable.weight_eq`). Consequently, no alpha-equivalence-invariant decoder can satisfy
   Equation (22) on all MILL formulas with unrestricted `1` (`no_left_inverse_toGraph_with_one`).
   Likewise, `(a ⊗ b) ⊸ 1 ⇔ a ⊸ (b ⊸ 1)` in MILL, yet their graphs have `0` edges versus `≥ 1`
   edge and are not vertex alpha-equivalent (`toGraph_curry_one_not_alphaEquiv`).
   - *Sharp formulation*: Restricting to `Formula.ValidUnit` (no subformula `A ⊸ B` whose
     antecedent `A` contains an atom while its consequent `B` has no atoms, encompassing all
     `1`-free formulas as well as `1`, `1 ⊗ A`, `A ⊗ 1`, `1 ⊸ A`, `1 ⊸ 1`), both Equation (21)
     and Equation (22) hold (`toFormulaFull_toGraph_equiv`, `toFormulaClique_toGraph_equiv`,
     `millEquiv_of_toGraph_isAlphaEquiv`).

5. **Section 2 MILL presentation (`paper.md:53, 62-86`)**:
   Following Abramsky [1] as cited in Section 2, `Formula` includes atomic propositions `.atom l`
   (used throughout Sections 3 and 6), `HasType` includes the variable identity rule
   `x : A ⊢ x : A` (`HasType.ax`), and left implication elimination `HasType.lolliL` includes its
   standard second premise `Δ, x : B ⊢ t₂ : C` alongside `Γ ⊢ t₁ : A`.
