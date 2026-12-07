# Soft Maximal Topologies (`arXiv:2208.07691v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samer Al Ghour and Zanyar A. Ameen, *Soft Maximal Topologies* (`arXiv:2208.07691`, version `arXiv:2208.07691v2`).

## Source & Attribution

- **Title**: *Soft Maximal Topologies*
- **Author(s)**: Samer Al Ghour, Zanyar A. Ameen
- **Copyright**: Copyright © 2022 Samer Al Ghour, Zanyar A. Ameen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07691 (`arXiv:2208.07691`, version `arXiv:2208.07691v2`); arXiv math.GN (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, lemma, proposition, theorem, remark, and concrete example in the compiled source of `arXiv:2208.07691v2` (`main.tex`) is formalized and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

The formalization builds on reusable general-topological and soft-topological modules in `PaperLib/Topology/`:

- `PaperLib/Topology/SimpleExtension/{Basic,MaximalCompact,MaximalConnected}.lean`: simple extensions $\tau[A]$, submaximal spaces, $\Gamma$-maximality, maximal compact spaces, and maximal connected spaces for general topological spaces.
- `PaperLib/Topology/SoftTopology/{Defs,Maps,Subspace,PointSeparation,Compact,Connected}.lean`: soft points, soft sets (`CompleteBooleanAlgebra`), soft topologies (`CompleteLattice`), soft functions and Galois adjunction, soft subspaces, soft $T_0/T_1/T_2$ separation, stability, soft compactness, and soft connectedness, together with order-isomorphisms between soft topologies on $(Z, E)$ and crisp topologies on $Z \times E$.

Three statement discrepancies in `arXiv:2208.07691v2` are documented below under `## Formalization Notes` with compiling standard-Lean-axioms counterexamples and repaired statements.

## Formalization Notes

1. **Join closure in Example `\ref{ex2}` (`main.tex:219-221`, `arXiv:2208.07691v2`)**:
   The source defines $\mathfrak{I} = \{Y_E \widetilde{\subseteq} \widetilde{\mathbb{N}} : Y_E = \{n(e)\} \text{ for } n \ne 1 \text{ or } 1(e) \widetilde{\in} Y_E \text{ if } Y_E^c \text{ is finite}\} \widetilde{\bigcup} \{\widetilde{\Phi}\}$ directly as a soft topology over $(\mathbb{N}_+, \{e\})$ (modeled with base type `ℕ+` since $1$ is the distinguished element). As a raw set family (`Papers.arxiv_2208_07691.ex2Comprehension`), it contains $\widetilde{\Phi}$ and $\widetilde{\mathbb{N}_+}$ and is closed under binary meets, but it is not closed under binary joins: `{2(e)}` and `{3(e)}` both belong to `ex2Comprehension`, whereas `{2(e)} ⊔ {3(e)}` does not (`Papers.arxiv_2208_07691.not_closed_sup_ex2Comprehension`, `Papers.arxiv_2208_07691.not_exists_softTopology_ex2Comprehension`). Taking the generated soft topology `SoftTopology.generateFrom ex2Comprehension` yields the Alexandroff soft topology `SoftTopology.alexandroff ⟨1, ()⟩`, which is maximal soft compact (`Papers.arxiv_2208_07691.generateFrom_ex2Comprehension_eq_alexandroff`, `Papers.arxiv_2208_07691.generateFrom_ex2Comprehension_isMaximalCompact`).

2. **Ambient soft compactness in Proposition `\ref{maxcomp=con=homeo}` and Theorem `\ref{maxcompactthm}` (`main.tex:245-247, 255-262`, `arXiv:2208.07691v2`)**:
   The source omits an ambient soft compactness hypothesis when stating that $(Z, \mathfrak{I}, E)$ is maximal soft compact if and only if every soft continuous bijection from a soft compact space onto $(Z, \mathfrak{I}, E)$ is a soft homeomorphism. Without ambient soft compactness (`hτ : τ.IsCompact`), the discrete soft topology on `(ℕ, Unit)` admits no soft continuous bijection from any soft compact space at all, so the bijection condition holds vacuously even though discrete `(ℕ, Unit)` is not maximal soft compact (`Papers.arxiv_2208_07691.discrete_nat_unit_counterexample`). Under `hτ : τ.IsCompact`, the full equivalence holds (`Papers.arxiv_2208_07691.isMaximalCompact_iff_isContinuous_bijective_isHomeomorph`, `Papers.arxiv_2208_07691.maxCompact_tfae`).

3. **Direction of implication in Theorem `\ref{maxconnthm}` (`main.tex:332-337`, `arXiv:2208.07691v2`)**:
   The theorem statement on `main.tex:333` asserts that if $(Y, E)$ and $(Y^c, E)$ are soft connected subspaces and one of them is soft open, then the ambient soft topology is maximal soft connected, whereas the proof on `main.tex:335-337` establishes the converse: in a maximal soft connected space, if $(Y, E)$ and $(Y^c, E)$ are soft connected subsets, then at least one of $(Y, E)$ or $(Y^c, E)$ is soft open (`Papers.arxiv_2208_07691.maxconnthm_valid`). The printed converse does not hold in general, as shown by a soft connected topology on `(Fin 3, Unit)` (`Papers.arxiv_2208_07691.maxconnthm_converse_counterexample`).

## Module Map (`namespace Papers.arxiv_2208_07691`)

- [`Papers/arxiv_2208_07691.lean`](Papers/arxiv_2208_07691/): top-level umbrella module re-exporting all three paper modules.
- [`Papers/arxiv_2208_07691/Preliminaries.lean`](Papers/arxiv_2208_07691/Preliminaries.lean): Section 2 soft set operations, soft topologies, bases, subspaces, interior/closure duality, soft maps, continuity/openness/homeomorphisms, and Section 3 lattice results (, , , , complete lattice theorem, Remark , and Definition ).
- [`Papers/arxiv_2208_07691/MaximalCompact.lean`](Papers/arxiv_2208_07691/MaximalCompact.lean): Subsection 3.1 maximal soft compact topologies, the Alexandroff soft topology on $(\mathbb{N}_+, \{e\})$, closed subsets, simple s-extensions, characterizations via closed-compact coincidence and continuous bijections, soft $T_1$ separation, and stability criteria.
- [`Papers/arxiv_2208_07691/MaximalConnected.lean`](Papers/arxiv_2208_07691/MaximalConnected.lean): Subsection 3.2 maximal soft connected topologies, particular-point and excluded-point maximal soft connected examples on $(\mathbb{R}, \{e_1, e_2\})$ (, , and parameter-slice crisp topologies), connected complementary partitions, soft $T_0$ separation, soft submaximality, dense simple extensions, and hereditary maximal connectedness on open, closed, and arbitrary soft connected subspaces.
