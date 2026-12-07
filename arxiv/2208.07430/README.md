# Topological Duality for Orthomodular Lattices

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Joseph McDonald** and **Katalin Bimbó**, *"Topological duality for orthomodular lattices"*, `arXiv:2208.07430v2` (2022), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Joseph McDonald and Katalin Bimbó, *"Topological duality for orthomodular lattices"*, `arXiv:2208.07430v2` (`main.tex`).

### 1. Least Closed Subspace Notation in Example 2.7

- **Source location (`arXiv:2208.07430v2`)**: Section 2.1, Example 2.7 (`main.tex` lines 149–151).
- **Note**: Example 2.7 writes the signature of the orthomodular lattice of closed linear subspaces of a complex Hilbert space $\mathcal{H}$ as $\langle\mathbb{C}(\mathcal{H});\cap,{}^{\perp},\emptyset\rangle$, denoting the bottom element by $\emptyset$. Because every linear subspace of $\mathcal{H}$ contains the zero vector $0$ (`Papers.arxiv_2208_07430.closedSubmodule_coe_ne_empty`), no closed linear subspace has underlying set $\emptyset$; the least closed linear subspace is the trivial zero subspace $\{0\}$.
- **Lean formalization**: In `Papers/arxiv_2208_07430/Frames.lean`, `Papers.arxiv_2208_07430.closedSubmodule_bot_coe_eq` verifies `((⊥ : ClosedSubmodule ℂ H) : Set H) = {0}` and `Papers.arxiv_2208_07430.closedSubmodule_coe_ne_empty` verifies `(U : Set H) ≠ ∅` for every `U : ClosedSubmodule ℂ H`, establishing the orthomodular lattice of closed subspaces of $\ell^2(\mathbb{N}, \mathbb{C})$ (`Papers.arxiv_2208_07430.nonempty_complOrthomodularLattice_closedSubmodule_lp_nat_complex`).

### 2. Omitted Non-Contradiction Axiom in Definition 5.2 (Affecting Completeness in Theorems 5.5 and 5.8)

- **Source location (`arXiv:2208.07430v2`)**: Section 5.1, Definition 5.2 (`main.tex` lines 694–720); Section 5.2, Theorem 5.5 and its proof (`main.tex` lines 743–771, specifically item 1 on line 762); Section 5.3, Theorem 5.8 (`main.tex` lines 809–813).
- **Note**: Definition 5.2 specifies the binary provability relation $\vdash_{\mathcal{Q}} \subseteq \mathcal{L}_{\mathcal{Q}} \times \mathcal{L}_{\mathcal{Q}}$ via six axiom schemas:
  1. $\alpha \vdash_{\mathcal{Q}} \alpha$,
  2. $F \vdash_{\mathcal{Q}} \beta$,
  3. $\alpha \wedge \beta \vdash_{\mathcal{Q}} \alpha$,
  4. $\alpha \wedge \beta \vdash_{\mathcal{Q}} \beta$,
  5. $\alpha \vdash_{\mathcal{Q}} \neg\neg\alpha$,
  6. $\neg\neg\alpha \vdash_{\mathcal{Q}} \alpha$,

  and four inference rules:
  7. $\alpha \vdash_{\mathcal{Q}} \beta \;/\; \neg\beta \vdash_{\mathcal{Q}} \neg\alpha$,
  8. $\alpha \vdash_{\mathcal{Q}} \beta,\; \beta \vdash_{\mathcal{Q}} \gamma \;/\; \alpha \vdash_{\mathcal{Q}} \gamma$,
  9. $\alpha \vdash_{\mathcal{Q}} \beta,\; \alpha \vdash_{\mathcal{Q}} \gamma \;/\; \alpha \vdash_{\mathcal{Q}} \beta \wedge \gamma$,
  10. $\alpha \vdash_{\mathcal{Q}} \beta,\; \neg\alpha \wedge \beta \vdash_{\mathcal{Q}} F \;/\; \beta \vdash_{\mathcal{Q}} \alpha$.

  Compared with the standard binary quantum logic presentations cited by the authors (Goldblatt 1974; Hartonas 2016), Definition 5.2 omits the non-contradiction axiom $\alpha \wedge \neg\alpha \vdash_{\mathcal{Q}} F$. In the proof of Theorem 5.5 (`main.tex` line 762), the authors rely on $[\alpha] \cdot -[\alpha] = 0$ in the Lindenbaum algebra $\mathfrak{A}_{\mathcal{Q}}$ (i.e., $\alpha \wedge \neg\alpha \vdash_{\mathcal{Q}} F$). Without this axiom, $F$ never appears on the right-hand side of any axiom, and Rule 10 only consumes $F$ in a premise rather than introducing it; consequently, no falsum-free formula can derive $F$.
- **Lean counterexample**: In `Papers/arxiv_2208_07430/QuantumLogic.lean`, the verbatim 10-clause provability relation is formalized as `Papers.arxiv_2208_07430.QDerivesRaw`. Interpreting formulas in the 3-element Kleene chain $K_3 = \{0 < m < 1\}$ (`Papers.arxiv_2208_07430.KleeneChain3`) with $\llbracket F \rrbracket = 0$, $\wedge = \min$, and involution $\neg 0 = 1$, $\neg m = m$, $\neg 1 = 0$ preserves $\le$ across all ten clauses of `QDerivesRaw` (`Papers.arxiv_2208_07430.QDerivesRaw.kleeneChain3_eval_le` — in particular, for Rule 10, whenever $x \le y$ and $\min(\neg x, y) = 0$, either $y = 0 \le x$ or $\neg x = 0$, giving $x = 1 \ge y$). Evaluating at $v(p_0) = m$ yields $\llbracket p_0 \wedge \neg p_0 \rrbracket = m \not\le 0 = \llbracket F \rrbracket$, establishing:
  - `Papers.arxiv_2208_07430.not_qDerivesRaw_var_conj_neg_falsum`: $\neg (p_0 \wedge \neg p_0 \vdash_{\mathcal{Q}}^{\mathrm{raw}} F)$,
  - `Papers.arxiv_2208_07430.algEntails_var_conj_neg_falsum`: $p_0 \wedge \neg p_0 \models_{\mathbb{OML}_0} F$ (since $a \sqcap a^{\mathrm{c}} = \bot$ in every orthomodular lattice),
  - `Papers.arxiv_2208_07430.topEntails_var_conj_neg_falsum`: $p_0 \wedge \neg p_0 \models_{\mathbb{OMS}_0} F$ (since $U \cap U^\perp = \{\omega\}$ for every $U \in \mathcal{CO}(\mathcal{X})^\dagger$),
  - `Papers.arxiv_2208_07430.not_forall_algEntails_imp_qDerivesRaw` and `Papers.arxiv_2208_07430.not_forall_topEntails_imp_qDerivesRaw`.
- **Amended statement and preservation of semantic equivalence**:
  - Soundness of the printed 10-clause system holds verbatim (`Papers.arxiv_2208_07430.QDerivesRaw.sound_algEntails` and `Papers.arxiv_2208_07430.QDerivesRaw.sound_topEntails`).
  - Equivalence between the algebraic and topological consequence relations, $\alpha \models_{\mathbb{OML}_0} \beta \Leftrightarrow \alpha \models_{\mathbb{OMS}_0} \beta$, holds unconditionally via Section 3 duality (`Papers.arxiv_2208_07430.algEntails_iff_topEntails`).
  - Adjoining the omitted non-contradiction axiom $\alpha \wedge \neg\alpha \vdash_{\mathcal{Q}} F$ (`QDerives.conj_neg_falsum` in `Papers.arxiv_2208_07430.QDerives`) makes the Lindenbaum algebra $\mathfrak{A}_{\mathcal{Q}}$ (`Papers.arxiv_2208_07430.LindenbaumQ`) an orthomodular lattice (`Papers.arxiv_2208_07430.instComplOrthomodularLatticeLindenbaumQ`) and establishes full soundness and completeness with respect to both $\mathbb{OML}_0$ (`Papers.arxiv_2208_07430.qDerives_iff_algEntails`) and $\mathbb{OMS}_0$ (`Papers.arxiv_2208_07430.qDerives_iff_topEntails`).

## Source & Attribution

- **Title**: *Topological duality for orthomodular lattices*
- **Author(s)**: Joseph McDonald, Katalin Bimbó
- **Copyright**: Copyright © 2022 Joseph McDonald, Katalin Bimbó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07430 (`arXiv:2208.07430v2`); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, proposition, lemma, theorem, corollary, example, and diagram in Sections 2–5 of `arXiv:2208.07430v2` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2208_07430`:

- **Ortholattices, orthomodular lattices, Hilbert-space closed subspaces, and orthomodular frames** (Section 2): equivalence of the 14-equation presentation, the reduced $\langle A; \cdot, -, 0 \rangle$ presentation, and Mathlib/`PaperLib` lattice classes; characterization of Boolean algebras as distributive ortholattices; orthomodularity of closed linear subspaces $\mathbb{C}(\mathcal{H})$ of an infinite-dimensional separable complex Hilbert space ($\ell^2(\mathbb{N}, \mathbb{C})$); the cancellation characterization $a \le b \wedge -a \cdot b = 0 \Rightarrow a = b$; the three Hasse-diagram benchmark lattices $\mathrm{O}_{2 \times 2}$, $\mathrm{O}_6$, and $\mathrm{OML}_6$; Hartonas's orthomodular frames $\langle X; \preceq, \perp, \Omega \rangle$; and Galois orthogonal complements $U^\perp$ and $\perp$-stable subsets.
- **Orthomodular spaces, topological representation, and algebraic realization** (Section 3): orthomodular spaces $\mathcal{X} = \langle X; \preceq, \perp, \Omega, \mathcal{T}_X \rangle$; Alexander's Subbase Theorem; construction of the dual filter spectrum $\mathscr{S}_0(\mathfrak{A}) = \langle \mathfrak{F}(\mathfrak{A}); \subseteq, \perp_A, \mathfrak{P}(\mathfrak{A}), \mathcal{T}(\mathcal{S}) \rangle$ (including the improper filter $\omega$) and verification that $\mathscr{S}_0(\mathfrak{A})$ is an orthomodular Stone space with $\mathcal{CO}(\mathscr{S}_0(\mathfrak{A}))^\dagger = \{h(a) : a \in A\}$; construction of the dual orthomodular lattice $\mathscr{A}_0(\mathcal{X}) = \langle \mathcal{CO}(\mathcal{X})^\dagger; \cap, {}^\perp, \{\omega\} \rangle$; the canonical representation isomorphism $h \colon \mathfrak{A} \xrightarrow{\sim} \mathscr{A}_0(\mathscr{S}_0(\mathfrak{A}))$; and the canonical algebraic realization relational homeomorphism $f \colon \mathcal{X} \xrightarrow{\sim} \mathscr{S}_0(\mathscr{A}_0(\mathcal{X}))$.
- **Categorical Stone-type duality** (Section 4): the category $\mathbb{OML}$ of orthomodular lattices and homomorphisms (`OMLCat`); the category $\mathbb{OMS}$ of orthomodular spaces and continuous weak $p$-morphisms (`OMSCat`); contravariant functors $\mathscr{S}_F$ and $\mathscr{A}_F$; naturality of $h$ and $f$ together with contravariant Hom-set bijections; and the dual equivalences of categories $\mathbb{OML}^{\mathrm{op}} \simeq \mathbb{OMS}$ (`omlOpEquivOMS`) and $\mathbb{OMS}^{\mathrm{op}} \simeq \mathbb{OML}$ (`omsOpEquivOML`).
- **Algebraic and topological semantics for quantum logic $\mathcal{Q}$** (Section 5): syntax of $\mathcal{L}_{\mathcal{Q}}$, binary provability $\vdash_{\mathcal{Q}}$, recursive algebraic and topological valuations, unconditional equivalence $\alpha \models_{\mathbb{OML}_0} \beta \Leftrightarrow \alpha \models_{\mathbb{OMS}_0} \beta$, the Lindenbaum orthomodular lattice $\mathfrak{A}_{\mathcal{Q}}$, and soundness and completeness with respect to both $\mathbb{OML}_0$ and $\mathbb{OMS}_0$. As documented in `## Formalization Notes`, Definition 5.2 in `arXiv:2208.07430v2` omits the non-contradiction axiom $\alpha \wedge \neg\alpha \vdash_{\mathcal{Q}} F$ used in the proof of Theorem 5.5; both the verbatim 10-clause relation (`QDerivesRaw`, with soundness and a 3-element Kleene-chain counterexample to completeness) and the repaired calculus (`QDerives`, with full algebraic and topological soundness and completeness) are formalized.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (§2.1–§2.2) | `Papers/arxiv_2208_07430/Frames.lean` | `EquationalOrtholattice`, `EquationalBooleanAlgebra`, `distrib_laws_iff_exists_booleanAlgebra`, `ReducedOrtholattice`, `ReducedOrthomodularLattice`, `closedSubmodule_compl_coe_eq`, `closedSubmodule_bot_coe_eq`, `closedSubmodule_coe_ne_empty`, `nonempty_complOrthomodularLattice_closedSubmodule_lp_nat_complex`, `not_distrib_closedSubmodule_lp_nat_complex`, `orthomodular_iff_eq_of_le_of_compl_inf_eq_bot`, `LatticeO2x2`, `LatticeO6`, `LatticeO6.ortholatticeEquivBenzeneO6`, `LatticeOML6`, `OrthomodularFrame`, `orthoCompl`, `IsOrthoStable` |
| Section 3 | `Papers/arxiv_2208_07430/Representation.lean` | `OrthomodularSpace`, `alexander_subbase_iff`, `FilterSpectrum`, `instOrthomodularSpaceFilterSpectrum`, `filterSpectrum_stone_and_ortho_proper`, `ClopenOrthoStable`, `instComplOrthomodularLatticeClopenOrthoStable`, `repOrderIso`, `exists_orthomodular_rep_iso`, `homeomorphOfContinuousBijective`, `orthomodularSpace_topology_eq_generateFrom_clopenOrthoStable`, `realizationRelHomeomorph`, `exists_realization_relHomeomorph` |
| Section 4 | `Papers/arxiv_2208_07430/Duality.lean` | `OMLHom` (`OrtholatticeHom`), `OMLIso` (`OrtholatticeEquiv`), `omlHomOfReduced`, `OMLCat`, `WeakPMorphism`, `OMSCat`, `spectrumMap`, `spectrumFunctorOp`, `algebraMap`, `algebraFunctorToOp`, `repClopen_naturality`, `realizationMap_naturality`, `omlHomEquivWeakPMorphism`, `weakPMorphismEquivOMLHom`, `omlOpEquivOMS`, `omsOpEquivOML` |
| Section 5 (§5.1–§5.3) | `Papers/arxiv_2208_07430/QuantumLogic.lean` | `QFormula`, `QDerivesRaw`, `QDerives`, `evalAlg`, `AlgEntails`, `KleeneChain3`, `not_forall_algEntails_imp_qDerivesRaw`, `LindenbaumQ`, `qDerives_iff_algEntails`, `evalTop`, `TopEntails`, `algEntails_iff_topEntails`, `qDerives_iff_topEntails` |
