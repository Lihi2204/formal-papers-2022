# Nested Sequents for Intuitionistic Grammar Logics via Structural Refinement

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Tim S. Lyon's paper *"Nested Sequents for Intuitionistic Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v2`), covering Sections 2–6 and Appendix A, together with self-contained proofs of the external results invoked in the paper (strong Hilbert completeness of intuitionistic and modal grammar logics, nested completeness for intuitionistic modal logics, and undecidability of classical grammar logics).

## Formalization Notes

This section records three statement refinements encountered while formalizing Tim S. Lyon, *"Nested Sequents for Intuitionistic Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v2`), in Lean 4. In each case, all formula-level main theorems of the paper remain valid, while the general relational or extension statement admits a concrete counterexample under all standing assumptions of the paper (denumerable propositional atoms $\Phi = \mathbb{N}$, denumerable labels $\mathrm{Lab} = \mathbb{N}$, and non-empty countable atomic modalities $\Sigma^+$) and holds sharply once the natural structural side condition implicit in the paper's proof is made explicit.

---

### 1. Sequent Soundness on Cyclic Relational Multisets (`body-4.tex`, `app-decid-proof.tex`)

#### Source Statement
- **Theorem 67** (`app-decid-proof.tex`): Proof-search and semantic validity decision statement for arbitrary labeled sequents in $\mathbf{L}^*_\Sigma(\mathcal{A})$.
- By contrast, **Theorem 35** and **Theorem 36** (`body-4.tex`) already restrict sequent soundness of $\mathbf{L}^*_\Sigma(\mathcal{A})$ and $\mathbf{L}_\Sigma(\mathcal{A})$ to labeled tree sequents, relying on the (F1)/(F2) upward-lifting argument for $(\supset_r)$.

#### Discrepancy and Counterexample
In the proof of Theorem 35 (`body-4.tex`), the inductive step for $(\supset_r)$ starts from a model $M$, a label interpretation $I$ satisfying $M, I \models \mathcal{R}, \Gamma$, and a future world $u \ge I(w)$ with $M, u \Vdash A$, and constructs a modified interpretation $I'$ with $I'(w) = u$ and $M, I' \models \mathcal{R}, \Gamma$ by appealing to forward/backward confluence conditions (F1) and (F2). Propagating the shift $I(w) \le u$ along edges of $\mathcal{R}$ via (F1) and (F2) requires choosing a fresh shifted world at each visited label; when the undirected skeleton of $\mathcal{R}$ contains a cycle (such as a self-loop $w R_a w$), revisiting an already-assigned label need not preserve the relational atom at the closing edge. Consequently, $\mathbf{L}_\Sigma(\mathcal{A})$ and $\mathbf{L}^*_\Sigma(\mathcal{A})$ are unsound for semantic validity on cyclic labeled sequents, so deciding $\mathbf{L}^*_\Sigma(\mathcal{A})$-derivability in Theorem 67 does not decide semantic validity for arbitrary (possibly cyclic) labeled sequents.

Concretely, let $\mathcal{A} = \emptyset$ and consider the cyclic sequent
$$\Lambda := w R_a w \vdash w : p \supset \langle a \rangle p.$$
1. **Derivability**: From the initial sequent $w R_a w, w : p \vdash w : p$, applying $(\langle a \rangle_r)$ (or $(p_{\langle a \rangle})$) yields $w R_a w, w : p \vdash w : \langle a \rangle p$, and applying $(\supset_r)$ yields $w R_a w \vdash w : p \supset \langle a \rangle p$ in both $\mathbf{L}_\Sigma(\emptyset)$ and $\mathbf{L}^*_\Sigma(\emptyset)$.
2. **Semantic refutation**: Let $W = \{w_0, u, w_1\}$ with $w_0 \le u$, $w_0 \le w_1$, and $u, w_1$ incomparable; set $R_a = R_{\overline{a}} = \{(w_0, w_0), (u, w_1), (w_1, u)\}$ and $V(q) = \{u\}$ for every $q \in \Phi$. Then $(W, \le, \{R_x\}, V)$ satisfies (F1), (F2), (F3), and valuation monotonicity (`threeWorldModel`). Under $I(z) = w_0$, we have $I(w) R_a I(w)$, yet at $u \ge w_0$ we have $M, u \Vdash p$ while the unique $R_a$-successor of $u$ is $w_1 \notin V(p)$, so $M, w_0 \not\Vdash p \supset \langle a \rangle p$.

- **Lean counterexample theorems**:
  - `Papers.arxiv_2210_17139.cyclic_sequent_counterexample_poly` (`LabeledSoundness.lean`, polymorphic over arbitrary `L`, `P`, `α`)
  - `Papers.arxiv_2210_17139.cyclic_sequent_counterexample_nat` (`LabeledSoundness.lean`, instantiated over denumerable `L = ℕ`, `P = ℕ`, `α = ℕ`)
  - `Papers.arxiv_2210_17139.cyclic_sequent_counterexample` (`LabeledSoundness.lean`)

#### Sharp Repair
Restricting general sequent soundness and semantic-validity decidability in Theorem 67 to relational forests (`IsRelForest Λ.rels` — acyclic undirected skeleton up to exact and converse relational-atom multiplicities) makes the (F1)/(F2) tree-lifting argument completely rigorous, generalizes Theorem 35 and Theorem 36 from labeled tree sequents to all relational forests, and yields matching strong sequent soundness and completeness:
- `Papers.arxiv_2210_17139.lcalcDeriv_sound_of_isRelForest` and `Papers.arxiv_2210_17139.rcalcDeriv_sound_of_isRelForest` (`LabeledSoundness.lean`)
- `Papers.arxiv_2210_17139.lcalcDeriv_iff_sequentValid_of_isRelForest` and `Papers.arxiv_2210_17139.rcalcDeriv_iff_sequentValid_of_isRelForest` (`ForestCompleteness.lean`)
- `Papers.arxiv_2210_17139.decideRCalcBool_iff_sequentValid_of_isRelForest` (`DecidabilityProofSearch.lean`; note that `decideRCalcBool_eq_true_iff` unconditionally decides `RCalcDeriv 𝒜 Λ` for every labeled sequent `Λ`)
- Formula-level soundness and completeness on empty-antecedent sequents $\vdash w : A$ hold unconditionally without change (`lcalc_empty_iff_valid` in `LabeledCompleteness.lean`, `rcalc_empty_iff_valid` in `StructuralRefinement.lean`, `decideValidBool_eq_true_iff` in `DecidabilityProofSearch.lean`), as does soundness on all labeled tree sequents (`IsRelTree.isRelForest` in `NestedSequent.lean`).

---

### 2. Disconnected Seriality Steps in Labeled Tree Derivations (`body-4.tex`)

#### Source Statement
- **Lemma 34** (`body-4.tex`): *"Every proof in $\mathbf{L}^*_\Sigma(\mathcal{A})$ of a labeled tree sequent is a labeled tree proof with the fixed root property."*

#### Discrepancy and Counterexample
In Figure 3 (`body-3.tex`), the seriality rule
$$\frac{\mathcal{R}, w R_x u, \Gamma \vdash v : A}{\mathcal{R}, \Gamma \vdash v : A} \; (d_x)$$
requires only that the target label $u$ is fresh ($u \notin \mathrm{Lab}(\mathcal{R}, \Gamma, v : A)$), placing no restriction on the source label $w$. When $(D_x) \in \mathcal{A}$ and $r, w, u \in \mathrm{Lab}$ are pairwise distinct, the conclusion $\emptyset, r : p \vdash r : p$ is a labeled tree sequent rooted at $r$, and applying $(d_x)$ to the initial sequent $w R_x u, r : p \vdash r : p$ is a valid 1-step $\mathbf{L}^*_\Sigma(\mathcal{A})$ derivation whose premise has two disconnected components ($\{w, u\}$ and $\{r\}$) and therefore is not a labeled tree sequent at any root.

- **Lean counterexample theorems**:
  - `Papers.arxiv_2210_17139.lemma11_disconnected_serD_counterexample` (`NestedTranslation.lean`)
  - `Papers.arxiv_2210_17139.lemma11_disconnected_serD_counterexample_nat` (`NestedTranslation.lean`, instantiated over `L = ℕ`, `P = ℕ`, `α = ℕ`)

#### Sharp Repair
1. When $\mathcal{A}$ contains no seriality axioms ($\forall x, (D_x) \notin \mathcal{A}$), every $\mathbf{L}^*_\Sigma(\mathcal{A})$ derivation of height $h$ of a labeled tree sequent rooted at $r$ is literally a fixed-root labeled tree derivation of height $h$: `Papers.arxiv_2210_17139.rcalcTreeDerivAt_of_no_ser` (`NestedTranslation.lean`).
2. For arbitrary $\mathcal{A}$ (including seriality axioms), pruning disconnected relational atoms created at inactive source labels transforms every $\mathbf{L}^*_\Sigma(\mathcal{A})$ derivation of height $h$ of a labeled tree sequent rooted at $r$ into a fixed-root labeled tree derivation (`RCalcTreeDerivAt 𝒜 r`) of height at most $h$: `Papers.arxiv_2210_17139.rcalcTreeDerivLe_of_derivAt` (`NestedTranslation.lean`). This suffices for the full bidirectional proof translation between $\mathbf{L}^*_\Sigma(\mathcal{A})$ and $\mathbf{N}^*_\Sigma(\mathcal{A})$ (`rcalcDeriv_iff_ncalcDeriv_toNestedSeq` and `ncalcDeriv_iff_rcalcDeriv_toLabeledTree` in `NestedEquivalence.lean`).

---

### 3. Unconstrained Non-HSL Path Axioms in $x$-Extensions (`body-6.tex`)

#### Source Statement
- **Definition of $x$-extension (`body-6.tex`)**: *"We define an intuitionistic grammar logic $\mathsf{IK_m}(\Sigma, \mathcal{A})$ to be an $x$-extension of an intuitionistic modal logic $\mathsf{IK}(\mathcal{B})$ iff (1) $D \in \mathcal{B}$ iff $D_x \in \mathcal{A}$, and (2) the Horn–Scott–Lemmon axiom $(\diamond^n \Box A \supset \Box^k A) \land (\diamond^k A \supset \Box^n \diamond A) \in \mathcal{B}$ iff the intuitionistic path axiom $(\langle \overline{x} \rangle^n \langle x \rangle^k A \supset \langle x \rangle A) \land ([x] A \supset [\overline{x}]^n [x]^k A) \in \mathcal{A}$."*
- **Theorem 53** (`body-6.tex`): *"Let $\Sigma$ be an alphabet with $x \in \Sigma$, $A$ be an $x$-formula, and $\mathsf{IK_m}(\Sigma, \mathcal{A})$ be an $x$-extension of $\mathsf{IK}(\mathcal{B})$. Then, $A$ is provable in $\mathbf{N}^*_\Sigma(\mathcal{A})$ iff $A$ is provable in $\mathsf{NIK}(\mathcal{B})$."*
- **Corollary 54** (`body-6.tex`): *"Let $\Sigma$ be an alphabet with $x \in \Sigma$ and $\mathsf{IK_m}(\Sigma, \mathcal{A})$ be an $x$-extension of $\mathsf{IK}(\mathcal{B})$. Then, $\mathsf{IK_m}(\Sigma, \mathcal{A})$ is an $x$-conservative extension of $\mathsf{IK}(\mathcal{B})$."*

#### Discrepancy and Counterexample
The equivalence in the definition of $x$-extension (`body-6.tex`) restricts only $(D_x)$ and path axioms of the Horn–Scott–Lemmon form $(I^{\overline{x}^n x^k}_x)$, leaving non-HSL intuitionistic path axioms with head $x$ or $\overline{x}$ (as well as backward seriality $(D_{\overline{x}})$) unconstrained in $\mathcal{A}$. For $\mathcal{B} = \emptyset$ and $\mathcal{A} = \{I^{x\overline{x}}_x\}$, the literal `IsXExtension x ∅ 𝒜` condition holds vacuously (since $x\overline{x} \neq \overline{x}^n x^k$ for all $n, k \in \mathbb{N}$), yet $x\overline{x} \in L_{g(\mathcal{A})}(x)$ allows $(p_{[x]})$ to propagate $[x] p$ forward along an $x$-nesting and back along its converse edge to the root. Consequently, the pure $x$-formula
$$(\langle x \rangle q \land [x] p) \supset p$$
is derivable in $\mathbf{N}^*_\Sigma(\mathcal{A})$ and $\mathcal{H}\mathsf{IK_m}(\Sigma, \mathcal{A})$, whereas it is falsified in a two-world $\mathsf{IK}(\emptyset)$-model and hence unprovable in $\mathsf{IK}(\emptyset)$ and $\mathsf{NIK}(\emptyset)$.

- **Lean counterexample theorems**:
  - `Papers.arxiv_2210_17139.separation_unconstrained_counterexample` (`Conservativity.lean`)
  - `Papers.arxiv_2210_17139.separation_unconstrained_counterexample_nat` (`Conservativity.lean`, instantiated over `P = ℕ`, `α = ℕ`)

#### Sharp Repair
Defining a *grammar-preserving $x$-extension* (`IsGrammarPreservingXExtension x ℬ 𝒜` in `Conservativity.lean`) by requiring `IsXExtension x ℬ 𝒜`, $(D_{\overline{x}}) \notin \mathcal{A}$, and $L_{g(\mathcal{A})}(x) = L_{g(\mathcal{B})}(x)$ captures the exact condition used in the proof of Theorem 53 (`body-6.tex`, where propagation paths over $x$-trees in $g(\mathcal{A})$ and $g(\mathcal{B})$ are identified):
- `Papers.arxiv_2210_17139.ncalcFormulaDeriv_iff_nikFormulaDeriv` (`Conservativity.lean`, Separation Theorem)
- `Papers.arxiv_2210_17139.ikm_conservative_over_ikModal` (`Conservativity.lean`, Conservative Extension Corollary)
- `Papers.arxiv_2210_17139.liftModalAxioms_isGrammarPreservingXExtension`, `Papers.arxiv_2210_17139.isGrammarPreservingXExtension_of_disjoint_heads`, and `Papers.arxiv_2210_17139.ewald_ikt_conservative_over_ik` (`Conservativity.lean`), establishing that canonical modal lifts, extensions whose extra axioms avoid heads $\{x, \overline{x}\}$, and Ewald's $\mathsf{IKt} = \mathsf{IK_m}(\Sigma, \emptyset)$ over $\mathsf{IK}$ all satisfy `IsGrammarPreservingXExtension`.

## Source & Attribution

- **Title**: *Nested Sequents for Intuitionistic Grammar Logics via Structural Refinement*
- **Author(s)**: Tim S. Lyon
- **Copyright**: Copyright © 2022 Tim S. Lyon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.17139 (`arXiv:2210.17139v2`); arXiv cs.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Module Map

### 1. Logical Preliminaries and Formal Grammars (Section 2)

| Module | Main Contents and Key Declarations |
| :--- | :--- |
| `SyntaxSemantics.lean` | Modal alphabet $\Sigma = \Sigma^+ \cup \Sigma^-$ (`ModalChar`), converse involution (`strConv`), intuitionistic multi-modal language (`Formula`), bi-relational Kripke models (`BiRelModel`, `Forces`, `forces_persistence`), seriality and intuitionistic path axioms (`AxiomSchema`), Hilbert system $\mathcal{H}\mathsf{IK_m}(\Sigma, \mathcal{A})$ (`IKmThm`, `IKmDerivable`), and Hilbert soundness (`ikmThm_sound`, `ikmDerivable_sound`). |
| `HilbertCompleteness.lean` | Prime-theory Lindenbaum extension via Zorn's lemma and canonical bi-relational $(\Sigma, \mathcal{A})$-model establishing strong and weak Hilbert completeness (`ikmDerivable_iff_semEntails`, `ikmThm_iff_valid`). |
| `FormalGrammars.lean` | Context-free $\mathcal{A}$-grammars $g(\mathcal{A})$ (`grammar`), one-step and multi-step derivations (`OneStepDerives`, `GrammarDerives`, `GrammarDerivesIn`, `derivationLength`), character languages $L_{g(\mathcal{A})}(x)$ (`charLang`), and semantic path lifting (`relStr_of_grammarDerives`). |

### 2. Labeled Sequent Calculi and Cut-Elimination (Section 3)

| Module | Main Contents and Key Declarations |
| :--- | :--- |
| `SequentDefs.lean` | Labeled formulas, relational atoms, and labeled sequents (`LabeledSequent`), the labeled calculus $\mathbf{L}_\Sigma(\mathcal{A})$ (`LCalcDerivAt`, `LCalcDeriv`), sequent semantics (`SequentSat`, `SequentValid`), relational forests (`IsRelForest`), propagation graphs and paths (`propGraph`, `PropPath`, `HasPropPath`), and the refined labeled calculus $\mathbf{L}^*_\Sigma(\mathcal{A})$ (`RCalcDerivAt`, `RCalcDeriv`). |
| `LabeledSoundness.lean` | Monotonicity lifting along relational forests (`relsSat_lift_of_isRelForest`), soundness of $\mathbf{L}_\Sigma(\mathcal{A})$ and $\mathbf{L}^*_\Sigma(\mathcal{A})$ on relational forests and formula sequents (`lcalcDeriv_sound_of_isRelForest`, `lcalcDeriv_empty_sound`, `rcalcDeriv_sound_of_isRelForest`), and cyclic-graph counterexamples (`cyclic_sequent_counterexample_poly`, `cyclic_sequent_counterexample_nat`). |
| `LabeledAdmissibility.lean` | Generalized initial sequents (`lcalc_gen_id`) and height-preserving admissibility of $(\bot_r)$, label substitution, and weakening in $\mathbf{L}_\Sigma(\mathcal{A})$ (`lcalc_botR_hp_admiss`, `lcalc_subst_hp_admiss`, `lcalc_wk_hp_admiss`). |
| `LabeledInvertibility.lean` | Height-preserving invertibility of $(\lor_l)$, $(\land_l)$, $(\supset_l)$ (right premise), $([x]_l)$, $(d_x)$, $(i^s_x)$, $(c_x)$, and $(\langle x \rangle_l)$ in $\mathbf{L}_\Sigma(\mathcal{A})$. |
| `LabeledContraction.lean` | Height-preserving admissibility of relational contraction $(c_{\mathcal{R}})$ and labeled-formula contraction $(c_{\mathcal{F}})$ (`lcalc_ctrRel_hp_admiss`, `lcalc_ctrForm_hp_admiss`). |
| `LabeledCutElimination.lean` | Syntactic admissibility of $(\mathrm{cut})$ in $\mathbf{L}_\Sigma(\mathcal{A})$ (`lcalc_cut_admiss`, `lcalc_cut_same`) by nested lexicographic induction on cut-formula complexity and derivation height. |
| `LabeledCompleteness.lean` | Simulation of $\mathcal{H}\mathsf{IK_m}(\Sigma, \mathcal{A})$ in $\mathbf{L}_\Sigma(\mathcal{A})$ (`lcalc_of_ikmThm`) and empty-antecedent soundness and completeness (`lcalc_empty_iff_valid`). |

### 3. Structural Refinement and Forest Completeness (Section 4)

| Module | Main Contents and Key Declarations |
| :--- | :--- |
| `StructuralRefinement.lean` | Elimination of $(i^s_x)$ and $(c_x)$ via propagation rules (`rcalc_of_lcalcAt`), converse simulation (`lcalc_of_rcalc`), syntactic equivalence of $\mathbf{L}_\Sigma(\mathcal{A})$ and $\mathbf{L}^*_\Sigma(\mathcal{A})$ (`rcalc_iff_lcalc`), formula completeness (`rcalc_empty_iff_valid`), and structural properties of $\mathbf{L}^*_\Sigma(\mathcal{A})$. |
| `ForestCompleteness.lean` | Characteristic formula encoding of relational-forest labeled sequents and strong sequent soundness and completeness on relational forests (`lcalcDeriv_iff_sequentValid_of_isRelForest`, `rcalcDeriv_iff_sequentValid_of_isRelForest`). |

### 4. Nested Sequent Calculi and Proof Translations (Section 5)

| Module | Main Contents and Key Declarations |
| :--- | :--- |
| `NestedSequent.lean` | Commutative monoid of antecedent nested sequents (`LHSSeq`), single-output full nested sequents (`FullSeq`), contexts and $\bot$-pruning (`OutputCtx`, `InputCtx`, `prune`), labeled tree sequents (`IsRelTree`, `IsLabeledTreeSeq`), nested propagation graphs (`NestedPropGraph`), the nested calculus $\mathbf{N}^*_\Sigma(\mathcal{A})$ (`NCalcDerivAt`, `NCalcDeriv`), and translations $\mathfrak{L}_w$ and $\mathfrak{N}_w$ (`toLabeledTree`, `toNestedSeq`). |
| `NestedTranslation.lean` | Round-trip translation identities (`toNestedSeq_toLabeledTree`, `exists_mapLabel_toLabeledTree_toNestedSeq`), fixed-root labeled tree derivations (`RCalcTreeDerivAt`), disconnected-$(d_x)$ counterexamples (`lemma11_disconnected_serD_counterexample`, `lemma11_disconnected_serD_counterexample_nat`), and disconnected-component pruning (`rcalcTreeDerivLe_of_derivAt`, `rcalcTreeDerivAt_of_no_ser`). |
| `NestedEquivalence.lean` | Relational witness correspondence (`RelatesNestedTree`), bidirectional proof translation between $\mathbf{L}^*_\Sigma(\mathcal{A})$ and $\mathbf{N}^*_\Sigma(\mathcal{A})$ (`rcalcDeriv_iff_ncalcDeriv_toNestedSeq`, `ncalcDeriv_iff_rcalcDeriv_toLabeledTree`), and soundness and completeness of $\mathbf{N}^*_\Sigma(\mathcal{A})$ (`ncalcFormulaDeriv_iff_valid`, `ncalcFormulaDeriv_iff_ikmThm`). |
| `NestedStructural.lean` | Height-preserving structural lemmas in $\mathbf{L}^*_\Sigma(\mathcal{A})$ (`rcalc_botR_hp_admiss`, `rcalc_wk_hp_admiss`, `rcalc_ctrRel_hp_admiss`, `rcalc_ctrForm_hp_admiss`) and height-nonincreasing translation `ncalcDerivAt_to_rcalcDerivLe`. |
| `NestedProperties.lean` | Height-preserving admissibility of $(\bot_r)$, $(n)$, $(w)$, off-spine and spine medial $(m)$, and contraction $(c)$, together with height-preserving invertibility of $(\lor_l)$, $(\land_l)$, $(\langle x \rangle_l)$, $(p_{[x]})$, and $(\supset_l)$ (right premise) in $\mathbf{N}^*_\Sigma(\mathcal{A})$ (`nested_properties`). |

### 5. Conservativity and General Undecidability (Sections 6.1–6.2)

| Module | Main Contents and Key Declarations |
| :--- | :--- |
| `ModalLogic.lean` | Intuitionistic mono-modal formulas (`ModalFormula`), Horn–Scott–Lemmon axioms and $\mathcal{H}\mathsf{IK}(\mathcal{B})$ (`IKModalThm`), necessity of (F2) for Fischer Servi axioms (`f2_indispensable_threeWorld_example`), canonical completeness of $\mathsf{IK}(\mathcal{B})$ (`ikModalThm_iff_ikmThm_liftModalAxioms`), and the mono-modal nested calculus $\mathsf{NIK}(\mathcal{B})$ (`NIKDerivAt`, `pruneNonX`). |
| `Conservativity.lean` | $x$-extensions and grammar-preserving $x$-extensions (`IsXExtension`, `IsGrammarPreservingXExtension`, `IsXConservativeExtension`), unconstrained $x$-extension counterexamples (`separation_unconstrained_counterexample`, `separation_unconstrained_counterexample_nat`), nested separation (`ncalcFormulaDeriv_iff_nikFormulaDeriv`), soundness and completeness of $\mathsf{NIK}(\mathcal{B})$ (`nikFormulaDeriv_iff_ikModalThm`), conservativity of $\mathsf{IK_m}(\Sigma, \mathcal{A})$ over $\mathsf{IK}(\mathcal{B})$ (`ikm_conservative_over_ikModal`), and conservativity of Ewald's $\mathsf{IKt}$ over $\mathsf{IK}$ (`ewald_ikt_conservative_over_ik`). |
| `ClassicalGrammar.lean` | Negation-normal-form classical grammar formulas (`ClassicalFormula`), Hilbert calculi $\mathcal{H}\mathsf{K_m}(\Sigma, \mathcal{A})$ (`KmThm`), classical Kripke models (`ClassicalModel`, `ClassicalValid`), one-sided labeled calculus $\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$ (`CCalcDerivAt`), soundness, and modal double-negation translation (`Formula.ddn`, `ClassicalFormula.ddn`, `ccalcDeriv_neg_ddnClassical`). |
| `ClassicalCompleteness.lean` | Grammar coincidence (`classicalGrammar_eq_grammar`), syntactic cut admissibility and contraction in $\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$ (`ccalc_cut`, `ccalc_ctrForm`), and canonical maximal-consistent-set completeness (`kmThm_iff_classicalValid`, `kmThm_iff_ccalcDeriv`). |
| `IntuitionisticReduction.lean` | Sequent-level modal double-negation translations between $\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$ and $\mathbf{L}^*_\Sigma(\mathcal{A})$ (`rcalcDeriv_neg_neg_ddn`, `rcalcDeriv_bot_of_ccalcDeriv`, `ccalcDeriv_of_rcalcDeriv`) and faithful reduction $A \in \mathsf{K_m}(\Sigma, \mathcal{A}) \iff A^\mathrm{N} \in \mathsf{IK_m}(\Sigma, \mathcal{A})$ (`kmThm_iff_ikmThm_ddn`, `classicalValid_iff_valid_ddn`). |
| `TMComputationCFG.lean` | Fixed finite universal Post-Turing machine `TM0` with undecidable even-step halting (`undec_even_cfgStep_undecidable`) and context-free grammars encoding forward-reversed and reversed-forward single-step computation transitions (`undecProds`, `UndecDerives`, `undecDerives_evenTop_iff`, `undecDerives_oddTop_iff`). |
| `Undecidability.lean` | Free word model intersection proof of classical grammar-logic undecidability (`classical_fixed_logic_undecidable`, `classical_general_valid_undecidable`), primitive-recursive Gödel coding (`instPrimcodableClassicalFormula`, `instPrimcodableFormula`, `primrec_classicalFormula_ddn`), and fixed-logic and general undecidability of intuitionistic grammar logics (`intuitionistic_fixed_logic_undecidable`, `intuitionistic_general_thm_undecidable`, `intuitionistic_general_valid_undecidable`). |

### 6. Simple Grammar Logics, Proof Search, and Decidability (Section 6.3 & Appendix A)

| Module | Main Contents and Key Declarations |
| :--- | :--- |
| `Decidability.lean` | Simple intuitionistic grammar logics (`IsSimpleAxiom`, `IsSimpleGrammarLogic`), length-$\le 1$ grammar characterization (`charLang_simple_length_le_one`, `hasPropPath_simple_iff`), simplified propagation rules (`rcalc_reflDia`, `rcalc_reflBox`, `rcalc_propDia₁`, `rcalc_propDia₂`, `rcalc_propBox₁`, `rcalc_propBox₂`), modal depth, subformulae, and $\mathcal{R}$-extensions (`RelExt`, `RelExt.depth_eq_of_rels_eq`). |
| `DecidabilityBounded.lean` | Depth-bounded restrictions of $\mathcal{R}$-extensions (`RelExt.boundedRestr`), bounded sequents (`IsBoundedSeq`), size-indexed pseudo-derivations and bounded derivations (`PseudoDeriv`, `BoundedPseudoDeriv`, `BoundedDerivAt`), and isolated relational-component elimination (`pseudoDeriv_drop_isolated`). |
| `DecidabilityLemma1.lean` | Transformation of arbitrary derivations in simple intuitionistic grammar logics into bounded derivations (`appendix_lemma1_aux`, `appendix_lemma1`, `exists_boundedDeriv_of_rcalcDeriv`). |
| `DecidabilityQuasiOrder.lean` | Sequent morphisms (`IsSeqMorphism`), pre-order $\preceq$ (`BoundedLe`), equivalence $\cong$ (`BoundedEquiv`), hereditarily finite subtree codes (`SubtreeCode`, `BoundedCode`), finite quotient theorem (`boundedEquiv_finite_quotient`), and explicit cardinality bound (`boundedCodeCardBound`, `exists_boundedEquiv_of_length_gt`). |
| `DecidabilityStruct.lean` | Depth monotonicity along sequent morphisms (`depth_map_le_of_isSeqMorphism`) and size-preserving non-base label swapping on bounded derivations (`boundedDerivAt_swap_nonbase`). |
| `DecidabilityInvert.lean` | Unified size-nonincreasing bounded left-invertibility (`LeftInvertMode`, `bounded_left_invert_lt`) for $(\lor_l)$, $(\land_l)$, $(\supset_l)$ (right premise), and $(\langle x \rangle_l)$. |
| `DecidabilityLemma3.lean` | Size-nonincreasing monotonicity of bounded derivability along the sequent pre-order $\Lambda_1 \preceq \Lambda_2$ (`boundedDerivAt_of_boundedLe`). |
| `DecidabilityIrredundant.lean` | Irredundant bounded derivations (`IrredundantDerivUnder`, `IrredundantDeriv`), extraction of irredundant derivations (`exists_irredundantDeriv_of_rcalcDeriv`), branch-height upper bound (`irredundantDeriv_height_lt`), and height-preserving non-base label swapping (`irredundantDerivUnder_swap_nonbase`). |
| `DecidabilitySearchCore.lean` | Concrete `List`-backed sequent states (`SeqState`) and zero-axiom computable decision procedures for simple propagation paths (`hasPropPathBool`) and the sequent pre-order $\preceq$ (`decideBoundedLeBool`), plus `searchHeightBound`. |
| `DecidabilitySearchEngine.lean` | Zero-axiom bounded irredundant proof-search engine `searchIrredBool` and its soundness and completeness (`searchIrredBool_sound`, `searchIrredBool_complete`). |
| `DecidabilityProofSearch.lean` | Top-level zero-axiom decision procedures and constructive `Decidable` instances for $\mathbf{L}^*_\Sigma(\mathcal{A})$-derivability, relational-forest sequent validity, formula validity, and Hilbert theoremhood in simple intuitionistic grammar logics (`decideSeqStateBool`, `decideRCalcBool`, `decideValidBool`, `decidableSequentValidSimple`, `decidableValidSimple`, `decidableIKmThmSimple`). |

## Statement Refinements and Formalization Notes

During formalization, three subtle hypothesis refinements in intermediate or relational sequent statements were identified, accompanied by explicit machine-checked counterexamples to the unrefined formulations and sharp repaired theorems preserving all main results of the paper; full details are given in [Formalization Notes](#formalization-notes):

1. **Forest acyclicity for general labeled-sequent soundness**: General sequent soundness of $\mathbf{L}_\Sigma(\mathcal{A})$ and $\mathbf{L}^*_\Sigma(\mathcal{A})$ requires the relational antecedent $\mathcal{R}$ to be acyclic (`IsRelForest Λ.rels`), because $(\supset_r)$ lifts a single world $I(w) \le u$ along $\mathcal{R}$ via (F1) and (F2) and can encounter conflicting world assignments around a relational cycle (`cyclic_sequent_counterexample_poly`, `cyclic_sequent_counterexample_nat`). Both calculi are proved sound and strongly complete on all relational forests (`lcalcDeriv_iff_sequentValid_of_isRelForest`, `rcalcDeriv_iff_sequentValid_of_isRelForest`), which includes all empty-antecedent formula sequents $\vdash w : A$ and all labeled tree sequents.
2. **Disconnected $(d_x)$ steps in labeled tree derivations**: When seriality $(D_x) \in \mathcal{A}$, a bottom-up application of $(d_x)$ to a labeled tree sequent only requires the target label $u$ to be fresh, allowing the source label $w$ to be chosen outside the sequent's labels and producing a disconnected two-component forest (`lemma11_disconnected_serD_counterexample`, `lemma11_disconnected_serD_counterexample_nat`). Pruning disconnected components transforms any $\mathbf{L}^*_\Sigma(\mathcal{A})$ derivation of a labeled tree sequent into a fixed-root labeled tree derivation without increasing height (`rcalcTreeDerivLe_of_derivAt`), and exact height preservation holds whenever $\mathcal{A}$ contains no seriality axioms (`rcalcTreeDerivAt_of_no_ser`).
3. **Grammar-preserving $x$-extensions for modal separation and conservativity**: The syntactic condition `IsXExtension` constrains $(D_x)$ and Horn–Scott–Lemmon axioms $(I^{\overline{x}^n x^k}_x)$ in $\mathcal{A}$ while leaving non-HSL path axioms with head $x$ or $\overline{x}$ (such as $I^{x\overline{x}}_x$) and backward seriality $(D_{\overline{x}})$ unconstrained (`separation_unconstrained_counterexample`, `separation_unconstrained_counterexample_nat`). Strengthening the condition to `IsGrammarPreservingXExtension` ($(D_{\overline{x}}) \notin \mathcal{A}$ and $L_{g(\mathcal{A})}(x) = L_{g(\mathcal{B})}(x)$, which holds for `liftModalAxioms x ℬ`, for $\mathcal{A} = \mathcal{B} = \emptyset$, and whenever extra path axioms avoid heads $x, \overline{x}$) yields the full separation and conservativity theorems (`ncalcFormulaDeriv_iff_nikFormulaDeriv`, `ikm_conservative_over_ikModal`, `ewald_ikt_conservative_over_ik`).
