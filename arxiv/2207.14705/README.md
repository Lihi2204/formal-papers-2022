# Carnap's Problem for Intuitionistic Propositional Logic

Formalization in Lean 4 (`v4.36.0`) of Haotian Tong and Dag Westerståhl, *"Carnap's problem for intuitionistic propositional logic"*, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Carnap's problem for intuitionistic propositional logic*
- **Author(s)**: Haotian Tong, Dag Westerståhl
- **Copyright**: Copyright © 2022 Haotian Tong, Dag Westerståhl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.14705v3 (`arXiv:2207.14705v3`, submitted 2022-07-29, revised 2022-12-25); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all formal definitions, propositions, lemmas, theorems, corollaries, and countermodels in Sections 2–4 of `Carnap_s_Problem_for_IL.tex` (`arXiv:2207.14705v3`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s. Section 5 of the preprint consists of philosophical commentary and open questions and is not formalized.

1. **Possible-Worlds & Nuclear Semantics (Sections 2.1–2.2)**:
   - Intuitionistic interpretations over posets (`IntuitionisticInterpretation`), compositional evaluation in upward-closed sets, and consequence consistency (`IntuitionisticInterpretation.ConsistentWith`).
   - Nuclear interpretations (`NuclearInterpretation`) over sublocales of `j`-fixed upsets for a nucleus `j : Nucleus (OrderDual (UpperSet X))`, standard nuclear semantics (`standardNuclearInterpretation`), and soundness (`standardNuclearInterpretation_consistentWith_intProvable`).
   - Concrete instances: Kripke semantics (`kripkeNucleus`), Beth semantics (`bethNucleus`, maximal-chain Zorn characterization `mem_bethNucleus_iff_maximalChain`, and strict separation `kripkeNucleus_lt_bethNucleus_forkPoset` on `Order.ForkPoset`), Dragalin semantics (`DragalinFrame`, `dragalinNucleus`), and Stone–Tarski topological semantics (`TopoInterpretation`, Dragalin's poset `NonemptyOpen` of nonempty open sets under reverse inclusion, dense nucleus `dragalinTopoNucleus`, fixpoint characterization, and locale isomorphism `dragalinTopoIso`).

2. **Carnap Categoricity & Holliday's Counterexample (Section 3)**:
   - Uniqueness of the standard nuclear interpretation consistent with intuitionistic propositional consequence (`carnapCategorical_nuclear` over `ℕ`, `carnapCategorical_nuclear_infinite` over `[Infinite P]`, and variable-count sharpness `not_carnapCategorical_empty_vars`).
   - Immediate corollaries for Kripke (`carnapCategorical_kripke`), Beth (`carnapCategorical_beth`), Dragalin (`carnapCategorical_dragalin`), and topological semantics (`carnapCategorical_topological`), as well as classical possible-worlds semantics on `Set W` (`carnapCategorical_classicalWorld`) and classical two-valued truth-table semantics on `Bool` (`carnapCategorical_bool`).
   - Holliday's regular-open topological counterexample (`HollidayCounterexample.lean`), proving that theorem-validity alone (`eval_hollidayTopo_eq_top_of_intProvable`) does not force consistency with intuitionistic consequence (`hollidayTopo_mp_counterexample`, `not_consistentWith_hollidayTopo_of_exists_dense_ne_top`) or equality with the standard topological interpretation (`hollidayTopoInterpretation_ne_standard_of_exists_nonregular`).

3. **Algebraic Semantics & Dummett Algebras (Section 4)**:
   - Algebraic interpretations (`AlgebraicInterpretation`, `AlgebraicInterpretation.ofHeytingAlgebra`, `AlgebraicInterpretation.ofBooleanAlgebra`), inequality-based consistency for finite and arbitrary premise sets (`ConsistentWith`, `ConsistentWithSet`), and syntactic compactness equivalence.
   - Algebraic Carnap categoricity showing that any algebraic interpretation consistent with intuitionistic consequence is a Heyting algebra (`algebraicCategoricity_ipc`), and any algebraic interpretation consistent with classical consequence is a Boolean algebra (`algebraicCategoricity_cpc`).
   - Dummett algebras `dummettAlgebra j` (`a →_j b = a ⇨ j b`), proving validity of all intuitionistic theorems (`eval_dummettAlgebra_eq_one_of_intProvable`) alongside a `Fin 3` countermodel (`not_isHeytingAlgebra_dummettAlgebra_fin3`, `not_consistentWith_dummettAlgebra_fin3`).

## Module Correspondence

| Source Location | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2.1 (Definitions 2.1–2.2) | `Papers/arxiv_2207_14705/NuclearSemantics.lean` | `IntuitionisticInterpretation`, `NuclearInterpretation`, `standardNuclearInterpretation`, `standardNuclearInterpretation_consistentWith_intProvable` |
| Section 2.2 (Examples 2.3–2.5, Definition 2.6) | `Papers/arxiv_2207_14705/NuclearSemantics.lean` | `kripkeNucleus`, `bethNucleus`, `mem_bethNucleus_iff_maximalChain`, `DragalinFrame`, `dragalinNucleus`, `kripkeNucleus_lt_bethNucleus_forkPoset` |
| Section 2.2 (Example 2.7, Theorem 2.8, Lemma 2.9) | `Papers/arxiv_2207_14705/TopologicalSemantics.lean` | `TopoInterpretation`, `standardTopoInterpretation`, `NonemptyOpen`, `dragalinTopoNucleus`, `dragalinTopoIso`, `standardNuclear_dragalinTopo_*`, `TopoInterpretation.toNuclear` |
| Section 3 (Definition 3.1, Theorem 3.2, Corollary 3.3, Remark 3.4) | `Papers/arxiv_2207_14705/NuclearCategoricity.lean` | `carnapCategorical_nuclear`, `carnapCategorical_kripke`, `carnapCategorical_beth`, `carnapCategorical_dragalin`, `carnapCategorical_classicalWorld`, `carnapCategorical_bool` |
| Section 3 (Corollary 3.3 topological, Alexandroff bridge) | `Papers/arxiv_2207_14705/TopologicalCategoricity.lean` | `carnapCategorical_topological`, `standardTopoInterpretation_consistentWith_intProvable`, `TopoInterpretation.toNegTopo`, `alexandroffTopology`, `kripkeToAlexandroffTopo` |
| Section 3 (Example 3.5) | `Papers/arxiv_2207_14705/HollidayCounterexample.lean` | `NegTopoInterpretation`, `hollidayTopoInterpretation`, `NegIntFormula.hollidayTrans`, `classicValid_iff_intProvable_hollidayTrans`, `eval_hollidayTopo_eq_top_of_intProvable`, `hollidayTopo_mp_counterexample`, `not_consistentWith_hollidayTopo_real` |
| Section 4 (Definitions 4.1–4.2, Theorem 4.3, Remark 4.4) | `Papers/arxiv_2207_14705/AlgebraicSemantics.lean` | `AlgebraicInterpretation`, `AlgebraicInterpretation.ConsistentWith`, `algebraicCategoricity_ipc`, `algebraicCategoricity_cpc`, `dummettAlgebra`, `not_consistentWith_dummettAlgebra_fin3` |
| Umbrella export | `Papers/arxiv_2207_14705.lean` | Exports all six modules under `Papers.arxiv_2207_14705` |

## Formalization Notes

Three minor discrepancies were identified in Example 3.5 (Section 3) of Haotian Tong and Dag Westerståhl, *"Carnap's problem for intuitionistic propositional logic"*, `arXiv:2207.14705v3` (submitted 2022-07-29, revised 2022-12-25), and are documented below with compiling Lean counterexamples and sharp formalized statements.

---

### 1. Implication Clause in Holliday's Topological Interpretation (Example 3.5, clause (8c))

- **Compiled source statement**: In (8c), the topological implication operation is printed as
  $$I^{\Omega(X)}(\to)(U, V) = I^{\Omega(X)}(\neg)(I^{\Omega(X)}(\land)(I^{\Omega(X)}(\neg)(U), V)),$$
  applying $I^{\Omega(X)}(\neg)$ to the antecedent $U$ rather than the consequent $V$.
- **Mathematical discrepancy**: With $I^{\Omega(X)}(\neg)$ on $U$ instead of $V$, the clause evaluates to $\mathit{int}(X - (\mathit{int}(X - \mathit{int}(\mathit{cl}(U))) \cap \mathit{int}(\mathit{cl}(V))))$ (corresponding to converse implication $\neg(\neg U \land V)$ rather than material implication $\neg(U \land \neg V)$). Consequently, the negative-translation identity (11) ($[\![\varphi]\!]^{I^{\Omega(X)}}_v = [\![g(\varphi)]\!]^{I^{\Omega(X)}_{\mathrm{st}}}_v$) fails, and intuitionistic theorems such as $p_0 \to (p_1 \to p_0)$ do not evaluate to $X$ under all valuations.
- **Lean counterexample**: `literalWes3cImp`, `literalWes3cInterpretation`, and `erratum_wes3c_counterexample` in `Papers/arxiv_2207_14705/HollidayCounterexample.lean` construct the literal interpretation on `Fin 2` equipped with the discrete topology and show that for $\varphi = p_0 \to (p_1 \to p_0)$ (provable from $\emptyset$ by `IntProvable.axI1`) and $v(p_0) = \emptyset$, $v(p_1) = X$, the literal interpretation evaluates $\varphi$ to $\emptyset \neq X$.
- **Formalized statement**: `hollidayTopoInterpretation` defines $I^{\Omega(X)}(\to)(U, V) = I^{\Omega(X)}(\neg)(I^{\Omega(X)}(\land)(U, I^{\Omega(X)}(\neg)(V)))$, matching the prose ("$\to$ and $\lor$ are defined classically from $\land$ and $\neg$") and (9d). Under this definition, `eval_hollidayTopo_eq_eval_standard_hollidayTrans` (identity (11)) and `eval_hollidayTopo_eq_top_of_intProvable` hold for every topological space $X$.

---

### 2. Unbound Formula Variable in the Negative Translation (Example 3.5, clause (9c))

- **Compiled source statement**: In (9c), the negation clause of the negative translation $g$ is printed as
  $$g(\neg \varphi) = \neg\neg\neg g(\psi),$$
  writing $\psi$ instead of $\varphi$ on the right-hand side.
- **Mathematical discrepancy**: Because $\psi$ is not bound on the left-hand side, substituting an arbitrary formula $\psi \neq \varphi$ breaks both classical adequacy ((10), $\models_{\mathsf{CPC}} \chi \iff \vdash_{\mathsf{IPC}} g(\chi)$) and the semantic equivalence (11).
- **Lean counterexample**: `literalWes4cTrans` and `erratum_wes4c_counterexample` in `Papers/arxiv_2207_14705/TopologicalCategoricity.lean` fix $\psi = p_1$ in the negation clause and show that $\varphi = \neg(p_0 \land \neg p_0)$ is classically valid (`NegIntFormula.ClassicValid`) whereas its literal translation is not intuitionistically provable.
- **Formalized statement**: `NegIntFormula.hollidayTrans` defines $g(\neg \varphi) = \neg\neg\neg g(\varphi)$, under which `classicValid_iff_intProvable_hollidayTrans` ((10)) and `eval_hollidayTopo_eq_eval_standard_hollidayTrans` ((11)) hold.

---

### 3. Unqualified Non-Standardness Claim Across Arbitrary Topological Spaces (Example 3.5(b))

- **Compiled source statement**: Example 3.5 opens with: *"Let $\Omega(X)$ be any topological space. We will define a topological interpretation $I^{\Omega(X)}$ ... such that (a) if $\vdash_{\mathsf{IPC}}\varphi$ then for all valuations $v$ on $\Omega(X)$, $[\![\varphi]\!]^{I^{\Omega(X)}}_v = X$, but (b) $I^{\Omega(X)}\neq I^{\Omega(X)}_{\mathrm{st}}$."*
- **Mathematical discrepancy**: When $(X, \Omega(X))$ is extremally disconnected (in particular, any discrete space or indiscrete space), every open subset $U \in \Omega(X)$ is regular open ($\mathit{int}(\mathit{cl}(U)) = U$). On every such space, Holliday's interpretation coincides identically with the standard topological interpretation ($I^{\Omega(X)} = I^{\Omega(X)}_{\mathrm{st}}$). Later in Example 3.5, the authors note the intended condition ("just find a space with open sets $U,V$ such that $\mathit{int}(\mathit{cl}(U)) \cap \mathit{int}(\mathit{cl}(V)) \neq U\cap V$").
- **Lean counterexamples**: `erratum_ex28b_discrete_counterexample` (on `Fin 2` with the discrete topology) and `erratum_ex28b_indiscrete_counterexample` (on `Fin 2` with the indiscrete topology) in `Papers/arxiv_2207_14705/HollidayCounterexample.lean` prove `hollidayTopoInterpretation (Fin 2) = standardNegTopoInterpretation (Fin 2)` in both topologies.
- **Formalized statement**: `hollidayTopoInterpretation_ne_standard_of_exists_nonregular` formalizes the exact hypothesis that $(X, \Omega(X))$ contains at least one non-regular open set ($\exists U \in \Omega(X),\, \mathit{int}(\mathit{cl}(U)) \neq U$), instantiated on Euclidean $\mathbb{R}$ (`hollidayTopoInterpretation_real_ne_standard`) and on the two-point Alexandroff poset (`hollidayKripkeInterpretation_fin2_ne_standard`).
