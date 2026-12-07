# Carnap's Problem for Intuitionistic Propositional Logic

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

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

This formalization covers all formal definitions, propositions, lemmas, theorems, corollaries, facts, and countermodels in Sections 2–4 and Section 5.2(1) of `Carnap_s_Problem_for_IL.tex` (`arXiv:2207.14705v3`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s. Section 5.1 and Section 5.2(2–5) consist of philosophical commentary and open questions.

1. **Possible-Worlds & Nuclear Semantics (Sections 2.1–2.2)**:
   - Intuitionistic interpretations over posets (`IntuitionisticInterpretation`), compositional evaluation in upward-closed sets, and consequence consistency (`IntuitionisticInterpretation.ConsistentWith`).
   - Nuclear interpretations (`NuclearInterpretation`) over sublocales of `j`-fixed upsets for a nucleus `j : Nucleus (OrderDual (UpperSet X))`, standard nuclear semantics (`standardNuclearInterpretation`), and soundness (`standardNuclearInterpretation_consistentWith_intProvable`).
   - Concrete instances: Kripke semantics (`kripkeNucleus`), Beth semantics (`bethNucleus`, maximal-chain Zorn characterization `mem_bethNucleus_iff_maximalChain`, and strict separation `kripkeNucleus_lt_bethNucleus_forkPoset` on `Order.ForkPoset`), Dragalin semantics (`DragalinFrame`, `dragalinNucleus`), and Stone–Tarski topological semantics (`TopoInterpretation`, Dragalin's poset `NonemptyOpen` of nonempty open sets under reverse inclusion, dense nucleus `dragalinTopoNucleus`, fixpoint characterization, and locale isomorphism `dragalinTopoIso`).

2. **Carnap Categoricity & Holliday's Counterexample (Section 3)**:
   - Uniqueness of the standard nuclear interpretation consistent with intuitionistic propositional consequence (`carnapCategorical_nuclear` over `ℕ`, `carnapCategorical_nuclear_infinite` over `[Infinite P]`, and variable-count sharpness `not_carnapCategorical_empty_vars`).
   - Immediate corollaries for Kripke (`carnapCategorical_kripke`), Beth (`carnapCategorical_beth`), Dragalin (`carnapCategorical_dragalin`), and topological semantics (`carnapCategorical_topological`), as well as classical possible-worlds semantics on `Set W` (`carnapCategorical_classicalWorld`) and classical two-valued truth-table semantics on `Bool` (`carnapCategorical_bool`).
   - Holliday's regular-open topological counterexample (`HollidayCounterexample.lean`), proving that theorem-validity alone (`eval_hollidayTopo_eq_top_of_intProvable`) does not force consistency with intuitionistic consequence (`hollidayTopo_mp_counterexample`, `not_consistentWith_hollidayTopo_of_exists_dense_ne_top`) or equality with the standard topological interpretation (`hollidayTopoInterpretation_ne_standard_of_exists_nonregular`).

3. **Algebraic Semantics & Dummett Algebras (Section 4)**:
   - Algebraic interpretations (`AlgebraicInterpretation`, `AlgebraicInterpretation.ofHeytingAlgebra`, `AlgebraicInterpretation.ofBooleanAlgebra`), inequality-based consistency for finite and arbitrary premise sets (`ConsistentWith`, `ConsistentWithSet`), syntactic compactness equivalence, and the full primitive-`⊤` `{0, 1, ∧, ∨, →}` syntax (`AlgIntFormula`, `AlgebraicInterpretation.evalAlg`, `ConsistentWithAlg`, `consistentWithAlg_iff_consistentWith_intProvable`, addressing Footnote 7 directly).
   - Algebraic Carnap categoricity showing that any algebraic interpretation consistent with intuitionistic consequence is a Heyting algebra (`algebraicCategoricity_ipc`, `algebraicCategoricity_ipc_iff`, `algebraicCategoricity_alg_ipc_iff`), and any algebraic interpretation consistent with classical consequence is a Boolean algebra (`algebraicCategoricity_cpc`, `algebraicCategoricity_cpc_iff`, `algebraicCategoricity_alg_cpc_iff`).
   - Dummett algebras `dummettAlgebra j` on carrier `H` (`0_j = j ⊥`, `1_j = ⊤`, `a ∧_j b = a ⊓ b`, `a ∨_j b = j (a ⊔ b)`, `a →_j b = a ⇨ j b`), proving validity of all intuitionistic theorems (`eval_dummettAlgebra_eq_one_of_intProvable`, `evalAlg_dummettAlgebra_eq_one_of_intProvable`) alongside a `Fin 3` countermodel (`not_isHeytingAlgebra_dummettAlgebra_fin3`, `not_consistentWith_dummettAlgebra_fin3`, `not_consistentWithAlg_dummettAlgebra_fin3`).

4. **Sublogic Fragments & Kripke Non-Categoricity (Section 5.2)**:
   - Parameterized fragment languages `L_Φ` and natural deduction `⊢_Φ` for `Φ ⊆ {¬, ∧, ∨, →}` (`Connective`, `FragFormula`, `FragProvable`), syntactic compactness (`FragProvable.iff_exists_finset_subset`), and empty-signature reduction (`fragProvable_empty_iff`).
   - Algebraic categoricity for `{∧, ∨}` (`fact5_1a`, `fact5_1a_of_infinite`, `not_fragProvable_empty_andOr`, `linearOrder_consistentWith_andOr`), `{¬, ∧, ∨}` (`PseudoComplementedDistribLattice`, `fact5_1b`, `fact5_1b_of_infinite` for nonempty carriers), and `{∨}` (`OrAlgInterpretation`, `algCategoricity_or`, `algCategoricity_or_of_infinite`, syntactic characterization `orProvable_iff_exists_varSet_subset`).
   - Kripke categoricity of `⊢_∧` (`AndKripkeInterpretation`, `carnapCategorical_kripke_and`), and Kripke non-categoricity of `⊢_∨` (`not_carnapCategorical_kripke_or` via `fin3OrKripkeInterpretation` on `Fin 3`, together with the nuclear-frame analysis `erratum_fact52_or_nucleus_counterexample` and `nucleusOrEval_consistentWith`) and of `⊢_¬` (`not_carnapCategorical_kripke_neg` via the Hilbert calculus `NegHilbert`, repaired normal-form characterization `NegChar`, `fragProvable_neg_iff_negHilbert`, `fragProvable_neg_iff_negChar`, and the 4-element poset `FourNegWorld` with `fourNegKripkeInterpretation`).

## Module Correspondence

| Source Location | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2.1 (Definitions 2.1–2.2) | `Papers/arxiv_2207_14705/NuclearSemantics.lean` | `IntuitionisticInterpretation`, `NuclearInterpretation`, `standardNuclearInterpretation`, `standardNuclearInterpretation_consistentWith_intProvable` |
| Section 2.2 (Examples 2.3–2.5, Definition 2.6) | `Papers/arxiv_2207_14705/NuclearSemantics.lean` | `kripkeNucleus`, `bethNucleus`, `mem_bethNucleus_iff_maximalChain`, `DragalinFrame`, `dragalinNucleus`, `kripkeNucleus_lt_bethNucleus_forkPoset` |
| Section 2.2 (Example 2.7, Theorem 2.8, Lemma 2.9) | `Papers/arxiv_2207_14705/TopologicalSemantics.lean` | `TopoInterpretation`, `standardTopoInterpretation`, `NonemptyOpen`, `dragalinTopoNucleus`, `dragalinTopoIso`, `standardNuclear_dragalinTopo_*`, `TopoInterpretation.toNuclear` |
| Section 3 (Definition 3.1, Theorem 3.2, Corollary 3.3, Remark 3.4) | `Papers/arxiv_2207_14705/NuclearCategoricity.lean` | `carnapCategorical_nuclear`, `carnapCategorical_kripke`, `carnapCategorical_beth`, `carnapCategorical_dragalin`, `carnapCategorical_classicalWorld`, `carnapCategorical_bool` |
| Section 3 (Corollary 3.3 topological, Alexandroff bridge) | `Papers/arxiv_2207_14705/TopologicalCategoricity.lean` | `carnapCategorical_topological`, `standardTopoInterpretation_consistentWith_intProvable`, `TopoInterpretation.toNegTopo`, `alexandroffTopology`, `kripkeToAlexandroffTopo` |
| Section 3 (Example 3.5) | `Papers/arxiv_2207_14705/HollidayCounterexample.lean` | `NegTopoInterpretation`, `hollidayTopoInterpretation`, `NegIntFormula.hollidayTrans`, `classicValid_iff_intProvable_hollidayTrans`, `eval_hollidayTopo_eq_top_of_intProvable`, `hollidayTopo_mp_counterexample`, `not_consistentWith_hollidayTopo_real` |
| Section 4 (Definitions 4.1–4.2, Footnote 7, Theorem 4.3, Remark 4.4) | `Papers/arxiv_2207_14705/AlgebraicSemantics.lean` | `AlgebraicInterpretation`, `AlgIntFormula`, `AlgebraicInterpretation.evalAlg`, `AlgebraicInterpretation.ConsistentWith`, `ConsistentWithAlg`, `algebraicCategoricity_ipc_iff`, `algebraicCategoricity_alg_ipc_iff`, `algebraicCategoricity_cpc_iff`, `dummettAlgebra`, `not_consistentWith_dummettAlgebra_fin3` |
| Section 5.2 (Sublogics `L_Φ`, Fact 5.1, eqs. (14)–(15)) | `Papers/arxiv_2207_14705/FragmentSemantics.lean` | `Connective`, `FragFormula`, `FragProvable`, `fragProvable_empty_iff`, `AndOrAlgInterpretation`, `fact5_1a`, `PseudoComplementedDistribLattice`, `fact5_1b`, `OrAlgInterpretation`, `algCategoricity_or`, `orProvable_iff_exists_varSet_subset` |
| Section 5.2 (`⊢_∧` categoricity, Fact 5.2, Hilbert rules, eqs. (17)–(19)) | `Papers/arxiv_2207_14705/FragmentNonCategoricity.lean` | `carnapCategorical_kripke_and`, `OrKripkeInterpretation`, `erratum_fact52_or_nucleus_counterexample`, `nucleusOrEval_consistentWith`, `fin3OrKripkeInterpretation`, `not_carnapCategorical_kripke_or`, `NegHilbert`, `NegChar`, `erratum_negChar_counterexample`, `FourNegWorld`, `fourNegKripkeInterpretation`, `not_carnapCategorical_kripke_neg` |

## Formalization Notes

Several minor discrepancies and conventions were identified in Haotian Tong and Dag Westerståhl, *"Carnap's problem for intuitionistic propositional logic"*, `arXiv:2207.14705v3` (submitted 2022-07-29, revised 2022-12-25) — three in Example 3.5 (Section 3), two in Section 4, and three in Section 5.2 — and are documented below. (We also note that Fact 5.1(b) carries an explicit `[Nonempty A]` hypothesis because the signature $\{\neg, \land, \lor\}$ has no nullary constants, so an empty carrier would vacuously satisfy consistency without being a bounded lattice.)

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
- **Mathematical discrepancy**: Whenever every open subset of $(X, \Omega(X))$ is closed (clopen)—equivalently, whenever $\Omega(X)$ is a Boolean algebra (locally indiscrete / partition topologies, including every discrete and every indiscrete space)—every open subset $U \in \Omega(X)$ is regular open ($\mathit{int}(\mathit{cl}(U)) = U$). On every such space, Holliday's interpretation coincides identically with the standard topological interpretation ($I^{\Omega(X)} = I^{\Omega(X)}_{\mathrm{st}}$). Later in Example 3.5, the authors note the intended condition ("just find a space with open sets $U,V$ such that $\mathit{int}(\mathit{cl}(U)) \cap \mathit{int}(\mathit{cl}(V)) \neq U\cap V$").
- **Lean counterexamples**: `erratum_ex28b_discrete_counterexample` (on `Fin 2` with the discrete topology) and `erratum_ex28b_indiscrete_counterexample` (on `Fin 2` with the indiscrete topology) in `Papers/arxiv_2207_14705/HollidayCounterexample.lean` prove `hollidayTopoInterpretation (Fin 2) = standardNegTopoInterpretation (Fin 2)` in both topologies.
- **Formalized statement**: `hollidayTopoInterpretation_ne_standard_of_exists_nonregular` formalizes the exact hypothesis that $(X, \Omega(X))$ contains at least one non-regular open set ($\exists U \in \Omega(X),\, \mathit{int}(\mathit{cl}(U)) \neq U$), instantiated on Euclidean $\mathbb{R}$ (`hollidayTopoInterpretation_real_ne_standard`) and on the two-point Alexandroff poset (`hollidayKripkeInterpretation_fin2_ne_standard`).

---

### 4. Literal $j(U \cup V)$ Construction Under Kripke Atomic Evaluation (Section 5.2, Fact 5.2 proof)

- **Compiled source statement**: In the proof outline for Fact 5.2, the authors take any poset $\mathcal{F}$ with a non-identity nucleus $j$ on $\mathit{Up}(\mathcal{F})$ and state that setting $I^{\mathcal{F}}(\lor)(U, V) = j(U \cup V)$ yields a non-standard Kripke interpretation consistent with $\vdash_\lor$.
- **Mathematical discrepancy**: In a Kripke interpretation, atomic propositions evaluate directly to arbitrary upsets $v(p) \in \mathit{Up}(\mathcal{F})$ without applying $j$ ($I^{\mathcal{F},\mathit{at}} = \mathrm{id}$). Whenever $j \neq \mathrm{id}$, there is an upset $U \in \mathit{Up}(\mathcal{F})$ with $U \subsetneq j(U)$; under the valuation $v(p) = U$, the interpretation evaluates $p \lor p$ to $j(U \cup U) = j(U) \not\subseteq U = [\![p]\!]^{I^\mathcal{F}}_v$, falsifying the valid derivation $p \lor p \vdash_\lor p$.
- **Lean counterexample**: `erratum_fact52_or_nucleus_counterexample` in `Papers/arxiv_2207_14705/FragmentNonCategoricity.lean` proves that for *every* poset $X$ and *every* non-identity nucleus $j \neq \perp$, `nucleusOrKripkeInterpretation j` fails `ConsistentWith (FragProvable (Φ := phiOr))`.
- **Formalized statements**: Two sharp repairs are formalized in `Papers/arxiv_2207_14705/FragmentNonCategoricity.lean`: (a) `nucleusOrEval` and `nucleusOrEval_consistentWith` show that $j(U \cup V)$ *is* consistent with $\vdash_\lor$ over a nuclear frame where atoms evaluate to $j(v(p))$; and (b) `fin3OrKripkeInterpretation` on `Fin 3` (`0 < 1 < 2`) gives a genuine Kripke interpretation (`I^{at} = id`, via any join-semilattice operation extending $U \cup V$ in `orKripkeInterpretation_consistentWith_of_semilattice`) establishing `not_carnapCategorical_kripke_or`.

---

### 5. Missing $n_i = m = 0$ Case in the $\vdash_\neg$ Characterization (Section 5.2, Fact 5.2 proof, equation (17))

- **Compiled source statement**: Equation (17) states that $\neg^{n_1} p_1, \dots, \neg^{n_k} p_k \vdash_\neg \neg^m q$ iff either $\{\neg^{n_1} p_1, \dots, \neg^{n_k} p_k\}$ is contradictory, or there exists $i$ with $q = p_i$ and either ($n_i, m$ both odd) or ($n_i, m$ both even and $m \ge 2$).
- **Mathematical discrepancy**: Requiring $m \ge 2$ when $n_i$ and $m$ are both even excludes the atomic identity case $n_i = m = 0$, even though $p \vdash_\neg p$ holds for the non-contradictory premise set $\{p\}$.
- **Lean counterexample**: `erratum_negChar_counterexample` in `Papers/arxiv_2207_14705/FragmentNonCategoricity.lean` exhibits $\Gamma = \{p_0\}$, $\varphi = p_0$, proving `FragProvable Γ φ` while disproving the literal disjunction with $m \ge 2$.
- **Formalized statement**: `NegChar` repairs the parity condition to `n % 2 = φ.toNegPow.1 % 2 ∧ (φ.toNegPow.1 = 0 → n = 0)` (permitting $n_i = m = 0$ while still forbidding $\neg\neg p \vdash_\neg p$). `fragProvable_neg_iff_negChar` and `fragProvable_neg_iff_negHilbert` prove full equivalence with `FragProvable` unconditionally.

---

### 6. Carrier of the Dummett Algebra $D(H, j)$ (Section 4, Remark 4.4 / BH19 Definition 3.24)

- **Compiled source statement**: Remark 4.4 describes $D(H, j)$ as having the same signature as the Heyting algebra of fixpoints $H_j$ (where $0_j = j0$, $a \land_j b = a \land b$, $a \lor_j b = j(a \lor b)$, $a \to_j b = a \to b$), except that $a \to^j b =_{\text{def}} a \to jb$.
- **Mathematical clarification**: On the fixpoint carrier $H_j$, every element $b \in H_j$ satisfies $jb = b$, so $a \to jb = a \to b$ and $D(H, j)$ would coincide with the Heyting algebra $H_j$ itself, contradicting Remark 4.4's statement that Dummett algebras "need not be Heyting algebras". As defined in Bezhanishvili–Holliday (BH19, Definition 3.24), the carrier of $D(H, j)$ is the full Heyting algebra $H$ equipped with $0^j = j0$, $1^j = 1$, $a \land^j b = a \land b$, $a \lor^j b = j(a \lor b)$, and $a \to^j b = a \to jb$.
- **Formalized statement**: `dummettAlgebra j` in `Papers/arxiv_2207_14705/AlgebraicSemantics.lean` takes carrier `H` with `zero := j ⊥`, `one := ⊤`, `and := (· ⊓ ·)`, `or a b := j (a ⊔ b)`, and `imp a b := a ⇨ j b`, validating every intuitionistic theorem (`eval_dummettAlgebra_eq_one_of_intProvable`, `evalAlg_dummettAlgebra_eq_one_of_intProvable`, `intProvable_empty_iff_forall_dummettAlgebra`) while failing to be a Heyting algebra or consistent with `IntProvable` on `Fin 3` (`not_isHeytingAlgebra_dummettAlgebra_fin3`, `not_consistentWith_dummettAlgebra_fin3`).

---

### 7. Material-Implication Convention in Theorem 4.3(2) (Section 4)

- **Compiled source statement**: Theorem 4.3(2) states that an algebraic interpretation $\mathcal{A}$ is consistent with $\vdash_{\mathsf{CPC}}$ iff $(A, 0^\mathcal{A}, 1^\mathcal{A}, \land^\mathcal{A}, \lor^\mathcal{A}, '^\mathcal{A}) \in \mathit{BA}$ where $a'^\mathcal{A} := a \to^\mathcal{A} 0^\mathcal{A}$.
- **Mathematical clarification**: The proof appeals to soundness of $\mathsf{CPC}$ for Boolean algebras, which relies on $\to^\mathcal{A}$ interpreting Boolean material implication ($a \to^\mathcal{A} b = b \lor^\mathcal{A} a'^\mathcal{A}$); if $\to^\mathcal{A}$ were unconstrained beyond $a \to^\mathcal{A} 0^\mathcal{A} = a'^\mathcal{A}$, the right-to-left direction would fail on the two-element Boolean algebra.
- **Formalized statement**: `algebraicCategoricity_cpc_iff` and `algebraicCategoricity_alg_cpc_iff` in `Papers/arxiv_2207_14705/AlgebraicSemantics.lean` formalize the intended condition `∃ inst : BooleanAlgebra A, AlgebraicInterpretation.ofBooleanAlgebra inst = A_alg` (which incorporates `a ⇨ b = b ⊔ aᶜ` via Mathlib's `BooleanAlgebra.himp_eq`).

---

### 8. Upset Enumeration for the Four-Element Poset (Section 5.2, Fact 5.2 proof)

- **Compiled source statement**: For the poset $X = \{0, 0', a, b\}$ with $0 < a$ and $0' < b$, the prose lists seven upsets: $\emptyset, X, \{a\}, \{0, a\}, \{b\}, \{0', b\}, \{a, b\}$.
- **Mathematical clarification**: The poset $X$ has nine upsets in total; the prose omits the two three-point upsets $\{0, a, b\}$ and $\{a, 0', b\}$, on both of which the modified negation $N$ agrees with standard Kripke negation $I_{\mathrm{st}}^\mathcal{F}(\neg)$ (evaluating both to $\emptyset$).
- **Formalized statement**: `fourNeg_upperSet_cases` in `Papers/arxiv_2207_14705/FragmentNonCategoricity.lean` explicitly enumerates and verifies all nine upsets of `FourNegWorld` in proving `fourNegKripkeInterpretation_consistentWith`.

