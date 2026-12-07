# Uniform and Modular Sequent Systems for Description Logics (`arXiv:2206.09020v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Uniform and Modular Sequent Systems for Description Logics*
- **Author(s)**: Tim Lyon, Jonas Karge
- **Copyright**: Copyright © 2022 Tim Lyon, Jonas Karge
- **Source**: https://arxiv.org/abs/2206.09020 (`arXiv:2206.09020v1`; DL 2022 / `arXiv cs.LO`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (incorporating four source-rule repairs documented in [Formalization Notes](#formalization-notes)). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, structural theorems, soundness, completeness, and appendix proofs of the compiled paper `arXiv:2206.09020v1`, formalized entirely inside `namespace Papers.arxiv_2206_09020` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero axioms outside standard Lean axioms, and zero unproved conjecture assumptions.

- **Syntax, Semantics & Language Profiles**: Expressive description logic syntax extending $\mathcal{ALC}$ with transitivity, role hierarchies, CRIAs, role relational axioms (RRAs) via descriptive definition schemata (`DDRSchema`), nominals, inverse roles, functionality, unqualified and qualified number restrictions (modeled with `Set.encard`), equality, inequality, negated role assertions, the universal role, and local reflexivity (`Syntax.lean`, `Semantics.lean`). Language restrictions and cross-feature requirements are modeled explicitly via `CalcSpec`, `CalcSpec.IsWellFormed`, and `Sequent.AllowedIn`.
- **Sequent Calculus & Soundness (`thm:G3ALC*-sound-complete`, forward direction)**: The modular labelled calculus `G3ALC*` (`Deriv`) builds multiset membership into axioms and non-deleting rules so weakening, substitution, contraction, and the DDR closure condition (`functClosureRule`, `functClosureRule_schema`) hold natively. Soundness (`deriv_sound`, `derivable_sound`, `derivableLe_sound`) holds unconditionally; non-vacuity and joint satisfiability for the full-feature calculus `allExtCalcSpec` are verified on concrete 2-element models (`demoInterp`, `demoTransDeriv_valid`, `demoGCIExDeriv_valid`).
- **Structural Properties & General Identity (`thm:admissible-rules`)**: Combined theorem `admissible_rules` proves (i) general identity for all well-formed internal and external formulae (`derivable_id_if`, `derivable_id_ef`), (ii) height-preserving invertibility of all 46 non-axiom rules (`invertLe_*` across 24 non-deleting and 22 deleting rules), and (iii) height-preserving admissibility of substitution (`derivableLe_sub`), left/right weakening (`derivableLe_wkl`, `derivableLe_wkr`), and left/right contraction (`derivableLe_ctrl`, `derivableLe_ctrr`).
- **Fair Proof Search & Completeness (`thm:G3ALC*-sound-complete`, backward direction)**: Assuming `[DecidableEq Ind]` and `[Infinite Ind]` (reflecting the paper's countable infinite individual vocabulary $\mathbf{I}$ supplying fresh eigenvariables), a deterministic 46-phase fair proof-search tree either yields a derivation or an infinite open branch via König's lemma (`exists_searchBranch`), from which a quotient countermodel modulo `≈` (`counterModel`) falsifies the root sequent (`counterModel_not_satisfies`), proving `derivable_complete` and `g3alc_sound_and_complete` (`Derivable cfg s ↔ ValidSequent cfg.ddrSchema s`).
- **Compiled-Source Rule Discrepancies**: Four literal rules in `{body-2,appendix}.tex` fail completeness, general identity, or height-preserving invertibility as printed; `Deriv` incorporates the minimal standard repairs, and `ErrataCounterexamples.lean` formalizes the literal rules (`LitDeriv`) alongside concrete counterexamples (documented in [Formalization Notes](#formalization-notes)).
- **Figures**: `main.tex` references `dl.pdf` solely as a workshop conference logo (`\DLLogo{}`), while `fig:G3ALC` and `fig:structural-rules` are inline `bussproofs` inference-rule displays formalized directly in `Calculus.lean`, `StructuralSubst.lean`, `StructuralBasic.lean`, and `Contraction.lean`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2206_09020.lean`](Papers/arxiv_2206_09020/) | Root umbrella exporting all 27 modules |
| [`Syntax.lean`](Papers/arxiv_2206_09020/Syntax.lean) | Roles, concepts, RRAs, EFs/IFs, sequents, KBs, weights, `[b/a]`, `ReplaceAtomicEF`, `CalcSpec`, `AllowedIn` |
| [`Semantics.lean`](Papers/arxiv_2206_09020/Semantics.lean) | `Interpretation`, concept/role/DDR/sequent semantics, `Set.encard` cardinality, canonical RRA schemata, rebinding |
| [`Calculus.lean`](Papers/arxiv_2206_09020/Calculus.lean) | Repaired `Deriv` (`G3ALC*`), `Deriv.height`, `Derivable`, `DerivableLe`, `functClosureRule` |
| [`Soundness.lean`](Papers/arxiv_2206_09020/Soundness.lean) | `functClosureRule_schema`, `deriv_sound`, `derivable_sound`, `allExtCalcSpec` & `demoInterp` witnesses |
| [`StructuralSubst.lean`](Papers/arxiv_2206_09020/StructuralSubst.lean) | Fresh individual/tuple selection, eigenvariable renaming, height-preserving `sub` (`derivableLe_sub`) |
| [`StructuralBasic.lean`](Papers/arxiv_2206_09020/StructuralBasic.lean) | Height-preserving `wkl`/`wkr`/`wk`, `dropTopL`/`dropBotR`, general identity (`derivable_id_if`, `derivable_id_ef`) |
| [`InvertibilityTarget.lean`](Papers/arxiv_2206_09020/InvertibilityTarget.lean) | `EraseTarget`, `applyTarget`, `PrincipalRule`, `InvertSpec`, passive formula preservation lemmas |
| [`InvertibilityNonDel.lean`](Papers/arxiv_2206_09020/InvertibilityNonDel.lean) | Height-preserving invertibility for all 24 non-deleting rules (`invertLe_*`) |
| [`InvertibilitySteps.lean`](Papers/arxiv_2206_09020/InvertibilitySteps.lean) | Eigenvariable-renaming step lemmas for the 10 binder rules in `invertEngine` |
| [`InvertibilityEngine.lean`](Papers/arxiv_2206_09020/InvertibilityEngine.lean) | Generic strong-height induction engine `invertEngine` for deleting rules |
| [`InvertibilityDelProp.lean`](Papers/arxiv_2206_09020/InvertibilityDelProp.lean) | Height-preserving invertibility for deleting propositional, GCI, quantifier, and `DDR_r` rules |
| [`InvertibilityDelExt.lean`](Papers/arxiv_2206_09020/InvertibilityDelExt.lean) | Height-preserving invertibility for deleting extension rules (`∘_l`, `cria_r`, number restrictions, `≉`, `¬R`, `Self`) |
| [`ContractionBase.lean`](Papers/arxiv_2206_09020/ContractionBase.lean) | `DupMem`, multiset duplicate-elimination induction, `CtrProp`/`CtrIH` step combinators |
| [`ContractionCore.lean`](Papers/arxiv_2206_09020/ContractionCore.lean) | Simultaneous height-preserving single-formula contraction across all four sequent contexts |
| [`Contraction.lean`](Papers/arxiv_2206_09020/Contraction.lean) | Multiset `derivableLe_ctrl` / `derivableLe_ctrr` and combined `admissible_rules` (`thm:admissible-rules`) |
| [`ProofSearchCore.lean`](Papers/arxiv_2206_09020/ProofSearchCore.lean) | Deterministic `chooseFresh*`, `SearchNode`, `IsClosedNode`, `foldBranch`, `StepPres`, `ValidStep` |
| [`ProofSearchRulesBase.lean`](Papers/arxiv_2206_09020/ProofSearchRulesBase.lean) | Generic step combinators and preservation lemmas shared across search phases 0–45 |
| [`ProofSearchRulesBool.lean`](Papers/arxiv_2206_09020/ProofSearchRulesBool.lean) | Proof-search phases 0–5 (`¬`, `⊔`, `⊓`) |
| [`ProofSearchRulesQuant.lean`](Papers/arxiv_2206_09020/ProofSearchRulesQuant.lean) | Proof-search phases 6–11 (`⊑`, `∃`, `∀`) |
| [`ProofSearchRulesRel.lean`](Papers/arxiv_2206_09020/ProofSearchRulesRel.lean) | Proof-search phases 12–17 (`DDR`, `∘`, `cria`) |
| [`ProofSearchRulesNomInv.lean`](Papers/arxiv_2206_09020/ProofSearchRulesNomInv.lean) | Proof-search phases 18–23 (nominals and inverse roles) |
| [`ProofSearchRulesNum.lean`](Papers/arxiv_2206_09020/ProofSearchRulesNum.lean) | Proof-search phases 24–31 (qualified and unqualified number restrictions) |
| [`ProofSearchRulesEq.lean`](Papers/arxiv_2206_09020/ProofSearchRulesEq.lean) | Proof-search phases 32–38 (`≈_l`, `Euc(≈)`, `Rep_1(≈)`, `Rep_2(≈)`, `{b}_l^2`, `≉`) |
| [`ProofSearchRulesMod.lean`](Papers/arxiv_2206_09020/ProofSearchRulesMod.lean) | Proof-search phases 39–45 (`¬R`, `U_l`, `Self`, `⊥_r`, `⊤_l`) |
| [`ProofSearchTree.lean`](Papers/arxiv_2206_09020/ProofSearchTree.lean) | Cyclic 46-phase `phaseStep`, König's lemma `exists_searchBranch`, closure contradictions, 46 `sat_*` lemmas |
| [`Completeness.lean`](Papers/arxiv_2206_09020/Completeness.lean) | Quotient `counterModel`, weight induction Truth Lemma, `derivable_complete`, `g3alc_sound_and_complete` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2206_09020/ErrataCounterexamples.lean) | Unified `LitDeriv` and concrete counterexamples for all four compiled-source rule discrepancies |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2206_09020'`, and `lake exe axioms --module 'Papers.arxiv_2206_09020'`.

## Formalization Notes

All findings below refer strictly to the compiled LaTeX source of Tim Lyon and Jonas Karge, *Uniform and Modular Sequent Systems for Description Logics* (`arXiv:2206.09020v1`, `{body-2,appendix}.tex`). The main sequent calculus [`Deriv`](Papers/arxiv_2206_09020/Calculus.lean) incorporates the minimal standard repairs restoring completeness and height-preserving invertibility, while [`ErrataCounterexamples.lean`](Papers/arxiv_2206_09020/ErrataCounterexamples.lean) formalizes the literal compiled rules (`LitDeriv`) and verified counterexamples.

---

### 1. One-Premise Left GCI Rule $(\sqsubseteq_l)$ Breaks Completeness

- **Compiled source location**: `body-2.tex:126-130` (`Figure 1`, rule `\impl`, `arXiv:2206.09020v1`).
- **Source formulation**: The compiled rule reads
  $$\frac{\mathcal{R}, P \sqsubseteq Q, a : P, a : Q, \Sigma \vdash \Pi, \mathcal{Q}}{\mathcal{R}, P \sqsubseteq Q, a : P, \Sigma \vdash \Pi, \mathcal{Q}} (\sqsubseteq_l),$$
  requiring $a : P$ to already appear in the antecedent $\Sigma$ (with the second premise commented out at `body-2.tex:127`).
- **Discrepancy**: With only this one-premise rule, `LitGCILDeriv` (`LitDeriv .onePremGci`) is incomplete (`thm:G3ALC*-sound-complete`): the semantically valid sequent $\neg D \sqsubseteq D \vdash a : D$ (`erratum1Sequent`, proved valid in `erratum1Sequent_valid`) has no derivation (`erratum1Sequent_not_litGCILDerivable`).
- **Formalized repair**: [`Deriv.gcil`](Papers/arxiv_2206_09020/Calculus.lean) restores the standard two-premise rule with premises $\mathcal{R}, P \sqsubseteq Q, \Sigma \vdash a : P, \Pi, \mathcal{Q}$ and $\mathcal{R}, P \sqsubseteq Q, a : Q, \Sigma \vdash \Pi, \mathcal{Q}$ (retaining $P \sqsubseteq Q$ in $\mathcal{R}$), under which `erratum1Sequent_derivable` holds and completeness (`derivable_complete`) follows.

---

### 2. Right At-Least Number-Restriction Rules $(\geqslant n r . P_r)$ and $(\geqslant n r_r)$ Break Completeness and Invertibility

- **Compiled source location**: `body-2.tex:610,650-655` and `appendix.tex:212-219` (`arXiv:2206.09020v1`).
- **Source formulation**: In the second premise family of $(\geqslant n r . P_r)$ (and by extension $(\geqslant n r_r)$ via `body-2.tex:610`), the compiled source writes
  $$\Big\{ \mathcal{R}, b_i \approx b_j, r(a,b_1), \ldots, r(a,b_n), \Sigma, a : (\leqslant n r . P) \vdash \Pi, \mathcal{Q} \ \big|\ 0 \leq i < j \leq n \Big\},$$
  which (a) uses index range $0 \leq i < j \leq n$ even though the rule only introduces $b_1, \ldots, b_n$, (b) inserts an extraneous $a : (\leqslant n r . P)$ into the antecedent of each equality premise, and (c) omits the principal consequent formula $a : (\geqslant n r . P)$.
- **Discrepancy**:
  1. *Completeness fails (`thm:G3ALC*-sound-complete`)*: Even for $n = 1$, the semantically valid sequent $r(a, b_1), b_1 : C \vdash a : (\geqslant 1 r . C)$ (`erratum2Sequent`, `erratum2Sequent_valid`) is underivable in `LitNumDeriv` (`erratum2Sequent_not_litNumDerivable`). Intuitively, the literal rule triggers an extra $i = 0 < j = 1$ equality premise containing $a : (\leqslant 1 r . C)$ on the left, which is jointly satisfied alongside the antecedents on the two-element `Bool` model `erratum2Model` (`erratum2Model_atMost_one`).
  2. *Height-preserving invertibility fails (`thm:admissible-rules` (ii))*: Even restricting indices to $1 \leq i < j \leq n$ (say $n = 2$), omitting $a : (\geqslant 2 r . C)$ from the equality premise makes the literal premise invalid: `erratum2InvSequent` is valid and derivable in height $\le 3$ (`erratum2InvSequent_derivable`, `erratum2InvSequent_valid`), whereas its $i = 0, j = 1$ equality premise `erratum2InvPremise` (lacking $a : (\geqslant 2 r . C)$ in the consequent) is falsified by `erratum2InvModel` (`erratum2InvPremise_invalid`).
- **Formalized repair**: [`Deriv.qAtLeastR`](Papers/arxiv_2206_09020/Calculus.lean) and [`Deriv.uAtLeastR`](Papers/arxiv_2206_09020/Calculus.lean) index $b : \mathrm{Fin}\, n \to \mathrm{Ind}$ with equality premises over $i < j$ in $\mathrm{Fin}\, n$ (corresponding to $1 \leq i < j \leq n$), preserve the principal formula $a : (\geqslant n r . A)$ (resp. $a : (\geqslant n r . \top)$) in the consequent, and drop the extraneous antecedent $a : (\leqslant n r . A)$, restoring `erratum2Sequent_derivable`, general identity (`derivable_id_if`), height-preserving invertibility (`invertLe_qAtLeastR`, `invertLe_uAtLeastR`), and completeness (`derivable_complete`).

---

### 3. Simultaneous All-Occurrence Substitution in $(\mathsf{Rep}_2(\approx))$ Breaks Completeness

- **Compiled source location**: `body-2.tex:661,720-723` (`arXiv:2206.09020v1`).
- **Source formulation**: `body-2.tex:661` defines $F[a/b]$ in $(\mathsf{Rep}_2(\approx))$ (`body-2.tex:720-723`) as replacing *all* occurrences of $a$ by $b$ in $F$ (matching `substEF b a F` in `LitEqAllDeriv`).
- **Discrepancy**: Simultaneous all-occurrence replacement cannot substitute just one coordinate of an external formula mentioning $a$ twice, so `LitEqAllDeriv` (`LitDeriv .allOccRep2`) fails completeness (`thm:G3ALC*-sound-complete`): the semantically valid sequent $r(a, a), a \approx b \vdash r(a, b)$ (`erratum3Sequent`, `erratum3Sequent_valid`) is underivable (`erratum3Sequent_not_litEqAllDerivable`).
- **Formalized repair**: [`Deriv.eqreplii`](Papers/arxiv_2206_09020/Calculus.lean) uses single/arbitrary-coordinate replacement via `ReplaceAtomicEF a b F F'`, under which `erratum3Sequent_derivable` holds and completeness (`derivable_complete`) follows.

---

### 4. Non-Atomic Formulae in $(\mathsf{Rep}_1(\approx))$ and $(\mathsf{Rep}_2(\approx))$ Break Height-Preserving Invertibility

- **Compiled source location**: `body-2.tex:688-723` (`arXiv:2206.09020v1`).
- **Source formulation**: $(\mathsf{Rep}_1(\approx))$ (`body-2.tex:688-691`) is stated for arbitrary complex concepts $P$ in $a : P$, and $(\mathsf{Rep}_2(\approx))$ (`body-2.tex:720-723`) is stated for arbitrary external formulae $F$ (including negated role assertions $\neg r(a, c)$ and compound EFs).
- **Discrepancy**: Permitting non-atomic formulae in $(\mathsf{Rep}_1(\approx))$ or $(\mathsf{Rep}_2(\approx))$ breaks height-preserving invertibility (`thm:admissible-rules` (ii)):
  1. In `LitRep1Deriv` (`LitDeriv .nonAtomRep1`), the sequent $a \approx b, a : \neg C, b : C \vdash \emptyset$ (`erratum4Rep1Concl`) has a derivation of height $\le 2$ (`erratum4Rep1_concl_height_le_two`), but its $(\neg_l)$-inverted premise $a \approx b, b : C \vdash a : C$ (`erratum4Rep1Prem`) has no derivation of height $\le 2$ (`erratum4Rep1_prem_not_le_two`).
  2. In `LitRep2Deriv` (`LitDeriv .nonAtomRep2`), the sequent $a \approx b, \neg r(a, c), r(b, c) \vdash \emptyset$ (`erratum4Rep2Concl`) has a derivation of height $\le 2$ (`erratum4Rep2_concl_height_le_two`), but its $(\neg \mathbf{R}_l)$-inverted premise $a \approx b, r(b, c) \vdash r(a, c)$ (`erratum4Rep2Prem`) has no derivation of height $\le 2$ (`erratum4Rep2_prem_not_le_two`).
- **Formalized repair**: [`Deriv.eqrepli`](Papers/arxiv_2206_09020/Calculus.lean) restricts left equality replacement on IFs to atomic concept assertions $a : C$, and [`Deriv.eqreplii`](Papers/arxiv_2206_09020/Calculus.lean) restricts left equality replacement on EFs (`ReplaceAtomicEF`) to atomic role assertions $r(x, y)$ and equalities $x \approx y$. Together with `InvertibilityEngine.lean`, this preserves height-preserving invertibility for all 46 non-axiom rules while remaining complete (`derivable_complete`).
