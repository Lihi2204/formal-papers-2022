# Correspondence and Canonicity Theory of Quasi-Inequalities and $\Pi_2$-Statements in Modal Subordination Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer strictly to the compiled text of `Modal_Subord_Algebra.tex` (lines 1–2595, `arXiv:2206.05509v1`, Zhiguang Zhao, *Correspondence and Canonicity Theory of Quasi-Inequalities and $\Pi_2$-Statements in Modal Subordination Algebras*). Both discrepancies occur in Section 2.1 when recalling background definitions and propositions from Bezhanishvili, Bezhanishvili, and Harding (`[BeBeHa15]`).

### 1. De Vries Additivity Clause (Section 2.1, Definition of Modal de Vries Algebra, line 241)

- **Compiled source (`arXiv:2206.05509v1`, `Modal_Subord_Algebra.tex`, lines 237–243)**:
  The second condition of de Vries additivity (citing `[BeBeHa15, Definition 4.7]`) is written as:
  > for all $a_1, a_2, b_1, b_2 \in B$, $a_1 \prec a_2$ and $b_1 \prec b_2$ implies that $\Diamond(a_1 \lor a_2) \prec \Diamond(b_1 \lor b_2)$.

- **Note**:
  In `[BeBeHa15, Definition 4.7]`, the condition is instead:
  > for all $a_1, a_2, b_1, b_2 \in B$, $a_1 \prec b_1$ and $a_2 \prec b_2$ implies $\Diamond(a_1 \lor a_2) \prec \Diamond b_1 \lor \Diamond b_2$.

  Under the literal text of line 241, setting $a_1 = a_2 = x$ and $b_1 = b_2 = 0$ in any contact algebra (where $0 \prec 0$ and $\Diamond 0 = 0$) yields $\Diamond x \prec \Diamond 0 = 0$, hence $\Diamond x = 0$ for all $x \in B$. This conflicts with the subsequent proposition citing `[BeBeHa15, Proposition 4.10]` (lines 249–251), since a finitely additive, normal, proximity-preserving operator need not be identically zero. Even if only the antecedent is adjusted to $a_1 \prec b_1 \land a_2 \prec b_2$ while keeping $\Diamond(b_1 \lor b_2)$ on the right-hand side, the subsequent proposition citing `[BeBeHa15, Proposition 4.15]` (, lines 260–262) fails because an upper continuous operator satisfying that weakened condition need not preserve binary joins.

- **Lean counterexamples (`Papers/arxiv_2206_05509/Algebras.lean`)**:
  - `Papers.arxiv_2206_05509.SubordinationAlgebra.dia_eq_bot_of_isLiteralPaperDeVriesAdditive`: in any contact algebra, `IsLiteralPaperDeVriesAdditive B` implies `dia x = ⊥` for all `x : B`.
  - `Papers.arxiv_2206_05509.SubordinationAlgebra.boolProd_id_not_isLiteralPaperDeVriesAdditive`: on the complete Boolean algebra `Bool × Bool` with discrete subordination `≤` (a de Vries algebra) and `dia = id` (which is finitely additive, normal, and proximity preserving), `IsLiteralPaperDeVriesAdditive (Bool × Bool)` fails.
  - `Papers.arxiv_2206_05509.SubordinationAlgebra.boolProd_topDetector_not_dia_sup`: on `Bool × Bool` with discrete subordination `≤` and `dia x = if x = ⊤ then ⊤ else ⊥`, both `IsRhsJoinedDeVriesAdditive (Bool × Bool)` and `IsUpperContinuous (Bool × Bool)` hold, yet `dia ((true, false) ⊔ (false, true)) ≠ dia (true, false) ⊔ dia (false, true)`.

- **Amended formalization**:
  `SubordinationAlgebra.IsDeVriesAdditive` and `IsModalDeVriesAlgebra` use the `[BeBeHa15, Definition 4.7]` condition (`a₁ ≺ b₁ → a₂ ≺ b₂ → dia (a₁ ⊔ a₂) ≺ dia b₁ ⊔ dia b₂`), under which all Section 2.1 propositions (`isProximityPreserving_of_isModalDeVriesAlgebra`, `isDeVriesAdditive_of_dia_sup_of_isProximityPreserving`, `dia_mono_of_isUpperContinuous`, `dia_sup_of_isUpperContinuous`) hold unconditionally.

### 2. Omitted Normality Hypothesis in Finite-Additivity Proposition (Section 2.1, lines 249–251)

- **Compiled source (`arXiv:2206.05509v1`, `Modal_Subord_Algebra.tex`, lines 249–251)**:
  The proposition citing `[BeBeHa15, Proposition 4.10]` states:
  > In a de Vries algebra $(B, \prec)$, if $\Diamond$ is finitely additive (i.e. $\Diamond(a \lor b) = \Diamond a \lor \Diamond b$ for all $a, b \in B$) and proximity preserving, then it is de Vries additive.

- **Note**:
  De Vries additivity requires $\Diamond 0 = 0$ (line 240), which `[BeBeHa15]` includes in finite additivity (preserving finite joins, including the empty join $0$). With only binary join preservation $\Diamond(a \lor b) = \Diamond a \lor \Diamond b$ and proximity preservation, $\Diamond 0 = 0$ does not follow.

- **Lean counterexample (`Papers/arxiv_2206_05509/Algebras.lean`)**:
  - `Papers.arxiv_2206_05509.SubordinationAlgebra.bool_constTop_not_dia_bot`: on `Bool` with discrete subordination `≤` (a de Vries algebra) and the constant operator `dia _ = ⊤`, both `∀ a b, dia (a ⊔ b) = dia a ⊔ dia b` and `IsProximityPreserving Bool` hold, yet `dia ⊥ ≠ ⊥` (so `IsDeVriesAdditive Bool` fails).

- **Amended formalization**:
  `SubordinationAlgebra.isDeVriesAdditive_of_dia_sup_of_isProximityPreserving` and `SubordinationAlgebra.isModalDeVriesAlgebra_of_dia_sup_of_isProximityPreserving` explicitly include the normality hypothesis `dia ⊥ = ⊥`.

## Source & Attribution

- **Title**: *Correspondence and Canonicity Theory of Quasi-Inequalities and $\Pi_2$-Statements in Modal Subordination Algebras*
- **Author(s)**: Zhiguang Zhao
- **Copyright**: Copyright © 2022 Zhiguang Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05509 (`arXiv:2206.05509v1`); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Summary

This formalization covers all compiled mathematical sections (Sections 2–18) of `arXiv:2206.05509v1` (`Modal_Subord_Algebra.tex`, lines 1–2595), including:

- the full algebraic hierarchy (subordination, contact, compingent, de Vries, modal de Vries, and modal subordination algebras), canonical extensions of Boolean algebras and maps, object-level Stone duality for birelational Stone spaces, and equivalence of algebraic and relational canonical extensions (Section 2);
- the modal subordination language, expanded hybrid modal language, admissible and arbitrary semantics, first-order correspondence language, and standard translation (Sections 3–4);
- Table 1 connective classification, signed generation tree branches, PIA/inductive/definite/skeleton trees, and inductive and restricted inductive quasi-inequalities (Section 5);
- the algorithm $\mathsf{ALBA}$, arbitrary-valuation soundness, Success Theorem for inductive quasi-inequalities, topologically correct executions, Esakia lemmas, Right- and Left-Handed Topological Ackermann Lemmas, admissible soundness, U-shaped canonicity argument, and equivalence with algebraic canonical-extension preservation (Sections 6–9);
- Part II syntax and semantics of $\Pi_2$-statements, inductive and restricted inductive $\Pi_2$-statements, the algorithm $\mathsf{ALBA}^{\Pi_2}$, soundness, success, topological correctness, admissible soundness, and canonicity (Sections 11–16);
- all three worked correspondence and canonicity examples (proximity preservation, reflexivity, symmetry, and transitivity/density) with explicit topologically correct executions and Stone-duality algebraic bridges (Sections 10 and 17);
- comparisons with de Rudder et al.'s tense slanted BAEs, Santoli's binary-modality Sahlqvist framework, and Balbiani–Kikot's two-layered precontact logic (Section 18).

Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems. All declarations live inside `namespace Papers.arxiv_2206_05509`.

Two minor Section 2.1 statement discrepancies in `arXiv:2206.05509v1` (transcriptions from `[BeBeHa15]`) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Map

| Paper Section (`arXiv:2206.05509v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1–2.2 (Algebras & upsets) | [`Algebras.lean`](Papers/arxiv_2206_05509/Algebras.lean) | `Subordination`, `IsSubordinationAlgebra`, `IsDeVriesAlgebra`, `IsModalDeVriesAlgebra`, `IsModalSubordinationAlgebra`, `SubordinationAlgebra.toModalAlgebra`, `SubordinationAlgebra.subordPFilter` |
| Section 2.3.1–2.3.2 (Canonical extensions) | [`CanonicalExtension.lean`](Papers/arxiv_2206_05509/CanonicalExtension.lean) | `CanExt.IsCanonicalExtension`, `CanExt.sigmaExt`, `CanExt.piExt`, `CanExt.stoneSetOrderIso` |
| Section 2.2 & 2.3.3 (Stone duality & relational CE) | [`Duality.lean`](Papers/arxiv_2206_05509/Duality.lean) | `IsBirelationalStoneSpace`, `DualSpace.subordRel`, `DualSpace.modalRel`, `SubordinationAlgebra.piSubord`, `SubordinationAlgebra.sigmaDia_eq_piDia`, `SubordinationAlgebra.piSubord_stoneSetOrderIso_iff` |
| Sections 3–4 (Syntax, semantics & ST) | [`SyntaxSemantics.lean`](Papers/arxiv_2206_05509/SyntaxSemantics.lean) | `ModalSubord.SubordFormula`, `ModalSubord.HybridFormula`, `ModalSubord.QuasiInequality`, `ModalSubord.AdmissiblyValidQuasi`, `ModalSubord.ArbitrarilyValidQuasi`, `ModalSubord.standardTranslationQuasi` |
| Section 6 ($\mathsf{ALBA}$ rules & traces) | [`AlbaRules.lean`](Papers/arxiv_2206_05509/AlbaRules.lean) | `ModalSubord.DistribStep`, `ModalSubord.Stage1Reduces`, `ModalSubord.ResiduationRule`, `ModalSubord.ApproxStep`, `ModalSubord.RightAckermannStep`, `ModalSubord.LeftAckermannStep`, `ModalSubord.Stage2Trace`, `ModalSubord.AlbaExecution`, `ModalSubord.albaOutputFO` |
| Section 7 ($\mathsf{ALBA}$ soundness) | [`AlbaSoundness.lean`](Papers/arxiv_2206_05509/AlbaSoundness.lean) | `ModalSubord.right_ackermann_lemma`, `ModalSubord.left_ackermann_lemma`, `ModalSubord.alba_soundness`, `ModalSubord.alba_soundness_albaOutputFO`, `ModalSubord.pureAlba_soundness` |
| Section 5 & Section 9 defs (Inductive & top. correctness) | [`InductiveQuasi.lean`](Papers/arxiv_2206_05509/InductiveQuasi.lean) | `ModalSubord.IsDependenceOrder`, `ModalSubord.IsPIATreeOn`, `ModalSubord.IsInductiveTreeOn`, `ModalSubord.IsDefiniteInductiveTreeOn`, `ModalSubord.QuasiInequality.IsInductive`, `ModalSubord.QuasiInequality.IsRestrictedInductive`, `ModalSubord.HybridFormula.IsSyntacticallyClosed`, `ModalSubord.AlbaExecution.IsTopologicallyCorrect` |
| Section 8 & Section 9.2 ($\mathsf{ALBA}$ success) | [`AlbaSuccess.lean`](Papers/arxiv_2206_05509/AlbaSuccess.lean) | `ModalSubord.stage1_definite_inductive`, `ModalSubord.stage2_approx_pos`, `ModalSubord.stage2_solvable_residuation`, `ModalSubord.alba_success`, `ModalSubord.alba_success_fo_correspondent`, `ModalSubord.alba_topologicallyCorrect_execution` |
| Section 9.1 & 9.3 (Topological Ackermann & canonicity) | [`Canonicity.lean`](Papers/arxiv_2206_05509/Canonicity.lean) | `ModalSubord.preimage_iInter_of_directed_isClosed`, `ModalSubord.right_topological_ackermann_lemma`, `ModalSubord.left_topological_ackermann_lemma`, `ModalSubord.admissiblyValidQuasi_iff_of_topologicallyCorrect_albaExecution`, `ModalSubord.QuasiInequality.IsCanonical`, `ModalSubord.isCanonical_iff_preservedUnderCanonicalExtensions` |
| Sections 11–14 ($\Pi_2$-statements & $\mathsf{ALBA}^{\Pi_2}$) | [`Pi2Alba.lean`](Papers/arxiv_2206_05509/Pi2Alba.lean) | `ModalSubord.ExistsStatement`, `ModalSubord.Pi2Statement`, `ModalSubord.AdmissiblyValidPi2`, `ModalSubord.ArbitrarilyValidPi2`, `ModalSubord.Pi2Statement.IsInductive`, `ModalSubord.Pi2Statement.IsRestrictedInductive`, `ModalSubord.Pi2AlbaExecution`, `ModalSubord.pi2Alba_soundness` |
| Sections 9, 15–16 ($\mathsf{ALBA}^{\Pi_2}$ success & canonicity) | [`Pi2SuccessCanonicity.lean`](Papers/arxiv_2206_05509/Pi2SuccessCanonicity.lean) | `ModalSubord.restricted_inductive_quasi_isCanonical`, `ModalSubord.pi2Alba_success_of_isInductive`, `ModalSubord.pi2Alba_success_of_isRestrictedInductive`, `ModalSubord.pi2Alba_topologicallyCorrect_execution`, `ModalSubord.restricted_inductive_pi2_isCanonical` |
| Sections 10 & 17 (Worked examples) | [`Examples.lean`](Papers/arxiv_2206_05509/Examples.lean) | `ModalSubord.isProximityPreserving_iff_dualSpace`, `ModalSubord.subord_imp_le_iff_refl_dualSpace`, `ModalSubord.subord_contrapos_iff_symm_dualSpace`, `ModalSubord.subord_dense_iff_trans_dualSpace` |
| Section 18 (Comparison with existing works) | [`Comparison.lean`](Papers/arxiv_2206_05509/Comparison.lean) | `Comparison.TenseSlantedBAE`, `Comparison.equivSubordinationTenseSlantedBAE`, `Comparison.IsSSahlqvistBimodal`, `Comparison.SantoliSahlqvistStatement`, `Comparison.IsContactSahlqvist`, `Comparison.equivSubordinationPrecontact` |

## Build

```bash
lake build
```
