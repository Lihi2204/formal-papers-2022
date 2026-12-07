# There Are No Minimal Essentially Undecidable Theories (`arXiv:2207.08174`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fedor Pakhomov, Juvenal Murwanashyaka, and Albert Visser, *There are no
minimal essentially undecidable Theories* (`arXiv:2207.08174`, 2022).

## Source & Attribution

- **Title**: *There are no minimal essentially undecidable Theories*
- **Author(s)**: Fedor Pakhomov, Juvenal Murwanashyaka, Albert Visser
- **Copyright**: Copyright © 2022 Fedor Pakhomov, Juvenal Murwanashyaka, Albert Visser (retained
  under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.08174 (`arXiv:2207.08174v2`); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable compiled mathematical definitions, constructions, lemmas, propositions, examples,
and theorems of `main.tex` (`arXiv:2207.08174`) are formalized in
Lean 4 with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) — using zero custom axioms and zero external megatheorems.

Two minor missing consistency guards in Section 2 (`\label{ess_undec_inter_1}` and
`\label{ess_undec_inter_2}`(i)) under the standard Tarski–Mostowski–Robinson convention where
essential undecidability includes consistency are documented in [Formalization Notes](#formalization-notes), accompanied
by formal counterexamples on `{⊥}` and sharp repaired theorems; all downstream results in
Sections 2–4 remain valid and are proved in full. Two non-theorem prose items in Section 4 — the
remark comparing the numbered Lindenbaum algebras of `J` and Peano Arithmetic via Pour-El–Kripke
(`main.tex:480–489`) and the open question on essentially Turing-persistent theories
(`main.tex:689–693`) — are non-claim discussions (the decidability of `theoryJ` used from the
remark is proved in `theoryJ_isDecidable`).

## Paper Modules (`Papers.arxiv_2207_08174`)

- `Papers/arxiv_2207_08174.lean`: root umbrella module exporting all four paper sections.
- `Papers/arxiv_2207_08174/Interpretability.lean` (Sections 1–2):
  - `IsInterpretabilityMinimal`, `IsInterpretabilityMinimum`,
    `isInterpretabilityMinimum_of_isInterpretabilityMinimal`,
    `exists_minimum_of_exists_minimal_re_essUndec`,
    `exists_minimum_of_exists_minimal_finite_essUndec`: reduction of interpretability-minimality
    to interpretability-minimum via the binary infimum `theoryInf` ($U \ovee V$).
  - `ess_undec_inter_1`, `ess_undec_inter_1_unguarded_counterexample`,
    `ess_undec_inter_2_i`, `ess_undec_inter_2_i_unguarded_counterexample`,
    `ess_undec_inter_2_ii`: piecewise-interpretability characterizations and closure of essential
    undecidability.
- `Papers/arxiv_2207_08174/FiniteTheories.lean` (Section 3):
  - `bracketTheory_finite_model_of_nat_models`,
    `bracketTheory_isEssentiallyUndecidable_of_not_nat_models`,
    `bracketTheory_of_isOrderSigma1`: Visser's theory `theoryTN` ($\mathsf{TN}$), pure-$\Sigma_1$
    compilation `compileOrderSigma1`, and the finite-model / essential-undecidability dichotomy
    for $[\sigma] = \mathsf{TN} + \exists x\,\exists \vec{y} < x\,\sigma_0(\vec{y})$.
  - `not_nat_models_iff_bracketTheory_piecewiseInterprets`, `no_minimum_finite_essUndec`,
    `no_minimal_finite_essUndec`: non-existence of a minimal finitely axiomatizable essentially
    undecidable theory over computable finite signatures.
- `Papers/arxiv_2207_08174/JaniczakAndFirstProof.lean` (Sections 4.1–4.2):
  - `janicz`, `janicz_effective`, `sentA_mutually_independent`,
    `janicz_extended_quantifier_elimination`, `theoryJ_isDecidable`: Janiczak's theorem, extended-signature quantifier elimination, and decidability of `theoryJ`.
  - `IsJXTheory`, `supersmurf`, `aanzienlijkesmurf`, `hulpsmurf_first_proof`,
    `grotesmurf_first_proof`: first proof via computable diagonal avoidance of a fixed RE
    essentially undecidable theory.
- `Papers/arxiv_2207_08174/ShoenfieldAndCompleteness.lean` (Sections 4.3–4.4):
  - `schonesmurf`, `IsTuringPersistent`, `schTheory`, `schTheory_turingEquivalent`,
    `schTheory_isTuringPersistent`, `exists_essUndec_of_re_noncomputable`,
    `example_nonTuringPersistent_of_re_degrees`, `example_essUndec_not_turingPersistent`:
    Shoenfield's splitting theorem, Turing persistence, Shoenfield's
    theory $\mathsf{sch}(a)$, and the Friedberg–Muchnik witness of an essentially undecidable
    theory that is not Turing-persistent.
  - `romo`, `soar`, `hulpsmurf_second_proof`, `grotesmurf_second_proof`,
    `hulpsmurf_second_proof_variant`, `grotesmurf_second_proof_variant`: $\Sigma^0_3$-completeness
    of `Rec` and `Rsep` and both variants of the second proof of
    `\label{hulpsmurf}` and `\label{grotesmurf}`.

## Reusable Library Modules (`PaperLib`)

General background constructions supporting the formalization live in `PaperLib/`:

- **Piecewise multi-dimensional interpretations with parameters**:
  `PaperLib.ModelTheory.Interpretation.{PiecewiseCore,PiecewiseInterpretation,PiecewiseTheory,PiecewiseInfimum,SyntaxCodeMaps,PiecewiseRaw,PiecewiseCoding,PiecewiseValidityCoding,PiecewiseComplexity}`
  (semantic quotients, composition, disjoint-sum marker infimum `theoryInf`, finite-model
  non-interpretability, syntactic coding, uniform RE consequence families, and $\Sigma^0_3$ upper
  bound on `PiecewiseInterprets`).
- **Sequential theories and decidability**:
  `PaperLib.ModelTheory.SequentialTheory.{TheoryTN,TheoryTNCompiler}`,
  `PaperLib.ModelTheory.Decidability.{FiniteModelDecidability,Janiczak,JaniczakElimination,JaniczakDecidability}`.
- **Computability and arithmetical hierarchy**:
  `PaperLib.Computability.Halting.{ShoenfieldSplitting,Sigma3Completeness}`.

## Formalization Notes

This document records statement discrepancies identified between the informal preprint
`main.tex` (Fedor Pakhomov, Juvenal Murwanashyaka, and Albert
Visser, *There are no minimal essentially undecidable Theories*, `arXiv:2207.08174`) and the
verified Lean 4 formalization in `Papers/arxiv_2207_08174/`. Both items below are local
missing consistency guards under the paper's standard convention that essentially undecidable
theories are consistent; both admit compiling counterexamples to the unguarded literal wording
and sharp repaired versions under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and all downstream theorems in the paper remain unaffected and proved in full.

### 1. Missing consistency guard in Theorem `\label{ess_undec_inter_1}`

- **Source location**: `main.tex:235–238` (`arXiv:2207.08174`).
- **Source statement**: "$U$ is essentially undecidable iff every consistent $V$ such that
  $V \rhd U$, is undecidable."
- **Discrepancy**: Throughout Section 3.2 (`main.tex:351–353`) and Section 4.4
  (`main.tex:753`), the paper follows the standard Tarski–Mostowski–Robinson convention
  (`main.tex:232`, `Theory.IsEssentiallyUndecidable`) under which an essentially undecidable
  theory must be consistent (`U.IsSatisfiable`). Under this convention, the right-hand side of
  Theorem `\label{ess_undec_inter_1}` omits the consistency requirement on `U` (and the
  informal definition at `main.tex:231` likewise omits explicitly repeating consistency of the
  base theory). When `U` is inconsistent, no consistent theory `V` piecewise-interprets `U`, so
  the right-hand condition holds vacuously while `U` is not essentially undecidable.
- **Formal counterexample (under standard Lean axioms)**:
  `Papers.arxiv_2207_08174.ess_undec_inter_1_unguarded_counterexample` in
  `Papers/arxiv_2207_08174/Interpretability.lean`, taking the finite empty-signature inconsistent
  theory `U := {⊥}` over `FirstOrder.Language.empty`.
- **Sharp repair**: `Papers.arxiv_2207_08174.ess_undec_inter_1` adds `U.IsSatisfiable` to the
  right-hand characterization:
  `U.IsEssentiallyUndecidable ↔ U.IsSatisfiable ∧ ∀ {L₁} ..., V.IsSatisfiable → V.PiecewiseInterprets U → V.IsUndecidable`.

### 2. Missing consistency guard on `V` in Theorem `\label{ess_undec_inter_2}`(i)

- **Source location**: `main.tex:245–249` (`arXiv:2207.08174`).
- **Source statement**: "If $U$ is essentially undecidable and $V \rhd U$, then $V$ is essentially
  undecidable."
- **Discrepancy**: Under the convention that essential undecidability includes consistency, any
  inconsistent finite-signature theory `V` trivially piecewise-interprets every theory `U` (in
  particular, `FirstOrder.Arithmetic.theoryR`), yet `V` is not essentially undecidable. The
  claim holds once `V` is assumed consistent (`V.IsSatisfiable`).
- **Formal counterexample (under standard Lean axioms)**:
  `Papers.arxiv_2207_08174.ess_undec_inter_2_i_unguarded_counterexample` in
  `Papers/arxiv_2207_08174/Interpretability.lean`, exhibiting
  `V : FirstOrder.Language.empty.Theory := {⊥}` piecewise-interpreting
  `FirstOrder.Arithmetic.theoryR` while failing `IsEssentiallyUndecidable`.
- **Sharp repair**: `Papers.arxiv_2207_08174.ess_undec_inter_2_i` assumes
  `hV : V.IsSatisfiable`. Part (ii) (`main.tex:250–251`, formalized as
  `Papers.arxiv_2207_08174.ess_undec_inter_2_ii`) requires no extra assumption because
  essential undecidability of `U` and `V` already guarantees their consistency, from which
  consistency of `theoryInf U V` follows.
