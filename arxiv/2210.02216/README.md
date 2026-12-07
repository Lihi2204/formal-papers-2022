# Correspondence Theory for Modal Fairtlough–Mendler Semantics of Intuitionistic Modal Logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Zhiguang Zhao's paper *Correspondence Theory for Modal
Fairtlough-Mendler Semantics of Intuitionistic Modal Logic*.

## Formalization Notes

The notes below record verified mathematical statement discrepancies identified while formalizing
Zhiguang Zhao, *Correspondence Theory for Modal Fairtlough-Mendler Semantics of Intuitionistic
Modal Logic* (`arXiv:2210.02216v1`, `Bi_Relational.tex`).

### 1. Section 2.2 — Nucleus Definition Omits Idempotence

- **Source location**: `Bi_Relational.tex`, Section 2.2
  (`\subsection{Nucleus}`), Definition (lines 177–192).
- **Note**: The source defines a nucleus on a Heyting algebra $\mathbb{H}$ as a
  map $j : \mathbb{H} \to \mathbb{H}$ satisfying only
  1. $j(a \land b) = j(a) \land j(b)$, and
  2. $a \le j(a)$,
  and states immediately below (lines 185–191) that idempotence $j(j(a)) = j(a)$ follows from those
  two conditions. Binary meet-preservation and inflationarity on a Heyting algebra entail
  $j(\top) = \top$ and monotonicity $a \le b \Rightarrow j(a) \le j(b)$, but do not entail
  idempotence $j(j(a)) = j(a)$ (or even $j(j(\bot)) = j(\bot)$, which is needed in the fixed-point
  Heyting algebra theorem on lines 200–208 so that $\bot_j = j(\bot)$ lies in $H_j = \{a \in H \mid
  a = j(a)\}$). Standard definitions of a nucleus include $j(j(a)) \le j(a)$ as a third axiom.
- **Lean counterexample**:
  `Papers.arxiv_2210_02216.erratum_meet_preserving_inflationary_not_idempotent_fin3` in
  [Examples.lean](Papers/arxiv_2210_02216/Examples.lean) constructs an explicit counterexample on the three-element Heyting
  algebra `Fin 3` ($0 < 1 < 2$, $\bot = 0$):
  $$j(0) = 1, \qquad j(1) = 2, \qquad j(2) = 2.$$
  This map satisfies $j(a \land b) = j(a) \land j(b)$ and $a \le j(a)$ for all
  $a, b \in \mathrm{Fin}\, 3$, yet $j(j(0)) = 2 \neq 1 = j(0)$ and $j(j(\bot)) \neq j(\bot)$.
- **Formalization repair**: Nuclei are represented via Mathlib's `Nucleus H` in
  [NuclearBitopology.lean](Papers/arxiv_2210_02216/NuclearBitopology.lean) (which includes `idempotent': ∀ a, j (j a) ≤
  j a`), and `RefinedBitopSpace.ro12Nucleus` / `FMFrame.ro12Nucleus` in
  [NuclearBitopology.lean](Papers/arxiv_2210_02216/NuclearBitopology.lean) and [Frames.lean](Papers/arxiv_2210_02216/Frames.lean) prove idempotence
  (`RefinedBitopSpace.ro12Op_idem`) directly for $\mathsf{I}_1 \mathsf{C}_2$. All subsequent
  results in Section 2.2 (`NucleusFixed` Heyting algebra and locale instances) hold under this
  standard definition.

## Source & Attribution

- **Title**: *Correspondence Theory for Modal Fairtlough-Mendler Semantics of Intuitionistic Modal Logic*
- **Author(s)**: Zhiguang Zhao
- **Copyright**: Copyright © 2022 Zhiguang Zhao (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2210.02216](https://arxiv.org/abs/2210.02216)
  (`arXiv:2210.02216`; `arXiv math.LO`, 2022-10-05; staged TeX source at
  `Bi_Relational.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from Zhiguang Zhao's preprint by
  translating and formalizing the mathematical definitions, semantic translations, inductive formula
  hierarchy, algorithm $\mathsf{ALBA}$, and correspondence theorems in Lean 4. No endorsement by or
  affiliation with the original author or copyright holder is implied.

## Scope & Formalization Notes

- **Scope & Axioms**: Formalizes the mathematical definitions, lemmas, propositions, corollaries,
  examples, and theorems across Sections 2–9 of `Bi_Relational.tex`
  (up to `\end{document}`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  with zero `sorry`s and no additional axioms or conditional hypotheses. Section 10 (Conclusions)
  consists of prose discussion and open research directions.
- **Section 2.2 Nucleus Definition**: The source definition of a nucleus omits idempotence
  $j(j(a)) \le j(a)$ while asserting $j(j(a)) = j(a)$ follows from binary meet-preservation and
  inflationarity; the formalization uses Mathlib's `Nucleus` (which includes idempotence) and
  provides an explicit counterexample on `Fin 3` showing why idempotence is independent (see
  `## Formalization Notes`).
- **Sections 7–8 Implementation Notes**:
  - In the Section 7 example ($\Box p \to p$, line 594 of `Bi_Relational.tex`), the inner closure in
    the displayed first-order formula writes subscript $x$ rather than $y$ in
    $\mathsf{RO}^{12}_x(i=y)$; Stage 3 generates the bound-variable $ST_y(\nomi)$ subformula.
  - In Section 8 (lines 619–641), premises of the form $\mathsf{MinVal}_p \le \bot$ (arising when
    $\bot$ appears in $\mathsf{PIA}_p$) remain in the system alongside $\mathsf{MinVal}_p \le p$,
    and propositional variables without lower-bound premises use the $n = 0$ ($\theta = \bot$) case
    of the right-handed Ackermann rule. Under the `IsAckermannReady` invariant, every occurring
    propositional variable satisfies the right-handed Ackermann side-conditions
    (`canAckermann p q = true`) by irreflexivity and transitivity of $<_\Omega$, so `eliminateProps`
    eliminates variables without needing $<_\Omega$ as an input.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2210_02216`.

| Module | Paper Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| [NuclearBitopology.lean](Papers/arxiv_2210_02216/NuclearBitopology.lean) | Sections 2.1–2.2 | `IsDenseNucleus` (`Nucleus.IsDense` bridge), `NucleusFixed` (`HeytingAlgebra`, `Order.Frame`, `orderIsoRange`, `orderIsoSublocale`), `RefinedBitopSpace`, `ro12Nucleus`, and `RefinedBitopSpace.RO12` |
| [Frames.lean](Papers/arxiv_2210_02216/Frames.lean) | Sections 2.1–2.2, 3.2 | `FMFrame`, Alexandroff refinement equivalence, `FMFrame.ro12Nucleus`, `FMFrame.RO12` (`Order.Frame`), and `FMModalFrame` (`SetRel`) |
| [SemanticAlgebras.lean](Papers/arxiv_2210_02216/SemanticAlgebras.lean) | Sections 4, 5.1 | `HeytingAlgebraWithOp`, `FMModalFrame.ComplexBAO`, adjunction $c \dashv e$ (`ro12Closure`, `ro12Embed`), nominal singleton join-density, `blackDiamondK`, and `blackDiamondRO12` |
| [Syntax.lean](Papers/arxiv_2210_02216/Syntax.lean) | Sections 3.1, 5.1, 7, 9 | `BasicFormula`, `Formula`, `Inequality`, `QuasiInequality`, `IsPure`, substitution, and syntactic polarity (`IsPosIn`, `IsNegIn`, `IsPositiveForm`) |
| [Semantics.lean](Papers/arxiv_2210_02216/Semantics.lean) | Sections 3.2, 5.1, 7, 9 | `Valuation`, `FMModel`, `Formula.Satisfies` and `Formula.evalRO12` coincidence, polarity monotonicity, and `BasicFormula.validOn_imp_iff_ineq` |
| [CorrespondenceLanguage.lean](Papers/arxiv_2210_02216/CorrespondenceLanguage.lean) | Sections 5.2–5.3 | `fmCorrespondenceLang`, `fmFrameLang`, `ro12FO`, `Formula.standardTranslation`, and Tarskian adequacy (`Formula.realize_standardTranslation_iff`) |
| [FrameTranslation.lean](Papers/arxiv_2210_02216/FrameTranslation.lean) | Section 7 (Stage 3) | `Formula.pureFrameTranslation`, `foUnivClose`, `pureQuasiListToFrameSentence`, and `validOn_all_pureQuasi_iff_realize_frameSentence` |
| [Inductive.lean](Papers/arxiv_2210_02216/Inductive.lean) | Sections 6, 7, 9 | `IsDependenceOrder`, `BasicFormula.IsInductive`, Stage 1 and Stage 2 rule soundness, and `validOn_rightAckermann_iff` |
| [Preprocessing.lean](Papers/arxiv_2210_02216/Preprocessing.lean) | Sections 7, 9 | `distribAnt`, `distribSuc` (`noAntRedex_distribAnt`, `noSucRedex_distribSuc`), `albaStage1` (`validOn_iff_albaStage1`), `reducePremise`, and `deleteTopPremises` |
| [ALBA.lean](Papers/arxiv_2210_02216/ALBA.lean) | Sections 7, 8, 9 | `reduceConcl`, `eliminateProps`, `alba`, `alba_soundness`, Axiom $\mathsf{T}$ example (`alba_axiomT_eq`), and non-inductive failure check |
| [Success.lean](Papers/arxiv_2210_02216/Success.lean) | Sections 8, 9 | `IsConjPIA`, `IsInductiveSucPrime`, `PremiseReady`, `IsAckermannReady`, `alba_succeeds_of_isInductive`, and `alba_inductive_soundness` |
| [Examples.lean](Papers/arxiv_2210_02216/Examples.lean) | Sections 2–9 | Non-degenerate `threeWorldModalFrame` with non-Boolean $\mathbb{H}_{\mathsf{RO}_{12}}$ and dense `threeWorldRo12Nucleus`, Axiom $\mathsf{T}$ refutation, multi-variable inductive witness, and `Fin 3` nucleus counterexample |
| [../arxiv-2210.02216.lean](Papers/arxiv_2210_02216/) | Sections 2–9 | Public umbrella re-exporting all twelve modules |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2210_02216'
lake exe axioms --module 'Papers.arxiv_2210_02216'
```
