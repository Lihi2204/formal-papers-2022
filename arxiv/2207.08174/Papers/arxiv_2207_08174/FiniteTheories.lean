module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Pakhomov, Juvenal Murwanashyaka,
   Albert Visser, "There are no minimal essentially undecidable Theories", arXiv:2207.08174,
   https://arxiv.org/abs/2207.08174. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08174.Interpretability
public import PaperLib.ModelTheory.Decidability.FiniteModelDecidability
public import PaperLib.ModelTheory.SequentialTheory.TheoryTNCompiler

import PaperLib.Computability.Halting.Completeness
import TauCeti.Computability.RE

/-!
# Finitely Axiomatisable Theories and Non-Minimality

Formalizes Section 3 of Fedor Pakhomov, Juvenal Murwanashyaka, and Albert Visser,
*There are no minimal essentially undecidable Theories* (`arXiv:2207.08174`):

- **Theories of a number ($\mathsf{TN}$) and pure $\Sigma_1$ brackets** (`§3.1`):
  Visser's finite theory `theoryTN` (`TN1`–`TN10`), pure $\Sigma_1$ sentences `PureSigma1Sentence`,
  the normal-form compiler `compileOrderSigma1`, and the bracket theory
  `σ.bracketTheory := insert σ.bracketAxiom theoryTN` ($[\sigma]$), satisfying finite-model
  existence (`Fin (m + 1) ⊨ σ.bracketTheory`) when `ℕ ⊨ σ.toSentence` and essential
  undecidability (when consistent) via interpretation of `theoryR` when `¬ (ℕ ⊨ σ.toSentence)`.
- **Non-existence of a minimal finitely axiomatisable essentially undecidable theory** (`§3.2`):
  reduces any hypothetical interpretability-minimal finitely axiomatisable essentially undecidable
  theory to an interpretability-minimum `A₀` via `theoryInf`, proves the separation equivalence
  `¬ (ℕ ⊨ σ.toSentence) ↔ σ.bracketTheory.PiecewiseInterprets A₀`, applies this to the computable
  bracket family representing `Nat.Partrec.diagonalHaltingSet`, and derives a contradiction from
  `REPred` closure of piecewise interpretability into a fixed finite theory `A₀`.

## Main declarations

- `Papers.arxiv_2207_08174.bracketTheory_finite_model_of_nat_models`,
  `Papers.arxiv_2207_08174.bracketTheory_isEssentiallyUndecidable_of_not_nat_models`:
  Section 3.1 dichotomy for the bracket theory $[\sigma]$.
- `Papers.arxiv_2207_08174.not_nat_models_iff_bracketTheory_piecewiseInterprets`:
  key equivalence $\mathbb{N} \not\models \sigma \iff [\sigma] \rhd A^\star$.
- `Papers.arxiv_2207_08174.no_minimum_finite_essUndec`,
  `Papers.arxiv_2207_08174.no_minimal_finite_essUndec`:
  non-existence of an interpretability-minimum and interpretability-minimal finitely axiomatisable
  essentially undecidable theory (Section 3.2).

## Source correspondence

- `main.tex` (`arXiv:2207.08174`, Section 3):
  - Section 3.1: `theoryTN`, `PureSigma1Sentence.bracketTheory`,
    `compileOrderSigma1`, `bracketTheory_finite_model_of_nat_models`,
    `bracketTheory_isEssentiallyUndecidable_of_not_nat_models`.
  - Section 3.2 (Main Theorem for finitely axiomatisable theories):
    `not_nat_models_iff_bracketTheory_piecewiseInterprets`, `no_minimum_finite_essUndec`,
    `no_minimal_finite_essUndec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08174

open FirstOrder FirstOrder.Language FirstOrder.Arithmetic

section BracketTheoryProperties

/-- **Section 3.1 (True case)**: if a pure $\Sigma_1$-sentence `σ` holds in `ℕ`, then
`σ.bracketTheory` (`[σ]`) admits a finite nonempty model `Fin (m + 1)`. -/
theorem bracketTheory_finite_model_of_nat_models (σ : PureSigma1Sentence)
    (hσ : ℕ ⊨ σ.toSentence) : ∃ m : ℕ, Fin (m + 1) ⊨ σ.bracketTheory :=
  exists_finSucc_models_bracketTheory_of_nat_models σ hσ

/-- **Section 3.1 (False consistent case)**: if a pure $\Sigma_1$-sentence `σ` is false in `ℕ`
and `σ.bracketTheory` is consistent, then `σ.bracketTheory` is essentially undecidable. -/
theorem bracketTheory_isEssentiallyUndecidable_of_not_nat_models (σ : PureSigma1Sentence)
    (hσ : ¬ (ℕ ⊨ σ.toSentence)) (hsat : σ.bracketTheory.IsSatisfiable) :
    σ.bracketTheory.IsEssentiallyUndecidable :=
  Theory.isEssentiallyUndecidable_of_interprets_theoryR hsat
    ⟨tnToArithInterp, σ.bracketTheory_interpretsVia_theoryR_of_not_nat_models hσ⟩

/-- **Section 3.1 (Normal-form bridge)**: every `IsOrderSigma1` sentence `φ` of
`Language.arithmetic` compiles effectively to a `PureSigma1Sentence` with identical truth value in
`ℕ`. -/
theorem bracketTheory_of_isOrderSigma1 {φ : Language.arithmetic.Sentence}
    (hφ : φ.IsOrderSigma1) :
    (ℕ ⊨ (compileOrderSigma1 φ).toSentence) ↔ (ℕ ⊨ φ) :=
  compileOrderSigma1_nat_models_iff hφ

end BracketTheoryProperties

section NoMinimalFiniteTheory

private lemma computablePred_or_bool {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a ↦ p a ∨ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) || decide (q a)) = true)
    (Primrec.or.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma rePred_theoryCodes_bracketFamily {f : ℕ → PureSigma1Sentence}
    (hf : Computable fun n ↦ Language.encodeSentence (f n).bracketAxiom) :
    REPred fun p : ℕ × ℕ ↦ theoryCodes Language.tn ((f p.1).bracketTheory) p.2 := by
  classical
  let tnCodes : List ℕ := theoryTN_finite.toFinset.toList.map Language.encodeSentence
  have hmemTN : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ tnCodes :=
    ((PrimrecRel.exists_mem_list (R := fun (a b : ℕ) ↦ a = b) Primrec.eq).comp
      (Primrec.const tnCodes) Primrec.snd).computablePred.of_eq fun _ ↦ by simp
  have heqAx : ComputablePred fun p : ℕ × ℕ ↦
      p.2 = Language.encodeSentence (f p.1).bracketAxiom :=
    (Computable.computablePred (p := fun p : ℕ × ℕ ↦
      decide (p.2 = Language.encodeSentence (f p.1).bracketAxiom) = true)
      ((Primrec.eq (α := ℕ)).decide.to_comp.comp Computable.snd
        (hf.comp Computable.fst))).of_eq fun _ ↦ by simp
  refine (computablePred_or_bool heqAx hmemTN).to_re.of_eq fun ⟨n, c⟩ ↦ ?_
  simp only [theoryCodes_iff, PureSigma1Sentence.bracketTheory_def, Set.mem_insert_iff, tnCodes,
    List.mem_map]
  constructor
  · rintro (rfl | ⟨τ, hτ, rfl⟩)
    · exact ⟨(f n).bracketAxiom, Or.inl rfl, rfl⟩
    · refine ⟨τ, Or.inr ?_, rfl⟩
      simpa using hτ
  · rintro ⟨τ, hτ, rfl⟩
    rcases hτ with rfl | hτ
    · exact Or.inl rfl
    · exact Or.inr ⟨τ, by simpa using hτ, rfl⟩

/-- **Section 3.2 Key Equivalence**: if `A₀` is an interpretability-minimum finitely axiomatizable
essentially undecidable theory in a computable finite signature, then for every pure
$\Sigma_1$-sentence `σ`, `ℕ ⊭ σ.toSentence` if and only if `σ.bracketTheory` piecewise-interprets
`A₀`. -/
theorem not_nat_models_iff_bracketTheory_piecewiseInterprets
    {L₀ : Language.{0, 0}} [ComputableLanguage L₀]
    [Finite (Σ n, L₀.Functions n)] [Finite (Σ n, L₀.Relations n)]
    {A₀ : L₀.Theory}
    (hmin : IsInterpretabilityMinimum
      (fun {_} _ _ _ U ↦ U.Finite ∧ U.IsEssentiallyUndecidable) A₀)
    (σ : PureSigma1Sentence) :
    ¬ (ℕ ⊨ σ.toSentence) ↔ σ.bracketTheory.PiecewiseInterprets A₀ := by
  have hmin' := (isInterpretabilityMinimum_iff _ _).1 hmin
  constructor
  · intro hnot
    by_cases hsat : σ.bracketTheory.IsSatisfiable
    · exact hmin'.2 σ.bracketTheory ⟨σ.bracketTheory_finite,
        bracketTheory_isEssentiallyUndecidable_of_not_nat_models σ hnot hsat⟩
    · exact piecewiseInterprets_of_not_isSatisfiable hsat A₀
  · intro hpi htrue
    obtain ⟨m, hm⟩ := bracketTheory_finite_model_of_nat_models σ htrue
    exact Theory.not_piecewiseInterprets_of_finite_model hmin'.1.2 (Fin (m + 1)) hpi

/-- **Section 3.2 (No minimum)**: there is no interpretability-minimum finitely axiomatisable
essentially undecidable theory over a computable finite signature. -/
theorem no_minimum_finite_essUndec :
    ¬ ∃ (L₀ : Language.{0, 0}) (_ : ComputableLanguage L₀)
      (_ : Finite (Σ n, L₀.Functions n)) (_ : Finite (Σ n, L₀.Relations n)) (A₀ : L₀.Theory),
      IsInterpretabilityMinimum
        (fun {_} _ _ _ U ↦ U.Finite ∧ U.IsEssentiallyUndecidable) A₀ := by
  rintro ⟨L₀, _, _, _, A₀, hmin⟩
  have hmin' := (isInterpretabilityMinimum_iff _ _).1 hmin
  obtain ⟨f, hcomp, hf, -⟩ := exists_computable_bracketFamily_diagonalHaltingSet
  have hre : REPred fun n ↦ (f n).bracketTheory.PiecewiseInterprets A₀ :=
    Theory.rePred_piecewiseInterprets_of_finite
      (rePred_theoryCodes_bracketFamily hcomp) hmin'.1.1
  have hcompl : REPred fun n ↦ n ∉ Nat.Partrec.diagonalHaltingSet :=
    hre.of_eq fun n ↦ by
      rw [← hf n]
      exact (not_nat_models_iff_bracketTheory_piecewiseInterprets hmin (f n)).symm
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not hcompl

/-- **Theorem (Section 3.2)**: there is no interpretability-minimal finitely axiomatisable
essentially undecidable theory over a computable finite signature. -/
theorem no_minimal_finite_essUndec :
    ¬ ∃ (L₀ : Language.{0, 0}) (_ : ComputableLanguage L₀)
      (_ : Finite (Σ n, L₀.Functions n)) (_ : Finite (Σ n, L₀.Relations n)) (A₀ : L₀.Theory),
      IsInterpretabilityMinimal
        (fun {_} _ _ _ U ↦ U.Finite ∧ U.IsEssentiallyUndecidable) A₀ :=
  fun h ↦ no_minimum_finite_essUndec (exists_minimum_of_exists_minimal_finite_essUndec h)

end NoMinimalFiniteTheory

end Papers.arxiv_2207_08174
