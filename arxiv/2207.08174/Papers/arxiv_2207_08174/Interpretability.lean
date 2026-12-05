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

public import PaperLib.ModelTheory.Interpretation.PiecewiseComplexity
public import PaperLib.ModelTheory.SequentialTheory.TheoryTN

/-!
# Basic Concepts of Piecewise Interpretability and Essential Undecidability

Formalizes Sections 1 and 2 of Fedor Pakhomov, Juvenal Murwanashyaka, and Albert Visser,
*There are no minimal essentially undecidable Theories* (`arXiv:2207.08174`):

- **Binary infimum and lower-semilattice structure**: the disjoint-sum infimum `theoryInf U V`
  ($U \ovee V$) preserves finite signatures, finite axiomatizability, and recursive enumerability,
  and acts as the binary greatest lower bound under `Theory.PiecewiseInterprets` (`\rhd` / `\lhd`).
- **Minimality-to-minimum reduction**: any class of
  countable finite-signature theories closed under `theoryInf` admits an interpretability-minimal
  member only if it admits an interpretability-minimum member (modulo mutual interpretability);
  in particular, this reduces Theorem `\label{grotesmurf}` to Lemma `\label{hulpsmurf}`, and
  performs the corresponding reduction for finitely axiomatizable theories.
- **Essential undecidability and interpretability**: characterization of essential
  undecidability via consistent
  interpreting theories, backward preservation of essential undecidability to consistent theories,
  closure of essential undecidability under `theoryInf`, and compiling counterexamples on `{⊥}`
  documenting the missing consistency side conditions in the unguarded paper statements.

## Main declarations

- `Papers.arxiv_2207_08174.IsInterpretabilityMinimal`,
  `Papers.arxiv_2207_08174.IsInterpretabilityMinimum`,
  `Papers.arxiv_2207_08174.isInterpretabilityMinimum_of_isInterpretabilityMinimal`:
  minimality and minimum predicates for finite-signature computable theory classes and the general
  reduction via `theoryInf`.
- `Papers.arxiv_2207_08174.exists_minimum_of_exists_minimal_re_essUndec`,
  `Papers.arxiv_2207_08174.exists_minimum_of_exists_minimal_finite_essUndec`:
  reductions for recursively enumerable and finitely axiomatizable essentially undecidable
  theories.
- `Papers.arxiv_2207_08174.ess_undec_inter_1`,
  `Papers.arxiv_2207_08174.ess_undec_inter_1_unguarded_counterexample`,
  `Papers.arxiv_2207_08174.ess_undec_inter_2_i`,
  `Papers.arxiv_2207_08174.ess_undec_inter_2_i_unguarded_counterexample`,
  `Papers.arxiv_2207_08174.ess_undec_inter_2_ii`:
  Section 2 theorems on essential undecidability and piecewise interpretability, together with
  counterexamples for unsatisfiable theories.

## Source correspondence

- `main.tex` (`arXiv:2207.08174`, Sections 1–2):
  - `\label{grotesmurf}`, `\label{hulpsmurf}`: `IsInterpretabilityMinimal`,
    `IsInterpretabilityMinimum`, `exists_minimum_of_exists_minimal_re_essUndec`.
  - `\label{ess_undec_inter_1}`: `ess_undec_inter_1`,
    `ess_undec_inter_1_unguarded_counterexample`.
  - `\label{ess_undec_inter_2}`: `ess_undec_inter_2_i`,
    `ess_undec_inter_2_i_unguarded_counterexample`, `ess_undec_inter_2_ii`.

## Formalization Notes

See `README.md#formalization-notes` (items 1–2): Theorems `\label{ess_undec_inter_1}` and
`\label{ess_undec_inter_2}`(i) omit the consistency (`IsSatisfiable`) guard on `U` (RHS) and `V`,
respectively, under the standard convention where essential undecidability includes consistency.
-/

public section

namespace Papers.arxiv_2207_08174

open FirstOrder FirstOrder.Language

section MinimalityAndInfimum

/-- A predicate on finite-signature computable first-order theories. -/
abbrev FiniteSigTheoryPred : Type 1 :=
  ∀ {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)], L.Theory → Prop

/-- A theory `T₀` in class `P` is **interpretability-minimal** in `P` if every `U` in `P`
interpretable in `T₀` (`T₀ ▷ U`, i.e., `U ◁ T₀`) also interprets `T₀` (`U ▷ T₀`). -/
def IsInterpretabilityMinimal (P : FiniteSigTheoryPred)
    {L₀ : Language.{0, 0}} [ComputableLanguage L₀]
    [Finite (Σ n, L₀.Functions n)] [Finite (Σ n, L₀.Relations n)]
    (T₀ : L₀.Theory) : Prop :=
  P T₀ ∧
    ∀ {L : Language.{0, 0}} [ComputableLanguage L]
      [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
      (U : L.Theory), P U → T₀.PiecewiseInterprets U → U.PiecewiseInterprets T₀

/-- Definitional unfolding of `IsInterpretabilityMinimal`. -/
theorem isInterpretabilityMinimal_def (P : FiniteSigTheoryPred)
    {L₀ : Language.{0, 0}} [ComputableLanguage L₀]
    [Finite (Σ n, L₀.Functions n)] [Finite (Σ n, L₀.Relations n)]
    (T₀ : L₀.Theory) :
    IsInterpretabilityMinimal P T₀ =
      (P T₀ ∧
        ∀ {L : Language.{0, 0}} [ComputableLanguage L]
          [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
          (U : L.Theory), P U → T₀.PiecewiseInterprets U → U.PiecewiseInterprets T₀) := by rfl

/-- Characterization of `IsInterpretabilityMinimal`. -/
@[simp] theorem isInterpretabilityMinimal_iff (P : FiniteSigTheoryPred)
    {L₀ : Language.{0, 0}} [ComputableLanguage L₀]
    [Finite (Σ n, L₀.Functions n)] [Finite (Σ n, L₀.Relations n)]
    (T₀ : L₀.Theory) :
    IsInterpretabilityMinimal P T₀ ↔
      (P T₀ ∧
        ∀ {L : Language.{0, 0}} [ComputableLanguage L]
          [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
          (U : L.Theory), P U → T₀.PiecewiseInterprets U → U.PiecewiseInterprets T₀) := Iff.rfl

/-- A theory `T₀` in class `P` is an **interpretability-minimum** in `P` if every `U` in `P`
interprets `T₀` (`U ▷ T₀`, i.e., `T₀ ◁ U`). -/
def IsInterpretabilityMinimum (P : FiniteSigTheoryPred)
    {L₀ : Language.{0, 0}} [ComputableLanguage L₀]
    [Finite (Σ n, L₀.Functions n)] [Finite (Σ n, L₀.Relations n)]
    (T₀ : L₀.Theory) : Prop :=
  P T₀ ∧
    ∀ {L : Language.{0, 0}} [ComputableLanguage L]
      [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
      (U : L.Theory), P U → U.PiecewiseInterprets T₀

/-- Definitional unfolding of `IsInterpretabilityMinimum`. -/
theorem isInterpretabilityMinimum_def (P : FiniteSigTheoryPred)
    {L₀ : Language.{0, 0}} [ComputableLanguage L₀]
    [Finite (Σ n, L₀.Functions n)] [Finite (Σ n, L₀.Relations n)]
    (T₀ : L₀.Theory) :
    IsInterpretabilityMinimum P T₀ =
      (P T₀ ∧
        ∀ {L : Language.{0, 0}} [ComputableLanguage L]
          [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
          (U : L.Theory), P U → U.PiecewiseInterprets T₀) := by rfl

/-- Characterization of `IsInterpretabilityMinimum`. -/
@[simp] theorem isInterpretabilityMinimum_iff (P : FiniteSigTheoryPred)
    {L₀ : Language.{0, 0}} [ComputableLanguage L₀]
    [Finite (Σ n, L₀.Functions n)] [Finite (Σ n, L₀.Relations n)]
    (T₀ : L₀.Theory) :
    IsInterpretabilityMinimum P T₀ ↔
      (P T₀ ∧
        ∀ {L : Language.{0, 0}} [ComputableLanguage L]
          [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
          (U : L.Theory), P U → U.PiecewiseInterprets T₀) := Iff.rfl

/-- Any interpretability-minimum theory in `P` is interpretability-minimal in `P`. -/
theorem isInterpretabilityMinimal_of_isInterpretabilityMinimum {P : FiniteSigTheoryPred}
    {L₀ : Language.{0, 0}} [ComputableLanguage L₀]
    [Finite (Σ n, L₀.Functions n)] [Finite (Σ n, L₀.Relations n)]
    {T₀ : L₀.Theory} (hmin : IsInterpretabilityMinimum P T₀) :
    IsInterpretabilityMinimal P T₀ :=
  ⟨hmin.1, fun U hU _ ↦ hmin.2 U hU⟩

/-- Closure of a class `P` under the binary disjoint-sum infimum `theoryInf`. -/
abbrev ClosedUnderTheoryInf (P : FiniteSigTheoryPred) : Prop :=
  ∀ {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₁.Relations n)]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {U : L₁.Theory} {V : L₂.Theory}, P U → P V → P (theoryInf U V)

/-- If a class `P` of finite-signature computable theories is closed under `theoryInf`, then any
interpretability-minimal member `T₀` of `P` is an interpretability-minimum in `P`. -/
theorem isInterpretabilityMinimum_of_isInterpretabilityMinimal
    {P : FiniteSigTheoryPred} (hclosed : ClosedUnderTheoryInf P)
    {L₀ : Language.{0, 0}} [ComputableLanguage L₀]
    [Finite (Σ n, L₀.Functions n)] [Finite (Σ n, L₀.Relations n)]
    {T₀ : L₀.Theory} (hmin : IsInterpretabilityMinimal P T₀) :
    IsInterpretabilityMinimum P T₀ := by
  refine ⟨hmin.1, fun {L} _ _ _ U hU ↦ ?_⟩
  let W := theoryInf T₀ U
  have hW : P W := hclosed hmin.1 hU
  have hTW : T₀.PiecewiseInterprets W := piecewiseInterprets_theoryInf_left T₀ U
  have hWT : W.PiecewiseInterprets T₀ := hmin.2 W hW hTW
  have hUW : U.PiecewiseInterprets W := piecewiseInterprets_theoryInf_right T₀ U
  exact hUW.trans hWT

/-- The class of recursively enumerable essentially undecidable theories in computable finite
signatures is closed under `theoryInf`. -/
theorem closedUnderTheoryInf_re_essUndec :
    ClosedUnderTheoryInf (fun {_} _ _ _ T ↦ T.IsRE ∧ T.IsEssentiallyUndecidable) :=
  fun hU hV ↦ ⟨theoryInf_isRE hU.1 hV.1, hU.2.theoryInf hV.2⟩

/-- The class of finitely axiomatizable essentially undecidable theories in computable finite
signatures is closed under `theoryInf`. -/
theorem closedUnderTheoryInf_finite_essUndec :
    ClosedUnderTheoryInf (fun {_} _ _ _ T ↦ T.Finite ∧ T.IsEssentiallyUndecidable) :=
  fun hU hV ↦ ⟨theoryInf_finite hU.1 hV.1, hU.2.theoryInf hV.2⟩

/-- **Section 1–2 Reduction (RE case)**: if there exists an interpretability-minimal recursively
enumerable essentially undecidable theory, then there exists an interpretability-minimum one. -/
theorem exists_minimum_of_exists_minimal_re_essUndec :
    (∃ (L : Language.{0, 0}) (_ : ComputableLanguage L)
      (_ : Finite (Σ n, L.Functions n)) (_ : Finite (Σ n, L.Relations n)) (T : L.Theory),
      IsInterpretabilityMinimal
        (fun {_} _ _ _ U ↦ U.IsRE ∧ U.IsEssentiallyUndecidable) T) →
    (∃ (L : Language.{0, 0}) (_ : ComputableLanguage L)
      (_ : Finite (Σ n, L.Functions n)) (_ : Finite (Σ n, L.Relations n)) (T : L.Theory),
      IsInterpretabilityMinimum
        (fun {_} _ _ _ U ↦ U.IsRE ∧ U.IsEssentiallyUndecidable) T) := by
  rintro ⟨L, hL, hF, hR, T, hmin⟩
  exact ⟨L, hL, hF, hR, T,
    isInterpretabilityMinimum_of_isInterpretabilityMinimal
      closedUnderTheoryInf_re_essUndec hmin⟩

/-- **Section 1–2 Reduction (finitely axiomatizable case)**: if there exists an
interpretability-minimal finitely axiomatizable essentially undecidable theory, then there exists
an interpretability-minimum one. -/
theorem exists_minimum_of_exists_minimal_finite_essUndec :
    (∃ (L : Language.{0, 0}) (_ : ComputableLanguage L)
      (_ : Finite (Σ n, L.Functions n)) (_ : Finite (Σ n, L.Relations n)) (T : L.Theory),
      IsInterpretabilityMinimal
        (fun {_} _ _ _ U ↦ U.Finite ∧ U.IsEssentiallyUndecidable) T) →
    (∃ (L : Language.{0, 0}) (_ : ComputableLanguage L)
      (_ : Finite (Σ n, L.Functions n)) (_ : Finite (Σ n, L.Relations n)) (T : L.Theory),
      IsInterpretabilityMinimum
        (fun {_} _ _ _ U ↦ U.Finite ∧ U.IsEssentiallyUndecidable) T) := by
  rintro ⟨L, hL, hF, hR, T, hmin⟩
  exact ⟨L, hL, hF, hR, T,
    isInterpretabilityMinimum_of_isInterpretabilityMinimal
      closedUnderTheoryInf_finite_essUndec hmin⟩

/-- Every unsatisfiable theory trivially piecewise-interprets any theory. -/
theorem piecewiseInterprets_of_not_isSatisfiable {L L' : Language.{0, 0}}
    {T : L.Theory} (hT : ¬ T.IsSatisfiable) (S : L'.Theory) :
    T.PiecewiseInterprets S :=
  (Theory.interprets_of_not_isSatisfiable hT S).piecewise

end MinimalityAndInfimum

section EssentialUndecidabilityAndInfimum

/-- **Theorem `\ref{ess_undec_inter_1}` (repaired with consistency of `U`)**: a theory `U` in a
computable finite signature is essentially undecidable if and only if `U` is consistent and every
consistent theory `V` (over a computable language) piecewise-interpreting `U` is undecidable. -/
theorem ess_undec_inter_1 {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)] (U : L.Theory) :
    U.IsEssentiallyUndecidable ↔
      U.IsSatisfiable ∧ ∀ {L₁ : Language.{0, 0}} [ComputableLanguage L₁]
        (V : L₁.Theory), V.IsSatisfiable → V.PiecewiseInterprets U → V.IsUndecidable :=
  Theory.isEssentiallyUndecidable_iff_forall_piecewiseInterprets U

/-- **Counterexample to unguarded `\ref{ess_undec_inter_1}`**: for the inconsistent theory
`U = {⊥}` in `Language.empty`, every consistent theory `V` piecewise-interpreting `U` is
vacuously undecidable (since no consistent theory can interpret `{⊥}`), yet `U` is not essentially
undecidable. -/
theorem ess_undec_inter_1_unguarded_counterexample :
    let U : Language.empty.Theory := {⊥}
    (∀ {L₁ : Language.{0, 0}} [ComputableLanguage L₁] (V : L₁.Theory),
      V.IsSatisfiable → V.PiecewiseInterprets U → V.IsUndecidable) ∧
      ¬ U.IsEssentiallyUndecidable := by
  intro U
  refine ⟨fun {L₁} _ V hV hVU ↦ ?_, fun hU ↦ ?_⟩
  · obtain ⟨M⟩ := hVU.isSatisfiable hV
    exact False.elim (M.is_model.realize_of_mem ⊥ rfl)
  · obtain ⟨M⟩ := hU.1
    exact M.is_model.realize_of_mem ⊥ rfl

/-- **Theorem `\ref{ess_undec_inter_2}` (i) (repaired with consistency of `V`)**: if `U` is
essentially undecidable, `V` is consistent, and `V` piecewise-interprets `U`, then `V` is
essentially undecidable. -/
theorem ess_undec_inter_2_i {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {U : L₂.Theory} {V : L₁.Theory} (hU : U.IsEssentiallyUndecidable)
    (hV : V.IsSatisfiable) (hI : V.PiecewiseInterprets U) :
    V.IsEssentiallyUndecidable :=
  hU.of_piecewiseInterprets hV hI

/-- **Counterexample to unguarded `\ref{ess_undec_inter_2}`(i)**: the inconsistent theory
`V = {⊥}` over `Language.empty` trivially piecewise-interprets the essentially undecidable theory
`FirstOrder.Arithmetic.theoryR`, yet `V` is not essentially undecidable. -/
theorem ess_undec_inter_2_i_unguarded_counterexample :
    let V : Language.empty.Theory := {⊥}
    FirstOrder.Arithmetic.theoryR.IsEssentiallyUndecidable ∧
      V.PiecewiseInterprets FirstOrder.Arithmetic.theoryR ∧
      ¬ V.IsEssentiallyUndecidable := by
  intro V
  have hnsat : ¬ V.IsSatisfiable := by
    rintro ⟨M⟩
    exact M.is_model.realize_of_mem ⊥ rfl
  refine ⟨FirstOrder.Arithmetic.theoryR_isEssentiallyUndecidable,
    piecewiseInterprets_of_not_isSatisfiable hnsat FirstOrder.Arithmetic.theoryR,
    fun hV ↦ hnsat hV.1⟩

/-- **Theorem `\ref{ess_undec_inter_2}` (ii)**: if `U` and `V` are essentially undecidable over
computable languages, then `theoryInf U V` (`U ⋎ V`) is essentially undecidable. -/
theorem ess_undec_inter_2_ii {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂]
    {U : L₁.Theory} {V : L₂.Theory}
    (hU : U.IsEssentiallyUndecidable) (hV : V.IsEssentiallyUndecidable) :
    (theoryInf U V).IsEssentiallyUndecidable :=
  hU.theoryInf hV

end EssentialUndecidabilityAndInfimum

end Papers.arxiv_2207_08174
