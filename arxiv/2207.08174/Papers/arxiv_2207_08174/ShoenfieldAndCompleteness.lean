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
public import PaperLib.Computability.Halting.Sigma3Completeness
public import PaperLib.ModelTheory.Decidability.JaniczakDecidability

import PaperLib.Computability.Primrec.NormalForm
import PaperLib.Computability.TuringDegree.Basic
import PaperLib.ModelTheory.Interpretation.PiecewiseCoding
import TauCeti.Computability.FriedbergMuchnik.Basic
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.RE

/-!
# Shoenfield's Splitting Theorem and Second Proof of Non-Minimality

Formalizes Sections 4.3 and 4.4 of Fedor Pakhomov, Juvenal Murwanashyaka, and Albert Visser,
*There are no minimal essentially undecidable Theories* (`arXiv:2207.08174`):

- **Shoenfield's splitting theorem** (`§4.3`): uniform computable compilers
  mapping any RE index `a` of an RE set $\mathcal{A}$ to RE indices `b` and `c` of disjoint RE sets
  $\mathcal{B}, \mathcal{C} \le_{\mathsf{T}} \mathcal{A}$ such that every RE separator $\mathcal{D}$
  satisfies $\mathcal{A} \le_{\mathsf{T}} \mathcal{D}$.
- **Turing persistence and Shoenfield's theory `sch(a)`** (`§4.3`): definition of Turing
  persistence `IsTuringPersistent`, downward Turing reducibility along piecewise interpretations
  from consistent RE theories, essential undecidability of undecidable Turing-persistent
  theories, Turing degree and Turing persistence of `schTheory a`, existence of an essentially
  undecidable theory in every noncomputable RE Turing degree, and the explicit counterexample
  (`U₀ ⊆ U₁ ⊆ U₂`) showing that essential undecidability does not imply Turing persistence and
  neither property is preserved under RE extensions.
- **Second proof of non-minimality** (`§4.4`): $\Sigma^0_3$-completeness of `Code.recSet`
  (`Rec`, Rogers–Mostowski) and
  `Code.rsepSet` (`Rsep`, Soare), together with both $\Sigma^0_3$-complexity reductions from `Rec`
  (via `schTheory`) and `Rsep` (via `soTheory`) establishing that no RE essentially undecidable
  theory is interpretability-minimum or interpretability-minimal.

## Main declarations

- `Papers.arxiv_2207_08174.schonesmurf`: Shoenfield's effective splitting theorem.
- `Papers.arxiv_2207_08174.theoryConseqSet`, `Papers.arxiv_2207_08174.IsTuringPersistent`:
  consequence-code oracle and Turing persistence for RE theories.
- `Papers.arxiv_2207_08174.schTheory`,
  `Papers.arxiv_2207_08174.schTheory_turingEquivalent`,
  `Papers.arxiv_2207_08174.schTheory_isTuringPersistent`,
  `Papers.arxiv_2207_08174.exists_essUndec_of_re_noncomputable`: Shoenfield's theory `sch(a)`
  and essentially undecidable theories in every noncomputable RE Turing degree.
- `Papers.arxiv_2207_08174.example_nonTuringPersistent_of_re_degrees`,
  `Papers.arxiv_2207_08174.example_essUndec_not_turingPersistent`: Section 4.3 example of
  essentially undecidable theories lacking Turing persistence (`U₀ ⊆ U₁ ⊆ U₂`).
- `Papers.arxiv_2207_08174.romo`, `Papers.arxiv_2207_08174.soar`: $\Sigma^0_3$-completeness of
  `Rec` and `Rsep`.
- `Papers.arxiv_2207_08174.hulpsmurf_second_proof`,
  `Papers.arxiv_2207_08174.grotesmurf_second_proof`,
  `Papers.arxiv_2207_08174.hulpsmurf_second_proof_variant`,
  `Papers.arxiv_2207_08174.grotesmurf_second_proof_variant`: second proof (via `Rec` and
  `Rsep`) of non-existence of an interpretability-minimum and interpretability-minimal RE
  essentially undecidable theory.

## Source correspondence

- `main.tex` (`arXiv:2207.08174`, Sections 4.3–4.4):
  - `\label{schonesmurf}`: `schonesmurf`.
  - Section 4.3 (Turing-persistence, `sch(a)`, Example): `IsTuringPersistent`,
    `IsTuringPersistent.turingReducible_of_piecewiseInterprets`,
    `IsTuringPersistent.isEssentiallyUndecidable_of_not_isDecidable`,
    `schTheory`, `schTheory_turingEquivalent`, `schTheory_isTuringPersistent`,
    `exists_essUndec_of_re_noncomputable`, `example_essUndec_not_turingPersistent`.
  - `\label{romo}`, `\label{soar}`: `romo`, `soar`.
  - `\label{hulpsmurf}`, `\label{grotesmurf}` (second proof and variant):
    `hulpsmurf_second_proof`, `grotesmurf_second_proof`, `hulpsmurf_second_proof_variant`,
    `grotesmurf_second_proof_variant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08174

open FirstOrder FirstOrder.Language
open Nat.Partrec (Code)
open Encodable Denumerable TauCeti.ArithmeticalHierarchy
open scoped Computability

private local instance instFiniteLangEquivFuncs : Finite (Σ n, langEquiv.Functions n) :=
  Finite.of_equiv Empty
    { toFun := fun x ↦ Empty.elim x, invFun := fun ⟨_, f⟩ ↦ Empty.elim f
      left_inv := fun x ↦ Empty.elim x, right_inv := fun ⟨_, f⟩ ↦ Empty.elim f }

private local instance instFiniteLangEquivRels : Finite (Σ n, langEquiv.Relations n) :=
  Finite.of_equiv Unit
    { toFun := fun _ ↦ ⟨2, .eqv⟩, invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, r⟩ ↦ by cases r; rfl }

section ShoenfieldAndPersistence

/-- **Theorem `\ref{schonesmurf}` (Shoenfield)**: from any RE index `a`, one can effectively compute
RE indices `bIdx a` and `cIdx a` of disjoint RE sets `B, C` such that `B ≤ᵀ A`, `C ≤ᵀ A`, and every
RE separator `D` (`B ⊆ D` and `Disjoint C D`) computes `A`. -/
theorem schonesmurf :
    ∃ bIdx cIdx : ℕ → ℕ, Computable bIdx ∧ Computable cIdx ∧
      ∀ a : ℕ,
        let A := (Denumerable.ofNat Code a).domSet (α := ℕ)
        let B := (Denumerable.ofNat Code (bIdx a)).domSet (α := ℕ)
        let C := (Denumerable.ofNat Code (cIdx a)).domSet (α := ℕ)
        B.oracle ≤ᵀ A.oracle ∧ C.oracle ≤ᵀ A.oracle ∧ Disjoint B C ∧
          ∀ D : Set ℕ, REPred (· ∈ D) → B ⊆ D → Disjoint C D → A.oracle ≤ᵀ D.oracle := by
  refine ⟨fun a ↦ encode (Code.shoenfieldBCode a),
    fun a ↦ encode (Code.shoenfieldCCode a),
    Computable.encode.comp Code.computable_shoenfieldBCode,
    Computable.encode.comp Code.computable_shoenfieldCCode, fun a ↦ ?_⟩
  dsimp only
  rw [Denumerable.ofNat_encode, Denumerable.ofNat_encode,
    Code.domSet_shoenfieldBCode, Code.domSet_shoenfieldCCode, ← Code.shoenfieldA_eq_domSet a]
  obtain ⟨_, _, hdisj, hBA, hCA, hsep⟩ := Code.shoenfield_splitting a
  exact ⟨hBA, hCA, hdisj, hsep⟩

/-- The set of Gödel codes of semantic consequences of a first-order theory `U`. -/
def theoryConseqSet (L : Language.{0, 0}) [ComputableLanguage L] (U : L.Theory) : Set ℕ :=
  { c | U.consequenceCodes c }

/-- Definitional unfolding of `theoryConseqSet`. -/
theorem theoryConseqSet_def (L : Language.{0, 0}) [ComputableLanguage L] (U : L.Theory) :
    theoryConseqSet L U = { c | U.consequenceCodes c } := by rfl

/-- Membership characterization of `theoryConseqSet`. -/
@[simp] theorem mem_theoryConseqSet (L : Language.{0, 0}) [ComputableLanguage L]
    (U : L.Theory) (c : ℕ) :
    c ∈ theoryConseqSet L U ↔ U.consequenceCodes c := Iff.rfl

private lemma rePred_theoryConseqSet {L : Language.{0, 0}} [ComputableLanguage L]
    {U : L.Theory} (hU : U.IsRE) : REPred (· ∈ theoryConseqSet L U) :=
  Theory.isRE_consequenceCodes_of_isRE hU

private lemma turingReducible_theoryConseqSet_of_equiv {L : Language.{0, 0}} [ComputableLanguage L]
    {U V : L.Theory} (h : ∀ σ : L.Sentence, U ⊨ᵇ σ ↔ V ⊨ᵇ σ) :
    (theoryConseqSet L U).oracle ≤ᵀ (theoryConseqSet L V).oracle := by
  have heq : theoryConseqSet L U = theoryConseqSet L V := by
    ext c
    exact exists_congr fun σ ↦ and_congr_left fun _ ↦ h σ
  rw [heq]
  exact TuringReducible.refl _

private lemma isDecidable_iff_turingReducible_empty {L : Language.{0, 0}} [ComputableLanguage L]
    (U : L.Theory) :
    U.IsDecidable ↔ (theoryConseqSet L U).oracle ≤ᵀ (∅ : Set ℕ).oracle :=
  (Set.turingReducible_empty_iff (theoryConseqSet L U)).symm

/-- An RE theory `U` is **Turing-persistent** if `U` is consistent and every consistent RE
extension `V` of `U` computes the theorems of `U` (`U ≤ᵀ V`). -/
def IsTuringPersistent {L : Language.{0, 0}} [ComputableLanguage L] (U : L.Theory) : Prop :=
  U.IsRE ∧ U.IsSatisfiable ∧
    ∀ V : L.Theory, V.IsRE → V.IsSatisfiable → (∀ σ ∈ U, V ⊨ᵇ σ) →
      (theoryConseqSet L U).oracle ≤ᵀ (theoryConseqSet L V).oracle

/-- Definitional unfolding of `IsTuringPersistent`. -/
theorem isTuringPersistent_def {L : Language.{0, 0}} [ComputableLanguage L] (U : L.Theory) :
    IsTuringPersistent U =
      (U.IsRE ∧ U.IsSatisfiable ∧
        ∀ V : L.Theory, V.IsRE → V.IsSatisfiable → (∀ σ ∈ U, V ⊨ᵇ σ) →
          (theoryConseqSet L U).oracle ≤ᵀ (theoryConseqSet L V).oracle) := by rfl

/-- Characterization of `IsTuringPersistent`. -/
@[simp] theorem isTuringPersistent_iff {L : Language.{0, 0}} [ComputableLanguage L] (U : L.Theory) :
    IsTuringPersistent U ↔
      U.IsRE ∧ U.IsSatisfiable ∧
        ∀ V : L.Theory, V.IsRE → V.IsSatisfiable → (∀ σ ∈ U, V ⊨ᵇ σ) →
          (theoryConseqSet L U).oracle ≤ᵀ (theoryConseqSet L V).oracle := Iff.rfl

/-- Turing-persistence implies Turing reducibility for syntactic supersets `U ⊆ V`. -/
theorem IsTuringPersistent.turingReducible_of_subset {L : Language.{0, 0}} [ComputableLanguage L]
    {U V : L.Theory} (hU : IsTuringPersistent U) (hVre : V.IsRE) (hVsat : V.IsSatisfiable)
    (hsub : U ⊆ V) :
    (theoryConseqSet L U).oracle ≤ᵀ (theoryConseqSet L V).oracle :=
  hU.2.2 V hVre hVsat fun _ hσ ↦ Theory.models_sentence_of_mem (hsub hσ)

/-- If `U` is Turing-persistent and a consistent RE theory `V` piecewise-interprets `U` (`U ◁ V`),
then `U ≤ᵀ V`. -/
theorem IsTuringPersistent.turingReducible_of_piecewiseInterprets
    {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {U : L₂.Theory} {V : L₁.Theory} (hU : IsTuringPersistent U)
    (hVre : V.IsRE) (hVsat : V.IsSatisfiable) (hI : V.PiecewiseInterprets U) :
    (theoryConseqSet L₂ U).oracle ≤ᵀ (theoryConseqSet L₁ V).oracle := by
  classical
  obtain ⟨I, hIvia⟩ := hI
  let V' : L₂.Theory := { σ | V ⊨ᵇ I.translateSentence σ }
  have hV'sat : V'.IsSatisfiable := by
    obtain ⟨M⟩ := hVsat
    have hVal : I.ValidIn M := hIvia.validIn_of_models M
    obtain ⟨w, hw⟩ := hVal.nonempty_param
    let Q := I.InterpretedQuotient M w (hVal.validAt hw).equivalence
    let _ : L₂.Structure Q := (hVal.validAt hw).quotientStructure
    have _ : Nonempty Q := let ⟨x, hx⟩ := (hVal.validAt hw).nonempty; ⟨I.quotientMk _ ⟨x, hx⟩⟩
    have _ : Q ⊨ V' := (Theory.model_iff _).mpr fun σ hσ ↦
      (I.realize_translateSentence_quotient_iff hVal σ).1
        (Theory.models_sentence_iff.1 hσ M) w hw
    exact Theory.Model.isSatisfiable Q
  have hequiv : ∀ σ : L₂.Sentence, V' ⊨ᵇ σ ↔ V ⊨ᵇ I.translateSentence σ := fun σ ↦ by
    refine ⟨fun h ↦ Theory.models_sentence_iff.2 fun M ↦ ?_,
      fun h ↦ Theory.models_sentence_of_mem h⟩
    have hVal : I.ValidIn M := hIvia.validIn_of_models M
    refine (I.realize_translateSentence_quotient_iff hVal σ).2 fun w hw ↦ ?_
    let Q := I.InterpretedQuotient M w (hVal.validAt hw).equivalence
    let _ : L₂.Structure Q := (hVal.validAt hw).quotientStructure
    have _ : Nonempty Q := let ⟨x, hx⟩ := (hVal.validAt hw).nonempty; ⟨I.quotientMk _ ⟨x, hx⟩⟩
    have _ : Q ⊨ V' := (Theory.model_iff _).mpr fun ψ hψ ↦
      (I.realize_translateSentence_quotient_iff hVal ψ).1
        (Theory.models_sentence_iff.1 hψ M) w hw
    exact Theory.models_sentence_iff.1 h (Theory.ModelType.of V' Q)
  obtain ⟨g, hg, hgf⟩ := computable_encodeSentence_translateSentence I
  have hV're : V'.IsRE := by
    rw [Theory.isRE_iff]
    have hred : (fun c ↦ g c ∈ theoryConseqSet L₁ V) ≤₀ (· ∈ theoryConseqSet L₁ V) :=
      ⟨g, hg, fun _ ↦ Iff.rfl⟩
    refine ((computablePred_isSentenceCode L₂).to_re.and
      ((rePred_theoryConseqSet hVre).of_manyOneReducible hred)).of_eq fun c ↦ ?_
    constructor
    · rintro ⟨⟨σ, rfl⟩, ⟨τ, hτ, heq⟩⟩
      rw [hgf σ] at heq
      exact ⟨σ, show V ⊨ᵇ I.translateSentence σ from encodeSentence_injective heq ▸ hτ, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨⟨σ, rfl⟩, ⟨I.translateSentence σ, hσ, (hgf σ).symm⟩⟩
  have hUV' : (theoryConseqSet L₂ U).oracle ≤ᵀ (theoryConseqSet L₂ V').oracle :=
    hU.2.2 V' hV're hV'sat fun σ hσ ↦ Theory.models_sentence_of_mem (hIvia.2 σ hσ)
  have hbot : encodeSentence (⊥ : L₁.Sentence) ∉ theoryConseqSet L₁ V := by
    rintro ⟨τ, hτ, heq⟩
    have hτ' : τ = ⊥ := encodeSentence_injective heq
    subst hτ'
    obtain ⟨M⟩ := hVsat
    exact BoundedFormula.realize_bot.1 (hτ.realize_sentence M)
  let h : ℕ → ℕ := fun c ↦
    if decide (isSentenceCode L₂ c) = true then g c else encodeSentence (⊥ : L₁.Sentence)
  have hh : Computable h :=
    (Computable.cond ((computablePred_isSentenceCode L₂).decide.of_eq fun _ ↦ rfl)
      hg (Computable.const (encodeSentence (⊥ : L₁.Sentence)))).of_eq fun c ↦ by
      dsimp only [h]; cases decide (isSentenceCode L₂ c) <;> rfl
  have hmany : (· ∈ theoryConseqSet L₂ V') ≤₀ (· ∈ theoryConseqSet L₁ V) := by
    refine ⟨h, hh, fun c ↦ ?_⟩
    by_cases hsc : isSentenceCode L₂ c
    · obtain ⟨σ, rfl⟩ := (isSentenceCode_iff c).1 hsc
      simp only [h, hsc, decide_true, ↓reduceIte, mem_theoryConseqSet,
        Theory.consequenceCodes_encodeSentence_iff, hgf σ]
      exact hequiv σ
    · have hnot : c ∉ theoryConseqSet L₂ V' := fun ⟨σ, _, heq⟩ ↦ hsc ⟨σ, heq⟩
      have hc : h c = encodeSentence (⊥ : L₁.Sentence) :=
        ite_eq_right (by simpa [decide_eq_true_eq] using hsc)
      rw [hc]
      exact iff_of_false hnot hbot
  exact hUV'.trans (ManyOneReducible.turingReducible_oracle hmany)

/-- Every Turing-persistent undecidable theory is essentially undecidable. -/
theorem IsTuringPersistent.isEssentiallyUndecidable_of_not_isDecidable
    {L : Language.{0, 0}} [ComputableLanguage L] {U : L.Theory}
    (hU : IsTuringPersistent U) (hndec : ¬ U.IsDecidable) :
    U.IsEssentiallyUndecidable := by
  refine ⟨hU.2.1, fun V hsub hVsat hVdec ↦ ?_⟩
  let V' : L.Theory := { σ | V ⊨ᵇ σ }
  have hV'sat : V'.IsSatisfiable := by
    obtain ⟨M⟩ := hVsat
    have _ : (↑M : Type) ⊨ V' := (Theory.model_iff _).2 fun σ hσ ↦ hσ.realize_sentence M
    exact Theory.Model.isSatisfiable (↑M : Type)
  have hequiv : ∀ σ : L.Sentence, V' ⊨ᵇ σ ↔ V ⊨ᵇ σ := fun σ ↦
    ⟨fun h ↦ Theory.models_sentence_iff.2 fun M ↦
      have _ : (↑M : Type) ⊨ V' := (Theory.model_iff _).2 fun ψ hψ ↦ hψ.realize_sentence M
      h.realize_sentence (Theory.ModelType.of V' M),
     fun h ↦ Theory.models_sentence_of_mem h⟩
  have hV're : V'.IsRE := by
    rw [Theory.isRE_iff]
    exact hVdec.to_re.of_eq fun c ↦ exists_congr fun σ ↦ and_congr_left fun _ ↦ Iff.rfl
  have hred := hU.2.2 V' hV're hV'sat fun σ hσ ↦
    Theory.models_sentence_of_mem (Theory.models_sentence_of_mem (hsub hσ))
  have hV'dec : (theoryConseqSet L V').oracle ≤ᵀ (∅ : Set ℕ).oracle :=
    (turingReducible_theoryConseqSet_of_equiv hequiv).trans
      ((isDecidable_iff_turingReducible_empty V).1 hVdec)
  exact hndec ((isDecidable_iff_turingReducible_empty U).2 (hred.trans hV'dec))

/-- Shoenfield's theory `sch(a)` in `langEquiv` extending `theoryJ` by `A_n` (`n ∈ B`) and
`¬ A_n` (`n ∈ C`) for the Shoenfield splitting `B, C` of `shoenfieldA a`. -/
def schTheory (a : ℕ) : langEquiv.Theory :=
  janiczExt (Code.shoenfieldB a) (Code.shoenfieldC a)

/-- Definitional unfolding of `schTheory`. -/
theorem schTheory_def (a : ℕ) :
    schTheory a = janiczExt (Code.shoenfieldB a) (Code.shoenfieldC a) := by rfl

/-- For every `a : ℕ`, `schTheory a` is recursively enumerable. -/
theorem schTheory_isRE (a : ℕ) : (schTheory a).IsRE :=
  isRE_janiczExt (Code.rePred_mem_shoenfieldB a) (Code.rePred_mem_shoenfieldC a)

/-- For every `a : ℕ`, `schTheory a` is consistent. -/
theorem schTheory_isSatisfiable (a : ℕ) : (schTheory a).IsSatisfiable :=
  isSatisfiable_janiczExt (Code.disjoint_shoenfieldB_shoenfieldC a)

private lemma turingReducible_shoenfieldA_of_extends_janiczExt
    {a : ℕ} {f : ℕ → ℕ} (hfcomp : Computable f)
    {P : Set ℕ} {V : langEquiv.Theory} (hVre : V.IsRE) (hVsat : V.IsSatisfiable)
    (hVext : ∀ σ ∈ janiczExt (f '' Code.shoenfieldB a ∪ P) (f '' Code.shoenfieldC a), V ⊨ᵇ σ) :
    (Code.shoenfieldA a).oracle ≤ᵀ (theoryConseqSet langEquiv V).oracle := by
  let D : Set ℕ := { i | V ⊨ᵇ sentA (f i) }
  have hDre : REPred (· ∈ D) := by
    have hred : (· ∈ D) ≤₀ (· ∈ theoryConseqSet langEquiv V) :=
      ⟨fun i ↦ encodeSentence (sentA (f i)),
        (primrec_encodeSentence_sentA.to_comp.comp hfcomp), fun i ↦ by
          simp [D]⟩
    exact (rePred_theoryConseqSet hVre).of_manyOneReducible hred
  have hBD : Code.shoenfieldB a ⊆ D := fun i hi ↦
    hVext (sentA (f i)) (Or.inl (Or.inr ⟨f i, Or.inl ⟨i, hi, rfl⟩, rfl⟩))
  have hCD : Disjoint (Code.shoenfieldC a) D := by
    refine Set.disjoint_left.2 fun i hiC hiD ↦ ?_
    have hneg : V ⊨ᵇ ∼(sentA (f i)) :=
      hVext (∼(sentA (f i))) (Or.inr ⟨f i, ⟨i, hiC, rfl⟩, rfl⟩)
    obtain ⟨M⟩ := hVsat
    exact (Sentence.realize_not (↑M : Type)).1 (hneg.realize_sentence M) (hiD.realize_sentence M)
  have hAD : (Code.shoenfieldA a).oracle ≤ᵀ D.oracle :=
    Code.turingReducible_shoenfieldA_of_separates hDre hBD hCD
  have hDV : D.oracle ≤ᵀ (theoryConseqSet langEquiv V).oracle :=
    ManyOneReducible.turingReducible_oracle
      ⟨fun i ↦ encodeSentence (sentA (f i)),
        primrec_encodeSentence_sentA.to_comp.comp hfcomp, fun i ↦ by
          simp [D]⟩
  exact hAD.trans hDV

/-- **Shoenfield's theory theorem (degree equality)**: `sch(a)` has the same Turing degree as
`shoenfieldA a`. -/
theorem schTheory_turingEquivalent (a : ℕ) :
    (theoryConseqSet langEquiv (schTheory a)).oracle ≡ᵀ (Code.shoenfieldA a).oracle := by
  refine ⟨turingReducible_consequenceCodes_janiczExt (Code.disjoint_shoenfieldB_shoenfieldC a)
      (Code.turingReducible_shoenfieldB a) (Code.turingReducible_shoenfieldC a), ?_⟩
  refine turingReducible_shoenfieldA_of_extends_janiczExt Computable.id (P := ∅)
    (schTheory_isRE a) (schTheory_isSatisfiable a) fun σ hσ ↦ ?_
  rw [Set.image_id, Set.image_id, Set.union_empty] at hσ
  exact Theory.models_sentence_of_mem hσ

/-- **Shoenfield's theory theorem (Turing persistence)**: `sch(a)` is Turing-persistent. -/
theorem schTheory_isTuringPersistent (a : ℕ) : IsTuringPersistent (schTheory a) := by
  refine ⟨schTheory_isRE a, schTheory_isSatisfiable a, fun V hVre hVsat hVext ↦ ?_⟩
  have hSA : (theoryConseqSet langEquiv (schTheory a)).oracle ≤ᵀ (Code.shoenfieldA a).oracle :=
    (schTheory_turingEquivalent a).1
  have hAV : (Code.shoenfieldA a).oracle ≤ᵀ (theoryConseqSet langEquiv V).oracle := by
    refine turingReducible_shoenfieldA_of_extends_janiczExt Computable.id (P := ∅)
      hVre hVsat fun σ hσ ↦ hVext σ ?_
    simpa [schTheory] using hσ
  exact hSA.trans hAV

/-- If `shoenfieldA a` is noncomputable, then `schTheory a` is essentially undecidable. -/
theorem schTheory_isEssentiallyUndecidable_of_not_computablePred {a : ℕ}
    (hnc : ¬ ComputablePred (· ∈ Code.shoenfieldA a)) :
    (schTheory a).IsEssentiallyUndecidable := by
  refine (schTheory_isTuringPersistent a).isEssentiallyUndecidable_of_not_isDecidable fun hdec ↦ ?_
  have hAdec : (Code.shoenfieldA a).oracle ≤ᵀ (∅ : Set ℕ).oracle :=
    (schTheory_turingEquivalent a).2.trans
      ((isDecidable_iff_turingReducible_empty (schTheory a)).1 hdec)
  exact hnc ((Set.turingReducible_empty_iff (Code.shoenfieldA a)).1 hAdec)

/-- `schTheory a` is essentially undecidable if and only if `shoenfieldA a` is noncomputable. -/
theorem schTheory_isEssentiallyUndecidable_iff (a : ℕ) :
    (schTheory a).IsEssentiallyUndecidable ↔ ¬ ComputablePred (· ∈ Code.shoenfieldA a) := by
  refine ⟨fun hess hcomp ↦ hess.isUndecidable ?_,
    schTheory_isEssentiallyUndecidable_of_not_computablePred⟩
  exact (isDecidable_iff_turingReducible_empty _).2
    ((schTheory_turingEquivalent a).1.trans ((Set.turingReducible_empty_iff _).2 hcomp))

/-- **Section 4.3 (Shoenfield)**: every noncomputable RE set `A` has an essentially undecidable,
Turing-persistent RE theory of the exact same Turing degree. -/
theorem exists_essUndec_of_re_noncomputable {A : Set ℕ} (hA : REPred (· ∈ A))
    (hnc : ¬ ComputablePred (· ∈ A)) :
    ∃ U : langEquiv.Theory, U.IsRE ∧ IsTuringPersistent U ∧ U.IsEssentiallyUndecidable ∧
      (theoryConseqSet langEquiv U).oracle ≡ᵀ A.oracle := by
  obtain ⟨c, hc⟩ := Code.rePred_iff_exists_domSet.1 hA
  have hAe : Code.shoenfieldA (encode c) = A := by
    rw [Code.shoenfieldA_eq_domSet, Denumerable.ofNat_encode, hc]
  have hnc' : ¬ ComputablePred (· ∈ Code.shoenfieldA (encode c)) := hAe ▸ hnc
  refine ⟨schTheory (encode c), schTheory_isRE (encode c),
    schTheory_isTuringPersistent (encode c),
    schTheory_isEssentiallyUndecidable_of_not_computablePred hnc', ?_⟩
  simpa [hAe] using schTheory_turingEquivalent (encode c)

private lemma rePred_image_two_mul {S : Set ℕ} (hS : REPred (· ∈ S)) :
    REPred (· ∈ (2 * ·) '' S) := by
  have hp : Computable fun n : ℕ ↦ n / 2 :=
    Primrec.nat_div.to_comp.comp Computable.id (Computable.const 2)
  have heven : ComputablePred fun n : ℕ ↦ n % 2 = 0 :=
    Computable.computablePred (p := fun n : ℕ ↦ n % 2 = 0)
      (Primrec.eq.decide.to_comp.comp
        (Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 2))
        (Computable.const 0))
  have hdiv : REPred fun n : ℕ ↦ n / 2 ∈ S :=
    hS.of_manyOneReducible ⟨fun n ↦ n / 2, hp, fun _ ↦ Iff.rfl⟩
  refine (heven.to_re.and hdiv).of_eq fun n ↦ ?_
  constructor
  · rintro ⟨hn, hdiv⟩; exact ⟨n / 2, hdiv, by dsimp only; omega⟩
  · rintro ⟨k, hk, hkeq⟩
    dsimp only at hkeq
    refine ⟨by omega, ?_⟩
    rwa [show n / 2 = k by omega]

private lemma rePred_image_two_mul_add_one {S : Set ℕ} (hS : REPred (· ∈ S)) :
    REPred (· ∈ (2 * · + 1) '' S) := by
  have hp : Computable fun n : ℕ ↦ n / 2 :=
    Primrec.nat_div.to_comp.comp Computable.id (Computable.const 2)
  have hodd : ComputablePred fun n : ℕ ↦ n % 2 = 1 :=
    Computable.computablePred (p := fun n : ℕ ↦ n % 2 = 1)
      (Primrec.eq.decide.to_comp.comp
        (Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 2))
        (Computable.const 1))
  have hdiv : REPred fun n : ℕ ↦ n / 2 ∈ S :=
    hS.of_manyOneReducible ⟨fun n ↦ n / 2, hp, fun _ ↦ Iff.rfl⟩
  refine (hodd.to_re.and hdiv).of_eq fun n ↦ ?_
  constructor
  · rintro ⟨hn, hdiv⟩; exact ⟨n / 2, hdiv, by dsimp only; omega⟩
  · rintro ⟨k, hk, hkeq⟩
    dsimp only at hkeq
    refine ⟨by omega, ?_⟩
    rwa [show n / 2 = k by omega]

private lemma turingReducible_image_two_mul (S : Set ℕ) :
    ((2 * ·) '' S).oracle ≤ᵀ S.oracle := by
  rw [Set.turingReducible_iff_computableIn_indicator]
  have hS : ComputableIn {S.oracle} (S.indicator 1 : ℕ → ℕ) := Set.computableIn_indicator S
  have hdiv : ComputableIn {S.oracle} (fun n : ℕ ↦ S.indicator 1 (n / 2)) :=
    hS.comp (Primrec.nat_div.to_comp.comp Computable.id (Computable.const 2)).computableIn
  have hmod : ComputableIn {S.oracle} (fun n : ℕ ↦ decide (n % 2 = 0)) :=
    (Primrec.eq.decide.to_comp.comp
      (Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 2))
      (Computable.const 0)).computableIn
  have hcond : ComputableIn {S.oracle}
      (fun n : ℕ ↦ if decide (n % 2 = 0) then S.indicator 1 (n / 2) else 0) :=
    ((Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      |>.to_comp.computableIn.comp (hmod.pair (hdiv.pair (Computable.const 0).computableIn))).of_eq
      fun n ↦ by dsimp only; cases decide (n % 2 = 0) <;> rfl
  refine hcond.of_eq fun n ↦ ?_
  dsimp only
  by_cases hn : n % 2 = 0
  · simp only [hn, decide_true, ↓reduceIte]
    have hmem : n ∈ (2 * ·) '' S ↔ n / 2 ∈ S := by
      refine ⟨fun ⟨k, hk, hkeq⟩ ↦ ?_, fun h ↦ ⟨n / 2, h, by dsimp only; omega⟩⟩
      dsimp only at hkeq
      rwa [show n / 2 = k by omega]
    by_cases hk : n / 2 ∈ S <;> simp [hmem, hk]
  · have hnot : n ∉ (2 * ·) '' S := by
      rintro ⟨k, _, hkeq⟩; dsimp only at hkeq; exact hn (by omega)
    simp [hn, hnot]

private lemma turingReducible_image_two_mul_add_one (S : Set ℕ) :
    ((2 * · + 1) '' S).oracle ≤ᵀ S.oracle := by
  rw [Set.turingReducible_iff_computableIn_indicator]
  have hS : ComputableIn {S.oracle} (S.indicator 1 : ℕ → ℕ) := Set.computableIn_indicator S
  have hdiv : ComputableIn {S.oracle} (fun n : ℕ ↦ S.indicator 1 (n / 2)) :=
    hS.comp (Primrec.nat_div.to_comp.comp Computable.id (Computable.const 2)).computableIn
  have hmod : ComputableIn {S.oracle} (fun n : ℕ ↦ decide (n % 2 = 1)) :=
    (Primrec.eq.decide.to_comp.comp
      (Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 2))
      (Computable.const 1)).computableIn
  have hcond : ComputableIn {S.oracle}
      (fun n : ℕ ↦ if decide (n % 2 = 1) then S.indicator 1 (n / 2) else 0) :=
    ((Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      |>.to_comp.computableIn.comp (hmod.pair (hdiv.pair (Computable.const 0).computableIn))).of_eq
      fun n ↦ by dsimp only; cases decide (n % 2 = 1) <;> rfl
  refine hcond.of_eq fun n ↦ ?_
  dsimp only
  by_cases hn : n % 2 = 1
  · simp only [hn, decide_true, ↓reduceIte]
    have hmem : n ∈ (2 * · + 1) '' S ↔ n / 2 ∈ S := by
      refine ⟨fun ⟨k, hk, hkeq⟩ ↦ ?_, fun h ↦ ⟨n / 2, h, by dsimp only; omega⟩⟩
      dsimp only at hkeq
      rwa [show n / 2 = k by omega]
    by_cases hk : n / 2 ∈ S <;> simp [hmem, hk]
  · have hnot : n ∉ (2 * · + 1) '' S := by
      rintro ⟨k, _, hkeq⟩; dsimp only at hkeq; exact hn (by omega)
    simp [hn, hnot]

private lemma computablePred_range_two_mul_add_one :
    ComputablePred (· ∈ Set.range (fun k : ℕ ↦ 2 * k + 1)) := by
  have hodd : ComputablePred fun n : ℕ ↦ n % 2 = 1 :=
    Computable.computablePred (p := fun n : ℕ ↦ n % 2 = 1)
      (Primrec.eq.decide.to_comp.comp
        (Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 2))
        (Computable.const 1))
  exact ComputablePred.of_eq hodd fun n ↦
    ⟨fun hn ↦ ⟨n / 2, by dsimp only; omega⟩, fun ⟨k, hk⟩ ↦ by dsimp only at hk; omega⟩

/-- **Section 4.3 Example (parameterized)**: given RE sets `X, W` with `0 < deg(X) < deg(W)`, the
theories `U₀ ⊆ U₁ ⊆ U₂` are all RE, consistent, and essentially undecidable, with `U₀` and `U₂`
Turing-persistent of degree `X`, and `U₁` of degree `W` and not Turing-persistent. -/
theorem example_nonTuringPersistent_of_re_degrees {X W : Set ℕ}
    (hX : REPred (· ∈ X)) (hW : REPred (· ∈ W))
    (hXnc : ¬ ComputablePred (· ∈ X)) (hXW : X.oracle ≤ᵀ W.oracle)
    (hWX : ¬ (W.oracle ≤ᵀ X.oracle)) :
    ∃ U₀ U₁ U₂ : langEquiv.Theory,
      U₀ ⊆ U₁ ∧ U₁ ⊆ U₂ ∧
      U₀.IsRE ∧ U₁.IsRE ∧ U₂.IsRE ∧
      U₀.IsEssentiallyUndecidable ∧ U₁.IsEssentiallyUndecidable ∧ U₂.IsEssentiallyUndecidable ∧
      IsTuringPersistent U₀ ∧ ¬ IsTuringPersistent U₁ ∧ IsTuringPersistent U₂ ∧
      (theoryConseqSet langEquiv U₀).oracle ≡ᵀ X.oracle ∧
      (theoryConseqSet langEquiv U₁).oracle ≡ᵀ W.oracle ∧
      (theoryConseqSet langEquiv U₂).oracle ≡ᵀ X.oracle := by
  obtain ⟨c, hc⟩ := Code.rePred_iff_exists_domSet.1 hX
  let a := encode c
  have hAe : Code.shoenfieldA a = X := by
    rw [Code.shoenfieldA_eq_domSet, Denumerable.ofNat_encode, hc]
  let B := Code.shoenfieldB a
  let C := Code.shoenfieldC a
  have hB_re : REPred (· ∈ B) := Code.rePred_mem_shoenfieldB a
  have hC_re : REPred (· ∈ C) := Code.rePred_mem_shoenfieldC a
  have hdisjBC : Disjoint B C := Code.disjoint_shoenfieldB_shoenfieldC a
  have hBX : B.oracle ≤ᵀ X.oracle := hAe ▸ Code.turingReducible_shoenfieldB a
  have hCX : C.oracle ≤ᵀ X.oracle := hAe ▸ Code.turingReducible_shoenfieldC a
  let B2 : Set ℕ := (2 * ·) '' B
  let C2 : Set ℕ := (2 * ·) '' C
  let W2 : Set ℕ := (2 * · + 1) '' W
  let O2 : Set ℕ := Set.range (fun k : ℕ ↦ 2 * k + 1)
  have hinj2 : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ by dsimp only at h; omega
  have hcomp2 : Computable (fun k : ℕ ↦ 2 * k) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id
  have hdisj_ev_odd : ∀ P : Set ℕ, P ⊆ O2 → Disjoint C2 P := fun P hP ↦
    Set.disjoint_left.2 fun n hnC hnP ↦ by
      obtain ⟨i, _, hi⟩ := hnC
      obtain ⟨j, hj⟩ := hP hnP
      dsimp only at hi hj
      omega
  have hdisjBC2 : Disjoint B2 C2 := Set.disjoint_image_of_injective hinj2 hdisjBC
  have hdisj1 : Disjoint (B2 ∪ W2) C2 :=
    Set.disjoint_union_left.2 ⟨hdisjBC2, (hdisj_ev_odd W2 (by
      rintro _ ⟨k, _, rfl⟩; exact ⟨k, rfl⟩)).symm⟩
  have hdisj2 : Disjoint (B2 ∪ O2) C2 :=
    Set.disjoint_union_left.2 ⟨hdisjBC2, (hdisj_ev_odd O2 Set.Subset.rfl).symm⟩
  let U₀ : langEquiv.Theory := janiczExt B2 C2
  let U₁ : langEquiv.Theory := janiczExt (B2 ∪ W2) C2
  let U₂ : langEquiv.Theory := janiczExt (B2 ∪ O2) C2
  have hsub01 : U₀ ⊆ U₁ := by
    rintro σ ((hJ | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩)
    · exact Or.inl (Or.inl hJ)
    · exact Or.inl (Or.inr ⟨n, Or.inl hn, rfl⟩)
    · exact Or.inr ⟨n, hn, rfl⟩
  have hsub12 : U₁ ⊆ U₂ := by
    rintro σ ((hJ | ⟨n, hn | ⟨k, _, rfl⟩, rfl⟩) | ⟨n, hn, rfl⟩)
    · exact Or.inl (Or.inl hJ)
    · exact Or.inl (Or.inr ⟨n, Or.inl hn, rfl⟩)
    · exact Or.inl (Or.inr ⟨2 * k + 1, Or.inr ⟨k, rfl⟩, rfl⟩)
    · exact Or.inr ⟨n, hn, rfl⟩
  have hU0re : U₀.IsRE :=
    isRE_janiczExt (rePred_image_two_mul hB_re) (rePred_image_two_mul hC_re)
  have hU1re : U₁.IsRE :=
    isRE_janiczExt ((rePred_image_two_mul hB_re).or (rePred_image_two_mul_add_one hW))
      (rePred_image_two_mul hC_re)
  have hU2re : U₂.IsRE :=
    isRE_janiczExt ((rePred_image_two_mul hB_re).or computablePred_range_two_mul_add_one.to_re)
      (rePred_image_two_mul hC_re)
  have hU0sat : U₀.IsSatisfiable := isSatisfiable_janiczExt hdisjBC2
  have hU1sat : U₁.IsSatisfiable := isSatisfiable_janiczExt hdisj1
  have hU2sat : U₂.IsSatisfiable := isSatisfiable_janiczExt hdisj2
  have hB2X : B2.oracle ≤ᵀ X.oracle := (turingReducible_image_two_mul B).trans hBX
  have hC2X : C2.oracle ≤ᵀ X.oracle := (turingReducible_image_two_mul C).trans hCX
  have hO2X : O2.oracle ≤ᵀ X.oracle :=
    ((Set.turingReducible_empty_iff O2).2 computablePred_range_two_mul_add_one).trans
      (Set.empty_turingReducible _)
  have hU0X : (theoryConseqSet langEquiv U₀).oracle ≤ᵀ X.oracle :=
    turingReducible_consequenceCodes_janiczExt hdisjBC2 hB2X hC2X
  have hU2X : (theoryConseqSet langEquiv U₂).oracle ≤ᵀ X.oracle :=
    turingReducible_consequenceCodes_janiczExt hdisj2 (Set.union_turingReducible hB2X hO2X) hC2X
  have hXext : ∀ (P : Set ℕ) {V : langEquiv.Theory},
      V.IsRE → V.IsSatisfiable → (∀ σ ∈ janiczExt (B2 ∪ P) C2, V ⊨ᵇ σ) →
      X.oracle ≤ᵀ (theoryConseqSet langEquiv V).oracle := fun P {V} hVre hVsat hVext ↦
    hAe ▸ turingReducible_shoenfieldA_of_extends_janiczExt hcomp2 hVre hVsat hVext
  have hU0tp : IsTuringPersistent U₀ := by
    refine ⟨hU0re, hU0sat, fun V hVre hVsat hVext ↦ hU0X.trans (hXext ∅
      hVre hVsat fun σ hσ ↦ hVext σ ?_)⟩
    simpa [U₀, B2, C2] using hσ
  have hU2tp : IsTuringPersistent U₂ :=
    ⟨hU2re, hU2sat, fun V hVre hVsat hVext ↦
      hU2X.trans (hXext O2 hVre hVsat hVext)⟩
  have hXU0 : X.oracle ≤ᵀ (theoryConseqSet langEquiv U₀).oracle :=
    hXext ∅ hU0re hU0sat fun σ hσ ↦
      Theory.models_sentence_of_mem (by simpa [U₀, B2, C2] using hσ)
  have hXU2 : X.oracle ≤ᵀ (theoryConseqSet langEquiv U₂).oracle :=
    hXext O2 hU2re hU2sat fun σ hσ ↦
      Theory.models_sentence_of_mem hσ
  have hU0ess : U₀.IsEssentiallyUndecidable :=
    hU0tp.isEssentiallyUndecidable_of_not_isDecidable fun hdec ↦
      hXnc ((Set.turingReducible_empty_iff X).1
        (hXU0.trans ((isDecidable_iff_turingReducible_empty U₀).1 hdec)))
  have hU1ess : U₁.IsEssentiallyUndecidable := hU0ess.mono_of_isSatisfiable hsub01 hU1sat
  have hU2ess : U₂.IsEssentiallyUndecidable := hU0ess.mono_of_isSatisfiable (hsub01.trans hsub12)
    hU2sat
  have hU1W : (theoryConseqSet langEquiv U₁).oracle ≤ᵀ W.oracle :=
    turingReducible_consequenceCodes_janiczExt hdisj1
      (Set.union_turingReducible (hB2X.trans hXW) (turingReducible_image_two_mul_add_one W))
      (hC2X.trans hXW)
  have hWU1 : W.oracle ≤ᵀ (theoryConseqSet langEquiv U₁).oracle := by
    refine ManyOneReducible.turingReducible_oracle
      ⟨fun k ↦ encodeSentence (sentA (2 * k + 1)),
        primrec_encodeSentence_sentA.to_comp.comp
          (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp,
        fun k ↦ ?_⟩
    simp only [mem_theoryConseqSet, Theory.consequenceCodes_encodeSentence_iff]
    constructor
    · intro hk
      exact Theory.models_sentence_of_mem (Or.inl (Or.inr ⟨2 * k + 1, Or.inr ⟨k, hk, rfl⟩, rfl⟩))
    · intro hmod
      have hM : JaniczakCarrier (B2 ∪ W2) ⊨ U₁ :=
        janiczakCarrier_models_janiczExt Set.Subset.rfl hdisj1
      have hsent : JaniczakCarrier (B2 ∪ W2) ⊨ sentA (2 * k + 1) :=
        hmod.realize_sentence (JaniczakCarrier (B2 ∪ W2))
      rw [janiczakCarrier_realize_sentA_iff] at hsent
      rcases hsent with ⟨i, _, hi⟩ | ⟨m, hm, hmEq⟩
      · dsimp only at hi; omega
      · dsimp only at hmEq
        exact (show k = m by omega) ▸ hm
  have hU1_not_tp : ¬ IsTuringPersistent U₁ := fun htp ↦
    hWX ((hWU1.trans (htp.turingReducible_of_subset hU2re hU2sat hsub12)).trans hU2X)
  exact ⟨U₀, U₁, U₂, hsub01, hsub12, hU0re, hU1re, hU2re, hU0ess, hU1ess, hU2ess,
    hU0tp, hU1_not_tp, hU2tp, ⟨hU0X, hXU0⟩, ⟨hU1W, hWU1⟩, ⟨hU2X, hXU2⟩⟩

/-- **Section 4.3 Example (concrete witness)**: there exist RE essentially undecidable theories
`U₀ ⊆ U₁ ⊆ U₂` such that `U₀` and `U₂` are Turing-persistent while `U₁` is not. -/
theorem example_essUndec_not_turingPersistent :
    ∃ U₀ U₁ U₂ : langEquiv.Theory,
      U₀ ⊆ U₁ ∧ U₁ ⊆ U₂ ∧
      U₀.IsRE ∧ U₁.IsRE ∧ U₂.IsRE ∧
      U₀.IsEssentiallyUndecidable ∧ U₁.IsEssentiallyUndecidable ∧ U₂.IsEssentiallyUndecidable ∧
      IsTuringPersistent U₀ ∧ ¬ IsTuringPersistent U₁ ∧ IsTuringPersistent U₂ := by
  have hIoo := TauCeti.degree_friedbergMuchnikSetA_mem_Ioo
  rw [Set.mem_Ioo] at hIoo
  have hle : TauCeti.friedbergMuchnikSetA.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle :=
    TauCeti.turingDegree_le_iff.1 hIoo.2.le
  have hnle : ¬ ((∅ : Set ℕ).jump.oracle ≤ᵀ TauCeti.friedbergMuchnikSetA.oracle) := fun h ↦
    hIoo.2.not_ge (TauCeti.turingDegree_le_iff.2 h)
  obtain ⟨U₀, U₁, U₂, h01, h12, hre0, hre1, hre2, hess0, hess1, hess2, htp0, hntp1, htp2, _⟩ :=
    example_nonTuringPersistent_of_re_degrees TauCeti.rePred_mem_friedbergMuchnikSetA
      Set.rePred_jump_empty TauCeti.not_computablePred_mem_friedbergMuchnikSetA hle hnle
  exact ⟨U₀, U₁, U₂, h01, h12, hre0, hre1, hre2, hess0, hess1, hess2, htp0, hntp1, htp2⟩

end ShoenfieldAndPersistence

section SecondProof

/-- **Theorem `\ref{romo}` (Rogers–Mostowski)**: `Code.recSet` (`Rec`) is `Σ⁰₃`-complete. -/
theorem romo : ArithmeticalHierarchy.IsSigmaComplete ∅ 3 (· ∈ Code.recSet) :=
  Code.isSigmaComplete_three_recSet

/-- **Theorem `\ref{soar}` (Soare)**: `Code.rsepSet` (`Rsep`) is `Σ⁰₃`-complete. -/
theorem soar : ArithmeticalHierarchy.IsSigmaComplete ∅ 3 (· ∈ Code.rsepSet) :=
  Code.isSigmaComplete_three_rsepSet

/-- The theory `so(a, b) := J + {A_i | i ∈ W_a} + {¬ A_j | j ∈ W_b}` for `p = Nat.pair a b`. -/
def soTheory (p : ℕ) : langEquiv.Theory :=
  janiczExt (Denumerable.ofNat Code p.unpair.1).domSet
    (Denumerable.ofNat Code p.unpair.2).domSet

/-- Definitional unfolding of `soTheory`. -/
theorem soTheory_def (p : ℕ) :
    soTheory p = janiczExt (Denumerable.ofNat Code p.unpair.1).domSet
      (Denumerable.ofNat Code p.unpair.2).domSet := by rfl

/-- For every `p : ℕ`, `soTheory p` is recursively enumerable. -/
theorem soTheory_isRE (p : ℕ) : (soTheory p).IsRE :=
  isRE_janiczExt (Denumerable.ofNat Code p.unpair.1).rePred_mem_domSet
    (Denumerable.ofNat Code p.unpair.2).rePred_mem_domSet

private lemma rePred_theoryCodes_janiczExt_family {B C : ℕ → Set ℕ}
    (hB : REPred fun q : ℕ × ℕ ↦ q.2 ∈ B q.1)
    (hC : REPred fun q : ℕ × ℕ ↦ q.2 ∈ C q.1) :
    REPred fun q : ℕ × ℕ ↦ theoryCodes langEquiv (janiczExt (B q.1) (C q.1)) q.2 := by
  have hJ : REPred fun q : ℕ × ℕ ↦ theoryCodes langEquiv theoryJ q.2 :=
    theoryJ_isRE.of_manyOneReducible ⟨Prod.snd, Computable.snd, fun _ ↦ Iff.rfl⟩
  have hBmem : IsSigma ∅ 1 fun p : (ℕ × ℕ) × ℕ ↦ p.2 ∈ B p.1.1 :=
    isSigma_one_empty_iff_rePred.2 <| hB.of_manyOneReducible
      ⟨fun p ↦ (p.1.1, p.2), (Computable.fst.comp Computable.fst).pair Computable.snd,
        fun _ ↦ Iff.rfl⟩
  have hBeq : IsSigma ∅ 1 fun p : (ℕ × ℕ) × ℕ ↦ encodeSentence (sentA p.2) = p.1.2 :=
    isSigma_one_empty_iff_rePred.2 <| ComputablePred.to_re <| Computable.computablePred
      (p := fun p : (ℕ × ℕ) × ℕ ↦ encodeSentence (sentA p.2) = p.1.2)
      ((Primrec.eq (α := ℕ)).decide.to_comp.comp
        (primrec_encodeSentence_sentA.to_comp.comp Computable.snd)
        (Computable.snd.comp Computable.fst))
  have hBex : REPred fun q : ℕ × ℕ ↦ ∃ i : ℕ, i ∈ B q.1 ∧ encodeSentence (sentA i) = q.2 :=
    isSigma_one_empty_iff_rePred.1 (hBmem.and hBeq).exists_nat
  have hCmem : IsSigma ∅ 1 fun p : (ℕ × ℕ) × ℕ ↦ p.2 ∈ C p.1.1 :=
    isSigma_one_empty_iff_rePred.2 <| hC.of_manyOneReducible
      ⟨fun p ↦ (p.1.1, p.2), (Computable.fst.comp Computable.fst).pair Computable.snd,
        fun _ ↦ Iff.rfl⟩
  have hCeq : IsSigma ∅ 1 fun p : (ℕ × ℕ) × ℕ ↦ encodeSentence (∼(sentA p.2)) = p.1.2 :=
    isSigma_one_empty_iff_rePred.2 <| ComputablePred.to_re <| Computable.computablePred
      (p := fun p : (ℕ × ℕ) × ℕ ↦ encodeSentence (∼(sentA p.2)) = p.1.2)
      (((Primrec.eq (α := ℕ)).decide.to_comp.comp
        ((primrec_negCode.comp primrec_encodeSentence_sentA).to_comp.comp Computable.snd)
        (Computable.snd.comp Computable.fst)).of_eq fun p ↦ by
          change decide (encodeBoundedFormula (sentA p.2).not = p.1.2) = _
          rw [encodeBoundedFormula_not]; rfl)
  have hCex : REPred fun q : ℕ × ℕ ↦
      ∃ i : ℕ, i ∈ C q.1 ∧ encodeSentence (∼(sentA i)) = q.2 :=
    isSigma_one_empty_iff_rePred.1 (hCmem.and hCeq).exists_nat
  refine ((hJ.or hBex).or hCex).of_eq fun ⟨a, c⟩ ↦ ?_
  simp only [theoryCodes_iff, janiczExt_def, Set.mem_union, Set.mem_image]
  constructor
  · rintro ((hJ' | ⟨i, hi, heq⟩) | ⟨i, hi, heq⟩)
    · obtain ⟨σ, hσ, hσeq⟩ := hJ'
      exact ⟨σ, Or.inl (Or.inl hσ), hσeq⟩
    · exact ⟨sentA i, Or.inl (Or.inr ⟨i, hi, rfl⟩), heq⟩
    · exact ⟨∼(sentA i), Or.inr ⟨i, hi, rfl⟩, heq⟩
  · rintro ⟨σ, (hJ' | ⟨i, hi, hσeq⟩) | ⟨i, hi, hσeq⟩, heq⟩
    · exact Or.inl (Or.inl ⟨σ, hJ', heq⟩)
    · exact Or.inl (Or.inr ⟨i, hi, hσeq ▸ heq⟩)
    · exact Or.inr ⟨i, hi, hσeq ▸ heq⟩

/-- Uniform recursive enumerability of axioms for `schTheory`. -/
theorem rePred_theoryCodes_schTheory :
    REPred fun q : ℕ × ℕ ↦ theoryCodes langEquiv (schTheory q.1) q.2 := by
  have hB : REPred fun q : ℕ × ℕ ↦ q.2 ∈ Code.shoenfieldB q.1 :=
    (Code.eval_part.comp (Code.computable_shoenfieldBCode.comp Computable.fst)
      Computable.snd).dom_re.of_eq fun q ↦ Code.dom_eval_shoenfieldBCode_iff q.1 q.2
  have hC : REPred fun q : ℕ × ℕ ↦ q.2 ∈ Code.shoenfieldC q.1 :=
    (Code.eval_part.comp (Code.computable_shoenfieldCCode.comp Computable.fst)
      Computable.snd).dom_re.of_eq fun q ↦ Code.dom_eval_shoenfieldCCode_iff q.1 q.2
  exact rePred_theoryCodes_janiczExt_family hB hC

/-- Uniform recursive enumerability of axioms for `soTheory`. -/
theorem rePred_theoryCodes_soTheory :
    REPred fun q : ℕ × ℕ ↦ theoryCodes langEquiv (soTheory q.1) q.2 := by
  have h1 : REPred fun q : ℕ × ℕ ↦ q.2 ∈ (Denumerable.ofNat Code q.1.unpair.1).domSet (α := ℕ) :=
    (Code.eval_part.comp
      ((Primrec.ofNat Code).to_comp.comp
        (_root_.Primrec.fst.to_comp.comp (_root_.Primrec.unpair.to_comp.comp Computable.fst)))
      Computable.snd).dom_re.of_eq fun q ↦ by simp
  have h2 : REPred fun q : ℕ × ℕ ↦ q.2 ∈ (Denumerable.ofNat Code q.1.unpair.2).domSet (α := ℕ) :=
    (Code.eval_part.comp
      ((Primrec.ofNat Code).to_comp.comp
        (_root_.Primrec.snd.to_comp.comp (_root_.Primrec.unpair.to_comp.comp Computable.fst)))
      Computable.snd).dom_re.of_eq fun q ↦ by simp
  exact (rePred_theoryCodes_janiczExt_family
    (B := fun a ↦ (Denumerable.ofNat Code a.unpair.1).domSet)
    (C := fun a ↦ (Denumerable.ofNat Code a.unpair.2).domSet) h1 h2).of_eq fun q ↦ by
      rw [soTheory_def]

/-- Key equivalence for the second proof (via `Rec`): if `U₀` is an interpretability-minimum
RE essentially undecidable theory, then `a ∉ Code.recSet ↔ (schTheory a).PiecewiseInterprets U₀`.
-/
theorem not_mem_recSet_iff_schTheory_piecewiseInterprets
    {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {U₀ : L.Theory}
    (hmin : IsInterpretabilityMinimum
      (fun {_} _ _ _ T ↦ T.IsRE ∧ T.IsEssentiallyUndecidable) U₀)
    (a : ℕ) :
    a ∉ Code.recSet ↔ (schTheory a).PiecewiseInterprets U₀ := by
  have hmin' := (isInterpretabilityMinimum_iff _ _).1 hmin
  rw [Code.mem_recSet_iff_computablePred_shoenfieldA, ← schTheory_isEssentiallyUndecidable_iff]
  constructor
  · intro hess
    exact hmin'.2 (schTheory a) ⟨schTheory_isRE a, hess⟩
  · intro hpi
    exact ess_undec_inter_2_i hmin'.1.2 (schTheory_isSatisfiable a) hpi

/-- Key equivalence for the variant second proof (via `Rsep`): if `U₀` is an
interpretability-minimum RE essentially undecidable theory, then
`p ∉ Code.rsepSet ↔ (soTheory p).PiecewiseInterprets U₀`. -/
theorem not_mem_rsepSet_iff_soTheory_piecewiseInterprets
    {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {U₀ : L.Theory}
    (hmin : IsInterpretabilityMinimum
      (fun {_} _ _ _ T ↦ T.IsRE ∧ T.IsEssentiallyUndecidable) U₀)
    (p : ℕ) :
    p ∉ Code.rsepSet ↔ (soTheory p).PiecewiseInterprets U₀ := by
  have hmin' := (isInterpretabilityMinimum_iff _ _).1 hmin
  let X := (Denumerable.ofNat Code p.unpair.1).domSet (α := ℕ)
  let Y := (Denumerable.ofNat Code p.unpair.2).domSet (α := ℕ)
  constructor
  · intro hnot
    by_cases hdisj : Disjoint X Y
    · have hsep : X.ComputablyInseparable Y := by
        refine ⟨hdisj, fun D hD hXD ↦ ?_⟩
        by_contra hne
        have hYD : Disjoint Y D :=
          Set.disjoint_iff_inter_eq_empty.2 <| by
            rw [Set.inter_comm]
            exact Set.not_nonempty_iff_eq_empty.1 hne
        exact hnot (Code.mem_rsepSet.2 ⟨D, hD, hXD, hYD⟩)
      exact hmin'.2 (soTheory p) ⟨soTheory_isRE p,
        isEssentiallyUndecidable_janiczExt_of_computablyInseparable hsep⟩
    · rw [Set.not_disjoint_iff] at hdisj
      obtain ⟨i, hiX, hiY⟩ := hdisj
      have hnsat : ¬ (soTheory p).IsSatisfiable := by
        rintro ⟨M⟩
        have hpos : (↑M : Type) ⊨ sentA i :=
          M.is_model.realize_of_mem _ (Or.inl (Or.inr ⟨i, hiX, rfl⟩))
        have hneg : (↑M : Type) ⊨ ∼(sentA i) :=
          M.is_model.realize_of_mem _ (Or.inr ⟨i, hiY, rfl⟩)
        exact (Sentence.realize_not (↑M : Type)).1 hneg hpos
      exact piecewiseInterprets_of_not_isSatisfiable hnsat U₀
  · intro hpi hp
    obtain ⟨D, hD, hXD, hYD⟩ := Code.mem_rsepSet.1 hp
    let T := janiczExt D Dᶜ
    have hTsub : soTheory p ⊆ T := by
      rintro σ ((hJ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
      · exact Or.inl (Or.inl hJ)
      · exact Or.inl (Or.inr ⟨i, hXD hi, rfl⟩)
      · exact Or.inr ⟨i, Set.disjoint_left.1 hYD hi, rfl⟩
    have hTsat : T.IsSatisfiable := isSatisfiable_janiczExt disjoint_compl_right
    have hTess : T.IsEssentiallyUndecidable :=
      ess_undec_inter_2_i hmin'.1.2 hTsat (hpi.mono_left hTsub)
    have hDcompl : ComputablePred (· ∈ Dᶜ) :=
      ComputablePred.of_eq hD.not fun _ ↦ (Set.mem_compl_iff _ _).symm
    have hTdec : T.IsDecidable := (isDecidable_iff_turingReducible_empty T).2 <|
      turingReducible_consequenceCodes_janiczExt disjoint_compl_right
        ((Set.turingReducible_empty_iff D).2 hD)
        ((Set.turingReducible_empty_iff Dᶜ).2 hDcompl)
    exact hTess.isUndecidable hTdec

/-- **Lemma `\ref{hulpsmurf}` (Second Proof, via `Rec`)**: there is no recursively enumerable
essentially undecidable theory over a computable finite signature that is the
interpretability-minimum among all such theories. -/
theorem hulpsmurf_second_proof :
    ¬ ∃ (L : Language.{0, 0}) (_ : ComputableLanguage L)
      (_ : Finite (Σ n, L.Functions n)) (_ : Finite (Σ n, L.Relations n)) (U₀ : L.Theory),
      IsInterpretabilityMinimum
        (fun {_} _ _ _ T ↦ T.IsRE ∧ T.IsEssentiallyUndecidable) U₀ := by
  rintro ⟨L, _, _, _, U₀, hmin⟩
  have hmin' := (isInterpretabilityMinimum_iff _ _).1 hmin
  have hsig : IsSigma ∅ 3 fun a ↦ (schTheory a).PiecewiseInterprets U₀ :=
    Theory.isSigma_three_piecewiseInterprets rePred_theoryCodes_schTheory hmin'.1.1
  have hnot : IsSigma ∅ 3 fun a ↦ a ∉ Code.recSet := by
    rw [show (fun a ↦ a ∉ Code.recSet) = (fun a ↦ (schTheory a).PiecewiseInterprets U₀) from
      funext fun a ↦ propext (not_mem_recSet_iff_schTheory_piecewiseInterprets hmin a)]
    exact hsig
  exact Code.not_isPi_three_recSet (isSigma_not_iff.1 hnot)

/-- **Theorem `\ref{grotesmurf}` (Second Proof, via `Rec`)**: there is no interpretability-minimal
recursively enumerable essentially undecidable theory over computable finite signatures. -/
theorem grotesmurf_second_proof :
    ¬ ∃ (L : Language.{0, 0}) (_ : ComputableLanguage L)
      (_ : Finite (Σ n, L.Functions n)) (_ : Finite (Σ n, L.Relations n)) (U₀ : L.Theory),
      IsInterpretabilityMinimal
        (fun {_} _ _ _ T ↦ T.IsRE ∧ T.IsEssentiallyUndecidable) U₀ :=
  fun h ↦ hulpsmurf_second_proof (exists_minimum_of_exists_minimal_re_essUndec h)

/-- **Lemma `\ref{hulpsmurf}` (Variant Second Proof, via `Rsep`)**: there is no recursively
enumerable essentially undecidable theory over a computable finite signature that is the
interpretability-minimum among all such theories. -/
theorem hulpsmurf_second_proof_variant :
    ¬ ∃ (L : Language.{0, 0}) (_ : ComputableLanguage L)
      (_ : Finite (Σ n, L.Functions n)) (_ : Finite (Σ n, L.Relations n)) (U₀ : L.Theory),
      IsInterpretabilityMinimum
        (fun {_} _ _ _ T ↦ T.IsRE ∧ T.IsEssentiallyUndecidable) U₀ := by
  rintro ⟨L, _, _, _, U₀, hmin⟩
  have hmin' := (isInterpretabilityMinimum_iff _ _).1 hmin
  have hsig : IsSigma ∅ 3 fun p ↦ (soTheory p).PiecewiseInterprets U₀ :=
    Theory.isSigma_three_piecewiseInterprets rePred_theoryCodes_soTheory hmin'.1.1
  have hnot : IsSigma ∅ 3 fun p ↦ p ∉ Code.rsepSet := by
    rw [show (fun p ↦ p ∉ Code.rsepSet) = (fun p ↦ (soTheory p).PiecewiseInterprets U₀) from
      funext fun p ↦ propext (not_mem_rsepSet_iff_soTheory_piecewiseInterprets hmin p)]
    exact hsig
  exact Code.not_isPi_three_rsepSet (isSigma_not_iff.1 hnot)

/-- **Theorem `\ref{grotesmurf}` (Variant Second Proof, via `Rsep`)**: there is no
interpretability-minimal recursively enumerable essentially undecidable theory over computable
finite signatures. -/
theorem grotesmurf_second_proof_variant :
    ¬ ∃ (L : Language.{0, 0}) (_ : ComputableLanguage L)
      (_ : Finite (Σ n, L.Functions n)) (_ : Finite (Σ n, L.Relations n)) (U₀ : L.Theory),
      IsInterpretabilityMinimal
        (fun {_} _ _ _ T ↦ T.IsRE ∧ T.IsEssentiallyUndecidable) U₀ :=
  fun h ↦ hulpsmurf_second_proof_variant (exists_minimum_of_exists_minimal_re_essUndec h)

end SecondProof

end Papers.arxiv_2207_08174
