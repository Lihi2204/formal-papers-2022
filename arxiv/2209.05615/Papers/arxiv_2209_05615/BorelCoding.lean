module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Harrison-Trainor, Miles Kretschmer,
   "INFINITARY LOGIC HAS NO EXPRESSIVE EFFICIENCY OVER FINITARY LOGIC", arXiv:2209.05615,
   https://arxiv.org/abs/2209.05615, DOI: https://doi.org/10.1017/jsl.2023.19. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.ModelTheory.Satisfiability
public import Papers.arxiv_2209_05615.MalitzPreservation
public import TauCeti.ModelTheory.Infinitary.QuantifierClass
public import TauCeti.ModelTheory.Infinitary.Semantics

import PaperLib.MeasureTheory.Constructions.CoanalyticSet
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.ModelTheory.Encoding
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.ModelTheory.Infinitary.GraphTranslation.Reconstruction
import TauCeti.ModelTheory.Infinitary.Satisfiability
import TauCeti.ModelTheory.ModelExistence.CountableModel
import TauCeti.ModelTheory.RelationalConfiguration.ModelsOf

/-!
# Borel-to-`L_{ω₁ω}` Coding and Bi-Analyticity of `X_ψ`

This module formalizes the Borel-to-`L_{ω₁ω}` decoder on Cantor space `D → Bool` and the
bi-analyticity (Borelness) of the set `X_ψ ⊆ D → Bool` of complete atom-theories consistent with
a finitary theory `T` that entail an `L_{ω₁ω}` sentence `ψ`. It also re-exports
`Papers.arxiv_2209_05615.malitz_preservation`.

## Main declarations

- `Papers.arxiv_2209_05615.BuiltFrom`: formulas built from positive and negative base sets via
  negation and countable disjunction.
- `Papers.arxiv_2209_05615.borel_decoder`: every Borel subset `Y` of `D → Bool` is represented
  by a formula in `BuiltFrom` over the finitary atoms and their negations.
- `Papers.arxiv_2209_05615.thTheory`, `Papers.arxiv_2209_05615.thModelSet`,
  `Papers.arxiv_2209_05615.measurableSet_thModelSet`: bi-analyticity and hence Borel
  measurability of `thModelSet T atomSent ψ` in `D → Bool`.

## Source correspondence

Source file: `main6-relative-version.tex` (arXiv:2209.05615).

- : `Papers.arxiv_2209_05615.MalitzPreservation`
  (re-exported here).
-  (Borel coding and bi-analyticity of `X_ψ`):
  `Papers.arxiv_2209_05615.BuiltFrom`, `Papers.arxiv_2209_05615.borel_decoder`,
  `Papers.arxiv_2209_05615.thTheory`, `Papers.arxiv_2209_05615.thModelSet`,
  `Papers.arxiv_2209_05615.measurableSet_thModelSet`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w uα uD

namespace Papers.arxiv_2209_05615

open FirstOrder FirstOrder.Language BoundedFormulaInf

/-! ### Borel-to-`L_{ω₁ω}` decoder -/

/-- Formulas built from positive and negative base sets `S_pos, S_neg` using negation and
countable disjunction. -/
inductive BuiltFrom {L : Language.{u, v}} {α : Type uα} {k : ℕ}
    (S_pos S_neg : Set (L.BoundedFormulaInf ℕ α k)) :
    L.BoundedFormulaInf ℕ α k → Prop
  | of_pos {φ} : φ ∈ S_pos → BuiltFrom S_pos S_neg φ
  | of_neg {φ} : φ ∈ S_neg → BuiltFrom S_pos S_neg φ
  | not {φ} : BuiltFrom S_pos S_neg φ → BuiltFrom S_pos S_neg φ.not
  | iSup {φs : ℕ → L.BoundedFormulaInf ℕ α k} :
      (∀ i, BuiltFrom S_pos S_neg (φs i)) → BuiltFrom S_pos S_neg (.iSup φs)

private inductive BorelCode (D : Type uD) : Type uD
  | pos (d : D)
  | neg (d : D)
  | not (c : BorelCode D)
  | iSup (cs : ℕ → BorelCode D)

private def BorelCode.eval {D : Type uD} (S : D → Bool) : BorelCode D → Prop
  | .pos d => S d = true
  | .neg d => S d = false
  | .not c => ¬ c.eval S
  | .iSup cs => ∃ i, (cs i).eval S

private def BorelCode.toFormula {L : Language.{u, v}} {α : Type uα} {k : ℕ} {D : Type uD}
    (atomForm : D → L.BoundedFormula α k) : BorelCode D → L.BoundedFormulaInf ℕ α k
  | .pos d => (atomForm d).toInf
  | .neg d => (∼(atomForm d)).toInf
  | .not c => (c.toFormula atomForm).not
  | .iSup cs => BoundedFormulaInf.iSup fun i => (cs i).toFormula atomForm

private theorem BorelCode.builtFrom {L : Language.{u, v}} {α : Type uα} {k : ℕ} {D : Type uD}
    (atomForm : D → L.BoundedFormula α k) (c : BorelCode D) :
    BuiltFrom (Set.range fun d => (atomForm d).toInf)
      (Set.range fun d => (∼(atomForm d)).toInf) (c.toFormula atomForm) := by
  induction c with
  | pos d => exact .of_pos ⟨d, rfl⟩
  | neg d => exact .of_neg ⟨d, rfl⟩
  | not c ih => exact .not ih
  | iSup cs ih => exact .iSup ih

private theorem BorelCode.realize_toFormula {L : Language.{u, v}} {α : Type uα} {k : ℕ}
    {D : Type uD} (atomForm : D → L.BoundedFormula α k) (c : BorelCode D)
    {M : Type w} [L.Structure M] (v : α → M) (xs : Fin k → M) (S : D → Bool)
    (hS : ∀ d, (atomForm d).Realize v xs ↔ S d = true) :
    (c.toFormula atomForm).Realize v xs ↔ c.eval S := by
  induction c with
  | pos d =>
    simp only [BorelCode.toFormula, BoundedFormula.realize_toInf, BorelCode.eval]
    exact hS d
  | neg d =>
    simp only [BorelCode.toFormula, BoundedFormula.realize_toInf, BoundedFormula.realize_not,
      BorelCode.eval]
    rw [hS d]
    cases S d <;> simp
  | not c ih =>
    simp only [BorelCode.toFormula, realize_not, BorelCode.eval, ih]
  | iSup cs ih =>
    simp only [BorelCode.toFormula, realize_iSup, BorelCode.eval, ih]

private def codeTop {D : Type uD} (d₀ : D) : BorelCode D :=
  .iSup fun n => if n = 0 then .pos d₀ else .neg d₀

private theorem codeTop_eval {D : Type uD} (d₀ : D) (S : D → Bool) :
    (codeTop d₀).eval S := by
  cases h : S d₀
  · exact ⟨1, by simp [BorelCode.eval, h]⟩
  · exact ⟨0, by simp [BorelCode.eval, h]⟩

private def codeInf {D : Type uD} (c₁ c₂ : BorelCode D) : BorelCode D :=
  .not (.iSup fun n => if n = 0 then .not c₁ else .not c₂)

private theorem codeInf_eval {D : Type uD} (c₁ c₂ : BorelCode D) (S : D → Bool) :
    (codeInf c₁ c₂).eval S ↔ c₁.eval S ∧ c₂.eval S := by
  simp only [codeInf, BorelCode.eval, not_exists]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [ite_true, one_ne_zero, ite_false, BorelCode.eval, not_not] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h₁, h₂⟩ n
    split_ifs <;> simp [BorelCode.eval, h₁, h₂]

private def cylPiSystem (D : Type uD) : Set (Set (D → Bool)) :=
  {s | s = ∅ ∨ ∃ (F : Finset D) (b : D → Bool), s = {f | ∀ d ∈ F, f d = b d}}

private theorem isPiSystem_cylPiSystem (D : Type uD) : IsPiSystem (cylPiSystem D) := by
  classical
  rintro s₁ (rfl | ⟨F₁, b₁, rfl⟩) s₂ (rfl | ⟨F₂, b₂, rfl⟩) _
  · exact .inl (Set.empty_inter _)
  · exact .inl (Set.empty_inter _)
  · exact .inl (Set.inter_empty _)
  · by_cases h : ∀ d ∈ F₁ ∩ F₂, b₁ d = b₂ d
    · refine .inr ⟨F₁ ∪ F₂, fun d => if d ∈ F₁ then b₁ d else b₂ d, ?_⟩
      ext f
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
      constructor
      · rintro ⟨h₁, h₂⟩ d (hd₁ | hd₂)
        · rw [ite_eq_left hd₁]; exact h₁ d hd₁
        · by_cases hd₁ : d ∈ F₁
          · rw [ite_eq_left hd₁]; exact h₁ d hd₁
          · rw [ite_eq_right hd₁]; exact h₂ d hd₂
      · intro hF
        refine ⟨fun d hd₁ => ?_, fun d hd₂ => ?_⟩
        · have := hF d (.inl hd₁)
          rwa [ite_eq_left hd₁] at this
        · have := hF d (.inr hd₂)
          by_cases hd₁ : d ∈ F₁
          · rw [ite_eq_left hd₁] at this
            rw [this, h d (Finset.mem_inter.2 ⟨hd₁, hd₂⟩)]
          · rwa [ite_eq_right hd₁] at this
    · refine .inl ?_
      push Not at h
      obtain ⟨d, hd, hne⟩ := h
      rw [Finset.mem_inter] at hd
      ext f
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h₁, h₂⟩
      exact hne ((h₁ d hd.1).symm.trans (h₂ d hd.2))

private theorem measurableSpace_pi_eq_generateFrom_cylPiSystem (D : Type uD) :
    (inferInstance : MeasurableSpace (D → Bool)) =
      MeasurableSpace.generateFrom (cylPiSystem D) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s hs => ?_)
  · change (⨆ d : D, MeasurableSpace.comap (fun f : D → Bool => f d) inferInstance) ≤ _
    refine iSup_le fun d => MeasurableSpace.comap_le_iff_le_map.2 fun A _ => ?_
    change @MeasurableSet (D → Bool) (MeasurableSpace.generateFrom (cylPiSystem D))
      ((fun f : D → Bool => f d) ⁻¹' A)
    have hmem : (fun f : D → Bool => f d) ⁻¹' A ∈ cylPiSystem D := by
      by_cases ht : true ∈ A <;> by_cases hf : false ∈ A
      · refine .inr ⟨∅, fun _ => true, ?_⟩
        ext f
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff]
        cases f d <;> simp [ht, hf]
      · refine .inr ⟨{d}, fun _ => true, ?_⟩
        ext f
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq]
        cases f d <;> simp [ht, hf]
      · refine .inr ⟨{d}, fun _ => false, ?_⟩
        ext f
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq]
        cases f d <;> simp [ht, hf]
      · refine .inl ?_
        ext f
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        cases f d <;> simp [ht, hf]
    exact MeasurableSpace.measurableSet_generateFrom hmem
  · rcases hs with rfl | ⟨F, b, rfl⟩
    · exact MeasurableSet.empty
    · have : {f : D → Bool | ∀ d ∈ F, f d = b d} =
          ⋂ d ∈ F, (fun f : D → Bool => f d) ⁻¹' {b d} := by
        ext f; simp
      rw [this]
      exact Finset.measurableSet_biInter F fun d _ =>
        (measurable_pi_apply d) (measurableSet_singleton (b d))

/-- **Borel-to-`L_{ω₁ω}` decoder.** For any nonempty type `D`,
any map `atomForm : D → L.BoundedFormula α k`, and every Borel set `Y : Set (D → Bool)`, there
exists an `L_{ω₁ω}` formula `φ_Y` built from `(atomForm d).toInf` and `(∼(atomForm d)).toInf`
via negation and countable disjunction such that `φ_Y` holds at `(v, xs)` in any structure `M`
precisely when the Boolean assignment `d ↦ (atomForm d).Realize v xs` lies in `Y`. -/
theorem borel_decoder {L : Language.{u, v}} {α : Type uα} {k : ℕ} {D : Type uD}
    [Nonempty D] (atomForm : D → L.BoundedFormula α k) {Y : Set (D → Bool)}
    (hY : MeasurableSet Y) :
    ∃ φ_Y : L.BoundedFormulaInf ℕ α k,
      BuiltFrom (Set.range fun d => (atomForm d).toInf)
        (Set.range fun d => (∼(atomForm d)).toInf) φ_Y ∧
      ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin k → M) (S : D → Bool),
        (∀ d, (atomForm d).Realize v xs ↔ S d = true) → (φ_Y.Realize v xs ↔ S ∈ Y) := by
  classical
  have hcode : ∀ (Z : Set (D → Bool)), MeasurableSet Z →
      ∃ c : BorelCode D, ∀ S : D → Bool, c.eval S ↔ S ∈ Z := by
    intro Z hZ
    refine MeasurableSpace.induction_on_inter
      (measurableSpace_pi_eq_generateFrom_cylPiSystem D) (isPiSystem_cylPiSystem D)
      ⟨.not (codeTop (Classical.arbitrary D)), fun S => by
        simp [BorelCode.eval, codeTop_eval]⟩
      ?_ ?_ ?_ Z hZ
    · rintro t (rfl | ⟨F, b, rfl⟩)
      · exact ⟨.not (codeTop (Classical.arbitrary D)), fun S => by
          simp [BorelCode.eval, codeTop_eval]⟩
      · induction F using Finset.induction_on with
        | empty =>
          exact ⟨codeTop (Classical.arbitrary D), fun S => by
            simp [codeTop_eval]⟩
        | @insert d F _ ih =>
          obtain ⟨cF, hcF⟩ := ih
          let cd : BorelCode D := if b d = true then .pos d else .neg d
          refine ⟨codeInf cd cF, fun S => ?_⟩
          rw [codeInf_eval, hcF S]
          simp only [Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
          refine and_congr_left' ?_
          cases hbd : b d <;> simp [cd, hbd, BorelCode.eval]
    · rintro t _ ⟨c, hc⟩
      exact ⟨.not c, fun S => by simp [BorelCode.eval, hc S]⟩
    · intro f _ _ hf
      choose cs hcs using hf
      exact ⟨.iSup cs, fun S => by simp [BorelCode.eval, hcs]⟩
  obtain ⟨c, hc⟩ := hcode Y hY
  exact ⟨c.toFormula atomForm, c.builtFrom atomForm, fun M _ v xs S hS =>
    (c.realize_toFormula atomForm v xs S hS).trans (hc S)⟩

/-! ### Bi-analyticity (Borelness) of `X_ψ` -/

/-- Given a theory `T`, a family `atomSent : D → L.Sentence`, and a Boolean valuation
`S : D → Bool`, `thTheory T atomSent S` is the finitary theory extending `T` by `atomSent d` when
`S d = true` and `∼(atomSent d)` when `S d = false`. -/
def thTheory {L : Language.{u, v}} {D : Type uD} (T : L.Theory) (atomSent : D → L.Sentence)
    (S : D → Bool) : L.Theory :=
  T ∪ {φ | ∃ d : D, S d = true ∧ φ = atomSent d} ∪
    {φ | ∃ d : D, S d = false ∧ φ = ∼(atomSent d)}

/-- Unfolding lemma for `thTheory`. -/
theorem thTheory_def {L : Language.{u, v}} {D : Type uD} (T : L.Theory)
    (atomSent : D → L.Sentence) (S : D → Bool) :
    thTheory T atomSent S =
      T ∪ {φ | ∃ d : D, S d = true ∧ φ = atomSent d} ∪
        {φ | ∃ d : D, S d = false ∧ φ = ∼(atomSent d)} := rfl

/-- Model characterization of `thTheory T atomSent S`. -/
@[simp, grind =]
theorem model_thTheory_iff {L : Language.{u, v}} {D : Type uD} {T : L.Theory}
    {atomSent : D → L.Sentence} {S : D → Bool} {M : Type w} [L.Structure M] :
    M ⊨ thTheory T atomSent S ↔ M ⊨ T ∧ ∀ d : D, M ⊨ atomSent d ↔ S d = true := by
  simp only [thTheory, Theory.model_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun φ hφ => h φ (.inl (.inl hφ)), fun d => ?_⟩
    cases hd : S d
    · simp only [Bool.false_eq_true, iff_false]
      exact (Sentence.realize_not M).1 (h (∼(atomSent d)) (.inr ⟨d, hd, rfl⟩))
    · simp only [iff_true]
      exact h (atomSent d) (.inl (.inr ⟨d, hd, rfl⟩))
  · rintro ⟨hT, hS⟩ φ ((hφ | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩)
    · exact hT φ hφ
    · exact (hS d).2 hd
    · exact (Sentence.realize_not M).2 fun h => by simp [(hS d).1 h] at hd

/-- The subset `X_ψ ⊆ D → Bool` of Boolean assignments `S` such that `thTheory T atomSent S` is
satisfiable and every model of `thTheory T atomSent S` satisfies `ψ`. -/
def thModelSet {L : Language.{u, v}} {D : Type uD} (T : L.Theory) (atomSent : D → L.Sentence)
    (ψ : L.Sentenceω) : Set (D → Bool) :=
  {S | (thTheory T atomSent S).IsSatisfiable ∧
    ∀ (M : Type (max u v)) [L.Structure M],
      M ⊨ thTheory T atomSent S → SentenceInf.Realize ψ M}

/-- Unfolding lemma for `thModelSet`. -/
theorem thModelSet_def {L : Language.{u, v}} {D : Type uD} (T : L.Theory)
    (atomSent : D → L.Sentence) (ψ : L.Sentenceω) :
    thModelSet T atomSent ψ =
      {S | (thTheory T atomSent S).IsSatisfiable ∧
        ∀ (M : Type (max u v)) [L.Structure M],
          M ⊨ thTheory T atomSent S → SentenceInf.Realize ψ M} := rfl

private theorem isClosed_setOf_isSatisfiable {L : Language.{u, v}} {D : Type uD}
    (T : L.Theory) (atomSent : D → L.Sentence) :
    IsClosed {S : D → Bool | (thTheory T atomSent S).IsSatisfiable} := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro S₀ hS₀
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hS₀
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable] at hS₀
  simp only [Theory.IsFinitelySatisfiable, not_forall] at hS₀
  obtain ⟨F, hF_sub, hF_unsat⟩ := hS₀
  have hmem : ∀ χ ∈ F, χ ∈ T ∨
      ∃ d : D, (S₀ d = true ∧ χ = atomSent d) ∨ (S₀ d = false ∧ χ = ∼(atomSent d)) := by
    intro χ hχ
    have h := hF_sub hχ
    simp only [thTheory, Set.mem_union, Set.mem_ofPred_eq] at h
    rcases h with (h | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
    · exact .inl h
    · exact .inr ⟨d, .inl ⟨hd, rfl⟩⟩
    · exact .inr ⟨d, .inr ⟨hd, rfl⟩⟩
  let K : Finset D := F.biUnion fun χ =>
    if h : ∃ d : D, (S₀ d = true ∧ χ = atomSent d) ∨ (S₀ d = false ∧ χ = ∼(atomSent d)) then
      {h.choose}
    else ∅
  refine ⟨{S : D → Bool | ∀ d ∈ K, S d = S₀ d}, fun S hS => ?_, ?_, fun _ _ => rfl⟩
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    intro hsat
    apply hF_unsat
    refine hsat.mono fun χ hχ => ?_
    rcases hmem χ hχ with hT | ⟨d, h1 | h2⟩
    · exact .inl (.inl hT)
    · have hex : ∃ d : D, (S₀ d = true ∧ χ = atomSent d) ∨
          (S₀ d = false ∧ χ = ∼(atomSent d)) := ⟨d, .inl h1⟩
      have hcK : hex.choose ∈ K :=
        Finset.mem_biUnion.2 ⟨χ, hχ, by simp [dite_eq_left hex]⟩
      have hSc : S hex.choose = S₀ hex.choose := hS hex.choose hcK
      rcases hex.choose_spec with ⟨hS₀c, hχeq⟩ | ⟨hS₀c, hχeq⟩
      · exact .inl (.inr ⟨hex.choose, hSc.trans hS₀c, hχeq⟩)
      · exact .inr ⟨hex.choose, hSc.trans hS₀c, hχeq⟩
    · have hex : ∃ d : D, (S₀ d = true ∧ χ = atomSent d) ∨
          (S₀ d = false ∧ χ = ∼(atomSent d)) := ⟨d, .inr h2⟩
      have hcK : hex.choose ∈ K :=
        Finset.mem_biUnion.2 ⟨χ, hχ, by simp [dite_eq_left hex]⟩
      have hSc : S hex.choose = S₀ hex.choose := hS hex.choose hcK
      rcases hex.choose_spec with ⟨hS₀c, hχeq⟩ | ⟨hS₀c, hχeq⟩
      · exact .inl (.inr ⟨hex.choose, hSc.trans hS₀c, hχeq⟩)
      · exact .inr ⟨hex.choose, hSc.trans hS₀c, hχeq⟩
  · have heq : {S : D → Bool | ∀ d ∈ K, S d = S₀ d} =
        ⋂ d ∈ K, (fun S : D → Bool => S d) ⁻¹' {S₀ d} := by
      ext S; simp
    rw [heq]
    exact isOpen_biInter_finset fun d _ =>
      (isOpen_discrete {S₀ d}).preimage (continuous_apply d)

private theorem polishSpace_pi_bool {D : Type uD} [Countable D] : PolishSpace (D → Bool) := by
  have : TopologicalSpace.IsCompletelyMetrizableSpace (D → Bool) :=
    TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable
  infer_instance

private theorem isSatisfiable_of_model {L : Language.{u, v}} {T : L.Theory}
    {M : Type w} [L.Structure M] [Nonempty M] (h : M ⊨ T) : T.IsSatisfiable :=
  Theory.Model.isSatisfiable M

private theorem encode_to_graph_config {L : Language.{u, v}} {D : Type uD}
    [Countable (Σ n, L.Functions n)]
    {T : L.Theory} {atomSent : D → L.Sentence} {ψ : L.Sentenceω}
    {T_conj : L.Sentenceω} (hT_count : (BoundedFormula.toOmega '' T).Countable)
    (hT_conj : T_conj = Theoryω.conjunction (BoundedFormula.toOmega '' T) hT_count)
    {M : Type (max u v)} [L.Structure M] {S : D → Bool}
    (hM : M ⊨ T ∧ ∀ d : D, M ⊨ atomSent d ↔ S d = true) (hψM : SentenceInf.Realize ψ M)
    {V : Type} [L.Structure V] (e_iso : M ≃[L] V) :
    ∃ c : TauCeti.RelationalConfiguration L.graphLanguage V,
      c ∈ TauCeti.RelationalConfiguration.modelsOf
          (graphAxiomsSentence Set.univ Set.countable_univ) ∧
        c ∈ TauCeti.RelationalConfiguration.modelsOf T_conj.relationalize ∧
        c ∈ TauCeti.RelationalConfiguration.modelsOf ψ.relationalize ∧
        ∀ d : D, S d = true ↔
          c ∈ TauCeti.RelationalConfiguration.modelsOf (atomSent d).toOmega.relationalize := by
  let Sg : L.graphLanguage.Structure V := graphExpansion L V
  refine ⟨@TauCeti.RelationalConfiguration.ofStructure L.graphLanguage V Sg,
    ?_, ?_, ?_, fun d => ?_⟩
  · rw [TauCeti.RelationalConfiguration.mem_modelsOf,
      TauCeti.RelationalConfiguration.toStructure_ofStructure]
    exact realize_graphAxiomsSentence_graphExpansion Set.univ Set.countable_univ V
  · rw [TauCeti.RelationalConfiguration.mem_modelsOf,
      TauCeti.RelationalConfiguration.toStructure_ofStructure,
      SentenceInf.realize_def, FormulaInf.realize_def,
      BoundedFormulaInf.realize_relationalize, ← FormulaInf.realize_def,
      ← SentenceInf.realize_def, hT_conj, Theoryω.realize_conjunction_iff,
      Theoryω.model_image_toOmega_iff]
    have : M ⊨ T := hM.1
    exact StrongHomClass.theory_model e_iso
  · rw [TauCeti.RelationalConfiguration.mem_modelsOf,
      TauCeti.RelationalConfiguration.toStructure_ofStructure,
      SentenceInf.realize_def, FormulaInf.realize_def,
      BoundedFormulaInf.realize_relationalize, ← FormulaInf.realize_def,
      ← SentenceInf.realize_def]
    exact (StrongHomClass.realize_sentenceInf e_iso ψ).1 hψM
  · rw [TauCeti.RelationalConfiguration.mem_modelsOf,
      TauCeti.RelationalConfiguration.toStructure_ofStructure,
      SentenceInf.realize_def, FormulaInf.realize_def,
      BoundedFormulaInf.realize_relationalize, ← FormulaInf.realize_def,
      ← SentenceInf.realize_def, Sentence.realize_toInf,
      ← StrongHomClass.realize_sentence e_iso (atomSent d)]
    exact (hM.2 d).symm

private theorem lift_thTheory_model {L : Language.{u, v}} {D : Type uD}
    {T : L.Theory} {atomSent : D → L.Sentence} {ψ : L.Sentenceω} {S : D → Bool}
    {V : Type} [L.Structure V] {W : Type (max u v)} [L.Structure W]
    (hTV : V ⊨ T) (hψV : SentenceInf.Realize ψ V)
    (hdV : ∀ d : D, V ⊨ atomSent d ↔ S d = true) (gV : V ≃[L] W) :
    W ⊨ thTheory T atomSent S ∧ SentenceInf.Realize ψ W := by
  have : V ⊨ T := hTV
  refine ⟨model_thTheory_iff.2 ⟨StrongHomClass.theory_model gV, fun d => ?_⟩,
    (StrongHomClass.realize_sentenceInf gV ψ).1 hψV⟩
  rw [← StrongHomClass.realize_sentence gV (atomSent d)]
  exact hdV d

private theorem decode_from_graph_config {L : Language.{u, v}} {D : Type uD}
    [Countable (Σ n, L.Functions n)]
    {T : L.Theory} {atomSent : D → L.Sentence} {ψ : L.Sentenceω}
    {T_conj : L.Sentenceω} (hT_count : (BoundedFormula.toOmega '' T).Countable)
    (hT_conj : T_conj = Theoryω.conjunction (BoundedFormula.toOmega '' T) hT_count)
    {S : D → Bool} {V : Type} [Countable V] [Nonempty V]
    [Sc : L.graphLanguage.Structure V]
    (hAx : @SentenceInf.Realize L.graphLanguage ℕ
      (graphAxiomsSentence Set.univ Set.countable_univ) V Sc)
    (hT : @SentenceInf.Realize L.graphLanguage ℕ T_conj.relationalize V Sc)
    (hψc : @SentenceInf.Realize L.graphLanguage ℕ ψ.relationalize V Sc)
    (hd : ∀ d : D, S d = true ↔
      @SentenceInf.Realize L.graphLanguage ℕ (atomSent d).toOmega.relationalize V Sc) :
    ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Countable M) (_ : Nonempty M),
      M ⊨ thTheory T atomSent S ∧ SentenceInf.Realize ψ M := by
  have hAxV : (graphAxioms (Set.univ : Set (Σ n, L.Functions n))).Model V :=
    model_graphAxioms_iff.2 fun ⟨k, f⟩ _ =>
      (realize_graphAxiomsSentence Set.univ Set.countable_univ).1 hAx f (Set.mem_univ _)
  let SV : L.Structure V := reconstructStructure L V
  have hTV : @Theory.Model L V SV T := by
    rw [← Theoryω.model_image_toOmega_iff, ← Theoryω.realize_conjunction_iff hT_count, ← hT_conj]
    have hT' := hT
    simp only [SentenceInf.realize_def, FormulaInf.realize_def] at hT' ⊢
    exact (BoundedFormulaInf.realize_relationalize_reconstructStructure T_conj hAxV
      (Set.subset_univ _) Empty.elim default).1 hT'
  have hψV : @SentenceInf.Realize L ℕ ψ V SV := by
    have hψ' := hψc
    simp only [SentenceInf.realize_def, FormulaInf.realize_def] at hψ' ⊢
    exact (BoundedFormulaInf.realize_relationalize_reconstructStructure ψ hAxV
      (Set.subset_univ _) Empty.elim default).1 hψ'
  have hdV : ∀ d : D, @Sentence.Realize L V SV (atomSent d) ↔ S d = true := fun d => by
    rw [hd d, SentenceInf.realize_def, FormulaInf.realize_def,
      BoundedFormulaInf.realize_relationalize_reconstructStructure (atomSent d).toOmega hAxV
        (Set.subset_univ _) Empty.elim default,
      ← FormulaInf.realize_def, ← SentenceInf.realize_def, Sentence.realize_toInf]
  let eV : V ≃ ULift.{max u v} V := Equiv.ulift.symm
  let SU : L.Structure (ULift.{max u v} V) := @Equiv.inducedStructure L V _ SV eV
  refine ⟨ULift.{max u v} V, SU, inferInstance, inferInstance, ?_⟩
  exact @lift_thTheory_model L D T atomSent ψ S V SV (ULift.{max u v} V) SU hTV hψV hdV
    (@Equiv.inducedStructureEquiv L V _ SV eV)

private theorem analyticSet_countable_modelsOf_union {L : Language.{u, v}} {D : Type uD}
    [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)] [Countable D]
    (T : L.Theory) (atomSent : D → L.Sentence) (ψ : L.Sentenceω) :
    MeasureTheory.AnalyticSet {S : D → Bool | ∃ (M : Type (max u v)) (_ : L.Structure M)
      (_ : Countable M) (_ : Nonempty M),
      M ⊨ thTheory T atomSent S ∧ SentenceInf.Realize ψ M} := by
  classical
  have : PolishSpace (D → Bool) := polishSpace_pi_bool
  have : Countable L.Symbols := inferInstance
  have : ∀ n, Countable (L.graphLanguage.Relations n) := fun n =>
    Function.Injective.countable (f := fun R : L.graphLanguage.Relations n =>
      (⟨n, R⟩ : Σ k, L.graphLanguage.Relations k)) fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  have hT_count : (BoundedFormula.toOmega '' T).Countable := (Set.to_countable T).image _
  let T_conj : L.Sentenceω := Theoryω.conjunction (BoundedFormula.toOmega '' T) hT_count
  let G (V : Type) : Set ((D → Bool) × TauCeti.RelationalConfiguration L.graphLanguage V) :=
    {p | p.2 ∈ TauCeti.RelationalConfiguration.modelsOf
          (graphAxiomsSentence Set.univ Set.countable_univ) ∧
        p.2 ∈ TauCeti.RelationalConfiguration.modelsOf T_conj.relationalize ∧
        p.2 ∈ TauCeti.RelationalConfiguration.modelsOf ψ.relationalize ∧
        ∀ d : D, p.1 d = true ↔
          p.2 ∈ TauCeti.RelationalConfiguration.modelsOf (atomSent d).toOmega.relationalize}
  have hG_ana : ∀ (V : Type) [Countable V],
      MeasureTheory.AnalyticSet (Prod.fst '' G V) := by
    intro V _
    have hmeas : MeasurableSet (G V) := by
      have h1 : MeasurableSet {p : (D → Bool) × TauCeti.RelationalConfiguration L.graphLanguage V |
          p.2 ∈ TauCeti.RelationalConfiguration.modelsOf
            (graphAxiomsSentence Set.univ Set.countable_univ)} :=
        measurable_snd (TauCeti.RelationalConfiguration.measurableSet_modelsOf _)
      have h2 : MeasurableSet {p : (D → Bool) × TauCeti.RelationalConfiguration L.graphLanguage V |
          p.2 ∈ TauCeti.RelationalConfiguration.modelsOf T_conj.relationalize} :=
        measurable_snd (TauCeti.RelationalConfiguration.measurableSet_modelsOf _)
      have h3 : MeasurableSet {p : (D → Bool) × TauCeti.RelationalConfiguration L.graphLanguage V |
          p.2 ∈ TauCeti.RelationalConfiguration.modelsOf ψ.relationalize} :=
        measurable_snd (TauCeti.RelationalConfiguration.measurableSet_modelsOf _)
      have h4 : MeasurableSet {p : (D → Bool) × TauCeti.RelationalConfiguration L.graphLanguage V |
          ∀ d : D, p.1 d = true ↔
            p.2 ∈ TauCeti.RelationalConfiguration.modelsOf (atomSent d).toOmega.relationalize} := by
        rw [Set.ofPred_forall]
        refine MeasurableSet.iInter fun d => ?_
        have hd_true : MeasurableSet {p : (D → Bool) ×
            TauCeti.RelationalConfiguration L.graphLanguage V | p.1 d = true} :=
          (measurableSet_singleton true).preimage ((measurable_pi_apply d).comp measurable_fst)
        have hd_mod : MeasurableSet {p : (D → Bool) ×
            TauCeti.RelationalConfiguration L.graphLanguage V |
            p.2 ∈ TauCeti.RelationalConfiguration.modelsOf (atomSent d).toOmega.relationalize} :=
          measurable_snd (TauCeti.RelationalConfiguration.measurableSet_modelsOf _)
        have hset : {p : (D → Bool) × TauCeti.RelationalConfiguration L.graphLanguage V |
            p.1 d = true ↔
              p.2 ∈ TauCeti.RelationalConfiguration.modelsOf
                (atomSent d).toOmega.relationalize} =
            ({p : (D → Bool) × TauCeti.RelationalConfiguration L.graphLanguage V | p.1 d = true} ∩
              {p : (D → Bool) × TauCeti.RelationalConfiguration L.graphLanguage V |
                p.2 ∈ TauCeti.RelationalConfiguration.modelsOf
                  (atomSent d).toOmega.relationalize}) ∪
            ({p : (D → Bool) × TauCeti.RelationalConfiguration L.graphLanguage V | p.1 d = true}ᶜ ∩
              {p : (D → Bool) × TauCeti.RelationalConfiguration L.graphLanguage V |
                p.2 ∈ TauCeti.RelationalConfiguration.modelsOf
                  (atomSent d).toOmega.relationalize}ᶜ) := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
          exact iff_iff_and_or_not_and_not
        rw [hset]
        exact (hd_true.inter hd_mod).union (hd_true.compl.inter hd_mod.compl)
      have heqG : G V =
          {p : (D → Bool) × TauCeti.RelationalConfiguration L.graphLanguage V |
            p.2 ∈ TauCeti.RelationalConfiguration.modelsOf
              (graphAxiomsSentence Set.univ Set.countable_univ)} ∩
          {p : (D → Bool) × TauCeti.RelationalConfiguration L.graphLanguage V |
            p.2 ∈ TauCeti.RelationalConfiguration.modelsOf T_conj.relationalize} ∩
          {p : (D → Bool) × TauCeti.RelationalConfiguration L.graphLanguage V |
            p.2 ∈ TauCeti.RelationalConfiguration.modelsOf ψ.relationalize} ∩
          {p : (D → Bool) × TauCeti.RelationalConfiguration L.graphLanguage V |
            ∀ d : D, p.1 d = true ↔
              p.2 ∈ TauCeti.RelationalConfiguration.modelsOf
                (atomSent d).toOmega.relationalize} := by
        ext p
        simp [G, and_assoc]
      rw [heqG]
      exact ((h1.inter h2).inter h3).inter h4
    exact hmeas.analyticSet.image_fst
  have heq : {S : D → Bool | ∃ (M : Type (max u v)) (_ : L.Structure M)
      (_ : Countable M) (_ : Nonempty M), M ⊨ thTheory T atomSent S ∧ SentenceInf.Realize ψ M} =
      (Prod.fst '' G ℕ) ∪ ⋃ m : ℕ, (Prod.fst '' G (Fin (m + 1))) := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨M, iM, hMc, hMne, hM, hψM⟩
      rw [@model_thTheory_iff L D T atomSent S M iM] at hM
      have helper : ∀ (V : Type) (e : M ≃ V),
          ∃ b : TauCeti.RelationalConfiguration L.graphLanguage V, (S, b) ∈ G V := by
        intro V e
        obtain ⟨c, hc⟩ := @encode_to_graph_config L D _ T atomSent ψ T_conj hT_count rfl M iM S
          hM hψM V (@Equiv.inducedStructure L M V iM e) (@Equiv.inducedStructureEquiv L M V iM e)
        exact ⟨c, hc⟩
      rcases finite_or_infinite M with _ | _
      · let ft : Fintype M := Fintype.ofFinite M
        have hpos : 0 < @Fintype.card M ft := @Fintype.card_pos M ft hMne
        let m := @Fintype.card M ft - 1
        have hm : @Fintype.card M ft = m + 1 := (Nat.sub_add_cancel hpos).symm
        obtain ⟨c, hc⟩ := helper (Fin (m + 1)) (@Fintype.equivFinOfCardEq M ft _ hm)
        exact .inr ⟨m, S, c, hc, rfl⟩
      · let den : Denumerable M :=
          @Denumerable.ofEncodableOfInfinite M (@Encodable.ofCountable M hMc) _
        obtain ⟨c, hc⟩ := helper ℕ (@Denumerable.eqv M den)
        exact .inl ⟨S, c, hc, rfl⟩
    · have extract : ∀ (V : Type) [Countable V] [Nonempty V],
          (∃ b : TauCeti.RelationalConfiguration L.graphLanguage V, (S, b) ∈ G V) →
          ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Countable M) (_ : Nonempty M),
            M ⊨ thTheory T atomSent S ∧ SentenceInf.Realize ψ M := by
        rintro V _ _ ⟨c, hAx, hT, hψc, hd⟩
        exact @decode_from_graph_config L D _ T atomSent ψ T_conj hT_count rfl S V _ _
          c.toStructure (TauCeti.RelationalConfiguration.mem_modelsOf.1 hAx)
          (TauCeti.RelationalConfiguration.mem_modelsOf.1 hT)
          (TauCeti.RelationalConfiguration.mem_modelsOf.1 hψc)
          (fun d => (hd d).trans TauCeti.RelationalConfiguration.mem_modelsOf)
      rintro (⟨_, c, hc, rfl⟩ | ⟨m, _, c, hc, rfl⟩)
      · exact extract ℕ ⟨c, hc⟩
      · exact extract (Fin (m + 1)) ⟨c, hc⟩
  rw [heq]
  exact (hG_ana ℕ).union (MeasureTheory.AnalyticSet.iUnion fun m => hG_ana (Fin (m + 1)))

/-- **Bi-analyticity (Borelness) of `X_ψ`.** Over a countable
first-order language `L`, suppose `T : L.Theory`, `ψ : L.Sentenceω`, and `atomSent : D → L.Sentence`
(`D` countable) have the property that any two models of `T` agreeing on all sentences in
`atomSent` agree on `ψ`. Then `thModelSet T atomSent ψ` is Borel measurable in `D → Bool`. -/
theorem measurableSet_thModelSet {L : Language.{u, v}} {D : Type uD}
    [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)] [Countable D]
    (T : L.Theory) (atomSent : D → L.Sentence) (ψ : L.Sentenceω)
    (h_agree : ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N],
      M ⊨ T → N ⊨ T → (∀ d : D, M ⊨ atomSent d ↔ N ⊨ atomSent d) →
      (SentenceInf.Realize ψ M ↔ SentenceInf.Realize ψ N)) :
    MeasurableSet (thModelSet T atomSent ψ) := by
  classical
  have : PolishSpace (D → Bool) := polishSpace_pi_bool
  have : Countable L.Symbols := inferInstance
  have hchar : ∀ (χ : L.Sentenceω),
      (∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N],
        M ⊨ T → N ⊨ T → (∀ d : D, M ⊨ atomSent d ↔ N ⊨ atomSent d) →
        (SentenceInf.Realize χ M ↔ SentenceInf.Realize χ N)) →
      thModelSet T atomSent χ =
        {S : D → Bool | ∃ (M : Type (max u v)) (_ : L.Structure M)
          (_ : Countable M) (_ : Nonempty M),
          M ⊨ thTheory T atomSent S ∧ SentenceInf.Realize χ M} := by
    intro χ hχ_agree
    ext S
    simp only [thModelSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hsat, hreal⟩
      obtain ⟨M₁⟩ := hsat
      have hT_count : (BoundedFormula.toOmega '' thTheory T atomSent S).Countable :=
        (Set.to_countable (thTheory T atomSent S)).image _
      let T' : L.Theoryω := insert χ (BoundedFormula.toOmega '' thTheory T atomSent S)
      have hT'M₁ : T'.Model M₁ :=
        Theoryω.model_insert_iff.2 ⟨hreal M₁ M₁.is_model,
          Theoryω.model_image_toOmega_iff.2 M₁.is_model⟩
      obtain ⟨M, iM, hMc, hMne, hTM⟩ :=
        @Theoryω.Model.exists_countable_model.{u, v, max u v, max u v} L T'
          (hT_count.insert χ) M₁ _ _ hT'M₁
      rw [Theoryω.model_insert_iff, Theoryω.model_image_toOmega_iff] at hTM
      exact ⟨M, iM, hMc, hMne, hTM.2, hTM.1⟩
    · rintro ⟨M, iM, _, hMne, hM, hχM⟩
      refine ⟨@isSatisfiable_of_model L (thTheory T atomSent S) M iM hMne hM, fun N iN hN => ?_⟩
      rw [@model_thTheory_iff L D T atomSent S M iM] at hM
      rw [@model_thTheory_iff L D T atomSent S N iN] at hN
      exact (@hχ_agree M N iM iN hM.1 hN.1 fun d => (hM.2 d).trans (hN.2 d).symm).1 hχM
  have hX : MeasureTheory.AnalyticSet (thModelSet T atomSent ψ) := by
    rw [hchar ψ h_agree]
    exact analyticSet_countable_modelsOf_union T atomSent ψ
  have h_agree_not : ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N],
      M ⊨ T → N ⊨ T → (∀ d : D, M ⊨ atomSent d ↔ N ⊨ atomSent d) →
      (SentenceInf.Realize ψ.not M ↔ SentenceInf.Realize ψ.not N) := fun M N _ _ hM hN hd => by
    simp only [SentenceInf.realize_not, h_agree M N hM hN hd]
  have hY : MeasureTheory.AnalyticSet (thModelSet T atomSent ψ.not) := by
    rw [hchar ψ.not h_agree_not]
    exact analyticSet_countable_modelsOf_union T atomSent ψ.not
  have hcompl : (thModelSet T atomSent ψ)ᶜ =
      thModelSet T atomSent ψ.not ∪ {S : D → Bool | (thTheory T atomSent S).IsSatisfiable}ᶜ := by
    ext S
    simp only [Set.mem_compl_iff, Set.mem_union, thModelSet, Set.mem_ofPred_eq, not_and, not_forall]
    constructor
    · intro h
      by_cases hsat : (thTheory T atomSent S).IsSatisfiable
      · left
        refine ⟨hsat, fun N iN hN => ?_⟩
        obtain ⟨M, iM, hM, hψM⟩ := h hsat
        rw [@model_thTheory_iff L D T atomSent S M iM] at hM
        rw [@model_thTheory_iff L D T atomSent S N iN] at hN
        exact SentenceInf.realize_not.2 fun hψN =>
          hψM ((@h_agree M N iM iN hM.1 hN.1 fun d => (hM.2 d).trans (hN.2 d).symm).2 hψN)
      · exact .inr hsat
    · rintro (⟨_, hnot⟩ | hunsat) hsat
      · obtain ⟨M₁⟩ := hsat
        exact ⟨M₁, inferInstance, M₁.is_model, SentenceInf.realize_not.1 (hnot M₁ M₁.is_model)⟩
      · exact (hunsat hsat).elim
  have hXc : MeasureTheory.AnalyticSet (thModelSet T atomSent ψ)ᶜ := by
    rw [hcompl]
    exact hY.union (isClosed_setOf_isSatisfiable T atomSent).isOpen_compl.measurableSet.analyticSet
  exact MeasureTheory.measurableSet_iff_isBiAnalyticSet.2 ⟨hX, hXc⟩

end Papers.arxiv_2209_05615
