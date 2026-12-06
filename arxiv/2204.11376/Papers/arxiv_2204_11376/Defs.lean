module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Attie, William Cocke, "Model Repair
   via Symmetry", arXiv:2204.11376, https://arxiv.org/abs/2204.11376. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Push

/-!
# Kripke Structures and CTL Semantics

Core definitions for Section 3.1 (`sec:ctl`, Definition `defn:structure`) and Appendix A
(`app:ctl`, Definition `def:kripke_semantics`) of Paul Attie and William Cocke,
*Model Repair via Symmetry* (`arXiv:2204.11376`).

## Main definitions

- `Papers.arxiv_2204_11376.CTLFormula`: Propositional branching-time temporal logic (CTL)
  formulae built from `true`, `false`, atomic propositions, Boolean connectives, and the
  temporal modalities `AX`, `EX`, `AR`, `ER`, together with derived modalities `AU`, `EU`,
  `AF`, `EF`, `AG`, `EG`.
- `Papers.arxiv_2204_11376.CTLFormula.IsPropositional` and
  `Papers.arxiv_2204_11376.CTLFormula.maxPropSubformulae`: Propositional CTL formulae and
  the maximal propositional subformulae of a CTL formula.
- `Papers.arxiv_2204_11376.KripkeStructure`: Finite total Kripke structures
  `(S, S₀, T, L, AP)` over an ambient state type `U`, together with a canonical bridge
  `KripkeStructure.toLTS` to `Cslib.LTS U Unit`.
- `Papers.arxiv_2204_11376.KripkeStructure.IsFullpath`,
  `Papers.arxiv_2204_11376.KripkeStructure.IsPath`, and
  `Papers.arxiv_2204_11376.KripkeStructure.Reachable`: Infinite fullpaths (bridged to
  `Cslib.LTS.OmegaExecution`), finite paths, and reachability.
- `Papers.arxiv_2204_11376.KripkeStructure.Satisfies` and
  `Papers.arxiv_2204_11376.KripkeStructure.Models`: CTL satisfaction `M, s ⊨ φ` and
  initial-state validity `M ⊨ φ`.
-/

public section

namespace Papers.arxiv_2204_11376

universe u v

/-! ### CTL Syntax -/

/-- Computation Tree Logic (CTL) formulae over a type `AP` of atomic propositions
(Section 3.1, `sec:ctl`). -/
inductive CTLFormula (AP : Type v) : Type v
  /-- Constant true proposition (`true`). -/
  | tt : CTLFormula AP
  /-- Constant false proposition (`false`). -/
  | ff : CTLFormula AP
  /-- Atomic proposition `p ∈ AP`. -/
  | atom : AP → CTLFormula AP
  /-- Boolean negation (`¬ φ`). -/
  | neg : CTLFormula AP → CTLFormula AP
  /-- Boolean conjunction (`φ ∧ ψ`). -/
  | and : CTLFormula AP → CTLFormula AP → CTLFormula AP
  /-- Boolean disjunction (`φ ∨ ψ`). -/
  | or : CTLFormula AP → CTLFormula AP → CTLFormula AP
  /-- Universal next-state modality (`AX φ`). -/
  | AX : CTLFormula AP → CTLFormula AP
  /-- Existential next-state modality (`EX φ`). -/
  | EX : CTLFormula AP → CTLFormula AP
  /-- Universal release modality (`A[φ R ψ]`). -/
  | AR : CTLFormula AP → CTLFormula AP → CTLFormula AP
  /-- Existential release modality (`E[φ R ψ]`). -/
  | ER : CTLFormula AP → CTLFormula AP → CTLFormula AP
  deriving DecidableEq

namespace CTLFormula

variable {AP : Type v}

/-- Universal until abbreviation `A[φ U ψ] := ¬ E[¬ φ R ¬ ψ]` (Section 3.1). -/
@[expose] def AU (φ ψ : CTLFormula AP) : CTLFormula AP :=
  .neg (.ER (.neg φ) (.neg ψ))

/-- Existential until abbreviation `E[φ U ψ] := ¬ A[¬ φ R ¬ ψ]` (Section 3.1). -/
@[expose] def EU (φ ψ : CTLFormula AP) : CTLFormula AP :=
  .neg (.AR (.neg φ) (.neg ψ))

/-- Universal eventually abbreviation `AF φ := A[true U φ]` (Section 3.1). -/
@[expose] def AF (φ : CTLFormula AP) : CTLFormula AP :=
  AU .tt φ

/-- Existential eventually abbreviation `EF φ := E[true U φ]` (Section 3.1). -/
@[expose] def EF (φ : CTLFormula AP) : CTLFormula AP :=
  EU .tt φ

/-- Universal always abbreviation `AG φ := A[false R φ]` (Section 3.1). -/
@[expose] def AG (φ : CTLFormula AP) : CTLFormula AP :=
  .AR .ff φ

/-- Existential always abbreviation `EG φ := E[false R φ]` (Section 3.1). -/
@[expose] def EG (φ : CTLFormula AP) : CTLFormula AP :=
  .ER .ff φ

/-- A CTL formula is propositional if it contains none of the temporal modalities
`AX`, `EX`, `AR`, `ER` (Section 3.1). -/
def IsPropositional : CTLFormula AP → Prop
  | .tt => True
  | .ff => True
  | .atom _ => True
  | .neg φ => IsPropositional φ
  | .and φ ψ => IsPropositional φ ∧ IsPropositional ψ
  | .or φ ψ => IsPropositional φ ∧ IsPropositional ψ
  | .AX _ => False
  | .EX _ => False
  | .AR _ _ => False
  | .ER _ _ => False

/-- Boolean decision procedure for `IsPropositional`. -/
def isPropositionalBool : CTLFormula AP → Bool
  | .tt => true
  | .ff => true
  | .atom _ => true
  | .neg φ => isPropositionalBool φ
  | .and φ ψ => isPropositionalBool φ && isPropositionalBool ψ
  | .or φ ψ => isPropositionalBool φ && isPropositionalBool ψ
  | .AX _ => false
  | .EX _ => false
  | .AR _ _ => false
  | .ER _ _ => false

theorem isPropositionalBool_eq_true_iff (φ : CTLFormula AP) :
    φ.isPropositionalBool = true ↔ φ.IsPropositional := by
  induction φ with
  | tt | ff | atom _ => simp [isPropositionalBool, IsPropositional]
  | neg φ ih => simpa [isPropositionalBool, IsPropositional] using ih
  | and φ ψ ih₁ ih₂ => simp [isPropositionalBool, IsPropositional, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [isPropositionalBool, IsPropositional, ih₁, ih₂]
  | AX _ | EX _ | AR _ _ | ER _ _ => simp [isPropositionalBool, IsPropositional]

instance instDecidablePredIsPropositional : DecidablePred (@IsPropositional AP) :=
  fun φ ↦ decidable_of_iff (φ.isPropositionalBool = true) (isPropositionalBool_eq_true_iff φ)

@[simp] theorem isPropositional_tt : (CTLFormula.tt : CTLFormula AP).IsPropositional := trivial
@[simp] theorem isPropositional_ff : (CTLFormula.ff : CTLFormula AP).IsPropositional := trivial
@[simp] theorem isPropositional_atom (p : AP) : (CTLFormula.atom p).IsPropositional := trivial
@[simp] theorem isPropositional_neg_iff {φ : CTLFormula AP} :
    (CTLFormula.neg φ).IsPropositional ↔ φ.IsPropositional := Iff.rfl
theorem isPropositional_and_iff {φ ψ : CTLFormula AP} :
    (CTLFormula.and φ ψ).IsPropositional ↔ φ.IsPropositional ∧ ψ.IsPropositional := Iff.rfl
theorem isPropositional_or_iff {φ ψ : CTLFormula AP} :
    (CTLFormula.or φ ψ).IsPropositional ↔ φ.IsPropositional ∧ ψ.IsPropositional := Iff.rfl
@[simp] theorem not_isPropositional_AX (φ : CTLFormula AP) :
    ¬ (CTLFormula.AX φ).IsPropositional := id
@[simp] theorem not_isPropositional_EX (φ : CTLFormula AP) :
    ¬ (CTLFormula.EX φ).IsPropositional := id
@[simp] theorem not_isPropositional_AR (φ ψ : CTLFormula AP) :
    ¬ (CTLFormula.AR φ ψ).IsPropositional := id
@[simp] theorem not_isPropositional_ER (φ ψ : CTLFormula AP) :
    ¬ (CTLFormula.ER φ ψ).IsPropositional := id

/-- The list of maximal propositional subformulae of a CTL formula `φ`.
If `φ` is propositional, its unique maximal propositional subformula is `φ` itself;
otherwise, its maximal propositional subformulae are collected recursively from its
immediate subformulae. -/
def maxPropSubformulae : CTLFormula AP → List (CTLFormula AP)
  | .tt => [.tt]
  | .ff => [.ff]
  | .atom p => [.atom p]
  | .neg φ =>
      if φ.isPropositionalBool then [.neg φ] else maxPropSubformulae φ
  | .and φ ψ =>
      if φ.isPropositionalBool && ψ.isPropositionalBool then
        [.and φ ψ]
      else
        maxPropSubformulae φ ++ maxPropSubformulae ψ
  | .or φ ψ =>
      if φ.isPropositionalBool && ψ.isPropositionalBool then
        [.or φ ψ]
      else
        maxPropSubformulae φ ++ maxPropSubformulae ψ
  | .AX φ => maxPropSubformulae φ
  | .EX φ => maxPropSubformulae φ
  | .AR φ ψ => maxPropSubformulae φ ++ maxPropSubformulae ψ
  | .ER φ ψ => maxPropSubformulae φ ++ maxPropSubformulae ψ

/-- If `φ` is propositional, `φ` is its unique maximal propositional subformula. -/
theorem maxPropSubformulae_of_isPropositional {φ : CTLFormula AP} (h : φ.IsPropositional) :
    φ.maxPropSubformulae = [φ] := by
  cases φ with
  | tt | ff | atom _ => rfl
  | neg φ =>
      have hb : φ.isPropositionalBool = true := (isPropositionalBool_eq_true_iff φ).2 h
      simp [maxPropSubformulae, hb]
  | and φ ψ =>
      have hb₁ : φ.isPropositionalBool = true := (isPropositionalBool_eq_true_iff φ).2 h.1
      have hb₂ : ψ.isPropositionalBool = true := (isPropositionalBool_eq_true_iff ψ).2 h.2
      simp [maxPropSubformulae, hb₁, hb₂]
  | or φ ψ =>
      have hb₁ : φ.isPropositionalBool = true := (isPropositionalBool_eq_true_iff φ).2 h.1
      have hb₂ : ψ.isPropositionalBool = true := (isPropositionalBool_eq_true_iff ψ).2 h.2
      simp [maxPropSubformulae, hb₁, hb₂]
  | AX _ | EX _ | AR _ _ | ER _ _ => exact False.elim h

theorem mem_maxPropSubformulae_self {φ : CTLFormula AP} (h : φ.IsPropositional) :
    φ ∈ φ.maxPropSubformulae := by
  simp [maxPropSubformulae_of_isPropositional h]

/-- Every member of `maxPropSubformulae φ` is propositional. -/
theorem isPropositional_of_mem_maxPropSubformulae {φ P : CTLFormula AP}
    (hP : P ∈ φ.maxPropSubformulae) : P.IsPropositional := by
  induction φ with
  | tt | ff | atom _ =>
      simp only [maxPropSubformulae, List.mem_singleton] at hP
      subst hP
      trivial
  | neg φ ih =>
      simp only [maxPropSubformulae] at hP
      cases hb : φ.isPropositionalBool with
      | true =>
          simp only [hb, ↓reduceIte, List.mem_singleton] at hP
          subst hP
          exact (isPropositionalBool_eq_true_iff φ).1 hb
      | false =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hP
          exact ih hP
  | and φ ψ ih₁ ih₂ =>
      simp only [maxPropSubformulae] at hP
      cases hb : (φ.isPropositionalBool && ψ.isPropositionalBool) with
      | true =>
          simp only [hb, ↓reduceIte, List.mem_singleton] at hP
          subst hP
          simp only [Bool.and_eq_true] at hb
          exact ⟨(isPropositionalBool_eq_true_iff φ).1 hb.1,
            (isPropositionalBool_eq_true_iff ψ).1 hb.2⟩
      | false =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hP
          exact hP.elim ih₁ ih₂
  | or φ ψ ih₁ ih₂ =>
      simp only [maxPropSubformulae] at hP
      cases hb : (φ.isPropositionalBool && ψ.isPropositionalBool) with
      | true =>
          simp only [hb, ↓reduceIte, List.mem_singleton] at hP
          subst hP
          simp only [Bool.and_eq_true] at hb
          exact ⟨(isPropositionalBool_eq_true_iff φ).1 hb.1,
            (isPropositionalBool_eq_true_iff ψ).1 hb.2⟩
      | false =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hP
          exact hP.elim ih₁ ih₂
  | AX _ ih => exact ih hP
  | EX _ ih => exact ih hP
  | AR _ _ ih₁ ih₂ =>
      simp only [maxPropSubformulae, List.mem_append] at hP
      exact hP.elim ih₁ ih₂
  | ER _ _ ih₁ ih₂ =>
      simp only [maxPropSubformulae, List.mem_append] at hP
      exact hP.elim ih₁ ih₂

theorem maxPropSubformulae_neg_of_not_isPropositional {φ : CTLFormula AP}
    (h : ¬ (CTLFormula.neg φ).IsPropositional) :
    (CTLFormula.neg φ).maxPropSubformulae = φ.maxPropSubformulae := by
  have hb : φ.isPropositionalBool = false := by
    cases hφ : φ.isPropositionalBool
    · rfl
    · exact False.elim (h ((isPropositionalBool_eq_true_iff φ).1 hφ))
  simp [maxPropSubformulae, hb]

theorem maxPropSubformulae_and_of_not_isPropositional {φ ψ : CTLFormula AP}
    (h : ¬ (CTLFormula.and φ ψ).IsPropositional) :
    (CTLFormula.and φ ψ).maxPropSubformulae =
      φ.maxPropSubformulae ++ ψ.maxPropSubformulae := by
  have hb : (φ.isPropositionalBool && ψ.isPropositionalBool) = false := by
    cases hφψ : (φ.isPropositionalBool && ψ.isPropositionalBool)
    · rfl
    · simp only [Bool.and_eq_true] at hφψ
      exact False.elim (h ⟨(isPropositionalBool_eq_true_iff φ).1 hφψ.1,
        (isPropositionalBool_eq_true_iff ψ).1 hφψ.2⟩)
  simp [maxPropSubformulae, hb]

theorem maxPropSubformulae_or_of_not_isPropositional {φ ψ : CTLFormula AP}
    (h : ¬ (CTLFormula.or φ ψ).IsPropositional) :
    (CTLFormula.or φ ψ).maxPropSubformulae =
      φ.maxPropSubformulae ++ ψ.maxPropSubformulae := by
  have hb : (φ.isPropositionalBool && ψ.isPropositionalBool) = false := by
    cases hφψ : (φ.isPropositionalBool && ψ.isPropositionalBool)
    · rfl
    · simp only [Bool.and_eq_true] at hφψ
      exact False.elim (h ⟨(isPropositionalBool_eq_true_iff φ).1 hφψ.1,
        (isPropositionalBool_eq_true_iff ψ).1 hφψ.2⟩)
  simp [maxPropSubformulae, hb]

@[simp] theorem maxPropSubformulae_AX (φ : CTLFormula AP) :
    (CTLFormula.AX φ).maxPropSubformulae = φ.maxPropSubformulae := by rfl

@[simp] theorem maxPropSubformulae_EX (φ : CTLFormula AP) :
    (CTLFormula.EX φ).maxPropSubformulae = φ.maxPropSubformulae := by rfl

@[simp] theorem maxPropSubformulae_AR (φ ψ : CTLFormula AP) :
    (CTLFormula.AR φ ψ).maxPropSubformulae =
      φ.maxPropSubformulae ++ ψ.maxPropSubformulae := by rfl

@[simp] theorem maxPropSubformulae_ER (φ ψ : CTLFormula AP) :
    (CTLFormula.ER φ ψ).maxPropSubformulae =
      φ.maxPropSubformulae ++ ψ.maxPropSubformulae := by rfl

theorem maxPropSubformulae_AG (φ : CTLFormula AP) :
    (CTLFormula.AG φ).maxPropSubformulae = [.ff] ++ φ.maxPropSubformulae := by
  rw [AG, maxPropSubformulae_AR, maxPropSubformulae_of_isPropositional isPropositional_ff]

end CTLFormula

/-! ### Kripke Structures -/

/-- A finite total Kripke structure `(S, S₀, T, L, AP)` embedded in an ambient state universe `U`
(Definition `defn:structure`, Section 3.1). Labels vanish outside `states` so that Kripke
structures are extensional in `(states, init, rel, label)`. -/
@[ext]
structure KripkeStructure (U : Type u) (AP : Type v) where
  /-- Set of states `S`. -/
  states : Set U
  /-- Finiteness of `S`. -/
  finite : states.Finite
  /-- Nonemptiness of `S`. -/
  nonempty : states.Nonempty
  /-- Set of initial states `S₀ ⊆ S`. -/
  init : Set U
  /-- Every initial state is a state of the structure. -/
  init_subset : init ⊆ states
  /-- Nonemptiness of `S₀`. -/
  init_nonempty : init.Nonempty
  /-- Transition relation `T ⊆ S × S`. -/
  edges : Set (U × U)
  /-- Every transition starts in `S`. -/
  rel_left : ∀ ⦃s t⦄, (s, t) ∈ edges → s ∈ states
  /-- Every transition ends in `S`. -/
  rel_right : ∀ ⦃s t⦄, (s, t) ∈ edges → t ∈ states
  /-- Labeling function `L : S → 2^{AP}` (canonical empty set outside `S`). -/
  label : U → Set AP
  /-- Canonical convention that `label` is empty outside `states`. -/
  label_outside : ∀ ⦃s⦄, s ∉ states → label s = ∅
  /-- Totality: every state has at least one outgoing transition. -/
  total : ∀ ⦃s⦄, s ∈ states → ∃ t ∈ states, (s, t) ∈ edges

namespace KripkeStructure

variable {U : Type u} {AP : Type v} (M : KripkeStructure U AP)

/-- Binary transition relation predicate `M.rel s t ↔ (s, t) ∈ M.edges`. -/
@[expose] def rel (s t : U) : Prop := (s, t) ∈ M.edges

@[simp] theorem mem_edges_iff (s t : U) : (s, t) ∈ M.edges ↔ M.rel s t := by rfl

theorem edges_eq_iff {M₁ M₂ : KripkeStructure U AP} :
    M₁.edges = M₂.edges ↔ M₁.rel = M₂.rel :=
  ⟨fun h ↦ by funext s t; exact congrArg ((s, t) ∈ ·) h,
   fun h ↦ by ext ⟨s, t⟩; exact iff_of_eq (congrFun (congrFun h s) t)⟩

/-- Canonical `Cslib.LTS` view of a Kripke structure (unlabelled transitions modelled with
label type `Unit`). -/
@[expose] def toLTS : Cslib.LTS U Unit where
  Tr := fun s _ t ↦ M.rel s t

@[simp] theorem toLTS_tr_iff (s t : U) (μ : Unit) : M.toLTS.Tr s μ t ↔ M.rel s t := Iff.rfl

/-- A finite nonempty sequence `π : List U` is a finite path in `M` if every state lies in
`M.states` and every consecutive pair is in `M.rel` (Section 3.1). -/
def IsPath (π : List U) : Prop :=
  π ≠ [] ∧ (∀ s ∈ π, s ∈ M.states) ∧
    ∀ (i : ℕ) (hi : i + 1 < π.length), M.rel (π[i]'(by omega)) (π[i + 1]'hi)

theorem isPath_iff {π : List U} :
    M.IsPath π ↔
      π ≠ [] ∧ (∀ s ∈ π, s ∈ M.states) ∧
        ∀ (i : ℕ) (hi : i + 1 < π.length), M.rel (π[i]'(by omega)) (π[i + 1]'hi) :=
  Iff.rfl

theorem IsPath.ne_nil {M : KripkeStructure U AP} {π : List U} (h : M.IsPath π) : π ≠ [] := h.1

theorem IsPath.mem_states {M : KripkeStructure U AP} {π : List U} (h : M.IsPath π)
    {s : U} (hs : s ∈ π) : s ∈ M.states :=
  h.2.1 s hs

theorem IsPath.step {M : KripkeStructure U AP} {π : List U} (h : M.IsPath π)
    (i : ℕ) (hi : i + 1 < π.length) :
    M.rel (π[i]'(by omega)) (π[i + 1]'hi) :=
  h.2.2 i hi

/-- An infinite sequence `π : ℕ → U` is a fullpath in `M` if `(π i, π (i + 1)) ∈ M.rel`
for every `i : ℕ` (Section 3.1). -/
def IsFullpath (π : ℕ → U) : Prop :=
  ∀ i : ℕ, M.rel (π i) (π (i + 1))

theorem isFullpath_iff {π : ℕ → U} :
    M.IsFullpath π ↔ ∀ i : ℕ, M.rel (π i) (π (i + 1)) :=
  Iff.rfl

theorem IsFullpath.step {M : KripkeStructure U AP} {π : ℕ → U} (hπ : M.IsFullpath π) (i : ℕ) :
    M.rel (π i) (π (i + 1)) :=
  hπ i

theorem IsFullpath.mem_states {M : KripkeStructure U AP} {π : ℕ → U} (hπ : M.IsFullpath π)
    (i : ℕ) : π i ∈ M.states :=
  M.rel_left (hπ i)

/-- Every state of a total Kripke structure is the starting point of some fullpath. -/
theorem exists_fullpath_from {s : U} (hs : s ∈ M.states) :
    ∃ π : ℕ → U, M.IsFullpath π ∧ π 0 = s := by
  classical
  let step : { x : U // x ∈ M.states } → { x : U // x ∈ M.states } :=
    fun x ↦ ⟨(M.total x.2).choose, (M.total x.2).choose_spec.1⟩
  let seq : ℕ → { x : U // x ∈ M.states } := fun n ↦ step^[n] ⟨s, hs⟩
  refine ⟨fun n ↦ (seq n).1, fun i ↦ ?_, rfl⟩
  have hstep : seq (i + 1) = step (seq i) := Function.iterate_succ_apply' step i ⟨s, hs⟩
  dsimp only
  rw [hstep]
  exact (M.total (seq i).2).choose_spec.2

/-- Fullpaths in `M` coincide with `Cslib.LTS.OmegaExecution` on `M.toLTS`. -/
theorem isFullpath_iff_omegaExecution (π : ℕ → U) :
    M.IsFullpath π ↔ M.toLTS.OmegaExecution (Cslib.ωSequence.mk π) (Cslib.ωSequence.const ()) := by
  rfl

/-- State `t` is reachable from `s` in `M` iff `(s, t)` lies in the reflexive-transitive
closure of `M.rel` (Section 3.1). -/
def ReachableFrom (s t : U) : Prop :=
  s ∈ M.states ∧ Relation.ReflTransGen M.rel s t

theorem reachableFrom_iff {s t : U} :
    M.ReachableFrom s t ↔ s ∈ M.states ∧ Relation.ReflTransGen M.rel s t :=
  Iff.rfl

/-- State `t` is reachable in `M` iff it is reachable from some initial state (Section 3.1). -/
def Reachable (t : U) : Prop :=
  ∃ s₀ ∈ M.init, M.ReachableFrom s₀ t

theorem reachable_iff {t : U} :
    M.Reachable t ↔ ∃ s₀ ∈ M.init, M.ReachableFrom s₀ t :=
  Iff.rfl

/-- Every state of `M` is reachable from an initial state (Section 3.1). -/
def AllReachable : Prop :=
  ∀ t ∈ M.states, M.Reachable t

theorem allReachable_iff :
    M.AllReachable ↔ ∀ t ∈ M.states, M.Reachable t :=
  Iff.rfl

theorem ReachableFrom.mem_right {s t : U} (h : M.ReachableFrom s t) : t ∈ M.states := by
  rcases h with ⟨hs, hrt⟩
  induction hrt with
  | refl => exact hs
  | tail _ hstep _ => exact M.rel_right hstep

theorem Reachable.mem_states {t : U} (h : M.Reachable t) : t ∈ M.states := by
  rcases h with ⟨_, _, hrf⟩
  exact hrf.mem_right

/-! ### CTL Semantics (Appendix A, Definition `def:kripke_semantics`) -/

/-- State satisfaction `M, s ⊨ φ` for CTL formulae (Appendix A, Definition `def:kripke_semantics`).
The release operators `AR` and `ER` follow clauses 8–9 verbatim. -/
def Satisfies (M : KripkeStructure U AP) : U → CTLFormula AP → Prop
  | _, .tt => True
  | _, .ff => False
  | s, .atom p => p ∈ M.label s
  | s, .neg φ => ¬ Satisfies M s φ
  | s, .and φ ψ => Satisfies M s φ ∧ Satisfies M s ψ
  | s, .or φ ψ => Satisfies M s φ ∨ Satisfies M s ψ
  | s, .AX φ => ∀ t, M.rel s t → Satisfies M t φ
  | s, .EX φ => ∃ t, M.rel s t ∧ Satisfies M t φ
  | s, .AR φ ψ =>
      ∀ π : ℕ → U, M.IsFullpath π → π 0 = s →
        ∀ k : ℕ, (∀ j < k, ¬ Satisfies M (π j) φ) → Satisfies M (π k) ψ
  | s, .ER φ ψ =>
      ∃ π : ℕ → U, M.IsFullpath π ∧ π 0 = s ∧
        ∀ k : ℕ, (∀ j < k, ¬ Satisfies M (π j) φ) → Satisfies M (π k) ψ

/-- Structure satisfaction `M ⊨ φ`, holding iff `M, s₀ ⊨ φ` for every initial state
`s₀ ∈ M.init` (Section 3.1). -/
def Models (M : KripkeStructure U AP) (φ : CTLFormula AP) : Prop :=
  ∀ s₀ ∈ M.init, M.Satisfies s₀ φ

theorem models_iff (φ : CTLFormula AP) :
    M.Models φ ↔ ∀ s₀ ∈ M.init, M.Satisfies s₀ φ :=
  Iff.rfl

@[simp] theorem satisfies_tt (s : U) : M.Satisfies s .tt := trivial
@[simp] theorem not_satisfies_ff (s : U) : ¬ M.Satisfies s .ff := id
@[simp] theorem satisfies_atom_iff (s : U) (p : AP) :
    M.Satisfies s (.atom p) ↔ p ∈ M.label s := Iff.rfl
@[simp] theorem satisfies_neg_iff (s : U) (φ : CTLFormula AP) :
    M.Satisfies s (.neg φ) ↔ ¬ M.Satisfies s φ := Iff.rfl
theorem satisfies_and_iff (s : U) (φ ψ : CTLFormula AP) :
    M.Satisfies s (.and φ ψ) ↔ M.Satisfies s φ ∧ M.Satisfies s ψ := Iff.rfl
theorem satisfies_or_iff (s : U) (φ ψ : CTLFormula AP) :
    M.Satisfies s (.or φ ψ) ↔ M.Satisfies s φ ∨ M.Satisfies s ψ := Iff.rfl
theorem satisfies_AX_iff (s : U) (φ : CTLFormula AP) :
    M.Satisfies s (.AX φ) ↔ ∀ t, M.rel s t → M.Satisfies t φ := Iff.rfl
theorem satisfies_EX_iff (s : U) (φ : CTLFormula AP) :
    M.Satisfies s (.EX φ) ↔ ∃ t, M.rel s t ∧ M.Satisfies t φ := Iff.rfl
theorem satisfies_AR_iff (s : U) (φ ψ : CTLFormula AP) :
    M.Satisfies s (.AR φ ψ) ↔
      ∀ π : ℕ → U, M.IsFullpath π → π 0 = s →
        ∀ k : ℕ, (∀ j < k, ¬ M.Satisfies (π j) φ) → M.Satisfies (π k) ψ := Iff.rfl
theorem satisfies_ER_iff (s : U) (φ ψ : CTLFormula AP) :
    M.Satisfies s (.ER φ ψ) ↔
      ∃ π : ℕ → U, M.IsFullpath π ∧ π 0 = s ∧
        ∀ k : ℕ, (∀ j < k, ¬ M.Satisfies (π j) φ) → M.Satisfies (π k) ψ := Iff.rfl

/-- Semantic characterization of `AG φ := A[false R φ]`. -/
theorem satisfies_AG_iff (s : U) (φ : CTLFormula AP) :
    M.Satisfies s (.AG φ) ↔
      ∀ π : ℕ → U, M.IsFullpath π → π 0 = s → ∀ k : ℕ, M.Satisfies (π k) φ := by
  simp [CTLFormula.AG, Satisfies]

/-- Semantic characterization of `EG φ := E[false R φ]`. -/
theorem satisfies_EG_iff (s : U) (φ : CTLFormula AP) :
    M.Satisfies s (.EG φ) ↔
      ∃ π : ℕ → U, M.IsFullpath π ∧ π 0 = s ∧ ∀ k : ℕ, M.Satisfies (π k) φ := by
  simp [CTLFormula.EG, Satisfies]

/-- Semantic characterization of `AU φ ψ := ¬ E[¬ φ R ¬ ψ]`. -/
theorem satisfies_AU_iff (s : U) (φ ψ : CTLFormula AP) :
    M.Satisfies s (.AU φ ψ) ↔
      ∀ π : ℕ → U, M.IsFullpath π → π 0 = s →
        ∃ k : ℕ, (∀ j < k, M.Satisfies (π j) φ) ∧ M.Satisfies (π k) ψ := by
  simp only [CTLFormula.AU, Satisfies]
  push Not
  rfl

/-- Semantic characterization of `EU φ ψ := ¬ A[¬ φ R ¬ ψ]`. -/
theorem satisfies_EU_iff (s : U) (φ ψ : CTLFormula AP) :
    M.Satisfies s (.EU φ ψ) ↔
      ∃ π : ℕ → U, M.IsFullpath π ∧ π 0 = s ∧
        ∃ k : ℕ, (∀ j < k, M.Satisfies (π j) φ) ∧ M.Satisfies (π k) ψ := by
  simp only [CTLFormula.EU, Satisfies]
  push Not
  rfl

/-- Semantic characterization of `AF φ := A[true U φ]`. -/
theorem satisfies_AF_iff (s : U) (φ : CTLFormula AP) :
    M.Satisfies s (.AF φ) ↔
      ∀ π : ℕ → U, M.IsFullpath π → π 0 = s → ∃ k : ℕ, M.Satisfies (π k) φ := by
  simp [CTLFormula.AF, satisfies_AU_iff]

/-- Semantic characterization of `EF φ := E[true U φ]`. -/
theorem satisfies_EF_iff (s : U) (φ : CTLFormula AP) :
    M.Satisfies s (.EF φ) ↔
      ∃ π : ℕ → U, M.IsFullpath π ∧ π 0 = s ∧ ∃ k : ℕ, M.Satisfies (π k) φ := by
  simp [CTLFormula.EF, satisfies_EU_iff]

/-- Satisfaction of a propositional CTL formula depends only on the atomic proposition labels
at the evaluated state. -/
theorem satisfies_propositional_of_label_eq {M₁ M₂ : KripkeStructure U AP} {s₁ s₂ : U}
    (hL : M₁.label s₁ = M₂.label s₂) {P : CTLFormula AP} (hP : P.IsPropositional) :
    M₁.Satisfies s₁ P ↔ M₂.Satisfies s₂ P := by
  induction P with
  | tt => simp [Satisfies]
  | ff => simp [Satisfies]
  | atom p => simp [Satisfies, hL]
  | neg φ ih => exact not_congr (ih hP)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ hP.1) (ih₂ hP.2)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ hP.1) (ih₂ hP.2)
  | AX _ | EX _ | AR _ _ | ER _ _ => exact False.elim hP

/-- On a state in `M.states`, `AG φ` holds iff `φ` holds at every state reachable from `s`. -/
theorem satisfies_AG_iff_reachableFrom {s : U} (hs : s ∈ M.states) (φ : CTLFormula AP) :
    M.Satisfies s (.AG φ) ↔ ∀ t, M.ReachableFrom s t → M.Satisfies t φ := by
  rw [satisfies_AG_iff]
  constructor
  · intro h t ⟨hs', hrt⟩
    clear hs
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl =>
        obtain ⟨π, hπ, hπ0⟩ := M.exists_fullpath_from hs'
        simpa [hπ0] using h π hπ hπ0 0
    | @head a b hab _ ih =>
        refine ih (fun π hπ hπ0 k ↦ ?_) (M.rel_right hab)
        let π' : ℕ → U := fun n ↦ match n with | 0 => a | n + 1 => π n
        have hπ' : M.IsFullpath π' := by
          intro i
          cases i with
          | zero => simpa [π', hπ0] using hab
          | succ n => exact hπ n
        exact h π' hπ' rfl (k + 1)
  · intro h π hπ hπ0 k
    refine h (π k) ⟨hs, ?_⟩
    clear h
    induction k with
    | zero => rw [hπ0]
    | succ k ih => exact ih.tail (hπ k)

end KripkeStructure

end Papers.arxiv_2204_11376
