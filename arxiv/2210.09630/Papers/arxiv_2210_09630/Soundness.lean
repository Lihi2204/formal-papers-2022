module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Completeness of Tableau
   Calculi for Two-Dimensional Hybrid Logics", arXiv:2210.09630,
   https://arxiv.org/abs/2210.09630, DOI: https://doi.org/10.1093/logcom/exae018. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09630.FrameConditions
public import Papers.arxiv_2210_09630.Tableau

/-!
# Two-Dimensional Hybrid Product Logic: Soundness of Tableau Calculi

This module formalizes soundness for all four internalized tableau calculi in
`Papers/arxiv-2210.09630/Tableau.lean`: HPL (`.hpl`), HdPL (`.hdpl`), decreasing-frame HdPL
(`.tabDec`), and the repaired decreasing-frame calculus (`.tabDecBridge`):
- Faithful dependent and independent product models on entry lists and branches
  (`Papers.«arxiv-2210.09630».HplFormula.IsDFaithfulEntries`,
  `Papers.«arxiv-2210.09630».HplFormula.IsFaithfulEntries`,
  `Papers.«arxiv-2210.09630».HplFormula.IsDFaithfulBranch`,
  `Papers.«arxiv-2210.09630».HplFormula.IsFaithfulBranch`) with monotonicity and root
  characterization.
- Invariance of entry shapes (`Papers.«arxiv-2210.09630».HplFormula.IsEntryShape`) across all 23
  single-step rules and along rooted derivation tableaux, guaranteeing that faithful open nodes
  cannot be closed
  (`Papers.«arxiv-2210.09630».HplFormula.not_isClosedEntries_of_isDFaithfulEntries`).
- The repaired single-step faithfulness lemma
  (`Papers.«arxiv-2210.09630».HplFormula.exists_dFaithful_step`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_faithful_step`) and finite-branch faithfulness lemma
  (`Papers.«arxiv-2210.09630».HplFormula.exists_maxBranch_dFaithful`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_maxBranch_faithful`).
- Soundness of formula and sequent provability for HPL, HdPL, $\mathbf{TAB}+Dec$, and
  $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$.

## Main declarations

- `Papers.«arxiv-2210.09630».HplFormula.IsDFaithfulEntries`,
  `Papers.«arxiv-2210.09630».HplFormula.IsFaithfulEntries`,
  `Papers.«arxiv-2210.09630».HplFormula.IsDFaithfulBranch`,
  `Papers.«arxiv-2210.09630».HplFormula.IsFaithfulBranch`: faithful model predicates.
- `Papers.«arxiv-2210.09630».HplFormula.IsEntryShape`,
  `Papers.«arxiv-2210.09630».HplFormula.Step.isEntryShape`,
  `Papers.«arxiv-2210.09630».HplFormula.isDerivationTableau_isEntryShape`,
  `Papers.«arxiv-2210.09630».HplFormula.not_isClosedEntries_of_isDFaithfulEntries`: entry-shape
  invariant and openness.
- `Papers.«arxiv-2210.09630».HplFormula.exists_dFaithful_step`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_faithful_step`: step faithfulness.
- `Papers.«arxiv-2210.09630».HplFormula.exists_maxBranch_dFaithful`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_maxBranch_faithful`: maximal finite branch
  faithfulness.
- `Papers.«arxiv-2210.09630».HplFormula.provable_hpl_sound`,
  `Papers.«arxiv-2210.09630».HplFormula.sequentProvable_hpl_sound`: HPL soundness.
- `Papers.«arxiv-2210.09630».HplFormula.provable_hdpl_sound`,
  `Papers.«arxiv-2210.09630».HplFormula.sequentProvable_hdpl_sound`: HdPL soundness.
- `Papers.«arxiv-2210.09630».HplFormula.provable_tabDec_sound`,
  `Papers.«arxiv-2210.09630».HplFormula.sequentProvable_tabDec_sound`: $\mathbf{TAB}+Dec$ soundness
  on decreasing d-product frames.
- `Papers.«arxiv-2210.09630».HplFormula.provable_tabDecBridge_sound`,
  `Papers.«arxiv-2210.09630».HplFormula.sequentProvable_tabDecBridge_sound`:
  $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$ soundness on decreasing d-product frames.

## Source correspondence

- `main.tex` (Section 4 `\label{secsound}`, `\label{deffaithful}`):
  `Papers.«arxiv-2210.09630».HplFormula.IsDFaithfulEntries`,
  `Papers.«arxiv-2210.09630».HplFormula.IsFaithfulEntries`,
  `Papers.«arxiv-2210.09630».HplFormula.IsDFaithfulBranch`,
  `Papers.«arxiv-2210.09630».HplFormula.IsFaithfulBranch`.
- `main.tex` (Section 4, `\label{lemsound}`):
  `Papers.«arxiv-2210.09630».HplFormula.exists_dFaithful_step`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_faithful_step`.
- `main.tex` (Section 4, `\label{lemsound2}`):
  `Papers.«arxiv-2210.09630».HplFormula.exists_maxBranch_dFaithful`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_maxBranch_faithful`.
- `main.tex` (Section 4, `\label{thmsound}` and Corollary 4.6):
  `Papers.«arxiv-2210.09630».HplFormula.provable_hpl_sound`,
  `Papers.«arxiv-2210.09630».HplFormula.sequentProvable_hpl_sound`.
- `main.tex` (Subsection 6.3, `\label{thmsoundd}`):
  `Papers.«arxiv-2210.09630».HplFormula.provable_hdpl_sound`,
  `Papers.«arxiv-2210.09630».HplFormula.sequentProvable_hdpl_sound`.
- `main.tex` (Subsection 6.4, Theorem 6.16, lines 1040--1048):
  `Papers.«arxiv-2210.09630».HplFormula.provable_tabDec_sound`,
  `Papers.«arxiv-2210.09630».HplFormula.sequentProvable_tabDec_sound`,
  `Papers.«arxiv-2210.09630».HplFormula.provable_tabDecBridge_sound`,
  `Papers.«arxiv-2210.09630».HplFormula.sequentProvable_tabDecBridge_sound`.

## Formalization notes

- In `main.tex` (Section 4, `\label{lemsound}`, lines 429--432),
  Lemma 4.2 states that if $\mathfrak{M}$ is faithful to $\Theta^m$ and $\Theta^{m+1}$ is any
  new branch resulting from a single rule application, then there exists a model $\mathfrak{M}'$
  faithful to $\Theta^{m+1}$. This universal claim over all child branches fails on the false
  branch of the branching rule $[\neg\land]$ (`Step.negAnd`), e.g. when `@_i @_a ¬(φ ∧ ψ)` holds
  because `φ` is false and `ψ` is true. The repaired lemma
  (`Papers.«arxiv-2210.09630».HplFormula.exists_dFaithful_step` and
  `Papers.«arxiv-2210.09630».HplFormula.exists_faithful_step`) asserts existentially that some
  child node `nd' ∈ children` has a faithful pair of nominal valuations.
- In `main.tex` (Subsection 6.3, `\label{thmsoundd}`, line 859),
  the soundness theorem for HdPL misprints "tableau calculus for HPL" and "class of product
  frames" instead of HdPL and dependent product frames
  (`Papers.«arxiv-2210.09630».HplFormula.provable_hdpl_sound`).
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section FaithfulModels

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Faithfulness predicate for a dependent product model `(R₁, R₂, valP, valN₁, valN₂)` with
respect to an entry list `l`. -/
def IsDFaithfulEntries {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)
    (l : List (TabEntry P N₁ N₂)) : Prop :=
  (∀ j b ψ, TabEntry.hasFormula l (.at1 j (.at2 b ψ)) →
    dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, valN₂ b) ψ) ∧
  (∀ j s, (IsNom1Lit s ∨ ∃ k, s = .dia1 (.nom1 k)) →
    TabEntry.hasFormula l (.at1 j s) →
    ∀ y : W₂, dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, y) s) ∧
  (∀ b t, (IsNom2Lit t ∨ ∃ c, t = .dia2 (.nom2 c)) →
    TabEntry.hasFormula l (.at2 b t) →
    ∀ x : W₁, dSatisfies R₁ R₂ valP valN₁ valN₂ (x, valN₂ b) t)

/-- Definitional expansion of `HplFormula.IsDFaithfulEntries`. -/
lemma isDFaithfulEntries_def {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)
    (l : List (TabEntry P N₁ N₂)) :
    IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ l =
      ((∀ j b ψ, TabEntry.hasFormula l (.at1 j (.at2 b ψ)) →
        dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, valN₂ b) ψ) ∧
      (∀ j s, (IsNom1Lit s ∨ ∃ k, s = .dia1 (.nom1 k)) →
        TabEntry.hasFormula l (.at1 j s) →
        ∀ y : W₂, dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, y) s) ∧
      (∀ b t, (IsNom2Lit t ∨ ∃ c, t = .dia2 (.nom2 c)) →
        TabEntry.hasFormula l (.at2 b t) →
        ∀ x : W₁, dSatisfies R₁ R₂ valP valN₁ valN₂ (x, valN₂ b) t)) := rfl

/-- Equivalence characterization of `HplFormula.IsDFaithfulEntries`. -/
lemma isDFaithfulEntries_iff {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {l : List (TabEntry P N₁ N₂)} :
    IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ l ↔
      (∀ j b ψ, TabEntry.hasFormula l (.at1 j (.at2 b ψ)) →
        dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, valN₂ b) ψ) ∧
      (∀ j s, (IsNom1Lit s ∨ ∃ k, s = .dia1 (.nom1 k)) →
        TabEntry.hasFormula l (.at1 j s) →
        ∀ y : W₂, dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, y) s) ∧
      (∀ b t, (IsNom2Lit t ∨ ∃ c, t = .dia2 (.nom2 c)) →
        TabEntry.hasFormula l (.at2 b t) →
        ∀ x : W₁, dSatisfies R₁ R₂ valP valN₁ valN₂ (x, valN₂ b) t) := Iff.rfl

/-- Faithfulness predicate for an independent product model (HPL) on an entry list `l`. -/
def IsFaithfulEntries {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)
    (l : List (TabEntry P N₁ N₂)) : Prop :=
  IsDFaithfulEntries R₁ (fun _ ↦ R₂) valP valN₁ valN₂ l

/-- Definitional expansion of `HplFormula.IsFaithfulEntries`. -/
lemma isFaithfulEntries_def {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)
    (l : List (TabEntry P N₁ N₂)) :
    IsFaithfulEntries R₁ R₂ valP valN₁ valN₂ l =
      IsDFaithfulEntries R₁ (fun _ ↦ R₂) valP valN₁ valN₂ l := rfl

/-- Equivalence characterization of `HplFormula.IsFaithfulEntries` via HPL `Satisfies`. -/
lemma isFaithfulEntries_iff {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {l : List (TabEntry P N₁ N₂)} :
    IsFaithfulEntries R₁ R₂ valP valN₁ valN₂ l ↔
      (∀ j b ψ, TabEntry.hasFormula l (.at1 j (.at2 b ψ)) →
        Satisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, valN₂ b) ψ) ∧
      (∀ j s, (IsNom1Lit s ∨ ∃ k, s = .dia1 (.nom1 k)) →
        TabEntry.hasFormula l (.at1 j s) →
        ∀ y : W₂, Satisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, y) s) ∧
      (∀ b t, (IsNom2Lit t ∨ ∃ c, t = .dia2 (.nom2 c)) →
        TabEntry.hasFormula l (.at2 b t) →
        ∀ x : W₁, Satisfies R₁ R₂ valP valN₁ valN₂ (x, valN₂ b) t) := Iff.rfl

/-- Faithfulness on entry lists is downward monotone under entry-list inclusion. -/
theorem IsDFaithfulEntries.mono {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {l₁ l₂ : List (TabEntry P N₁ N₂)} (hsub : ∀ e ∈ l₁, e ∈ l₂)
    (h : IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ l₂) :
    IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ l₁ :=
  ⟨fun j b ψ hm ↦ h.1 j b ψ (hm.mono hsub),
   fun j s hs hm y ↦ h.2.1 j s hs (hm.mono hsub) y,
   fun b t ht hm x ↦ h.2.2 b t ht (hm.mono hsub) x⟩

/-- HPL faithfulness on entry lists is downward monotone under entry-list inclusion. -/
theorem IsFaithfulEntries.mono {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {l₁ l₂ : List (TabEntry P N₁ N₂)} (hsub : ∀ e ∈ l₁, e ∈ l₂)
    (h : IsFaithfulEntries R₁ R₂ valP valN₁ valN₂ l₂) :
    IsFaithfulEntries R₁ R₂ valP valN₁ valN₂ l₁ :=
  IsDFaithfulEntries.mono hsub h

/-- Every model is faithful to the empty entry list. -/
@[simp, grind =]
theorem isDFaithfulEntries_nil {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂} :
    IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ ([] : List (TabEntry P N₁ N₂)) ↔ True := by
  refine iff_true_intro ⟨?_, ?_, ?_⟩
  · intro _ _ _ h; exact False.elim (TabEntry.hasFormula_nil h)
  · intro _ _ _ h; exact False.elim (TabEntry.hasFormula_nil h)
  · intro _ _ _ h; exact False.elim (TabEntry.hasFormula_nil h)

/-- Every HPL model is faithful to the empty entry list. -/
@[simp, grind =]
theorem isFaithfulEntries_nil {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂} :
    IsFaithfulEntries R₁ R₂ valP valN₁ valN₂ ([] : List (TabEntry P N₁ N₂)) ↔ True :=
  isDFaithfulEntries_nil

/-- Faithfulness on an appended entry list splits into faithfulness on both parts. -/
@[simp, grind =]
theorem isDFaithfulEntries_append {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {l₁ l₂ : List (TabEntry P N₁ N₂)} :
    IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ (l₁ ++ l₂) ↔
      IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ l₁ ∧
        IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ l₂ := by
  constructor
  · intro h
    exact ⟨h.mono fun _ he ↦ List.mem_append_left _ he,
      h.mono fun _ he ↦ List.mem_append_right _ he⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun j b ψ hm ↦ ?_, fun j s hs hm y ↦ ?_, fun b t ht hm x ↦ ?_⟩
    · rcases TabEntry.hasFormula_append.mp hm with hm₁ | hm₂
      · exact h₁.1 j b ψ hm₁
      · exact h₂.1 j b ψ hm₂
    · rcases TabEntry.hasFormula_append.mp hm with hm₁ | hm₂
      · exact h₁.2.1 j s hs hm₁ y
      · exact h₂.2.1 j s hs hm₂ y
    · rcases TabEntry.hasFormula_append.mp hm with hm₁ | hm₂
      · exact h₁.2.2 b t ht hm₁ x
      · exact h₂.2.2 b t ht hm₂ x

/-- HPL faithfulness on an appended entry list splits into faithfulness on both parts. -/
@[simp, grind =]
theorem isFaithfulEntries_append {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {l₁ l₂ : List (TabEntry P N₁ N₂)} :
    IsFaithfulEntries R₁ R₂ valP valN₁ valN₂ (l₁ ++ l₂) ↔
      IsFaithfulEntries R₁ R₂ valP valN₁ valN₂ l₁ ∧
        IsFaithfulEntries R₁ R₂ valP valN₁ valN₂ l₂ :=
  isDFaithfulEntries_append

/-- Root equivalence for `IsDFaithfulEntries`: a model is faithful to a singleton doubly
prefixed entry `[⟨@_i @_a φ, acc⟩]` iff it satisfies `φ` at `(valN₁ i, valN₂ a)`. -/
@[simp, grind =]
theorem isDFaithfulEntries_singleton_iff {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁}
    {R₂ : W₁ → SetRel W₂ W₂} {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂} {acc : Bool} :
    IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ [⟨.at1 i (.at2 a φ), acc⟩] ↔
      dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ i, valN₂ a) φ := by
  constructor
  · intro h
    exact h.1 i a φ (TabEntry.hasFormula.of_mem List.mem_cons_self)
  · intro hsat
    refine ⟨fun j b ψ hm ↦ ?_, fun j s hs hm _ ↦ ?_, fun b t _ hm _ ↦ ?_⟩
    · rcases TabEntry.hasFormula_cons.mp hm with hEq | hnil
      · cases hEq; exact hsat
      · exact False.elim (TabEntry.hasFormula_nil hnil)
    · rcases TabEntry.hasFormula_cons.mp hm with hEq | hnil
      · rcases hs with hlit | ⟨k, hk⟩
        · rcases isNom1Lit_iff.mp hlit with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk] at hEq <;> cases hEq
        · rw [hk] at hEq; cases hEq
      · exact False.elim (TabEntry.hasFormula_nil hnil)
    · rcases TabEntry.hasFormula_cons.mp hm with hEq | hnil
      · cases hEq
      · exact False.elim (TabEntry.hasFormula_nil hnil)

/-- Root equivalence for HPL `IsFaithfulEntries`: a model is faithful to `[⟨@_i @_a φ, acc⟩]`
iff it satisfies `φ` at `(valN₁ i, valN₂ a)`. -/
@[simp, grind =]
theorem isFaithfulEntries_singleton_iff {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁}
    {R₂ : SetRel W₂ W₂} {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂} {acc : Bool} :
    IsFaithfulEntries R₁ R₂ valP valN₁ valN₂ [⟨.at1 i (.at2 a φ), acc⟩] ↔
      Satisfies R₁ R₂ valP valN₁ valN₂ (valN₁ i, valN₂ a) φ :=
  isDFaithfulEntries_singleton_iff

/-- Faithfulness predicate for a dependent product model with respect to a branch `b` of `T`. -/
def IsDFaithfulBranch {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)
    (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath) : Prop :=
  (∀ j b' ψ, .at1 j (.at2 b' ψ) ∈ BranchFormulas T b →
    dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, valN₂ b') ψ) ∧
  (∀ j s, (IsNom1Lit s ∨ ∃ k, s = .dia1 (.nom1 k)) →
    .at1 j s ∈ BranchFormulas T b →
    ∀ y : W₂, dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, y) s) ∧
  (∀ b' t, (IsNom2Lit t ∨ ∃ c, t = .dia2 (.nom2 c)) →
    .at2 b' t ∈ BranchFormulas T b →
    ∀ x : W₁, dSatisfies R₁ R₂ valP valN₁ valN₂ (x, valN₂ b') t)

/-- Definitional expansion of `HplFormula.IsDFaithfulBranch`. -/
lemma isDFaithfulBranch_def {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)
    (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath) :
    IsDFaithfulBranch R₁ R₂ valP valN₁ valN₂ T b =
      ((∀ j b' ψ, .at1 j (.at2 b' ψ) ∈ BranchFormulas T b →
        dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, valN₂ b') ψ) ∧
      (∀ j s, (IsNom1Lit s ∨ ∃ k, s = .dia1 (.nom1 k)) →
        .at1 j s ∈ BranchFormulas T b →
        ∀ y : W₂, dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, y) s) ∧
      (∀ b' t, (IsNom2Lit t ∨ ∃ c, t = .dia2 (.nom2 c)) →
        .at2 b' t ∈ BranchFormulas T b →
        ∀ x : W₁, dSatisfies R₁ R₂ valP valN₁ valN₂ (x, valN₂ b') t)) := rfl

/-- Equivalence characterization of `HplFormula.IsDFaithfulBranch`. -/
lemma isDFaithfulBranch_iff {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} {b : BranchPath} :
    IsDFaithfulBranch R₁ R₂ valP valN₁ valN₂ T b ↔
      (∀ j b' ψ, .at1 j (.at2 b' ψ) ∈ BranchFormulas T b →
        dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, valN₂ b') ψ) ∧
      (∀ j s, (IsNom1Lit s ∨ ∃ k, s = .dia1 (.nom1 k)) →
        .at1 j s ∈ BranchFormulas T b →
        ∀ y : W₂, dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, y) s) ∧
      (∀ b' t, (IsNom2Lit t ∨ ∃ c, t = .dia2 (.nom2 c)) →
        .at2 b' t ∈ BranchFormulas T b →
        ∀ x : W₁, dSatisfies R₁ R₂ valP valN₁ valN₂ (x, valN₂ b') t) := Iff.rfl

/-- Faithfulness predicate for an independent product model (HPL) on a branch `b` of `T`. -/
def IsFaithfulBranch {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)
    (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath) : Prop :=
  IsDFaithfulBranch R₁ (fun _ ↦ R₂) valP valN₁ valN₂ T b

/-- Definitional expansion of `HplFormula.IsFaithfulBranch`. -/
lemma isFaithfulBranch_def {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)
    (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath) :
    IsFaithfulBranch R₁ R₂ valP valN₁ valN₂ T b =
      IsDFaithfulBranch R₁ (fun _ ↦ R₂) valP valN₁ valN₂ T b := rfl

/-- Equivalence characterization of `HplFormula.IsFaithfulBranch` via HPL `Satisfies`. -/
lemma isFaithfulBranch_iff {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} {b : BranchPath} :
    IsFaithfulBranch R₁ R₂ valP valN₁ valN₂ T b ↔
      (∀ j b' ψ, .at1 j (.at2 b' ψ) ∈ BranchFormulas T b →
        Satisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, valN₂ b') ψ) ∧
      (∀ j s, (IsNom1Lit s ∨ ∃ k, s = .dia1 (.nom1 k)) →
        .at1 j s ∈ BranchFormulas T b →
        ∀ y : W₂, Satisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, y) s) ∧
      (∀ b' t, (IsNom2Lit t ∨ ∃ c, t = .dia2 (.nom2 c)) →
        .at2 b' t ∈ BranchFormulas T b →
        ∀ x : W₁, Satisfies R₁ R₂ valP valN₁ valN₂ (x, valN₂ b') t) := Iff.rfl

/-- Along a finite branch ending at `T p = some nd` in a derivation tableau, branch faithfulness
is equivalent to entry-list faithfulness at `nd.entries`. -/
theorem isDFaithfulBranch_finite_iff {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁}
    {R₂ : W₁ → SetRel W₂ W₂} {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {p : List Bool} {nd : TableauNode P N₁ N₂} (hp : T p = some nd) :
    IsDFaithfulBranch R₁ R₂ valP valN₁ valN₂ T (.finite p) ↔
      IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ nd.entries := by
  simp only [isDFaithfulBranch_def, isDFaithfulEntries_def, branchFormulas_finite_iff hT hp]

/-- Along a finite branch ending at `T p = some nd` in a derivation tableau, HPL branch
faithfulness is equivalent to HPL entry-list faithfulness at `nd.entries`. -/
theorem isFaithfulBranch_finite_iff {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {p : List Bool} {nd : TableauNode P N₁ N₂} (hp : T p = some nd) :
    IsFaithfulBranch R₁ R₂ valP valN₁ valN₂ T (.finite p) ↔
      IsFaithfulEntries R₁ R₂ valP valN₁ valN₂ nd.entries :=
  isDFaithfulBranch_finite_iff hT hp

end FaithfulModels

section EntryShape

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Syntactic shape invariant for tableau entries: every entry carries either a doubly prefixed
formula `@_j @_b ψ`, a singly first-dimension prefixed nominal literal or accessibility diamond
`@_j s`, or a singly second-dimension prefixed nominal literal or accessibility diamond
`@_b t`. -/
def IsEntryShape (l : List (TabEntry P N₁ N₂)) : Prop :=
  ∀ e ∈ l,
    (∃ j b ψ, e.formula = .at1 j (.at2 b ψ)) ∨
    (∃ j s, (IsNom1Lit s ∨ ∃ k, s = .dia1 (.nom1 k)) ∧ e.formula = .at1 j s) ∨
    (∃ b t, (IsNom2Lit t ∨ ∃ c, t = .dia2 (.nom2 c)) ∧ e.formula = .at2 b t)

/-- Definitional expansion of `HplFormula.IsEntryShape`. -/
lemma isEntryShape_def (l : List (TabEntry P N₁ N₂)) :
    IsEntryShape l =
      (∀ e ∈ l,
        (∃ j b ψ, e.formula = .at1 j (.at2 b ψ)) ∨
        (∃ j s, (IsNom1Lit s ∨ ∃ k, s = .dia1 (.nom1 k)) ∧ e.formula = .at1 j s) ∨
        (∃ b t, (IsNom2Lit t ∨ ∃ c, t = .dia2 (.nom2 c)) ∧ e.formula = .at2 b t)) := rfl

/-- Equivalence characterization of `HplFormula.IsEntryShape`. -/
lemma isEntryShape_iff {l : List (TabEntry P N₁ N₂)} :
    IsEntryShape l ↔
      ∀ e ∈ l,
        (∃ j b ψ, e.formula = .at1 j (.at2 b ψ)) ∨
        (∃ j s, (IsNom1Lit s ∨ ∃ k, s = .dia1 (.nom1 k)) ∧ e.formula = .at1 j s) ∨
        (∃ b t, (IsNom2Lit t ∨ ∃ c, t = .dia2 (.nom2 c)) ∧ e.formula = .at2 b t) := Iff.rfl

/-- The empty entry list satisfies `HplFormula.IsEntryShape`. -/
@[simp, grind =]
theorem isEntryShape_nil : IsEntryShape ([] : List (TabEntry P N₁ N₂)) ↔ True :=
  iff_true_intro (isEntryShape_iff.mpr fun _ he ↦ by cases he)

/-- Cons characterization of `HplFormula.IsEntryShape`. -/
@[simp, grind =]
theorem isEntryShape_cons {e : TabEntry P N₁ N₂} {l : List (TabEntry P N₁ N₂)} :
    IsEntryShape (e :: l) ↔
      ((∃ j b ψ, e.formula = .at1 j (.at2 b ψ)) ∨
       (∃ j s, (IsNom1Lit s ∨ ∃ k, s = .dia1 (.nom1 k)) ∧ e.formula = .at1 j s) ∨
       (∃ b t, (IsNom2Lit t ∨ ∃ c, t = .dia2 (.nom2 c)) ∧ e.formula = .at2 b t)) ∧
      IsEntryShape l := by
  simp only [isEntryShape_def, List.mem_cons, forall_eq_or_imp]

/-- Append characterization of `HplFormula.IsEntryShape`. -/
@[simp, grind =]
theorem isEntryShape_append {l₁ l₂ : List (TabEntry P N₁ N₂)} :
    IsEntryShape (l₁ ++ l₂) ↔ IsEntryShape l₁ ∧ IsEntryShape l₂ := by
  simp only [isEntryShape_def, List.mem_append]
  exact ⟨fun h ↦ ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩,
    fun ⟨h₁, h₂⟩ e he ↦ he.elim (h₁ e) (h₂ e)⟩

/-- Any singleton entry with a doubly prefixed formula `@_i @_a φ` satisfies `IsEntryShape`. -/
theorem isEntryShape_singleton_at1_at2 (i : N₁) (a : N₂) (φ : HplFormula P N₁ N₂) (acc : Bool) :
    IsEntryShape [⟨.at1 i (.at2 a φ), acc⟩] :=
  isEntryShape_iff.mpr fun _ he ↦ by
    rcases List.mem_singleton.mp he with rfl
    exact Or.inl ⟨i, a, φ, rfl⟩

private lemma isEntryShape_append_at1_at2 {l : List (TabEntry P N₁ N₂)} (hl : IsEntryShape l)
    (j : N₁) (b : N₂) (ψ : HplFormula P N₁ N₂) (acc : Bool) :
    IsEntryShape (l ++ [⟨.at1 j (.at2 b ψ), acc⟩]) :=
  isEntryShape_append.mpr ⟨hl, isEntryShape_singleton_at1_at2 j b ψ acc⟩

private lemma isEntryShape_append_at1_s {l : List (TabEntry P N₁ N₂)} (hl : IsEntryShape l)
    (j : N₁) {s : HplFormula P N₁ N₂} (hs : IsNom1Lit s ∨ ∃ k, s = .dia1 (.nom1 k))
    (acc : Bool) :
    IsEntryShape (l ++ [⟨.at1 j s, acc⟩]) :=
  isEntryShape_append.mpr ⟨hl, isEntryShape_iff.mpr fun _ he ↦ by
    rcases List.mem_singleton.mp he with rfl
    exact Or.inr (Or.inl ⟨j, s, hs, rfl⟩)⟩

private lemma isEntryShape_append_at2_t {l : List (TabEntry P N₁ N₂)} (hl : IsEntryShape l)
    (b : N₂) {t : HplFormula P N₁ N₂} (ht : IsNom2Lit t ∨ ∃ c, t = .dia2 (.nom2 c))
    (acc : Bool) :
    IsEntryShape (l ++ [⟨.at2 b t, acc⟩]) :=
  isEntryShape_append.mpr ⟨hl, isEntryShape_iff.mpr fun _ he ↦ by
    rcases List.mem_singleton.mp he with rfl
    exact Or.inr (Or.inr ⟨b, t, ht, rfl⟩)⟩

/-- Every single-step tableau rule preserves `HplFormula.IsEntryShape`. -/
theorem Step.isEntryShape {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    {children : List (TableauNode P N₁ N₂)} (hstep : Step c nd children)
    (hshape : IsEntryShape nd.entries) :
    ∀ nd' ∈ children, IsEntryShape nd'.entries := by
  intro nd' hmem
  cases hstep with
  | negNeg i a φ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using isEntryShape_append_at1_at2 hshape i a φ false
  | and i a φ ψ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    rw [appendNew_entries, isEntryShape_append]
    exact ⟨hshape, isEntryShape_cons.mpr ⟨Or.inl ⟨i, a, φ, rfl⟩,
      isEntryShape_singleton_at1_at2 i a ψ false⟩⟩
  | negAnd i a φ ψ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simpa [appendNew_entries] using isEntryShape_append_at1_at2 hshape i a (.neg φ) false
    · simpa [appendNew_entries] using isEntryShape_append_at1_at2 hshape i a (.neg ψ) false
  | dia1 i j a φ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    rw [isEntryShape_append]
    exact ⟨hshape, isEntryShape_cons.mpr ⟨Or.inr (Or.inl ⟨i, .dia1 (.nom1 j),
      Or.inr ⟨j, rfl⟩, rfl⟩), isEntryShape_singleton_at1_at2 j a φ false⟩⟩
  | dia2 i a b φ _ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    rw [isEntryShape_append]
    exact ⟨hshape, isEntryShape_cons.mpr ⟨Or.inr (Or.inr ⟨a, .dia2 (.nom2 b),
      Or.inr ⟨b, rfl⟩, rfl⟩), isEntryShape_singleton_at1_at2 i b φ false⟩⟩
  | dia2d i a b φ _ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    rw [isEntryShape_append]
    exact ⟨hshape, isEntryShape_cons.mpr ⟨Or.inl ⟨i, a, .dia2 (.nom2 b), rfl⟩,
      isEntryShape_singleton_at1_at2 i b φ false⟩⟩
  | negDia1 _ j a φ _ _ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using isEntryShape_append_at1_at2 hshape j a (.neg φ) false
  | negDia2 i _ b φ _ _ _ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using isEntryShape_append_at1_at2 hshape i b (.neg φ) false
  | negDia2d i _ b φ _ _ _ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using isEntryShape_append_at1_at2 hshape i b (.neg φ) false
  | at1 _ j a φ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using isEntryShape_append_at1_at2 hshape j a φ false
  | at2 i _ b φ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using isEntryShape_append_at1_at2 hshape i b φ false
  | negAt1 _ j a φ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using isEntryShape_append_at1_at2 hshape j a (.neg φ) false
  | negAt2 i _ b φ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using isEntryShape_append_at1_at2 hshape i b (.neg φ) false
  | red1 i _ s _ hs _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using isEntryShape_append_at1_s hshape i (Or.inl hs) false
  | red2 _ a t _ ht _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using isEntryShape_append_at2_t hshape a (Or.inl ht) false
  | neg1 _ j _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using
      isEntryShape_append_at1_s hshape j (Or.inl (Or.inl ⟨j, rfl⟩)) false
  | neg2 _ b _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using
      isEntryShape_append_at2_t hshape b (Or.inl (Or.inl ⟨b, rfl⟩)) false
  | id1 _ j a φ _ _ _ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using isEntryShape_append_at1_at2 hshape j a φ false
  | id2 i _ b φ _ _ _ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using isEntryShape_append_at1_at2 hshape i b φ false
  | id1' _ j s _ _ hs _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using isEntryShape_append_at1_s hshape j (Or.inl hs) false
  | id2' _ b t _ _ ht _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using isEntryShape_append_at2_t hshape b (Or.inl ht) false
  | dec i _ a b _ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using isEntryShape_append_at1_at2 hshape i a (.dia2 (.nom2 b)) true
  | bridge1 i _ k _ _ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    simpa [appendNew_entries] using
      isEntryShape_append_at1_s hshape i (Or.inr ⟨k, rfl⟩) true

private lemma step_children_of_isDerivationTableau {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {p : List Bool} {b : Bool} {nd nd' : TableauNode P N₁ N₂}
    (hp : T p = some nd) (hpb : T (p ++ [b]) = some nd') :
    ∃ children, Step c nd children ∧ nd' ∈ children := by
  have hTdef := (isDerivationTableau_def c r T).mp hT
  rcases hTdef.2.2 p nd hp with ⟨hnoneF, hnoneT⟩ | ⟨_, hstep⟩
  · cases b <;> [rw [hnoneF] at hpb; rw [hnoneT] at hpb] <;> cases hpb
  · rcases hstep with ⟨_, hs₁, hF, hT'⟩ | ⟨_, _, hs₂, hF, hT'⟩
    · cases b
      · rw [hF] at hpb; cases hpb; exact ⟨_, hs₁, List.mem_cons_self⟩
      · rw [hT'] at hpb; cases hpb
    · cases b
      · rw [hF] at hpb; cases hpb; exact ⟨_, hs₂, List.mem_cons_self⟩
      · rw [hT'] at hpb; cases hpb; exact ⟨_, hs₂, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- Every node of a derivation tableau rooted at `@_i @_a φ` satisfies `HplFormula.IsEntryShape`. -/
theorem isDerivationTableau_isEntryShape {c : HybridCalculus} {i : N₁} {a : N₂}
    {φ : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i (.at2 a φ)) T)
    (p : List Bool) (nd : TableauNode P N₁ N₂) (hp : T p = some nd) :
    IsEntryShape nd.entries := by
  induction p using List.reverseRecOn generalizing nd with
  | nil =>
    have hroot : T [] = some ⟨[⟨.at1 i (.at2 a φ), false⟩], [], []⟩ :=
      ((isDerivationTableau_def c (.at1 i (.at2 a φ)) T).mp hT).1
    rw [hroot] at hp
    cases hp
    exact isEntryShape_singleton_at1_at2 i a φ false
  | append_singleton q b ih =>
    obtain ⟨nd₀, hq⟩ := Option.isSome_iff_exists.mp
      (hT.isSome_of_prefix ⟨[b], rfl⟩ (by rw [hp]; rfl))
    obtain ⟨children, hstep, hmem⟩ := step_children_of_isDerivationTableau hT hq hp
    exact hstep.isEntryShape (ih nd₀ hq) nd hmem

/-- No entry list satisfying `IsEntryShape` can be simultaneously faithful to a dependent product
model (over nonempty `W₁`, `W₂`) and closed. -/
theorem not_isClosedEntries_of_isDFaithfulEntries {W₁ W₂ : Type*} [Nonempty W₁] [Nonempty W₂]
    {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {l : List (TabEntry P N₁ N₂)} (hshape : IsEntryShape l)
    (hfaith : IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ l) :
    ¬ IsClosedEntries l := by
  intro hclosed
  rw [isClosedEntries_def] at hclosed
  rcases hclosed with ⟨i, a, φ, h₁, h₂⟩ | ⟨i, φ, h₁, h₂⟩ | ⟨a, φ, h₁, h₂⟩
  · have hsat₁ := hfaith.1 i a φ h₁
    have hsat₂ := hfaith.1 i a (.neg φ) h₂
    exact (dSatisfies_neg R₁ R₂ valP valN₁ valN₂ (valN₁ i, valN₂ a) φ).mp hsat₂ hsat₁
  · obtain ⟨y₀⟩ := ‹Nonempty W₂›
    rcases (TabEntry.hasFormula_def l (.at1 i (.neg φ))).mp h₂ with ⟨e₂, he₂, hf₂⟩
    have hs₂ : IsNom1Lit (.neg φ) := by
      rcases hshape e₂ he₂ with ⟨_, _, _, h⟩ | ⟨_, _, hs, h⟩ | ⟨_, _, _, h⟩
      · rw [hf₂] at h; cases h
      · rw [hf₂] at h
        injection h with _ hEq
        rw [← hEq] at hs
        rcases hs with hlit | ⟨_, hdia⟩
        · exact hlit
        · cases hdia
      · rw [hf₂] at h; cases h
    rcases isNom1Lit_iff.mp hs₂ with ⟨k, hk⟩ | ⟨k, hk⟩
    · cases hk
    · cases hk
      have hsat₁ := hfaith.2.1 i (.nom1 k) (Or.inl (Or.inl ⟨k, rfl⟩)) h₁ y₀
      have hsat₂ := hfaith.2.1 i (.neg (.nom1 k)) (Or.inl (Or.inr ⟨k, rfl⟩)) h₂ y₀
      exact (dSatisfies_neg R₁ R₂ valP valN₁ valN₂ (valN₁ i, y₀) (.nom1 k)).mp hsat₂ hsat₁
  · obtain ⟨x₀⟩ := ‹Nonempty W₁›
    rcases (TabEntry.hasFormula_def l (.at2 a (.neg φ))).mp h₂ with ⟨e₂, he₂, hf₂⟩
    have ht₂ : IsNom2Lit (.neg φ) := by
      rcases hshape e₂ he₂ with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, ht, h⟩
      · rw [hf₂] at h; cases h
      · rw [hf₂] at h; cases h
      · rw [hf₂] at h
        injection h with _ hEq
        rw [← hEq] at ht
        rcases ht with hlit | ⟨_, hdia⟩
        · exact hlit
        · cases hdia
    rcases isNom2Lit_iff.mp ht₂ with ⟨c, hc⟩ | ⟨c, hc⟩
    · cases hc
    · cases hc
      have hsat₁ := hfaith.2.2 a (.nom2 c) (Or.inl (Or.inl ⟨c, rfl⟩)) h₁ x₀
      have hsat₂ := hfaith.2.2 a (.neg (.nom2 c)) (Or.inl (Or.inr ⟨c, rfl⟩)) h₂ x₀
      exact (dSatisfies_neg R₁ R₂ valP valN₁ valN₂ (x₀, valN₂ a) (.nom2 c)).mp hsat₂ hsat₁

/-- No entry list satisfying `IsEntryShape` can be simultaneously faithful to an HPL product
model (over nonempty `W₁`, `W₂`) and closed. -/
theorem not_isClosedEntries_of_isFaithfulEntries {W₁ W₂ : Type*} [Nonempty W₁] [Nonempty W₂]
    {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {l : List (TabEntry P N₁ N₂)} (hshape : IsEntryShape l)
    (hfaith : IsFaithfulEntries R₁ R₂ valP valN₁ valN₂ l) :
    ¬ IsClosedEntries l :=
  not_isClosedEntries_of_isDFaithfulEntries hshape hfaith

end EntryShape

section StepFaithfulness

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

private lemma isDFaithfulEntries_update_valN1 {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁}
    {R₂ : W₁ → SetRel W₂ W₂} {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {l : List (TabEntry P N₁ N₂)} (hfaith : IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ l)
    {j : N₁} (hfresh : j ∉ branchNoms1 l) (x' : W₁) :
    ∃ valN₁' : N₁ → W₁,
      valN₁' j = x' ∧
      (∀ k, k ≠ j → valN₁' k = valN₁ k) ∧
      IsDFaithfulEntries R₁ R₂ valP valN₁' valN₂ l := by
  classical
  refine ⟨Function.update valN₁ j x', Function.update_self j x' valN₁,
    fun k hk ↦ Function.update_of_ne hk x' valN₁, ?_⟩
  refine ⟨fun i b ψ hm ↦ ?_, fun i s hs hm y ↦ ?_, fun b t ht hm x ↦ ?_⟩
  · rcases (TabEntry.hasFormula_def l _).mp hm with ⟨e, he, hf⟩
    have hj : j ∉ e.formula.noms1 := fun hmem ↦ hfresh (mem_branchNoms1.mpr ⟨e, he, hmem⟩)
    rw [hf] at hj
    have hne : j ≠ i := fun hEq ↦ hj (by simp [hEq])
    have hjψ : j ∉ ψ.noms1 := fun hmem ↦ hj (by simp [hmem])
    rw [Function.update_of_ne hne.symm x' valN₁]
    exact (dSatisfies_update_valN1 hjψ x').mpr (hfaith.1 i b ψ hm)
  · rcases (TabEntry.hasFormula_def l _).mp hm with ⟨e, he, hf⟩
    have hj : j ∉ e.formula.noms1 := fun hmem ↦ hfresh (mem_branchNoms1.mpr ⟨e, he, hmem⟩)
    rw [hf] at hj
    have hne : j ≠ i := fun hEq ↦ hj (by simp [hEq])
    have hjs : j ∉ s.noms1 := fun hmem ↦ hj (by simp [hmem])
    rw [Function.update_of_ne hne.symm x' valN₁]
    exact (dSatisfies_update_valN1 hjs x').mpr (hfaith.2.1 i s hs hm y)
  · rcases (TabEntry.hasFormula_def l _).mp hm with ⟨e, he, hf⟩
    have hj : j ∉ e.formula.noms1 := fun hmem ↦ hfresh (mem_branchNoms1.mpr ⟨e, he, hmem⟩)
    rw [hf] at hj
    have hjt : j ∉ t.noms1 := by simpa using hj
    exact (dSatisfies_update_valN1 hjt x').mpr (hfaith.2.2 b t ht hm x)

private lemma isDFaithfulEntries_update_valN2 {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁}
    {R₂ : W₁ → SetRel W₂ W₂} {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {l : List (TabEntry P N₁ N₂)} (hfaith : IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ l)
    {b : N₂} (hfresh : b ∉ branchNoms2 l) (y' : W₂) :
    ∃ valN₂' : N₂ → W₂,
      valN₂' b = y' ∧
      (∀ c, c ≠ b → valN₂' c = valN₂ c) ∧
      IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂' l := by
  classical
  refine ⟨Function.update valN₂ b y', Function.update_self b y' valN₂,
    fun c hc ↦ Function.update_of_ne hc y' valN₂, ?_⟩
  refine ⟨fun i a ψ hm ↦ ?_, fun i s hs hm y ↦ ?_, fun a t ht hm x ↦ ?_⟩
  · rcases (TabEntry.hasFormula_def l _).mp hm with ⟨e, he, hf⟩
    have hb : b ∉ e.formula.noms2 := fun hmem ↦ hfresh (mem_branchNoms2.mpr ⟨e, he, hmem⟩)
    rw [hf] at hb
    have hne : b ≠ a := fun hEq ↦ hb (by simp [hEq])
    have hbψ : b ∉ ψ.noms2 := fun hmem ↦ hb (by simp [hmem])
    rw [Function.update_of_ne hne.symm y' valN₂]
    exact (dSatisfies_update_valN2 hbψ y').mpr (hfaith.1 i a ψ hm)
  · rcases (TabEntry.hasFormula_def l _).mp hm with ⟨e, he, hf⟩
    have hb : b ∉ e.formula.noms2 := fun hmem ↦ hfresh (mem_branchNoms2.mpr ⟨e, he, hmem⟩)
    rw [hf] at hb
    have hbs : b ∉ s.noms2 := by simpa using hb
    exact (dSatisfies_update_valN2 hbs y').mpr (hfaith.2.1 i s hs hm y)
  · rcases (TabEntry.hasFormula_def l _).mp hm with ⟨e, he, hf⟩
    have hb : b ∉ e.formula.noms2 := fun hmem ↦ hfresh (mem_branchNoms2.mpr ⟨e, he, hmem⟩)
    rw [hf] at hb
    have hne : b ≠ a := fun hEq ↦ hb (by simp [hEq])
    have hbt : b ∉ t.noms2 := fun hmem ↦ hb (by simp [hmem])
    rw [Function.update_of_ne hne.symm y' valN₂]
    exact (dSatisfies_update_valN2 hbt y').mpr (hfaith.2.2 a t ht hm x)

private lemma isDFaithfulEntries_singleton_at1_s {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁}
    {R₂ : W₁ → SetRel W₂ W₂} {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {j : N₁} {s : HplFormula P N₁ N₂} (hs : IsNom1Lit s ∨ ∃ k, s = .dia1 (.nom1 k))
    {acc : Bool} (hsat : ∀ y : W₂, dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, y) s) :
    IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ [⟨.at1 j s, acc⟩] := by
  refine ⟨fun i b ψ hm ↦ ?_, fun i s' _ hm y ↦ ?_, fun b t _ hm _ ↦ ?_⟩
  · rcases TabEntry.hasFormula_cons.mp hm with hEq | hnil
    · rcases hs with hlit | ⟨k, hk⟩
      · rcases isNom1Lit_iff.mp hlit with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk] at hEq <;> cases hEq
      · rw [hk] at hEq; cases hEq
    · exact False.elim (TabEntry.hasFormula_nil hnil)
  · rcases TabEntry.hasFormula_cons.mp hm with hEq | hnil
    · cases hEq; exact hsat y
    · exact False.elim (TabEntry.hasFormula_nil hnil)
  · rcases TabEntry.hasFormula_cons.mp hm with hEq | hnil
    · cases hEq
    · exact False.elim (TabEntry.hasFormula_nil hnil)

private lemma isDFaithfulEntries_singleton_at2_t {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁}
    {R₂ : W₁ → SetRel W₂ W₂} {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {b : N₂} {t : HplFormula P N₁ N₂} {acc : Bool}
    (hsat : ∀ x : W₁, dSatisfies R₁ R₂ valP valN₁ valN₂ (x, valN₂ b) t) :
    IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ [⟨.at2 b t, acc⟩] := by
  refine ⟨fun i a ψ hm ↦ ?_, fun i s _ hm _ ↦ ?_, fun a t' _ hm x ↦ ?_⟩
  · rcases TabEntry.hasFormula_cons.mp hm with hEq | hnil
    · cases hEq
    · exact False.elim (TabEntry.hasFormula_nil hnil)
  · rcases TabEntry.hasFormula_cons.mp hm with hEq | hnil
    · cases hEq
    · exact False.elim (TabEntry.hasFormula_nil hnil)
  · rcases TabEntry.hasFormula_cons.mp hm with hEq | hnil
    · cases hEq; exact hsat x
    · exact False.elim (TabEntry.hasFormula_nil hnil)

/-- Single-step faithfulness preservation: if `(R₁, R₂, valP, valN₁, valN₂)` is faithful to
`nd.entries`, `Step c nd children`, `R₂` is constant if `c = .hpl`, and `(R₁, R₂)` is decreasing
if `c = .tabDec ∨ c = .tabDecBridge`, then some child `nd' ∈ children` admits nominal valuations
`(valN₁', valN₂')` faithful to `nd'.entries`. -/
theorem exists_dFaithful_step {W₁ W₂ : Type*} [Nonempty W₁] [Nonempty W₂]
    {c : HybridCalculus} {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    (hconst : c = .hpl → ∃ R₂₀, R₂ = fun _ ↦ R₂₀)
    (hdec : (c = .tabDec ∨ c = .tabDecBridge) → IsDecreasing R₁ R₂)
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {nd : TableauNode P N₁ N₂} {children : List (TableauNode P N₁ N₂)}
    (hfaith : IsDFaithfulEntries R₁ R₂ valP valN₁ valN₂ nd.entries)
    (hstep : Step c nd children) :
    ∃ nd' ∈ children, ∃ valN₁' valN₂',
      IsDFaithfulEntries R₁ R₂ valP valN₁' valN₂' nd'.entries := by
  classical
  cases hstep with
  | negNeg i a φ acc hmem _ =>
    have hsat := hfaith.1 i a (.neg (.neg φ)) (TabEntry.hasFormula.of_mem hmem)
    simp only [dSatisfies_neg, not_not] at hsat
    exact ⟨_, List.mem_cons_self, valN₁, valN₂, by simpa [appendNew_entries] using ⟨hfaith, hsat⟩⟩
  | and i a φ ψ acc hmem _ =>
    have hsat := hfaith.1 i a (.and φ ψ) (TabEntry.hasFormula.of_mem hmem)
    rw [dSatisfies_and] at hsat
    refine ⟨_, List.mem_cons_self, valN₁, valN₂, ?_⟩
    rw [appendNew_entries, isDFaithfulEntries_append]
    refine ⟨hfaith, ?_⟩
    rw [show ([⟨.at1 i (.at2 a φ), false⟩, ⟨.at1 i (.at2 a ψ), false⟩] :
        List (TabEntry P N₁ N₂)) =
        [⟨.at1 i (.at2 a φ), false⟩] ++ [⟨.at1 i (.at2 a ψ), false⟩] from rfl,
      isDFaithfulEntries_append, isDFaithfulEntries_singleton_iff,
      isDFaithfulEntries_singleton_iff]
    exact hsat
  | negAnd i a φ ψ acc hmem _ _ =>
    have hsat := hfaith.1 i a (.neg (.and φ ψ)) (TabEntry.hasFormula.of_mem hmem)
    simp only [dSatisfies_neg, dSatisfies_and, not_and] at hsat
    by_cases hφ : dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ i, valN₂ a) φ
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, valN₁, valN₂, ?_⟩
      simpa [appendNew_entries] using ⟨hfaith, hsat hφ⟩
    · refine ⟨_, List.mem_cons_self, valN₁, valN₂, ?_⟩
      simpa [appendNew_entries] using ⟨hfaith, hφ⟩
  | dia1 i j a φ hmem _ hfresh =>
    have hsat := hfaith.1 i a (.dia1 φ) (TabEntry.hasFormula.of_mem hmem)
    obtain ⟨x', hx', hφ⟩ := (dSatisfies_dia1 R₁ R₂ valP valN₁ valN₂ (valN₁ i, valN₂ a) φ).mp hsat
    obtain ⟨valN₁', hj', hagree, hfaith'⟩ := isDFaithfulEntries_update_valN1 hfaith hfresh x'
    have hi_mem : i ∈ branchNoms1 nd.entries :=
      mem_branchNoms1.mpr ⟨_, hmem, by simp⟩
    have hij : i ≠ j := fun hEq ↦ hfresh (hEq ▸ hi_mem)
    have hjφ : j ∉ φ.noms1 := fun hmemφ ↦
      hfresh (mem_branchNoms1.mpr ⟨_, hmem, by simp [hmemφ]⟩)
    have hsat' : dSatisfies R₁ R₂ valP valN₁' valN₂ (valN₁' j, valN₂ a) φ := by
      rw [hj']
      exact (dSatisfies_congr_single_nom1 hjφ (fun k hk ↦ (hagree k hk).symm)).mp hφ
    have hacc' : ∀ y : W₂,
        dSatisfies R₁ R₂ valP valN₁' valN₂ (valN₁' i, y) (.dia1 (.nom1 j)) := by
      intro y
      rw [dSatisfies_dia1]
      exact ⟨x', by simpa [hagree i hij] using hx', by simp [hj']⟩
    refine ⟨_, List.mem_cons_self, valN₁', valN₂, ?_⟩
    rw [isDFaithfulEntries_append]
    refine ⟨hfaith', ?_⟩
    rw [show ([⟨.at1 i (.dia1 (.nom1 j)), true⟩, ⟨.at1 j (.at2 a φ), false⟩] :
        List (TabEntry P N₁ N₂)) =
        [⟨.at1 i (.dia1 (.nom1 j)), true⟩] ++ [⟨.at1 j (.at2 a φ), false⟩] from rfl]
    rw [isDFaithfulEntries_append, isDFaithfulEntries_singleton_iff]
    exact ⟨isDFaithfulEntries_singleton_at1_s (Or.inr ⟨j, rfl⟩) hacc', hsat'⟩
  | dia2 i a b φ hc hmem _ hfresh =>
    obtain ⟨R₂₀, rfl⟩ := hconst hc
    have hsat := hfaith.1 i a (.dia2 φ) (TabEntry.hasFormula.of_mem hmem)
    obtain ⟨y', hy', hφ⟩ :=
      (dSatisfies_dia2 R₁ (fun _ ↦ R₂₀) valP valN₁ valN₂ (valN₁ i, valN₂ a) φ).mp hsat
    obtain ⟨valN₂', hb', hagree, hfaith'⟩ := isDFaithfulEntries_update_valN2 hfaith hfresh y'
    have ha_mem : a ∈ branchNoms2 nd.entries :=
      mem_branchNoms2.mpr ⟨_, hmem, by simp⟩
    have hab : a ≠ b := fun hEq ↦ hfresh (hEq ▸ ha_mem)
    have hbφ : b ∉ φ.noms2 := fun hmemφ ↦
      hfresh (mem_branchNoms2.mpr ⟨_, hmem, by simp [hmemφ]⟩)
    have hsat' : dSatisfies R₁ (fun _ ↦ R₂₀) valP valN₁ valN₂' (valN₁ i, valN₂' b) φ := by
      rw [hb']
      exact (dSatisfies_congr_single_nom2 hbφ (fun c hc' ↦ (hagree c hc').symm)).mp hφ
    have hacc' : ∀ x : W₁,
        dSatisfies R₁ (fun _ ↦ R₂₀) valP valN₁ valN₂' (x, valN₂' a) (.dia2 (.nom2 b)) := by
      intro x
      rw [dSatisfies_dia2]
      exact ⟨y', by simpa [hagree a hab] using hy', by simp [hb']⟩
    refine ⟨_, List.mem_cons_self, valN₁, valN₂', ?_⟩
    rw [isDFaithfulEntries_append]
    refine ⟨hfaith', ?_⟩
    rw [show ([⟨.at2 a (.dia2 (.nom2 b)), false⟩, ⟨.at1 i (.at2 b φ), false⟩] :
        List (TabEntry P N₁ N₂)) =
        [⟨.at2 a (.dia2 (.nom2 b)), false⟩] ++ [⟨.at1 i (.at2 b φ), false⟩] from rfl]
    rw [isDFaithfulEntries_append, isDFaithfulEntries_singleton_iff]
    exact ⟨isDFaithfulEntries_singleton_at2_t hacc', hsat'⟩
  | dia2d i a b φ _ hmem _ hfresh =>
    have hsat := hfaith.1 i a (.dia2 φ) (TabEntry.hasFormula.of_mem hmem)
    obtain ⟨y', hy', hφ⟩ := (dSatisfies_dia2 R₁ R₂ valP valN₁ valN₂ (valN₁ i, valN₂ a) φ).mp hsat
    obtain ⟨valN₂', hb', hagree, hfaith'⟩ := isDFaithfulEntries_update_valN2 hfaith hfresh y'
    have ha_mem : a ∈ branchNoms2 nd.entries :=
      mem_branchNoms2.mpr ⟨_, hmem, by simp⟩
    have hab : a ≠ b := fun hEq ↦ hfresh (hEq ▸ ha_mem)
    have hbφ : b ∉ φ.noms2 := fun hmemφ ↦
      hfresh (mem_branchNoms2.mpr ⟨_, hmem, by simp [hmemφ]⟩)
    have hsat' : dSatisfies R₁ R₂ valP valN₁ valN₂' (valN₁ i, valN₂' b) φ := by
      rw [hb']
      exact (dSatisfies_congr_single_nom2 hbφ (fun c hc' ↦ (hagree c hc').symm)).mp hφ
    have hacc' : dSatisfies R₁ R₂ valP valN₁ valN₂'
        (valN₁ i, valN₂' a) (.dia2 (.nom2 b)) := by
      rw [dSatisfies_dia2]
      exact ⟨y', by simpa [hagree a hab] using hy', by simp [hb']⟩
    refine ⟨_, List.mem_cons_self, valN₁, valN₂', ?_⟩
    rw [isDFaithfulEntries_append]
    refine ⟨hfaith', ?_⟩
    rw [show ([⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩, ⟨.at1 i (.at2 b φ), false⟩] :
        List (TabEntry P N₁ N₂)) =
        [⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩] ++ [⟨.at1 i (.at2 b φ), false⟩] from rfl,
      isDFaithfulEntries_append, isDFaithfulEntries_singleton_iff,
      isDFaithfulEntries_singleton_iff]
    exact ⟨hacc', hsat'⟩
  | negDia1 i j a φ acc₁ acc₂ hmem₁ hmem₂ _ =>
    obtain ⟨y₀⟩ := ‹Nonempty W₂›
    have hsat₁ := hfaith.1 i a (.neg (.dia1 φ)) (TabEntry.hasFormula.of_mem hmem₁)
    have hsat₂ := hfaith.2.1 i (.dia1 (.nom1 j)) (Or.inr ⟨j, rfl⟩)
      (TabEntry.hasFormula.of_mem hmem₂) y₀
    obtain ⟨x', hx', hEq⟩ :=
      (dSatisfies_dia1 R₁ R₂ valP valN₁ valN₂ (valN₁ i, y₀) (.nom1 j)).mp hsat₂
    have hrel : (valN₁ i, valN₁ j) ∈ R₁ := by
      simpa [dSatisfies_nom1] using hEq ▸ hx'
    have hnot : ¬ dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ j, valN₂ a) φ := by
      intro hφ
      exact hsat₁ ((dSatisfies_dia1 R₁ R₂ valP valN₁ valN₂ (valN₁ i, valN₂ a) φ).mpr
        ⟨valN₁ j, hrel, hφ⟩)
    exact ⟨_, List.mem_cons_self, valN₁, valN₂, by simpa [appendNew_entries] using ⟨hfaith, hnot⟩⟩
  | negDia2 i a b φ acc₁ acc₂ hc hmem₁ hmem₂ _ =>
    obtain ⟨R₂₀, rfl⟩ := hconst hc
    obtain ⟨x₀⟩ := ‹Nonempty W₁›
    have hsat₁ := hfaith.1 i a (.neg (.dia2 φ)) (TabEntry.hasFormula.of_mem hmem₁)
    have hsat₂ := hfaith.2.2 a (.dia2 (.nom2 b)) (Or.inr ⟨b, rfl⟩)
      (TabEntry.hasFormula.of_mem hmem₂) x₀
    obtain ⟨y', hy', hEq⟩ :=
      (dSatisfies_dia2 R₁ (fun _ ↦ R₂₀) valP valN₁ valN₂ (x₀, valN₂ a) (.nom2 b)).mp hsat₂
    have hrel : (valN₂ a, valN₂ b) ∈ R₂₀ := by
      simpa [dSatisfies_nom2] using hEq ▸ hy'
    have hnot : ¬ dSatisfies R₁ (fun _ ↦ R₂₀) valP valN₁ valN₂ (valN₁ i, valN₂ b) φ := by
      intro hφ
      exact hsat₁ ((dSatisfies_dia2 R₁ (fun _ ↦ R₂₀) valP valN₁ valN₂
        (valN₁ i, valN₂ a) φ).mpr ⟨valN₂ b, hrel, hφ⟩)
    exact ⟨_, List.mem_cons_self, valN₁, valN₂, by simpa [appendNew_entries] using ⟨hfaith, hnot⟩⟩
  | negDia2d i a b φ acc₁ acc₂ _ hmem₁ hmem₂ _ =>
    have hsat₁ := hfaith.1 i a (.neg (.dia2 φ)) (TabEntry.hasFormula.of_mem hmem₁)
    have hsat₂ := hfaith.1 i a (.dia2 (.nom2 b)) (TabEntry.hasFormula.of_mem hmem₂)
    obtain ⟨y', hy', hEq⟩ :=
      (dSatisfies_dia2 R₁ R₂ valP valN₁ valN₂ (valN₁ i, valN₂ a) (.nom2 b)).mp hsat₂
    have hrel : (valN₂ a, valN₂ b) ∈ R₂ (valN₁ i) := by
      simpa [dSatisfies_nom2] using hEq ▸ hy'
    have hnot : ¬ dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ i, valN₂ b) φ := by
      intro hφ
      exact hsat₁ ((dSatisfies_dia2 R₁ R₂ valP valN₁ valN₂ (valN₁ i, valN₂ a) φ).mpr
        ⟨valN₂ b, hrel, hφ⟩)
    exact ⟨_, List.mem_cons_self, valN₁, valN₂, by simpa [appendNew_entries] using ⟨hfaith, hnot⟩⟩
  | at1 i j a φ acc hmem _ =>
    have hsat := hfaith.1 i a (.at1 j φ) (TabEntry.hasFormula.of_mem hmem)
    rw [dSatisfies_at1] at hsat
    exact ⟨_, List.mem_cons_self, valN₁, valN₂, by simpa [appendNew_entries] using ⟨hfaith, hsat⟩⟩
  | at2 i a b φ acc hmem _ =>
    have hsat := hfaith.1 i a (.at2 b φ) (TabEntry.hasFormula.of_mem hmem)
    rw [dSatisfies_at2] at hsat
    exact ⟨_, List.mem_cons_self, valN₁, valN₂, by simpa [appendNew_entries] using ⟨hfaith, hsat⟩⟩
  | negAt1 i j a φ acc hmem _ =>
    have hsat := hfaith.1 i a (.neg (.at1 j φ)) (TabEntry.hasFormula.of_mem hmem)
    simp only [dSatisfies_neg, dSatisfies_at1] at hsat
    exact ⟨_, List.mem_cons_self, valN₁, valN₂, by simpa [appendNew_entries] using ⟨hfaith, hsat⟩⟩
  | negAt2 i a b φ acc hmem _ =>
    have hsat := hfaith.1 i a (.neg (.at2 b φ)) (TabEntry.hasFormula.of_mem hmem)
    simp only [dSatisfies_neg, dSatisfies_at2] at hsat
    exact ⟨_, List.mem_cons_self, valN₁, valN₂, by simpa [appendNew_entries] using ⟨hfaith, hsat⟩⟩
  | red1 i a s acc hs hmem _ =>
    have hsat := hfaith.1 i a s (TabEntry.hasFormula.of_mem hmem)
    have hsat' : ∀ y : W₂, dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ i, y) s :=
      fun y ↦ (hs.dSatisfies_congr_snd (w := (valN₁ i, valN₂ a)) (w' := (valN₁ i, y)) rfl).mp hsat
    refine ⟨_, List.mem_cons_self, valN₁, valN₂, ?_⟩
    rw [appendNew_entries, isDFaithfulEntries_append]
    exact ⟨hfaith, isDFaithfulEntries_singleton_at1_s (Or.inl hs) hsat'⟩
  | red2 i a t acc ht hmem _ =>
    have hsat := hfaith.1 i a t (TabEntry.hasFormula.of_mem hmem)
    have hsat' : ∀ x : W₁, dSatisfies R₁ R₂ valP valN₁ valN₂ (x, valN₂ a) t :=
      fun x ↦ (ht.dSatisfies_congr_fst (w := (valN₁ i, valN₂ a)) (w' := (x, valN₂ a)) rfl).mp hsat
    refine ⟨_, List.mem_cons_self, valN₁, valN₂, ?_⟩
    rw [appendNew_entries, isDFaithfulEntries_append]
    exact ⟨hfaith, isDFaithfulEntries_singleton_at2_t hsat'⟩
  | neg1 i j acc _ _ =>
    refine ⟨_, List.mem_cons_self, valN₁, valN₂, ?_⟩
    rw [appendNew_entries, isDFaithfulEntries_append]
    exact ⟨hfaith, isDFaithfulEntries_singleton_at1_s (Or.inl (Or.inl ⟨j, rfl⟩)) (fun _ ↦ rfl)⟩
  | neg2 a b acc _ _ =>
    refine ⟨_, List.mem_cons_self, valN₁, valN₂, ?_⟩
    rw [appendNew_entries, isDFaithfulEntries_append]
    exact ⟨hfaith, isDFaithfulEntries_singleton_at2_t (fun _ ↦ rfl)⟩
  | id1 i j a φ acc₁ acc₂ hmem₁ hmem₂ _ _ =>
    obtain ⟨y₀⟩ := ‹Nonempty W₂›
    have hsat₁ := hfaith.1 i a φ (TabEntry.hasFormula.of_mem hmem₁)
    have hsat₂ := hfaith.2.1 i (.nom1 j) (Or.inl (Or.inl ⟨j, rfl⟩))
      (TabEntry.hasFormula.of_mem hmem₂) y₀
    rw [dSatisfies_nom1] at hsat₂
    dsimp at hsat₂
    rw [hsat₂] at hsat₁
    exact ⟨_, List.mem_cons_self, valN₁, valN₂,
      by simpa [appendNew_entries] using ⟨hfaith, hsat₁⟩⟩
  | id2 i a b φ acc₁ acc₂ hmem₁ hmem₂ _ _ =>
    obtain ⟨x₀⟩ := ‹Nonempty W₁›
    have hsat₁ := hfaith.1 i a φ (TabEntry.hasFormula.of_mem hmem₁)
    have hsat₂ := hfaith.2.2 a (.nom2 b) (Or.inl (Or.inl ⟨b, rfl⟩))
      (TabEntry.hasFormula.of_mem hmem₂) x₀
    rw [dSatisfies_nom2] at hsat₂
    dsimp at hsat₂
    rw [hsat₂] at hsat₁
    exact ⟨_, List.mem_cons_self, valN₁, valN₂,
      by simpa [appendNew_entries] using ⟨hfaith, hsat₁⟩⟩
  | id1' i j s acc₁ acc₂ hs hmem₁ hmem₂ _ =>
    obtain ⟨y₀⟩ := ‹Nonempty W₂›
    have hsat₁ := hfaith.2.1 i s (Or.inl hs) (TabEntry.hasFormula.of_mem hmem₁)
    have hsat₂ := hfaith.2.1 i (.nom1 j) (Or.inl (Or.inl ⟨j, rfl⟩))
      (TabEntry.hasFormula.of_mem hmem₂) y₀
    rw [dSatisfies_nom1] at hsat₂
    refine ⟨_, List.mem_cons_self, valN₁, valN₂, ?_⟩
    rw [appendNew_entries, isDFaithfulEntries_append]
    exact ⟨hfaith, isDFaithfulEntries_singleton_at1_s (Or.inl hs)
      fun y ↦ by rw [← hsat₂]; exact hsat₁ y⟩
  | id2' a b t acc₁ acc₂ ht hmem₁ hmem₂ _ =>
    obtain ⟨x₀⟩ := ‹Nonempty W₁›
    have hsat₁ := hfaith.2.2 a t (Or.inl ht) (TabEntry.hasFormula.of_mem hmem₁)
    have hsat₂ := hfaith.2.2 a (.nom2 b) (Or.inl (Or.inl ⟨b, rfl⟩))
      (TabEntry.hasFormula.of_mem hmem₂) x₀
    rw [dSatisfies_nom2] at hsat₂
    refine ⟨_, List.mem_cons_self, valN₁, valN₂, ?_⟩
    rw [appendNew_entries, isDFaithfulEntries_append]
    exact ⟨hfaith, isDFaithfulEntries_singleton_at2_t
      fun x ↦ by rw [← hsat₂]; exact hsat₁ x⟩
  | dec i j a b hc hmem₁ hmem₂ _ =>
    obtain ⟨y₀⟩ := ‹Nonempty W₂›
    have hsat₁ := hfaith.2.1 i (.dia1 (.nom1 j)) (Or.inr ⟨j, rfl⟩)
      (TabEntry.hasFormula.of_mem hmem₁) y₀
    have hsat₂ := hfaith.1 j a (.dia2 (.nom2 b)) (TabEntry.hasFormula.of_mem hmem₂)
    obtain ⟨x', hx', hEq₁⟩ :=
      (dSatisfies_dia1 R₁ R₂ valP valN₁ valN₂ (valN₁ i, y₀) (.nom1 j)).mp hsat₁
    obtain ⟨y', hy', hEq₂⟩ :=
      (dSatisfies_dia2 R₁ R₂ valP valN₁ valN₂ (valN₁ j, valN₂ a) (.nom2 b)).mp hsat₂
    have hrel₁ : (valN₁ i, valN₁ j) ∈ R₁ := by simpa [dSatisfies_nom1] using hEq₁ ▸ hx'
    have hrel₂ : (valN₂ a, valN₂ b) ∈ R₂ (valN₁ j) := by simpa [dSatisfies_nom2] using hEq₂ ▸ hy'
    have hrel_dec : (valN₂ a, valN₂ b) ∈ R₂ (valN₁ i) := (hdec hc).subset hrel₁ hrel₂
    refine ⟨_, List.mem_cons_self, valN₁, valN₂, ?_⟩
    rw [appendNew_entries, isDFaithfulEntries_append, isDFaithfulEntries_singleton_iff,
      dSatisfies_dia2]
    exact ⟨hfaith, valN₂ b, hrel_dec, by simp⟩
  | bridge1 i j k acc hc hmem₁ hmem₂ _ =>
    obtain ⟨y₀⟩ := ‹Nonempty W₂›
    have hsat₁ := hfaith.2.1 i (.dia1 (.nom1 j)) (Or.inr ⟨j, rfl⟩)
      (TabEntry.hasFormula.of_mem hmem₁) y₀
    have hsat₂ := hfaith.2.1 j (.nom1 k) (Or.inl (Or.inl ⟨k, rfl⟩))
      (TabEntry.hasFormula.of_mem hmem₂) y₀
    obtain ⟨x', hx', hEq₁⟩ :=
      (dSatisfies_dia1 R₁ R₂ valP valN₁ valN₂ (valN₁ i, y₀) (.nom1 j)).mp hsat₁
    rw [dSatisfies_nom1] at hsat₂
    have hrel : (valN₁ i, valN₁ k) ∈ R₁ := by
      rw [← hsat₂]
      simpa [dSatisfies_nom1] using hEq₁ ▸ hx'
    refine ⟨_, List.mem_cons_self, valN₁, valN₂, ?_⟩
    rw [appendNew_entries, isDFaithfulEntries_append]
    exact ⟨hfaith, isDFaithfulEntries_singleton_at1_s (Or.inr ⟨k, rfl⟩)
      fun y ↦ (dSatisfies_dia1 R₁ R₂ valP valN₁ valN₂ (valN₁ i, y) (.nom1 k)).mpr
        ⟨valN₁ k, hrel, by simp⟩⟩

/-- HPL specialization of `HplFormula.exists_dFaithful_step` for independent product models. -/
theorem exists_faithful_step {W₁ W₂ : Type*} [Nonempty W₁] [Nonempty W₂]
    {c : HybridCalculus} {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {nd : TableauNode P N₁ N₂} {children : List (TableauNode P N₁ N₂)}
    (hfaith : IsFaithfulEntries R₁ R₂ valP valN₁ valN₂ nd.entries)
    (hstep : Step c nd children) :
    ∃ nd' ∈ children, ∃ valN₁' valN₂',
      IsFaithfulEntries R₁ R₂ valP valN₁' valN₂' nd'.entries :=
  exists_dFaithful_step (fun _ ↦ ⟨R₂, rfl⟩) (fun _ ↦ isDecreasing_const R₁ R₂) hfaith hstep

end StepFaithfulness

section Soundness

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Maximal-branch faithfulness: if `T` is a derivation tableau for calculus `c` rooted at
`@_i @_a φ` with all maximal branches finite, `R₂` is constant if `c = .hpl`, `(R₁, R₂)` is
decreasing if `c = .tabDec ∨ c = .tabDecBridge`, and `(R₁, R₂, valP, valN₁, valN₂)` satisfies
`φ` at `(valN₁ i, valN₂ a)`, then some maximal finite branch `p` (`T p = some nd`) has nominal
valuations `(valN₁', valN₂')` faithful to `nd.entries`. -/
theorem exists_maxBranch_dFaithful {W₁ W₂ : Type*} [Nonempty W₁] [Nonempty W₂]
    {c : HybridCalculus} {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    (hconst : c = .hpl → ∃ R₂₀, R₂ = fun _ ↦ R₂₀)
    (hdec : (c = .tabDec ∨ c = .tabDecBridge) → IsDecreasing R₁ R₂)
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i (.at2 a φ)) T)
    (hfin : ∀ b, IsMaximalBranch T b → ∃ p, b = .finite p)
    (hsat : dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ i, valN₂ a) φ) :
    ∃ p nd valN₁' valN₂',
      IsMaximalBranch T (.finite p) ∧ T p = some nd ∧
        IsDFaithfulEntries R₁ R₂ valP valN₁' valN₂' nd.entries := by
  classical
  by_contra hno
  push Not at hno
  have hstepEx : ∀ (p : List Bool) (nd : TableauNode P N₁ N₂)
      (v₁ : N₁ → W₁) (v₂ : N₂ → W₂),
      T p = some nd → IsDFaithfulEntries R₁ R₂ valP v₁ v₂ nd.entries →
      ∃ (b : Bool) (nd' : TableauNode P N₁ N₂) (v₁' : N₁ → W₁) (v₂' : N₂ → W₂),
        T (p ++ [b]) = some nd' ∧ IsDFaithfulEntries R₁ R₂ valP v₁' v₂' nd'.entries := by
    intro p nd v₁ v₂ hp hfaith
    have hTdef := (isDerivationTableau_def c (.at1 i (.at2 a φ)) T).mp hT
    rcases hTdef.2.2 p nd hp with ⟨hF, hT'⟩ | ⟨_, hch⟩
    · exfalso
      exact hno p nd v₁ v₂ (isMaximalBranch_finite T p |>.mpr ⟨by rw [hp]; rfl, hF, hT'⟩)
        hp hfaith
    · rcases hch with ⟨nd₁, hs₁, hF, _⟩ | ⟨ndL, ndR, hs₂, hF, hT'⟩
      · obtain ⟨nd', hmem, v₁', v₂', hfaith'⟩ :=
          exists_dFaithful_step hconst hdec hfaith hs₁
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl
        exact ⟨false, nd', v₁', v₂', hF, hfaith'⟩
      · obtain ⟨nd', hmem, v₁', v₂', hfaith'⟩ :=
          exists_dFaithful_step hconst hdec hfaith hs₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨false, nd', v₁', v₂', hF, hfaith'⟩
        · exact ⟨true, nd', v₁', v₂', hT', hfaith'⟩
  let State := { x : List Bool × TableauNode P N₁ N₂ × (N₁ → W₁) × (N₂ → W₂) //
    T x.1 = some x.2.1 ∧ IsDFaithfulEntries R₁ R₂ valP x.2.2.1 x.2.2.2 x.2.1.entries }
  have hroot : T [] = some ⟨[⟨.at1 i (.at2 a φ), false⟩], [], []⟩ :=
    ((isDerivationTableau_def c (.at1 i (.at2 a φ)) T).mp hT).1
  let s₀ : State :=
    ⟨([], ⟨[⟨.at1 i (.at2 a φ), false⟩], [], []⟩, valN₁, valN₂), hroot,
      isDFaithfulEntries_singleton_iff.mpr hsat⟩
  let nextB (s : State) : Bool :=
    Classical.choose (hstepEx s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2 s.2.1 s.2.2)
  let nextS (s : State) : State :=
    let ex := Classical.choose_spec
      (hstepEx s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2 s.2.1 s.2.2)
    let nd' := Classical.choose ex
    let ex₁ := Classical.choose_spec ex
    let v₁' := Classical.choose ex₁
    let ex₂ := Classical.choose_spec ex₁
    let v₂' := Classical.choose ex₂
    let h := Classical.choose_spec ex₂
    ⟨(s.1.1 ++ [nextB s], nd', v₁', v₂'), h.1, h.2⟩
  let seq : ℕ → State := Nat.rec s₀ (fun _ s ↦ nextS s)
  let f : ℕ → Bool := fun n ↦ nextB (seq n)
  have hpref : ∀ n : ℕ, (seq n).1.1 = prefixList f n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change (nextS (seq n)).1.1 = prefixList f n ++ [f n]
      rw [← ih]
  have hinf : IsMaximalBranch T (.infinite f) := by
    intro n
    have hn := (seq n).2.1
    rw [hpref n] at hn
    rw [hn]
    rfl
  obtain ⟨p, hp⟩ := hfin (.infinite f) hinf
  cases hp

/-- HPL specialization of `HplFormula.exists_maxBranch_dFaithful`. -/
theorem exists_maxBranch_faithful {W₁ W₂ : Type*} [Nonempty W₁] [Nonempty W₂]
    {c : HybridCalculus} {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i (.at2 a φ)) T)
    (hfin : ∀ b, IsMaximalBranch T b → ∃ p, b = .finite p)
    (hsat : Satisfies R₁ R₂ valP valN₁ valN₂ (valN₁ i, valN₂ a) φ) :
    ∃ p nd valN₁' valN₂',
      IsMaximalBranch T (.finite p) ∧ T p = some nd ∧
        IsFaithfulEntries R₁ R₂ valP valN₁' valN₂' nd.entries :=
  exists_maxBranch_dFaithful (fun _ ↦ ⟨R₂, rfl⟩) (fun _ ↦ isDecreasing_const R₁ R₂)
    hT hfin hsat

private lemma dSatisfies_of_provable {W₁ W₂ : Type*} [Nonempty W₁] [Nonempty W₂]
    {c : HybridCalculus} {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    (hconst : c = .hpl → ∃ R₂₀, R₂ = fun _ ↦ R₂₀)
    (hdec : (c = .tabDec ∨ c = .tabDecBridge) → IsDecreasing R₁ R₂)
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂} (hprov : Provable c φ) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w φ := by
  classical
  by_contra hnot
  obtain ⟨i, a, hi, ha, T, hT, hclosed⟩ := (provable_def c φ).mp hprov
  let valN₁' : N₁ → W₁ := Function.update valN₁ i w.1
  let valN₂' : N₂ → W₂ := Function.update valN₂ a w.2
  have hsat' : dSatisfies R₁ R₂ valP valN₁' valN₂' (valN₁' i, valN₂' a) (.neg φ) := by
    have hw : (valN₁' i, valN₂' a) = w := by
      ext <;> simp [valN₁', valN₂']
    rw [hw, dSatisfies_neg]
    have hcongr1 :
        dSatisfies R₁ R₂ valP valN₁' valN₂' w φ ↔ dSatisfies R₁ R₂ valP valN₁ valN₂' w φ :=
      dSatisfies_update_valN1 hi w.1
    have hcongr2 :
        dSatisfies R₁ R₂ valP valN₁ valN₂' w φ ↔ dSatisfies R₁ R₂ valP valN₁ valN₂ w φ :=
      dSatisfies_update_valN2 ha w.2
    rw [hcongr1, hcongr2]
    exact hnot
  have hfin : ∀ b, IsMaximalBranch T b → ∃ p, b = .finite p :=
    fun b hb ↦ closedTableau_branches_finite hT hclosed hb
  obtain ⟨p, nd, valN₁'', valN₂'', hmax, hp, hfaith⟩ :=
    exists_maxBranch_dFaithful hconst hdec hT hfin hsat'
  have hopen : ¬ IsClosedEntries nd.entries :=
    not_isClosedEntries_of_isDFaithfulEntries
      (isDerivationTableau_isEntryShape hT p nd hp) hfaith
  have hcl : IsClosedEntries nd.entries :=
    (isClosedBranch_finite_iff hT hp).mp (((isClosedTableau_def T).mp hclosed) (.finite p) hmax)
  exact hopen hcl

/-- Soundness of HPL tableau provability: every formula provable in `.hpl` is universally valid
across all nonempty countable product frames. -/
theorem provable_hpl_sound {φ : HplFormula P N₁ N₂} (h : Provable .hpl φ) : Valid φ := by
  rw [valid_def]
  intro W₁ W₂ _ _ _ _ R₁ R₂ valP valN₁ valN₂ w
  rw [satisfies_iff_dSatisfies]
  exact dSatisfies_of_provable (fun _ ↦ ⟨R₂, rfl⟩) (by rintro (hc | hc) <;> cases hc) h

/-- Sequent soundness for HPL: if `Γ ⊢ Δ` in `.hpl`, then `Γ ⊨ Δ`. -/
theorem sequentProvable_hpl_sound [Nonempty P] {Γ Δ : Finset (HplFormula P N₁ N₂)}
    (h : SequentProvable .hpl Γ Δ) : SemanticEntails Γ Δ := by
  rw [semanticEntails_def]
  rw [sequentProvable_def] at h
  exact provable_hpl_sound h

/-- Soundness of HdPL tableau provability: every formula provable in `.hdpl` is universally valid
across all nonempty countable dependent product frames. -/
theorem provable_hdpl_sound {φ : HplFormula P N₁ N₂} (h : Provable .hdpl φ) : DValid φ := by
  rw [dValid_def]
  intro W₁ W₂ _ _ _ _ R₁ R₂ valP valN₁ valN₂ w
  exact dSatisfies_of_provable (by intro hc; cases hc) (by rintro (hc | hc) <;> cases hc) h

/-- Sequent soundness for HdPL: if `Γ ⊢ Δ` in `.hdpl`, then `Γ ⊨ Δ` over dependent product
frames. -/
theorem sequentProvable_hdpl_sound [Nonempty P] {Γ Δ : Finset (HplFormula P N₁ N₂)}
    (h : SequentProvable .hdpl Γ Δ) : DSemanticEntails Γ Δ := by
  rw [dSemanticEntails_def]
  rw [sequentProvable_def] at h
  exact provable_hdpl_sound h

/-- Soundness of $\mathbf{TAB}+Dec$: every formula provable in `.tabDec` is valid across all
nonempty countable decreasing dependent product frames. -/
theorem provable_tabDec_sound {φ : HplFormula P N₁ N₂} (h : Provable .tabDec φ) : DecValid φ := by
  rw [decValid_def]
  intro W₁ W₂ _ _ _ _ R₁ R₂ hdec valP valN₁ valN₂ w
  exact dSatisfies_of_provable (by intro hc; cases hc) (fun _ ↦ hdec) h

/-- Sequent soundness for $\mathbf{TAB}+Dec$: if `Γ ⊢ Δ` in `.tabDec`, then `⋀ Γ → ⋁ Δ` is
valid across all nonempty countable decreasing dependent product frames. -/
theorem sequentProvable_tabDec_sound [Nonempty P] {Γ Δ : Finset (HplFormula P N₁ N₂)}
    (h : SequentProvable .tabDec Γ Δ) : DecValid (.imp (.conjFinset Γ) (.disjFinset Δ)) := by
  rw [sequentProvable_def] at h
  exact provable_tabDec_sound h

/-- Soundness of $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$: every formula provable in
`.tabDecBridge` is valid across all nonempty countable decreasing dependent product frames. -/
theorem provable_tabDecBridge_sound {φ : HplFormula P N₁ N₂}
    (h : Provable .tabDecBridge φ) : DecValid φ := by
  rw [decValid_def]
  intro W₁ W₂ _ _ _ _ R₁ R₂ hdec valP valN₁ valN₂ w
  exact dSatisfies_of_provable (by intro hc; cases hc) (fun _ ↦ hdec) h

/-- Sequent soundness for $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$: if `Γ ⊢ Δ` in
`.tabDecBridge`, then `⋀ Γ → ⋁ Δ` is valid across all nonempty countable decreasing dependent
product frames. -/
theorem sequentProvable_tabDecBridge_sound [Nonempty P] {Γ Δ : Finset (HplFormula P N₁ N₂)}
    (h : SequentProvable .tabDecBridge Γ Δ) :
    DecValid (.imp (.conjFinset Γ) (.disjFinset Δ)) := by
  rw [sequentProvable_def] at h
  exact provable_tabDecBridge_sound h

end Soundness

end HplFormula

end Papers.arxiv_2210_09630
